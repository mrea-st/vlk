use std::time::Instant;

use serde_json::{Map, Value, json};

use crate::loader::Image;
use crate::loader::image_reads::unsigned;
use vlk_arch::arch::DataModel;
use vlk_base::deadline::passed;
use vlk_base::error::Result;
use vlk_base::target::{Format, Isa};
use vlk_types::types::{CType, Definition, Member, Precision};

use super::{bytes, error, little_endian, pointer_width, span};

const MAX_VALUES: u64 = 65536;
const MAX_BYTES: u64 = 16 * 1024 * 1024;

#[derive(Clone, Copy)]
enum Scalar {
    Integer { bits: u32, signed: bool },
    Float(Precision),
}

impl Scalar {
    fn size(self) -> u64 {
        match self {
            Self::Integer { bits, .. } => u64::from(bits / 8),
            Self::Float(Precision::Single) => 4,
            Self::Float(Precision::Double) => 8,
        }
    }
}

struct Reader<'image> {
    image: &'image Image,
    little: bool,
    definitions: Vec<Definition>,
    members: Vec<Member>,
    remaining: u64,
    deadline: Option<Instant>,
}

impl Reader<'_> {
    fn scalar(&self, name: &str) -> Option<Scalar> {
        let ty = CType::Named(name.to_owned());
        let precision = match name {
            "f32" => Some(Precision::Single),
            "f64" => Some(Precision::Double),
            _ => ty.precision(),
        };
        if let Some(precision) = precision {
            return Some(Scalar::Float(precision));
        }
        let model = DataModel::of(self.image.isa, self.image.format);
        ty.integer_in(model).map(|(bits, signed)| Scalar::Integer {
            bits,
            signed: signed && !(ty.is_plain_char() && self.unsigned_char()),
        })
    }

    /// Whether the platform's `char` has no sign.
    fn unsigned_char(&self) -> bool {
        self.image.format == Format::Elf
            && matches!(
                self.image.isa,
                Isa::Arm32
                    | Isa::AArch64
                    | Isa::PowerPc
                    | Isa::PowerPc64
                    | Isa::RiscV32
                    | Isa::RiscV64
            )
    }

    fn array(&self, name: &str) -> Result<Option<(String, u64)>> {
        if name.ends_with(']') {
            let Some((base, dimensions)) = name.split_once('[') else {
                return Err(error("array type must be TYPE[N]"));
            };
            let Some((count, rest)) = dimensions.split_once(']') else {
                return Err(error("array type must be TYPE[N]"));
            };
            let Ok(count) = count.parse::<u64>() else {
                return Err(error("array length must be an unsigned integer"));
            };
            if count == 0 || count > MAX_VALUES {
                return Err(error("array length must be between 1 and 65536"));
            }
            if !rest.is_empty() && !rest.starts_with('[') {
                return Err(error("invalid array dimensions"));
            }
            return Ok(Some((format!("{}{rest}", base.trim()), count)));
        }
        Ok(None)
    }

    fn size(&self, name: &str, depth: usize) -> Result<u64> {
        if depth > 16 {
            return Err(error("type nesting exceeds 16 levels"));
        }
        let array = self.array(name)?;
        if let Some((base, count)) = array {
            let size = self.size(&base, depth + 1)?;
            return match size.checked_mul(count).filter(|size| *size <= MAX_BYTES) {
                Some(size) => Ok(size),
                None => Err(error("array size exceeds 16 MiB")),
            };
        }
        if name == "pointer" || name.ends_with('*') {
            return pointer_width(self.image);
        }
        if let Some(scalar) = self.scalar(name) {
            return Ok(scalar.size());
        }
        if name.starts_with("struct ") {
            let mut found = self
                .definitions
                .iter()
                .filter(|definition| definition.name == name);
            if let Some(definition) = found.next() {
                // Different compilation units may give the same tag different layouts.
                if found.any(|other| {
                    other.size != definition.size || other.members != definition.members
                }) {
                    return Err(error(format!("ambiguous debug type: {name}")));
                }
                if definition.size > 0 && definition.size <= MAX_BYTES {
                    return Ok(definition.size);
                }
            }
        }
        Err(error(format!("unknown or unsupported memory type: {name}")))
    }

    fn value(&mut self, address: u64, name: &str, depth: usize) -> Result<(Value, u64)> {
        passed(self.deadline)?;
        if self.remaining == 0 || depth > 16 {
            return Err(error("read exceeds value count or type nesting limit"));
        }
        self.remaining -= 1;
        if name == "cstring" || name == "utf16" {
            return self.string(address, name == "utf16");
        }
        let size = self.size(name, depth)?;
        let value_bytes = bytes(self.image, address, size)?;
        let array = self.array(name)?;
        if let Some((base, count)) = array {
            let mut values = Vec::new();
            let mut at = address;
            for _ in 0..count {
                let (value, width) = self.value(at, &base, depth + 1)?;
                values.push(value);
                at = match at.checked_add(width) {
                    Some(at) => at,
                    None => return Err(error("array address overflow")),
                };
            }
            return Ok((json!(values), size));
        }
        if let Some(tag) = name.strip_prefix("struct ")
            && !name.ends_with('*')
        {
            let fields: Vec<Member> = self
                .members
                .iter()
                .filter(|member| member.structure == tag)
                .cloned()
                .collect();
            let mut result = Map::new();
            for field in fields {
                if result.contains_key(&field.name) {
                    continue;
                }
                let Ok(offset) = u64::try_from(field.offset) else {
                    return Err(error("negative debug field offset"));
                };
                let Some(end) = offset.checked_add(field.width).filter(|end| *end <= size) else {
                    return Err(error("debug field exceeds structure size"));
                };
                let Some(at) = address.checked_add(offset) else {
                    return Err(error("debug field address overflow"));
                };
                let field_type = self.member_type(&field.ty, end - offset, depth + 1)?;
                let (value, width) = self.value(at, &field_type, depth + 1)?;
                if width != field.width {
                    return Err(error(format!(
                        "unsupported debug field layout: {}",
                        field.name
                    )));
                }
                result.insert(field.name, value);
            }
            if result.is_empty() {
                return Err(error(format!("no readable fields for {name}")));
            }
            return Ok((Value::Object(result), size));
        }
        let raw = unsigned(&value_bytes, self.little);
        let finite = |value: f64, text: String| {
            if value.is_finite() {
                json!(value)
            } else {
                json!(text)
            }
        };
        let scalar = self.scalar(name).filter(|_| !name.ends_with('*'));
        let value = match scalar {
            Some(Scalar::Float(Precision::Single)) => {
                let value = f32::from_bits(raw as u32);
                finite(value.into(), value.to_string())
            }
            Some(Scalar::Float(Precision::Double)) => {
                let value = f64::from_bits(raw);
                finite(value, value.to_string())
            }
            Some(Scalar::Integer { signed: true, .. }) => {
                let shift = 64 - size * 8;
                let value = ((raw << shift) as i64) >> shift;
                if size == 8 {
                    json!(value.to_string())
                } else {
                    json!(value)
                }
            }
            Some(Scalar::Integer { .. }) if size < 8 => json!(raw),
            _ => json!(vlk_base::addr::format(raw)),
        };
        Ok((value, size))
    }

    fn member_type(&self, ty: &CType, width: u64, depth: usize) -> Result<String> {
        match ty {
            CType::Array(base) => {
                let base_name = self.member_type(base, 0, depth + 1)?;
                let size = self.size(&base_name, depth + 1)?;
                if width == 0 || !width.is_multiple_of(size) {
                    return Err(error("unknown debug array length"));
                }
                Ok(format!("{base_name}[{}]", width / size))
            }
            _ => Ok(ty.to_string()),
        }
    }

    fn string(&self, address: u64, utf16: bool) -> Result<(Value, u64)> {
        let width = if utf16 { 2 } else { 1 };
        let mut consumed = 0u64;
        let mut units = Vec::new();
        loop {
            passed(self.deadline)?;
            consumed += width;
            if consumed > MAX_BYTES {
                return Err(error("unterminated string exceeds 16 MiB"));
            }
            // Validate the entire prefix, so adjacent sections cannot complete a string.
            span(self.image, address, consumed)?;
            let Some(at) = address.checked_add(consumed - width) else {
                return Err(error("string address overflow"));
            };
            let unit_bytes = bytes(self.image, at, width)?;
            let unit = unsigned(&unit_bytes, self.little) as u16;
            if unit == 0 {
                break;
            }
            units.push(unit);
        }
        let text = if utf16 {
            match String::from_utf16(&units) {
                Ok(text) => text,
                Err(_) => return Err(error(format!("invalid UTF-16 string at 0x{address:x}"))),
            }
        } else {
            let bytes: Vec<u8> = units.into_iter().map(|unit| unit as u8).collect();
            match String::from_utf8(bytes) {
                Ok(text) => text,
                Err(_) => return Err(error(format!("C string at 0x{address:x} is not UTF-8"))),
            }
        };
        Ok((json!(text), consumed))
    }
}

pub fn read(
    image: &Image,
    address: u64,
    name: &str,
    count: u64,
    deadline: Option<Instant>,
) -> Result<Value> {
    passed(deadline)?;
    if count > MAX_VALUES || name.len() > 4096 {
        return Err(error(
            "read count exceeds 65536 or type name exceeds 4096 bytes",
        ));
    }
    let little = little_endian(image, "native")?;
    let mut reader = Reader {
        image,
        little,
        definitions: Vec::new(),
        members: Vec::new(),
        remaining: MAX_VALUES,
        deadline,
    };
    if name.contains("struct ") {
        // Units repeat what they include, and functions what their unit defines.
        let mut units = std::collections::BTreeSet::new();
        let mut definitions = std::collections::BTreeSet::new();
        let mut members = std::collections::BTreeSet::new();
        for function in image.functions.values() {
            passed(deadline)?;
            if let Some(types) = crate::loader::dwarf::function_types(image, function.addr) {
                if !units.insert((types.source.function.unit, types.abi.is_ok())) {
                    continue;
                }
                let unit = crate::loader::dwarf::unit_types(image, &types);
                let new_definitions = unit.definitions.iter().filter(|definition| {
                    definitions.insert((
                        definition.name.clone(),
                        definition.size,
                        definition.members.clone(),
                    ))
                });
                reader.definitions.extend(new_definitions.cloned());
                let new_members = unit.members.iter().filter(|member| {
                    members.insert((
                        member.structure.clone(),
                        member.offset,
                        member.name.clone(),
                        member.ty.to_string(),
                    ))
                });
                reader.members.extend(new_members.cloned());
                if reader.definitions.len() > MAX_VALUES as usize
                    || reader.members.len() > MAX_VALUES as usize
                {
                    return Err(error(
                        "debug type information exceeds 65536 definitions or fields",
                    ));
                }
            }
        }
    }
    let mut values = Vec::new();
    let mut at = address;
    for _ in 0..count {
        let (value, size) = reader.value(at, name.trim(), 0)?;
        values.push(value);
        at = match at.checked_add(size) {
            Some(at) => at,
            None => return Err(error(format!("read at 0x{address:x}: address overflow"))),
        };
        if at - address > MAX_BYTES {
            return Err(error("read exceeds 16 MiB"));
        }
        span(image, address, at - address)?;
    }
    if count == 0 {
        span(image, address, 0)?;
        if name != "cstring"
            && name != "utf16"
            && let Err(error) = reader.size(name.trim(), 0)
        {
            return Err(error);
        }
    }
    Ok(
        json!({"addr": vlk_base::addr::format(address), "type": name, "values": values, "bytes": at - address}),
    )
}
