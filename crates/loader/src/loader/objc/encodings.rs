//! The types that the encodings of Objective-C methods give: what each takes and returns.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use rustc_hash::FxHashMap;
use vlk_types::types::abi::{LayoutField, LayoutKind, TypeLayout};
use vlk_types::types::calls::{FunctionSource, TypeSource};
use vlk_types::types::{CType, Convention, Definition, Member, Precision};

use crate::loader::Image;
use crate::loader::dwarf::{FunctionTypes, UnitTypes};

/// The unit that [`FunctionTypes`] of this source name.
pub(in crate::loader) const SOURCE: u64 = u64::MAX - 1;

/// How many types deep a type is followed.
const DEPTH: usize = 16;

/// A method of a class or a category of the image, or one that a protocol declares.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Method {
    /// Where its code is, which one of a protocol has not.
    pub address: Option<u64>,
    pub selector: String,
    /// The types of the result and the arguments, each before its place.
    pub encoding: String,
}

type Declared = Option<Arc<FunctionTypes>>;

/// What the methods of an image declare.
#[derive(Debug, Default)]
pub struct MethodTypes {
    /// None where methods that share code have other types.
    addresses: FxHashMap<u64, Declared>,
    /// None where methods that answer one selector have other types.
    selectors: FxHashMap<String, Declared>,
    unit: Arc<UnitTypes>,
}

impl MethodTypes {
    fn read(image: &Image) -> Self {
        let mut found = Self::default();
        if image.objc_methods.is_empty() {
            return found;
        }
        let mut records = Records::default();
        let mut encodings: FxHashMap<(&str, usize), Declared> = FxHashMap::default();
        for method in &image.objc_methods {
            let colons = method.selector.matches(':').count();
            encodings
                .entry((&method.encoding, colons))
                .or_insert_with(|| {
                    let method = Signature::parse(&method.encoding, &mut records)?;
                    (method.arguments.len() == 2 + colons).then(|| method.types(image))?
                });
        }
        records.drop_ambiguous();
        for declared in encodings.values_mut() {
            declared.take_if(|types| {
                let params = types.params.iter().filter_map(|(_, ty)| ty.as_ref());
                let mut held = params.chain(&types.ret).filter_map(CType::structure);
                held.any(|tag| !records.known.contains_key(tag))
            });
        }
        found.unit = Arc::new(records.unit());
        for method in &image.objc_methods {
            let colons = method.selector.matches(':').count();
            let types = &encodings[&(method.encoding.as_str(), colons)];
            let join = |known: &mut Declared| {
                let same = |known: &FunctionTypes| {
                    let types = types.as_ref();
                    types
                        .is_some_and(|types| types.params == known.params && types.ret == known.ret)
                };
                known.take_if(|known| !same(known));
            };
            let types = || types.clone();
            if let Some(address) = method.address {
                let known = found.addresses.entry(address);
                known.and_modify(join).or_insert_with(types);
            }
            found
                .selectors
                .entry(method.selector.clone())
                .and_modify(join)
                .or_insert_with(types);
        }
        found
    }
}

impl Image {
    fn method_types(&self) -> &MethodTypes {
        self.objc_types.get_or_init(|| MethodTypes::read(self))
    }

    /// What the methods of the image that answer `selector` take and return, where they agree,
    /// with the structures they name.
    #[must_use]
    pub fn selector_types(&self, selector: &str) -> Option<(Arc<FunctionTypes>, Arc<UnitTypes>)> {
        let types = self.method_types();
        let declared = types.selectors.get(selector)?.clone()?;
        Some((declared, types.unit.clone()))
    }
}

/// What the encoding of the method at `address` declares.
pub(in crate::loader) fn function_types(image: &Image, address: u64) -> Option<FunctionTypes> {
    let declared = image.method_types().addresses.get(&address)?.as_ref()?;
    Some((**declared).clone())
}

pub(in crate::loader) fn unit_types(image: &Image) -> Arc<UnitTypes> {
    image.method_types().unit.clone()
}

/// The structures the encodings hold by value.
#[derive(Default)]
struct Records {
    /// The fields of each, by its tag.
    known: BTreeMap<String, Vec<(CType, TypeLayout)>>,
    /// The tags that stand for several structures, which C cannot tell apart.
    ambiguous: BTreeSet<String>,
}

impl Records {
    /// Forgets the structures that have or hold one with an ambiguous tag.
    fn drop_ambiguous(&mut self) {
        self.known.retain(|tag, _| !self.ambiguous.contains(tag));
        loop {
            let lost =
                |ty: &CType| (ty.structure()).is_some_and(|tag| !self.known.contains_key(tag));
            let holds = |fields: &Vec<(CType, TypeLayout)>| fields.iter().any(|(ty, _)| lost(ty));
            let mut known = self.known.iter();
            let Some((tag, _)) = known.find(|(_, fields)| holds(fields)) else {
                return;
            };
            let tag = tag.clone();
            self.known.remove(&tag);
        }
    }

    fn unit(&self) -> UnitTypes {
        let mut unit = UnitTypes::default();
        for (tag, fields) in &self.known {
            if let Some(layout) = record_layout(fields) {
                unit.definitions.push(definition(tag, fields, &layout));
                self.members(tag, 0, "", fields, DEPTH, &mut unit);
            }
        }
        unit
    }

    /// Adds the fields of the structure `tag` from `base` on, named from `prefix`.
    fn members(
        &self,
        tag: &str,
        base: u64,
        prefix: &str,
        fields: &[(CType, TypeLayout)],
        depth: usize,
        unit: &mut UnitTypes,
    ) {
        for ((ty, layout), offset) in fields.iter().zip(offsets(fields)) {
            let inner = ty.structure().and_then(|inner| self.known.get(inner));
            let member = Member {
                structure: tag.to_owned(),
                offset: (base + offset) as i64,
                name: format!("{prefix}{}", field_name(offset)),
                ty: ty.clone(),
                width: layout.size,
            };
            match inner {
                Some(inner) if depth > 0 => {
                    let prefix = format!("{}.", member.name);
                    unit.embedded_members.push(member);
                    self.members(tag, base + offset, &prefix, inner, depth - 1, unit);
                }
                _ => unit.members.push(member),
            }
        }
    }
}

fn field_name(offset: u64) -> String {
    format!("f_{offset:x}")
}

fn alignment(layout: &TypeLayout) -> u64 {
    layout.alignment.unwrap_or(1)
}

/// Where each of `fields` is in a structure of them.
fn offsets(fields: &[(CType, TypeLayout)]) -> impl Iterator<Item = u64> {
    fields.iter().scan(0u64, |end, (_, layout)| {
        let offset = end.next_multiple_of(alignment(layout));
        *end = offset + layout.size;
        Some(offset)
    })
}

fn record_layout(fields: &[(CType, TypeLayout)]) -> Option<TypeLayout> {
    let widest = fields.iter().map(|(_, layout)| alignment(layout)).max()?;
    let last = fields.last()?.1.size;
    let end = offsets(fields).last()? + last;
    let fields = fields.iter().zip(offsets(fields));
    let fields = fields.map(|((_, layout), offset)| LayoutField {
        bit_offset: offset * 8,
        bit_size: None,
        defined: true,
        layout: layout.clone(),
    });
    Some(TypeLayout {
        size: end.next_multiple_of(widest),
        alignment: Some(widest),
        kind: LayoutKind::Struct(fields.collect()),
        trivial: true,
    })
}

fn definition(tag: &str, fields: &[(CType, TypeLayout)], layout: &TypeLayout) -> Definition {
    let names: Vec<String> = offsets(fields).map(field_name).collect();
    let types = fields.iter().map(|(ty, _)| ty);
    let contained = types.clone().filter(|ty| ty.structure().is_some());
    let mut contains: Vec<String> = contained.map(ToString::to_string).collect();
    contains.dedup();
    Definition {
        name: format!("struct {tag}"),
        members: (types.zip(&names))
            .map(|(ty, name)| format!("{};", ty.declaration(name)))
            .collect(),
        fields: names,
        contains,
        size: layout.size,
        alignment: layout.alignment,
        compatible_with: vec![Convention::AppleArm64, Convention::SysV],
    }
}

/// A type an encoding gives; a value of none is `void`.
type Value = (CType, Option<TypeLayout>);

struct Signature {
    result: Value,
    arguments: Vec<Value>,
}

impl Signature {
    /// Reads `encoding`, whose places have to follow from the sizes of the types: a type
    /// that has no encoding leaves only its place.
    fn parse(encoding: &str, records: &mut Records) -> Option<Self> {
        let mut text = Text(encoding.as_bytes());
        let result = text.value(records, DEPTH)?;
        let size = text.number()?;
        let mut arguments = Vec::new();
        let mut end = 0;
        while !text.0.is_empty() {
            let argument = text.value(records, DEPTH)?;
            if text.number()? != end {
                return None;
            }
            let layout = argument.1.as_ref()?;
            end += match layout.kind {
                LayoutKind::Integer | LayoutKind::Boolean => layout.size.max(4),
                _ => layout.size,
            };
            arguments.push(argument);
        }
        (size == end).then_some(Self { result, arguments })
    }

    fn types(self, image: &Image) -> Declared {
        let count = self.arguments.len();
        let aggregate = |layout: &Option<TypeLayout>| {
            let composite = layout.as_ref().filter(|layout| layout.is_composite());
            composite.map(|layout| layout.size)
        };
        let names = ["self", "_cmd"].into_iter().map(|name| Some(name.into()));
        let names = names.chain(std::iter::repeat(None));
        let (types, layouts): (Vec<_>, Vec<_>) = self.arguments.into_iter().unzip();
        let (ret, ret_layout) = self.result;
        Some(Arc::new(FunctionTypes {
            locals: Vec::new(),
            locals_from_body: Vec::new(),
            registers: Vec::new(),
            params: names.zip(types.into_iter().map(Some)).collect(),
            param_function_results: Vec::new(),
            ret: Some(ret),
            ret_aggregate_size: aggregate(&ret_layout),
            param_aggregate_sizes: layouts.iter().map(aggregate).collect(),
            variadic: false,
            param_layouts: layouts.into_iter().flatten().map(Ok).collect(),
            ret_layout: Ok(ret_layout),
            abi: image.platform_abi(),
            source: FunctionSource {
                function: TypeSource {
                    unit: SOURCE,
                    die: 0,
                },
                parameters: vec![None; count],
                result: None,
            },
        }))
    }
}

/// What is left of an encoding.
struct Text<'a>(&'a [u8]);

impl<'a> Text<'a> {
    fn byte(&mut self) -> Option<u8> {
        let (&first, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(first)
    }

    fn while_of(&mut self, of: impl Fn(&u8) -> bool) -> &'a [u8] {
        let end = self.0.iter().position(|byte| !of(byte));
        let (taken, rest) = self.0.split_at(end.unwrap_or(self.0.len()));
        self.0 = rest;
        taken
    }

    fn number(&mut self) -> Option<u64> {
        let digits = self.while_of(u8::is_ascii_digit);
        std::str::from_utf8(digits).ok()?.parse().ok()
    }

    /// Takes the rest of what an opening byte began, up to the byte that closes it.
    fn skip_to(&mut self, close: u8) -> Option<()> {
        let open = [b"{}", b"()", b"[]", b"<>"];
        loop {
            let next = self.byte()?;
            if next == close {
                return Some(());
            }
            if let Some(pair) = open.iter().find(|pair| pair[0] == next) {
                self.skip_to(pair[1])?;
            } else if next == b'"' {
                self.while_of(|byte| *byte != b'"');
                self.byte()?;
            }
        }
    }

    fn value(&mut self, records: &mut Records, depth: usize) -> Option<Value> {
        let depth = depth.checked_sub(1)?;
        let constant = self.while_of(|byte| b"rnNoORVA".contains(byte));
        let constant = constant.contains(&b'r');
        let scalar = |ty: CType, size: u64, kind: LayoutKind| {
            let layout = TypeLayout {
                size,
                alignment: Some(size),
                kind,
                trivial: true,
            };
            Some((ty, Some(layout)))
        };
        let integer = |bytes: u8, signed: bool| {
            let ty = CType::Int { bytes, signed };
            scalar(ty, bytes.into(), LayoutKind::Integer)
        };
        let float = |precision: Precision| {
            let ty = CType::Named(precision.name().to_owned());
            let bytes = u64::from(precision.bits() / 8);
            scalar(ty, bytes, LayoutKind::Float(precision))
        };
        let pointer = |target: CType| scalar(CType::pointer_to(target), 8, LayoutKind::Pointer);
        let character = || {
            let name = if constant { "const char" } else { "char" };
            CType::Named(name.to_owned())
        };
        match self.byte()? {
            b'v' => Some((CType::Void, None)),
            b'c' => integer(1, true),
            b'C' => integer(1, false),
            b's' => integer(2, true),
            b'S' => integer(2, false),
            b'i' | b'l' => integer(4, true),
            b'I' | b'L' => integer(4, false),
            b'q' => integer(8, true),
            b'Q' => integer(8, false),
            b'B' => scalar(CType::Named("_Bool".to_owned()), 1, LayoutKind::Boolean),
            b'f' => float(Precision::Single),
            b'd' => float(Precision::Double),
            b'*' => pointer(character()),
            b'#' | b':' => pointer(CType::Void),
            b'@' => {
                match self.0.first() {
                    Some(b'?') => {
                        self.byte();
                        // The types of a block.
                        if self.0.first() == Some(&b'<') {
                            self.byte();
                            self.skip_to(b'>')?;
                        }
                    }
                    Some(b'"') => {
                        self.byte();
                        self.while_of(|byte| *byte != b'"');
                        self.byte()?;
                    }
                    _ => {}
                }
                pointer(CType::Void)
            }
            b'^' => pointer(self.target(depth)?),
            b'{' => self.structure(records, depth),
            _ => None,
        }
    }

    /// What a pointer points to: `void` for all but scalars and pointers.
    fn target(&mut self, depth: usize) -> Option<CType> {
        self.while_of(|byte| b"rnNoORVA".contains(byte));
        let close = match self.0.first()? {
            b'{' => b'}',
            b'(' => b')',
            b'[' => b']',
            b'?' => {
                self.byte();
                return Some(CType::Void);
            }
            _ => return Some(self.value(&mut Records::default(), depth)?.0),
        };
        self.byte();
        self.skip_to(close)?;
        Some(CType::Void)
    }

    fn structure(&mut self, records: &mut Records, depth: usize) -> Option<Value> {
        let start = self.0;
        let name = self.while_of(|byte| *byte != b'=' && *byte != b'}');
        if self.byte()? != b'=' {
            return None;
        }
        let mut fields = Vec::new();
        while *self.0.first()? != b'}' {
            let (ty, layout) = self.value(records, depth)?;
            fields.push((ty, layout?));
        }
        let encoding = &start[..start.len() - self.0.len()];
        self.byte();
        let tag = tag(name, &encoding[name.len() + 1..])?;
        let layout = record_layout(&fields)?;
        let ty = CType::Named(format!("struct {tag}"));
        match records.known.get(&tag) {
            Some(known) if *known == fields => {}
            Some(_) => {
                records.ambiguous.insert(tag);
            }
            None => {
                records.known.insert(tag, fields);
            }
        }
        Some((ty, Some(layout)))
    }
}

/// The tag for the structure called `name`; one without a name is called after its `fields`.
fn tag(name: &[u8], fields: &[u8]) -> Option<String> {
    let identifier = |text: &[u8]| {
        let mut bytes = text.iter();
        bytes.all(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
            && text.first().is_some_and(|first| !first.is_ascii_digit())
    };
    let text = |bytes: &[u8]| Some(std::str::from_utf8(bytes).ok()?.to_owned());
    if name == b"?" {
        return identifier(fields).then(|| Some(format!("vlk_{}", text(fields)?)))?;
    }
    identifier(name).then(|| text(name))?
}

#[cfg(test)]
mod tests;
