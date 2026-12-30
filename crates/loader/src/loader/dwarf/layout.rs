use super::aggregates::parts;
use super::{
    Types, aggregate_keyword, attribute, byte_count, is_alias, member_offset, name_of,
    plausible_type, type_name, type_of, type_size, untagged_aggregate,
};
use crate::loader::aggregates::{Aggregate, Padding, laid_out};
use crate::loader::language::Language;
use gimli::{AttributeValue, Dwarf, EndianSlice, RunTimeEndian, Unit};
use vlk_base::target::LongDouble;
use vlk_types::types::abi::{LayoutField, LayoutKind, TypeLayout};
use vlk_types::types::{AbiIssue, CType, Precision};

type Reader<'a> = EndianSlice<'a, RunTimeEndian>;

/// Whether the unit is of C, whose structures a function takes and returns by layout alone.
pub(super) fn plain_types(unit: &Unit<Reader<'_>>) -> Result<(), AbiIssue> {
    let mut entries = unit.entries();
    let dfs = entries.next_dfs().map_err(|_| AbiIssue::UnknownLayout)?;
    let root = dfs.ok_or(AbiIssue::UnknownLayout)?;
    let Some(AttributeValue::Language(language)) = attribute(root, gimli::DW_AT_language) else {
        return Err(AbiIssue::UnsupportedProfile);
    };
    if Language::from_dwarf(language) != Language::C {
        return Err(AbiIssue::UnsupportedProfile);
    }
    Ok(())
}

pub(super) fn plain_function(
    unit: &Unit<Reader<'_>>,
    function: &gimli::DebuggingInformationEntry<Reader<'_>>,
) -> Result<(), AbiIssue> {
    plain_types(unit)?;
    match attribute(function, gimli::DW_AT_calling_convention) {
        None | Some(AttributeValue::CallingConvention(gimli::DW_CC_normal)) => Ok(()),
        _ => Err(AbiIssue::UnsupportedProfile),
    }
}

fn alignment(value: Option<AttributeValue<Reader<'_>>>) -> Result<Option<u64>, AbiIssue> {
    value
        .map(|value| {
            byte_count(value)
                .filter(|n| n.is_power_of_two())
                .ok_or(AbiIssue::UnknownLayout)
        })
        .transpose()
}

fn type_offset(
    entry: &gimli::DebuggingInformationEntry<Reader<'_>>,
) -> Result<gimli::UnitOffset, AbiIssue> {
    type_of(entry).ok_or(AbiIssue::UnknownLayout)
}

pub fn read(
    unit: &Types<'_>,
    offset: gimli::UnitOffset,
    depth: usize,
) -> Result<TypeLayout, AbiIssue> {
    if depth == 0 {
        return Err(AbiIssue::UnknownLayout);
    }
    let entry = unit.entry(offset)?;
    let explicit_alignment = alignment(attribute(&entry, gimli::DW_AT_alignment))?;
    let byte_size = attribute(&entry, gimli::DW_AT_byte_size).and_then(byte_count);
    if is_alias(entry.tag()) {
        let target = type_offset(&entry)?;
        let mut layout = read(unit, target, depth - 1)?;
        if explicit_alignment.is_some() {
            layout.alignment = explicit_alignment;
        }
        return Ok(layout);
    }
    let (size, natural_alignment, kind, trivial) = match entry.tag() {
        gimli::DW_TAG_pointer_type => {
            let size = byte_size.unwrap_or(u64::from(unit.encoding().address_size));
            (size, Some(size), LayoutKind::Pointer, true)
        }
        gimli::DW_TAG_base_type => {
            let size = byte_size.ok_or(AbiIssue::UnknownLayout)?;
            let kind = match attribute(&entry, gimli::DW_AT_encoding) {
                Some(AttributeValue::Encoding(
                    gimli::DW_ATE_signed
                    | gimli::DW_ATE_unsigned
                    | gimli::DW_ATE_signed_char
                    | gimli::DW_ATE_unsigned_char,
                )) => LayoutKind::Integer,
                Some(AttributeValue::Encoding(gimli::DW_ATE_boolean)) if size == 1 => {
                    LayoutKind::Boolean
                }
                Some(AttributeValue::Encoding(gimli::DW_ATE_float)) => match size {
                    4 => LayoutKind::Float(Precision::Single),
                    8 => LayoutKind::Float(Precision::Double),
                    16 => {
                        let name = unit.strings.and_then(|dwarf| name_of(dwarf, unit, &entry));
                        match unit.wide_float(name.as_deref()) {
                            Some(LongDouble::Quad) => {
                                unit.quad.clone().ok_or(AbiIssue::UnsupportedType)?
                            }
                            Some(LongDouble::Pair) => LayoutKind::LongDouble,
                            None => return Err(AbiIssue::UnsupportedType),
                        }
                    }
                    _ => return Err(AbiIssue::UnsupportedType),
                },
                _ => return Err(AbiIssue::UnsupportedType),
            };
            if !matches!(size, 1 | 2 | 4 | 8 | 16) {
                return Err(AbiIssue::UnsupportedType);
            }
            (size, Some(size), kind, true)
        }
        gimli::DW_TAG_enumeration_type => {
            let type_target = type_offset(&entry)?;
            let mut layout = read(unit, type_target, depth - 1)?;
            if !matches!(layout.kind, LayoutKind::Integer) {
                return Err(AbiIssue::UnsupportedType);
            }
            if explicit_alignment.is_some() {
                layout.alignment = explicit_alignment;
            }
            return Ok(layout);
        }
        gimli::DW_TAG_array_type if let Some(ty) = vector(unit, &entry) => {
            let (size, kind) = match ty.vector_bytes() {
                Some(size) => (size, LayoutKind::Vector),
                None => (8, LayoutKind::Float(Precision::Double)),
            };
            (size, Some(size), kind, true)
        }
        gimli::DW_TAG_array_type => array_layout(unit, offset, &entry, byte_size, depth)?,
        tag if aggregate_keyword(tag).is_some() => {
            aggregate_layout(unit, offset, &entry, byte_size, depth)?
        }
        _ => return Err(AbiIssue::UnsupportedType),
    };
    Ok(TypeLayout {
        size,
        alignment: explicit_alignment.or(natural_alignment),
        kind,
        trivial,
    })
}

/// The size, natural alignment, kind and triviality of a type.
type LayoutParts = (u64, Option<u64>, LayoutKind, bool);

/// The type of the array at `entry` where it is a vector that a register passes. One of
/// eight bytes is passed as a double is.
pub(super) fn vector(
    unit: &Types<'_>,
    entry: &gimli::DebuggingInformationEntry<Reader<'_>>,
) -> Option<CType> {
    attribute(entry, gimli::DW_AT_GNU_vector)?;
    let size = type_size(unit, entry.offset(), 16)?;
    unit.vectors.contains(&size).then(|| {
        if size == 8 {
            CType::Named("double".to_owned())
        } else {
            CType::vector(size)
        }
    })
}

fn array_layout(
    unit: &Types<'_>,
    offset: gimli::UnitOffset,
    entry: &gimli::DebuggingInformationEntry<Reader<'_>>,
    byte_size: Option<u64>,
    depth: usize,
) -> Result<LayoutParts, AbiIssue> {
    let type_target = type_offset(entry)?;
    let element = read(unit, type_target, depth - 1)?;
    let count = array_count(unit, offset)?;
    if attribute(entry, gimli::DW_AT_byte_stride)
        .and_then(byte_count)
        .is_some_and(|stride| stride != element.size)
        || attribute(entry, gimli::DW_AT_bit_stride).is_some()
    {
        return Err(AbiIssue::UnsupportedType);
    }
    let size = element
        .size
        .checked_mul(count)
        .ok_or(AbiIssue::UnknownLayout)?;
    if byte_size.is_some_and(|declared| declared != size) {
        return Err(AbiIssue::UnknownLayout);
    }
    let alignment = element.alignment;
    let trivial = element.trivial;
    Ok((
        size,
        alignment,
        LayoutKind::Array {
            element: Box::new(element),
            count,
        },
        trivial,
    ))
}

/// The layout of the structure, union or class at `offset`, from its data
/// members. Base classes and member functions make it non-trivial.
fn aggregate_layout(
    unit: &Types<'_>,
    offset: gimli::UnitOffset,
    entry: &gimli::DebuggingInformationEntry<Reader<'_>>,
    byte_size: Option<u64>,
    depth: usize,
) -> Result<LayoutParts, AbiIssue> {
    if attribute(entry, gimli::DW_AT_declaration).is_some() {
        return Err(AbiIssue::UnknownLayout);
    }
    let size = byte_size.ok_or(AbiIssue::UnknownLayout)?;
    let union = entry.tag() == gimli::DW_TAG_union_type;
    let mut trivial = entry.tag() != gimli::DW_TAG_class_type
        && matches!(
            attribute(entry, gimli::DW_AT_calling_convention),
            None | Some(AttributeValue::CallingConvention(
                gimli::DW_CC_normal | gimli::DW_CC_pass_by_value
            ))
        );
    let mut fields = Vec::new();
    for child in &unit.children(offset)? {
        if matches!(
            child.tag(),
            gimli::DW_TAG_inheritance | gimli::DW_TAG_subprogram
        ) {
            trivial = false;
        }
        if child.tag() != gimli::DW_TAG_member {
            continue;
        }
        if attribute(child, gimli::DW_AT_external) == Some(AttributeValue::Flag(true)) {
            continue;
        }
        if attribute(child, gimli::DW_AT_alignment).is_some() {
            return Err(AbiIssue::UnsupportedType);
        }
        let type_target = type_offset(child)?;
        let field_layout = read(unit, type_target, depth - 1)?;
        trivial &= field_layout.trivial;
        let bit_size = attribute(child, gimli::DW_AT_bit_size).and_then(byte_count);
        let byte_offset = if union || attribute(child, gimli::DW_AT_data_bit_offset).is_some() {
            0
        } else {
            member_offset(child).ok_or(AbiIssue::UnknownLayout)?
        };
        let bit_offset = field_bit_offset(child, byte_offset, field_layout.size, bit_size)?;
        let defined = bit_size.is_none() || attribute(child, gimli::DW_AT_name).is_some();
        fields.push(LayoutField {
            bit_offset,
            bit_size,
            layout: field_layout,
            defined,
        });
    }
    let kind = if union {
        LayoutKind::Union(fields)
    } else {
        LayoutKind::Struct(fields)
    };
    Ok((size, None, kind, trivial))
}

fn field_bit_offset(
    entry: &gimli::DebuggingInformationEntry<Reader<'_>>,
    byte_offset: u64,
    storage_size: u64,
    bit_size: Option<u64>,
) -> Result<u64, AbiIssue> {
    if let Some(offset) = attribute(entry, gimli::DW_AT_data_bit_offset) {
        return byte_count(offset).ok_or(AbiIssue::UnknownLayout);
    }
    let start = byte_offset.checked_mul(8).ok_or(AbiIssue::UnknownLayout)?;
    match attribute(entry, gimli::DW_AT_bit_offset) {
        Some(offset) => {
            let offset = byte_count(offset).ok_or(AbiIssue::UnknownLayout)?;
            let size = bit_size.ok_or(AbiIssue::UnknownLayout)?;
            let low = storage_size
                .checked_mul(8)
                .and_then(|storage| storage.checked_sub(offset))
                .and_then(|high| high.checked_sub(size))
                .ok_or(AbiIssue::UnknownLayout)?;
            start.checked_add(low).ok_or(AbiIssue::UnknownLayout)
        }
        None => Ok(start),
    }
}

pub(super) fn array_count(unit: &Types<'_>, offset: gimli::UnitOffset) -> Result<u64, AbiIssue> {
    dimensions(unit, offset)?
        .into_iter()
        .try_fold(1u64, u64::checked_mul)
        .ok_or(AbiIssue::UnknownLayout)
}

/// The length of each dimension of the array at `offset`, of which there is at least one.
pub(super) fn dimensions(
    unit: &Types<'_>,
    offset: gimli::UnitOffset,
) -> Result<Vec<u64>, AbiIssue> {
    let mut lengths = Vec::new();
    for child in &unit.children(offset)? {
        if child.tag() != gimli::DW_TAG_subrange_type {
            continue;
        }
        let number = |name| {
            attribute(child, name)
                .map(|value| byte_count(value).ok_or(AbiIssue::UnknownLayout))
                .transpose()
        };
        let lower = number(gimli::DW_AT_lower_bound)?.unwrap_or(0);
        let length = match number(gimli::DW_AT_count)? {
            Some(count) => Some(count),
            None => number(gimli::DW_AT_upper_bound)?
                .and_then(|upper| upper.checked_sub(lower)?.checked_add(1)),
        };
        lengths.push(length.ok_or(AbiIssue::UnknownLayout)?);
    }
    if lengths.is_empty() {
        return Err(AbiIssue::UnknownLayout);
    }
    Ok(lengths)
}

pub(super) fn declaration(
    dwarf: &Dwarf<Reader<'_>>,
    unit: &Types<'_>,
    offset: gimli::UnitOffset,
    name: &str,
    depth: usize,
) -> Option<String> {
    if depth == 0 {
        return None;
    }
    let entry = unit.entry(offset).ok()?;
    let target = type_offset(&entry).ok();
    match entry.tag() {
        gimli::DW_TAG_typedef
            if target.is_some_and(|target| untagged_aggregate(unit, target).is_some()) =>
        {
            let ty = type_name(dwarf, unit, offset, depth)?;
            Some(format!("{};", ty.declaration(name)))
        }
        tag if is_alias(tag) => {
            let text = declaration(dwarf, unit, target?, name, depth - 1)?;
            let ty = type_name(dwarf, unit, offset, depth)?;
            Some(crate::loader::qualifiers::member(text, &ty))
        }
        gimli::DW_TAG_array_type if vector(unit, &entry).is_none() => {
            let count = array_count(unit, offset).ok()?;
            let element_type = type_offset(&entry).ok()?;
            declaration(
                dwarf,
                unit,
                element_type,
                &format!("{name}[{count}]"),
                depth - 1,
            )
        }
        _ => {
            let ty = type_name(dwarf, unit, offset, depth).filter(plausible_type)?;
            Some(format!("{};", ty.declaration(name)))
        }
    }
}

pub(super) fn generated(
    dwarf: &Dwarf<Reader<'_>>,
    unit: &Types<'_>,
    offset: gimli::UnitOffset,
    padding: Padding,
    depth: usize,
) -> Result<TypeLayout, AbiIssue> {
    let member_layout = read(unit, offset, depth)?;
    let original = vlk_types::types::abi::canonical(&member_layout)?;
    let entry = unit.entry(offset)?;
    match entry.tag() {
        tag if is_alias(tag) => {
            let target = type_offset(&entry)?;
            generated(dwarf, unit, target, padding, depth - 1)
        }
        gimli::DW_TAG_array_type if vector(unit, &entry).is_none() => {
            generated_array(dwarf, unit, offset, &entry, padding, depth)
        }
        tag if aggregate_keyword(tag).is_some() => {
            let aggregate = Aggregate {
                union: entry.tag() == gimli::DW_TAG_union_type,
                size: original.size,
                alignment: original.alignment,
                padding,
            };
            let parts = parts(dwarf, unit, offset, aggregate, depth - 1);
            laid_out(parts.ok_or(AbiIssue::UnknownLayout)?, &original)
        }
        _ => Ok(original),
    }
}

fn generated_array(
    dwarf: &Dwarf<Reader<'_>>,
    unit: &Types<'_>,
    offset: gimli::UnitOffset,
    entry: &gimli::DebuggingInformationEntry<Reader<'_>>,
    padding: Padding,
    depth: usize,
) -> Result<TypeLayout, AbiIssue> {
    let type_target = type_offset(entry)?;
    let element = generated(dwarf, unit, type_target, padding, depth - 1)?;
    let count = array_count(unit, offset)?;
    let array_size = element
        .size
        .checked_mul(count)
        .ok_or(AbiIssue::UnknownLayout)?;
    Ok(TypeLayout {
        size: array_size,
        alignment: element.alignment,
        trivial: element.trivial,
        kind: LayoutKind::Array {
            element: Box::new(element),
            count,
        },
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_types::types::{Convention, RegisterClass};

    #[test]
    fn aggregate_debug_layouts_preserve_fields_and_bit_ranges() {
        for (isa, convention) in [
            ("x86_64", Convention::SysV),
            ("aarch64", Convention::Aapcs64),
        ] {
            for level in ["O0", "O2"] {
                let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
                    .join(format!(
                        "tests/fixtures/metrics/structs.{isa}.{level}.debug.elf"
                    ));
                let image = crate::loader::load_file(&path).expect("fixture");
                let passed = |layout: &TypeLayout| {
                    let abi = image.platform_abi().expect("a platform's convention");
                    let signature = abi.place(std::slice::from_ref(layout), None, None);
                    signature.expect("a place").arguments.remove(0)
                };
                let types = |name| {
                    let function = crate::loader::named(&image, name);
                    super::super::function_types(&image, function.addr).expect("types")
                };
                let point = types("point_add");
                assert_eq!(point.abi.map(|abi| abi.convention), Ok(convention));
                assert_eq!(point.param_layouts.len(), 2);
                for layout in &point.param_layouts {
                    let layout = layout.as_ref().expect("point layout");
                    assert_eq!((layout.size, layout.alignment), (8, None));
                    let LayoutKind::Struct(fields) = &layout.kind else {
                        panic!("point fields");
                    };
                    assert_eq!(
                        fields
                            .iter()
                            .map(|field| field.bit_offset)
                            .collect::<Vec<_>>(),
                        [0, 32]
                    );
                }
                assert_eq!(
                    point
                        .ret_layout
                        .as_ref()
                        .expect("result")
                        .as_ref()
                        .expect("point")
                        .size,
                    8
                );
                let flags = types("flags_level");
                let layout = flags.param_layouts[0].as_ref().expect("flags layout");
                assert_eq!((layout.size, layout.alignment), (4, None));
                let canonical = vlk_types::types::abi::canonical(layout).expect("canonical flags");
                assert_eq!(canonical.alignment, Some(4));
                assert_eq!(passed(&canonical).defined_bits, [(0, 8)]);
                let unit = super::super::unit_types(&image, &flags);
                let definition = unit
                    .definitions
                    .iter()
                    .find(|definition| definition.name == "struct flags")
                    .expect("flags definition");
                assert_eq!((definition.size, definition.alignment), (4, Some(4)));
                let either = [Convention::SysV, Convention::Win64];
                let conventions = if isa == "x86_64" {
                    &either[..]
                } else {
                    &[convention]
                };
                assert_eq!(definition.compatible_with, conventions);
                assert!(
                    definition
                        .members
                        .iter()
                        .all(|member| member.starts_with("uint8_t gap_"))
                );
                let word = types("word_low_byte");
                let layout = word.param_layouts[0].as_ref().expect("union layout");
                let LayoutKind::Union(fields) = &layout.kind else {
                    panic!("union alternatives");
                };
                assert_eq!(fields.len(), 3);
                assert!(fields.iter().any(|field| matches!(
                    field.layout.kind,
                    LayoutKind::Float(Precision::Single)
                )));
                assert!(
                    fields.iter().any(|field| matches!(
                        field.layout.kind,
                        LayoutKind::Array { count: 4, .. }
                    ))
                );
                let canonical = vlk_types::types::abi::canonical(layout).expect("canonical union");
                let vlk_types::types::Passing::Direct(pieces) = passed(&canonical).passing else {
                    panic!("union register");
                };
                assert_eq!(pieces.len(), 1);
                assert_eq!(pieces[0].class, Some(RegisterClass::Integer));
            }
        }
    }
}
