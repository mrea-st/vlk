use rustc_hash::FxHashMap;
use std::sync::{Arc, Mutex, OnceLock};

use gimli::{AttributeValue, Dwarf, EndianSlice, RunTimeEndian, Unit};

use super::{
    FunctionTypes, Types, aggregate_size, attribute, attribute_offset, attribute_string,
    byte_count, definitions_with_sources, layout, plausible_type, source_id, type_name,
};
use crate::loader::Image;
use vlk_types::types::abi::TypeLayout;
use vlk_types::types::calls::{CallDeclaration, CallType, FunctionSource, TypeGraph, TypeSource};
use vlk_types::types::{Abi, AbiIssue, CType};

pub type Answer = Result<Option<Arc<CallDeclaration>>, AbiIssue>;

type UnitCell = Arc<OnceLock<Result<Arc<CallUnit>, AbiIssue>>>;

/// The declarations of callees found so far: the index of the debug
/// information, the units parsed, and the answer for each call address.
#[derive(Debug, Default)]
pub struct Declarations {
    pub index: OnceLock<Result<CallIndex, AbiIssue>>,
    pub units: Mutex<FxHashMap<u64, UnitCell>>,
    pub addresses: Mutex<FxHashMap<u64, Arc<OnceLock<Answer>>>>,
}

#[derive(Debug, Default)]
pub struct CallIndex {
    pub addresses: std::collections::BTreeMap<u64, Vec<TypeSource>>,
    pub unresolved_ranges: Vec<std::ops::Range<u64>>,
}

#[derive(Debug, Default)]
pub struct CallUnit {
    pub functions: std::collections::BTreeMap<TypeSource, Result<FunctionTypes, AbiIssue>>,
    pub graph: Arc<TypeGraph>,
}

fn call_entry<'a>(
    dwarf: &Dwarf<EndianSlice<'a, RunTimeEndian>>,
    unit: &Unit<EndianSlice<'a, RunTimeEndian>>,
    entry: &gimli::DebuggingInformationEntry<EndianSlice<'a, RunTimeEndian>>,
) -> Result<(Option<u64>, Vec<std::ops::Range<u64>>), AbiIssue> {
    let explicit =
        attribute(entry, gimli::DW_AT_entry_pc).or_else(|| attribute(entry, gimli::DW_AT_low_pc));
    let address = match explicit {
        Some(value) => {
            let offset = attribute_offset(dwarf, unit, value).ok_or(AbiIssue::UnknownLayout)?;
            Some(offset)
        }
        None => None,
    };
    let mut ranges = Vec::new();
    if attribute(entry, gimli::DW_AT_ranges).is_some() {
        let mut entries = super::die_ranges(dwarf, unit, entry).ok_or(AbiIssue::UnknownLayout)?;
        while let Some(range) = entries.next().map_err(|_| AbiIssue::UnknownLayout)? {
            if range.begin < range.end {
                ranges.push(range.begin..range.end);
            }
        }
    }
    Ok((
        address.or_else(|| ranges.first().map(|range| range.start)),
        ranges,
    ))
}

/// The code of a function from where it is entered. None for a declaration,
/// and for an abstract or a discarded function.
pub(super) fn entry_range<'a>(
    dwarf: &Dwarf<EndianSlice<'a, RunTimeEndian>>,
    unit: &Unit<EndianSlice<'a, RunTimeEndian>>,
    entry: &gimli::DebuggingInformationEntry<EndianSlice<'a, RunTimeEndian>>,
) -> Option<std::ops::Range<u64>> {
    let (address, _) = call_entry(dwarf, unit, entry).ok()?;
    let mut ranges = super::die_ranges(dwarf, unit, entry)?;
    while let Some(range) = ranges.next().ok()? {
        let start = address.unwrap_or(range.begin);
        if start != 0 && (range.begin..range.end).contains(&start) {
            return Some(range.begin..range.end);
        }
    }
    None
}

pub(super) fn call_origins(
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    offset: gimli::UnitOffset<usize>,
) -> Result<Vec<gimli::UnitOffset<usize>>, AbiIssue> {
    fn visit(
        unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
        offset: gimli::UnitOffset<usize>,
        pending: &mut Vec<gimli::UnitOffset<usize>>,
        result: &mut Vec<gimli::UnitOffset<usize>>,
    ) -> Result<(), AbiIssue> {
        if pending.contains(&offset) || pending.len() >= 32 || result.len() >= 256 {
            return Err(AbiIssue::UnknownLayout);
        }
        if result.contains(&offset) {
            return Ok(());
        }
        pending.push(offset);
        result.push(offset);
        let entry = unit.entry(offset).map_err(|_| AbiIssue::UnknownLayout)?;
        for name in [gimli::DW_AT_abstract_origin, gimli::DW_AT_specification] {
            if let Some(value) = attribute(&entry, name) {
                let AttributeValue::UnitRef(parent) = value else {
                    return Err(AbiIssue::UnknownLayout);
                };
                visit(unit, parent, pending, result)?;
            }
        }
        pending.pop();
        Ok(())
    }
    let mut result = Vec::new();
    visit(unit, offset, &mut Vec::new(), &mut result)?;
    let type_entry = unit.entry(offset).map_err(|_| AbiIssue::UnknownLayout)?;
    let tag = type_entry.tag();
    for parent in &result {
        let parent_entry = unit.entry(*parent).map_err(|_| AbiIssue::UnknownLayout)?;
        if parent_entry.tag() != tag {
            return Err(AbiIssue::UnknownLayout);
        }
    }
    Ok(result)
}

fn call_attribute<'a>(
    unit: &Unit<EndianSlice<'a, RunTimeEndian>>,
    origins: &[gimli::UnitOffset<usize>],
    name: gimli::DwAt,
) -> Result<Option<AttributeValue<EndianSlice<'a, RunTimeEndian>>>, AbiIssue> {
    let mut found = None;
    for offset in origins {
        let entry = unit.entry(*offset).map_err(|_| AbiIssue::UnknownLayout)?;
        if let Some(value) = attribute(&entry, name) {
            if found.as_ref().is_some_and(|before| *before != value) {
                return Err(AbiIssue::UnknownLayout);
            }
            found = Some(value);
        }
    }
    Ok(found)
}

fn call_parameters(
    unit: &Types<'_>,
    origins: &[gimli::UnitOffset<usize>],
) -> Result<(Vec<gimli::UnitOffset<usize>>, bool), AbiIssue> {
    let mut found: Option<(Vec<gimli::UnitOffset<usize>>, bool)> = None;
    for offset in origins {
        let mut parameters = Vec::new();
        let mut variadic = false;
        for child in &unit.children(*offset)? {
            match child.tag() {
                gimli::DW_TAG_formal_parameter => parameters.push(child.offset()),
                gimli::DW_TAG_unspecified_parameters => variadic = true,
                _ => {}
            }
        }
        if parameters.is_empty() && !variadic {
            continue;
        }
        if let Some((before, before_variadic)) = &found {
            if *before_variadic != variadic || before.len() != parameters.len() {
                return Err(AbiIssue::UnknownLayout);
            }
            for (before, parameter) in before.iter().zip(&parameters) {
                let type_origins = call_origins(unit, *before)?;
                let before = call_attribute(unit, &type_origins, gimli::DW_AT_type)?;
                let origins = call_origins(unit, *parameter)?;
                let parameter = call_attribute(unit, &origins, gimli::DW_AT_type)?;
                if before != parameter {
                    return Err(AbiIssue::UnknownLayout);
                }
            }
        } else {
            found = Some((parameters, variadic));
        }
    }
    Ok(found.unwrap_or_default())
}

fn call_function_types(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
    entry: &gimli::DebuggingInformationEntry<EndianSlice<'_, RunTimeEndian>>,
    abi: Abi,
) -> Result<FunctionTypes, AbiIssue> {
    let origins = call_origins(unit, entry.offset())?;
    let prototyped = call_attribute(unit, &origins, gimli::DW_AT_prototyped)?;
    if prototyped != Some(AttributeValue::Flag(true)) {
        return Err(AbiIssue::UnsupportedProfile);
    }
    let type_attribute = call_attribute(unit, &origins, gimli::DW_AT_calling_convention)?;
    match type_attribute {
        None | Some(AttributeValue::CallingConvention(gimli::DW_CC_normal)) => {}
        _ => return Err(AbiIssue::UnsupportedProfile),
    }
    let type_attribute = call_attribute(unit, &origins, gimli::DW_AT_type)?;
    let result = match type_attribute {
        None => None,
        Some(AttributeValue::UnitRef(offset)) => Some(offset),
        _ => return Err(AbiIssue::UnknownLayout),
    };
    let ret = match result {
        None => Some(CType::Void),
        Some(offset) => type_name(dwarf, unit, offset, 16).filter(plausible_type),
    };
    let ret_layout = result
        .map(|offset| layout::read(unit, offset, 16))
        .transpose();
    let ret_aggregate_size = result.and_then(|offset| aggregate_size(unit, offset, 16));
    let (children, variadic) = call_parameters(unit, &origins)?;
    let mut params = Vec::new();
    let mut parameters = Vec::new();
    let mut param_layouts = Vec::new();
    let mut param_aggregate_sizes = Vec::new();
    for offset in children {
        let origins = call_origins(unit, offset)?;
        let type_attribute = call_attribute(unit, &origins, gimli::DW_AT_type)?;
        let Some(AttributeValue::UnitRef(offset)) = type_attribute else {
            return Err(AbiIssue::UnknownLayout);
        };
        let name = origins.iter().find_map(|offset| {
            unit.entry(*offset)
                .ok()
                .and_then(|entry| attribute(&entry, gimli::DW_AT_name))
                .and_then(|value| attribute_string(dwarf, unit, value))
        });
        params.push((
            name,
            type_name(dwarf, unit, offset, 16).filter(plausible_type),
        ));
        parameters.push(source_id(unit, offset));
        param_layouts.push(layout::read(unit, offset, 16));
        param_aggregate_sizes.push(aggregate_size(unit, offset, 16));
    }
    let function = source_id(unit, entry.offset()).ok_or(AbiIssue::UnknownLayout)?;
    Ok(FunctionTypes {
        globals: Vec::new(),
        param_function_results: Vec::new(),
        params,
        ret,
        ret_aggregate_size,
        param_aggregate_sizes,
        variadic,
        locals: Vec::new(),
        registers: Vec::new(),
        members: Vec::new(),
        embedded_members: Vec::new(),
        union_members: Vec::new(),
        definitions: Vec::new(),
        param_layouts,
        ret_layout,
        abi: Ok(abi),
        source: FunctionSource {
            function,
            parameters,
            result: result.and_then(|offset| source_id(unit, offset)),
        },
    })
}

pub fn call_index(image: &Image) -> Result<CallIndex, AbiIssue> {
    let codeview = crate::loader::codeview::call_index(image);
    let mut found = match dwarf_call_index(image) {
        Ok(found) => found,
        Err(issue) if codeview.addresses.is_empty() => return Err(issue),
        Err(_) => return Ok(codeview),
    };
    for (address, sources) in codeview.addresses {
        found.addresses.entry(address).or_default().extend(sources);
    }
    Ok(found)
}

/// A unit that cannot be read declares nothing, and leaves unresolved what it
/// covers, where that can be read.
fn dwarf_call_index(image: &Image) -> Result<CallIndex, AbiIssue> {
    let dwarf = super::load(image);
    let mut found = CallIndex::default();
    let mut units = dwarf.units();
    while let Ok(Some(header)) = units.next() {
        let Ok(unit) = dwarf.unit(header) else {
            continue;
        };
        let mut declared = CallIndex::default();
        if add_declarations(&dwarf, &unit, &mut declared).is_some() {
            for (address, sources) in declared.addresses {
                found.addresses.entry(address).or_default().extend(sources);
            }
            found.unresolved_ranges.extend(declared.unresolved_ranges);
        } else if let Some(mut ranges) = super::unit_ranges(&dwarf, &unit) {
            while let Ok(Some(range)) = ranges.next() {
                found.unresolved_ranges.push(range.begin..range.end);
            }
        }
    }
    Ok(found)
}

fn add_declarations(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    found: &mut CallIndex,
) -> Option<()> {
    let mut entries = unit.entries();
    while let Some(entry) = entries.next_dfs().ok()? {
        if entry.tag() != gimli::DW_TAG_subprogram {
            continue;
        }
        let Ok((address, ranges)) = call_entry(dwarf, unit, entry) else {
            continue;
        };
        if let Some(address) = address {
            let Some(source) = source_id(unit, entry.offset()) else {
                continue;
            };
            found.addresses.entry(address).or_default().push(source);
        }
        for range in ranges {
            match address.filter(|address| range.contains(address)) {
                Some(address) => {
                    if range.start < address {
                        found.unresolved_ranges.push(range.start..address);
                    }
                    if let Some(after) = address.checked_add(1).filter(|after| *after < range.end) {
                        found.unresolved_ranges.push(after..range.end);
                    }
                }
                None => found.unresolved_ranges.push(range),
            }
        }
    }
    Some(())
}

fn call_dimensions(
    unit: &Types<'_>,
    entry: &gimli::DebuggingInformationEntry<EndianSlice<'_, RunTimeEndian>>,
    source: &TypeLayout,
) -> Result<Vec<u64>, AbiIssue> {
    let vlk_types::types::abi::LayoutKind::Array { element, count } = &source.kind else {
        return Err(AbiIssue::UnknownLayout);
    };
    if !matches!(
        attribute(entry, gimli::DW_AT_ordering),
        None | Some(AttributeValue::Ordering(gimli::DW_ORD_row_major))
    ) || attribute(entry, gimli::DW_AT_bit_stride).is_some()
        || attribute(entry, gimli::DW_AT_GNU_vector).is_some()
    {
        return Err(AbiIssue::UnsupportedType);
    }
    if let Some(stride) = attribute(entry, gimli::DW_AT_byte_stride)
        && byte_count(stride) != Some(element.size)
    {
        return Err(AbiIssue::UnknownLayout);
    }
    let mut dimensions = Vec::new();
    let mut product = 1u64;
    for child in &unit.children(entry.offset())? {
        if child.tag() != gimli::DW_TAG_subrange_type {
            continue;
        }
        if dimensions.len() >= 256
            || attribute(child, gimli::DW_AT_abstract_origin).is_some()
            || attribute(child, gimli::DW_AT_specification).is_some()
            || attribute(child, gimli::DW_AT_byte_stride).is_some()
            || attribute(child, gimli::DW_AT_bit_stride).is_some()
        {
            return Err(AbiIssue::UnknownLayout);
        }
        let lower_bound = attribute(child, gimli::DW_AT_lower_bound)
            .map(|value| byte_count(value).ok_or(AbiIssue::UnknownLayout))
            .transpose()?;
        let lower = lower_bound.unwrap_or(0);
        if lower != 0 {
            return Err(AbiIssue::UnsupportedType);
        }
        let count = attribute(child, gimli::DW_AT_count)
            .map(|value| byte_count(value).ok_or(AbiIssue::UnknownLayout))
            .transpose()?;
        let upper_bound = attribute(child, gimli::DW_AT_upper_bound)
            .map(|value| byte_count(value).ok_or(AbiIssue::UnknownLayout))
            .transpose()?;
        let upper = upper_bound
            .map(|value| value.checked_add(1).ok_or(AbiIssue::UnknownLayout))
            .transpose()?;
        if count
            .zip(upper)
            .is_some_and(|(count, upper)| count != upper)
        {
            return Err(AbiIssue::UnknownLayout);
        }
        let length = count.or(upper).ok_or(AbiIssue::UnknownLayout)?;
        product = product.checked_mul(length).ok_or(AbiIssue::UnknownLayout)?;
        dimensions.push(length);
    }
    if dimensions.is_empty() || product != *count {
        return Err(AbiIssue::UnknownLayout);
    }
    Ok(dimensions)
}

fn call_enumerators(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
    entry: &gimli::DebuggingInformationEntry<EndianSlice<'_, RunTimeEndian>>,
) -> Result<Vec<(String, i128)>, AbiIssue> {
    let mut enumerators = Vec::new();
    for child in &unit.children(entry.offset())? {
        if child.tag() != gimli::DW_TAG_enumerator {
            continue;
        }
        if enumerators.len() >= 65536
            || attribute(child, gimli::DW_AT_abstract_origin).is_some()
            || attribute(child, gimli::DW_AT_specification).is_some()
        {
            return Err(AbiIssue::UnknownLayout);
        }
        let name = attribute(child, gimli::DW_AT_name)
            .and_then(|value| attribute_string(dwarf, unit, value))
            .ok_or(AbiIssue::UnknownLayout)?;
        let value = match attribute(child, gimli::DW_AT_const_value) {
            Some(AttributeValue::Sdata(value)) => i128::from(value),
            Some(value) => {
                let size = byte_count(value).ok_or(AbiIssue::UnknownLayout)?;
                i128::from(size)
            }
            None => return Err(AbiIssue::UnknownLayout),
        };
        enumerators.push((name, value));
    }
    Ok(enumerators)
}

pub fn call_unit(image: &Image, source: u64) -> Result<CallUnit, AbiIssue> {
    if source == crate::loader::codeview::SOURCE {
        return Ok(crate::loader::codeview::call_unit(image));
    }
    dwarf_call_unit(image, source)
}

fn dwarf_call_unit(image: &Image, source: u64) -> Result<CallUnit, AbiIssue> {
    let dwarf = super::load(image);
    let mut units = dwarf.units();
    while let Some(header) = units.next().map_err(|_| AbiIssue::UnknownLayout)? {
        if header
            .offset()
            .to_debug_info_offset(&header)
            .and_then(|offset| u64::try_from(offset.0).ok())
            != Some(source)
        {
            continue;
        }
        let unit = dwarf.unit(header).map_err(|_| AbiIssue::UnknownLayout)?;
        let unit = Types::of_unit(unit);
        let mut found = CallUnit::default();
        let supported = unit_functions(image, &dwarf, &unit, &mut found.functions)?;
        if !supported {
            return Ok(found);
        }
        found.graph = Arc::new(type_graph(image, &dwarf, &unit)?);
        return Ok(found);
    }
    Err(AbiIssue::UnknownLayout)
}

/// Adds to `functions` the declared types of each function of the unit that
/// has an address. Returns whether the types of any of them are all known,
/// so that the unit's types are worth reading.
fn unit_functions(
    image: &Image,
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
    functions: &mut std::collections::BTreeMap<TypeSource, Result<FunctionTypes, AbiIssue>>,
) -> Result<bool, AbiIssue> {
    let mut supported = false;
    let mut entries = unit.entries();
    while let Some(entry) = entries.next_dfs().map_err(|_| AbiIssue::UnknownLayout)? {
        if entry.tag() != gimli::DW_TAG_subprogram {
            continue;
        }
        let Ok((Some(_), _)) = call_entry(dwarf, unit, entry) else {
            continue;
        };
        let Some(id) = source_id(unit, entry.offset()) else {
            continue;
        };
        let types = image
            .platform_abi()
            .and_then(|abi| layout::plain_function(unit, entry).map(|()| abi))
            .and_then(|abi| call_function_types(dwarf, unit, entry, abi));
        supported |= types.as_ref().is_ok_and(|types| {
            !types.variadic
                && types.ret.is_some()
                && types.ret_layout.is_ok()
                && types.params.iter().all(|(_, ty)| ty.is_some())
                && types.param_layouts.iter().all(Result::is_ok)
        });
        functions.insert(id, types);
    }
    Ok(supported)
}

fn type_graph(
    image: &Image,
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
) -> Result<TypeGraph, AbiIssue> {
    let mut graph = TypeGraph::default();
    let abi = image.platform_abi().ok();
    for (offset, definition, members) in definitions_with_sources(dwarf, unit, abi) {
        let id = source_id(unit, offset).ok_or(AbiIssue::UnknownLayout)?;
        graph.definitions.insert(id, definition);
        graph.generated_members.insert(id, members);
    }
    let mut entries = unit.entries();
    while let Some(entry) = entries.next_dfs().map_err(|_| AbiIssue::UnknownLayout)? {
        if !matches!(
            entry.tag(),
            gimli::DW_TAG_base_type
                | gimli::DW_TAG_pointer_type
                | gimli::DW_TAG_array_type
                | gimli::DW_TAG_structure_type
                | gimli::DW_TAG_union_type
                | gimli::DW_TAG_enumeration_type
                | gimli::DW_TAG_typedef
                | gimli::DW_TAG_const_type
                | gimli::DW_TAG_volatile_type
                | gimli::DW_TAG_restrict_type
        ) {
            continue;
        }
        let Some(id) = source_id(unit, entry.offset()) else {
            continue;
        };
        let described = call_type(dwarf, unit, entry)?;
        graph.types.insert(id, described);
    }
    Ok(graph)
}

/// What a declaration of a callee needs of the type at `entry`: its size
/// and layout, the types it refers to, and whether all of that is known.
fn call_type(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
    entry: &gimli::DebuggingInformationEntry<EndianSlice<'_, RunTimeEndian>>,
) -> Result<CallType, AbiIssue> {
    let aggregate = matches!(
        entry.tag(),
        gimli::DW_TAG_structure_type | gimli::DW_TAG_union_type
    );
    let mut references = Vec::new();
    let mut members = Vec::new();
    let mut complete = attribute(entry, gimli::DW_AT_abstract_origin).is_none()
        && attribute(entry, gimli::DW_AT_specification).is_none();
    if let Some(value) = attribute(entry, gimli::DW_AT_type) {
        match value {
            AttributeValue::UnitRef(offset) => {
                let reference = source_id(unit, offset).ok_or(AbiIssue::UnknownLayout)?;
                references.push(reference)
            }
            _ => complete = false,
        }
    }
    if aggregate {
        complete &= member_types(dwarf, unit, entry, &mut references, &mut members)?;
    }
    let source_layout = layout::read(unit, entry.offset(), 16);
    let mut dimensions = Vec::new();
    if entry.tag() == gimli::DW_TAG_array_type {
        match source_layout
            .as_ref()
            .map_err(|issue| *issue)
            .and_then(|layout| call_dimensions(unit, entry, layout))
        {
            Ok(found) => dimensions = found,
            Err(_) => complete = false,
        }
    }
    if aggregate && attribute(entry, gimli::DW_AT_declaration).is_none() && source_layout.is_err() {
        complete = false;
    }
    let mut enumerators = Vec::new();
    if entry.tag() == gimli::DW_TAG_enumeration_type {
        match call_enumerators(dwarf, unit, entry) {
            Ok(found) => enumerators = found,
            Err(_) => complete = false,
        }
    }
    Ok(CallType {
        tag: entry.tag().0,
        name: attribute(entry, gimli::DW_AT_name)
            .and_then(|value| attribute_string(dwarf, unit, value)),
        spelling: type_name(dwarf, unit, entry.offset(), 16).filter(plausible_type),
        size: attribute(entry, gimli::DW_AT_byte_size).and_then(byte_count),
        encoding: match attribute(entry, gimli::DW_AT_encoding) {
            Some(AttributeValue::Encoding(encoding)) => Some(u16::from(encoding.0)),
            _ => None,
        },
        layout: source_layout,
        dimensions,
        enumerators,
        references,
        members,
        complete,
        pointer: entry.tag() == gimli::DW_TAG_pointer_type,
        aggregate,
    })
}

/// Adds the type of each member of the structure or union at `entry` to
/// `references`, and with the member's name to `members`. Returns whether
/// every member names its type in this unit and is declared in full.
fn member_types(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
    entry: &gimli::DebuggingInformationEntry<EndianSlice<'_, RunTimeEndian>>,
    references: &mut Vec<TypeSource>,
    members: &mut Vec<(Option<String>, TypeSource)>,
) -> Result<bool, AbiIssue> {
    let mut complete = true;
    for child in &unit.children(entry.offset())? {
        if child.tag() != gimli::DW_TAG_member {
            continue;
        }
        match attribute(child, gimli::DW_AT_type) {
            Some(AttributeValue::UnitRef(offset)) => {
                let source = source_id(unit, offset).ok_or(AbiIssue::UnknownLayout)?;
                references.push(source);
                let name = attribute(child, gimli::DW_AT_name)
                    .and_then(|value| attribute_string(dwarf, unit, value));
                members.push((name, source));
                complete &= attribute(child, gimli::DW_AT_abstract_origin).is_none()
                    && attribute(child, gimli::DW_AT_specification).is_none();
            }
            _ => complete = false,
        }
    }
    Ok(complete)
}

#[cfg(test)]
mod tests;
