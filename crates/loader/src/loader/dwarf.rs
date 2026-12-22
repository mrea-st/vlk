use gimli::{AttributeValue, Dwarf, EndianSlice, RunTimeEndian, SectionId, Unit};

use crate::loader::Image;
use vlk_types::types::abi::TypeLayout;
use vlk_types::types::calls::{FunctionSource, TypeSource};
use vlk_types::types::{AbiIssue, AbiProfile, CType, Definition, Member};

mod aggregates;
mod globals;
pub mod go_results;

mod layout;
mod locals;
pub mod variadic;
pub mod virtual_calls;

use aggregates::{definitions, definitions_with_sources, structure_members};

#[derive(Debug, Clone)]
pub struct DwarfFunction {
    pub addr: u64,
    pub size: u64,
    pub name: String,
}

#[derive(Debug, Clone)]
pub struct FunctionTypes {
    pub globals: Vec<(u64, CType, u64)>,
    pub locals: Vec<vlk_types::types::DebugLocal>,
    pub registers: Vec<(u16, String)>,
    /// Parameter names and types; either may be absent from the debug info.
    pub params: Vec<(Option<String>, Option<CType>)>,
    /// For each parameter declared a pointer to a function, the type that
    /// function returns; empty where the source does not tell.
    pub param_function_results: Vec<Option<CType>>,
    pub ret: Option<CType>,
    /// The size of a returned structure or union, which decides whether it
    /// comes back in registers or through memory the caller provides.
    pub ret_aggregate_size: Option<u64>,
    pub param_aggregate_sizes: Vec<Option<u64>>,
    /// Further, variadic, parameters follow the declared ones.
    pub variadic: bool,
    pub members: Vec<Member>,
    /// The structures and unions held by value inside another, each by its
    /// path and offset in the outermost.
    pub embedded_members: Vec<Member>,
    /// The members of a union, at whatever depth, that `members` leaves out for
    /// another at the same offset.
    pub union_members: Vec<Member>,
    pub definitions: Vec<Definition>,
    pub param_layouts: Vec<Result<TypeLayout, AbiIssue>>,
    pub ret_layout: Result<Option<TypeLayout>, AbiIssue>,
    pub abi_profile: Result<AbiProfile, AbiIssue>,
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "Declaration origins are currently inspected only by tests."
        )
    )]
    pub source: FunctionSource,
}

pub(crate) fn order(image: &Image) -> RunTimeEndian {
    if image.byte_order() == Some(object::Endianness::Big) {
        RunTimeEndian::Big
    } else {
        RunTimeEndian::Little
    }
}

fn attribute<'a>(
    entry: &gimli::DebuggingInformationEntry<EndianSlice<'a, RunTimeEndian>>,
    name: gimli::DwAt,
) -> Option<AttributeValue<EndianSlice<'a, RunTimeEndian>>> {
    entry
        .attrs()
        .iter()
        .find(|attribute| attribute.name() == name)
        .map(|attribute| attribute.value())
}

fn resolve_low(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    entry: &gimli::DebuggingInformationEntry<EndianSlice<'_, RunTimeEndian>>,
) -> Option<u64> {
    let Some(value) = attribute(entry, gimli::DW_AT_low_pc) else {
        return None;
    };
    match value {
        AttributeValue::DebugAddrIndex(index) => dwarf.address(unit, index).ok(),
        other => attribute_offset(dwarf, unit, other),
    }
}

fn type_name(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    offset: gimli::UnitOffset<usize>,
    depth: usize,
) -> Option<CType> {
    if depth == 0 {
        return None;
    }
    let Ok(entry) = unit.entry(offset) else {
        return None;
    };
    // A base type's name may have several words (`unsigned char`).
    let name = attribute(&entry, gimli::DW_AT_name).and_then(|value| {
        let Ok(text) = dwarf.attr_string(unit, value) else {
            return None;
        };
        let text = text.to_string_lossy().into_owned();
        text.split(' ').all(plausible_name).then_some(text)
    });
    let outer = attribute(&entry, gimli::DW_AT_type).and_then(|value| match value {
        AttributeValue::UnitRef(offset) => Some(offset),
        _ => None,
    });
    match entry.tag() {
        gimli::DW_TAG_pointer_type => {
            let target = outer
                .and_then(|offset| type_name(dwarf, unit, offset, depth - 1))
                .unwrap_or(CType::Void);
            Some(CType::pointer_to(target))
        }
        gimli::DW_TAG_typedef
            if let Some(keyword) = outer.and_then(|offset| untagged_aggregate(unit, offset)) =>
        {
            name.map(|name| CType::Named(format!("{keyword} {name}")))
        }
        gimli::DW_TAG_const_type
        | gimli::DW_TAG_volatile_type
        | gimli::DW_TAG_restrict_type
        | gimli::DW_TAG_typedef => {
            outer.and_then(|offset| type_name(dwarf, unit, offset, depth - 1))
        }
        gimli::DW_TAG_structure_type => name.map(|name| CType::Named(format!("struct {name}"))),
        gimli::DW_TAG_union_type => name.map(|name| CType::Named(format!("union {name}"))),
        gimli::DW_TAG_enumeration_type => {
            outer.and_then(|offset| type_name(dwarf, unit, offset, depth - 1))
        }
        gimli::DW_TAG_array_type => {
            let Some(element) = outer.and_then(|offset| type_name(dwarf, unit, offset, depth - 1))
            else {
                return None;
            };
            Some(CType::Array(Box::new(element)))
        }
        gimli::DW_TAG_base_type => {
            let ty = CType::Named(match name {
                Some(name) => name,
                None => return None,
            });
            let size = attribute(&entry, gimli::DW_AT_byte_size).and_then(byte_count);
            if let (Some((bits, _)), Some(bytes)) = (ty.integer(), size)
                && u64::from(bits) != bytes.saturating_mul(8)
            {
                if !matches!(bytes, 1 | 2 | 4 | 8) {
                    return None;
                }
                let signed = match attribute(&entry, gimli::DW_AT_encoding) {
                    Some(AttributeValue::Encoding(
                        gimli::DW_ATE_signed | gimli::DW_ATE_signed_char,
                    )) => true,
                    Some(AttributeValue::Encoding(
                        gimli::DW_ATE_unsigned
                        | gimli::DW_ATE_unsigned_char
                        | gimli::DW_ATE_boolean,
                    )) => false,
                    _ => return None,
                };
                return Some(CType::int(bytes as u8, signed));
            }
            Some(ty)
        }
        // A function declared without its parameters says nothing of them.
        gimli::DW_TAG_subroutine_type
            if matches!(
                attribute(&entry, gimli::DW_AT_prototyped),
                Some(AttributeValue::Flag(true))
            ) =>
        {
            let ret = match outer {
                Some(offset) => type_name(dwarf, unit, offset, depth - 1)?,
                None => CType::Void,
            };
            let (listed, variadic) = parameter_entries(unit, offset);
            let params = listed
                .into_iter()
                .map(|parameter| {
                    let entry = unit.entry(parameter).ok()?;
                    match attribute(&entry, gimli::DW_AT_type)? {
                        AttributeValue::UnitRef(offset) => {
                            type_name(dwarf, unit, offset, depth - 1)
                        }
                        _ => None,
                    }
                })
                .collect::<Option<Vec<_>>>()?;
            Some(CType::Function {
                params,
                ret: Box::new(ret),
                variadic,
                convention: declared_convention(&entry),
            })
        }
        _ => name.map(CType::Named),
    }
}

/// The i386 convention a function type names. The numbers are those LLVM
/// gives the conventions that DWARF leaves to its users.
fn declared_convention(
    entry: &gimli::DebuggingInformationEntry<EndianSlice<'_, RunTimeEndian>>,
) -> vlk_types::types::Convention {
    use vlk_types::types::Convention;
    match attribute(entry, gimli::DW_AT_calling_convention) {
        Some(AttributeValue::CallingConvention(gimli::DwCc(0xb1))) => Convention::Stdcall,
        Some(AttributeValue::CallingConvention(gimli::DwCc(0xb3))) => Convention::Fastcall,
        Some(AttributeValue::CallingConvention(gimli::DwCc(0xb5))) => Convention::Thiscall,
        _ => Convention::Cdecl,
    }
}

/// The keyword of the structure or union at `offset` when it has no tag, as
/// one a typedef names; such a structure takes the typedef's name as its tag.
fn untagged_aggregate(
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    offset: gimli::UnitOffset<usize>,
) -> Option<&'static str> {
    let entry = unit.entry(offset).ok()?;
    let keyword = match entry.tag() {
        gimli::DW_TAG_structure_type => "struct",
        gimli::DW_TAG_union_type => "union",
        _ => return None,
    };
    attribute(&entry, gimli::DW_AT_name)
        .is_none()
        .then_some(keyword)
}

/// The tags the typedefs of the unit give the structures and unions that
/// have none, by the offset of each.
fn typedef_tags(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
) -> rustc_hash::FxHashMap<gimli::UnitOffset<usize>, String> {
    let mut tags = rustc_hash::FxHashMap::default();
    let mut entries = unit.entries();
    while let Ok(Some(entry)) = entries.next_dfs() {
        if entry.tag() != gimli::DW_TAG_typedef {
            continue;
        }
        if let Some(AttributeValue::UnitRef(target)) = attribute(entry, gimli::DW_AT_type)
            && untagged_aggregate(unit, target).is_some()
            && let Some(name) = attribute(entry, gimli::DW_AT_name)
                .and_then(|value| attribute_string(dwarf, unit, value))
        {
            tags.entry(target).or_insert(name);
        }
    }
    tags
}

/// The type the function returns that the type at `offset` points to, where
/// it is a pointer to a function: void where it returns nothing.
fn pointed_function_result(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    offset: gimli::UnitOffset<usize>,
    depth: usize,
) -> Option<CType> {
    // The type `offset` names, past its qualifiers and typedefs, and the
    // type that one refers to.
    let unqualified = |mut offset, mut depth: usize| loop {
        let entry = unit.entry(offset).ok()?;
        let outer = attribute(&entry, gimli::DW_AT_type).and_then(|value| match value {
            AttributeValue::UnitRef(offset) => Some(offset),
            _ => None,
        });
        match entry.tag() {
            gimli::DW_TAG_const_type
            | gimli::DW_TAG_volatile_type
            | gimli::DW_TAG_restrict_type
            | gimli::DW_TAG_typedef
                if depth > 0 =>
            {
                offset = outer?;
                depth -= 1;
            }
            tag => return Some((tag, outer)),
        }
    };
    let (gimli::DW_TAG_pointer_type, Some(target)) = unqualified(offset, depth)? else {
        return None;
    };
    let (gimli::DW_TAG_subroutine_type, result) = unqualified(target, depth)? else {
        return None;
    };
    match result {
        Some(result) => type_name(dwarf, unit, result, depth).filter(plausible_type),
        None => Some(CType::Void),
    }
}

fn aggregate_size(
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    offset: gimli::UnitOffset<usize>,
    depth: usize,
) -> Option<u64> {
    if depth == 0 {
        return None;
    }
    let Some(entry) = unit.entry(offset).ok() else {
        return None;
    };
    match entry.tag() {
        gimli::DW_TAG_structure_type | gimli::DW_TAG_union_type => {
            let Some(byte_size) = attribute(&entry, gimli::DW_AT_byte_size) else {
                return None;
            };
            match byte_size {
                AttributeValue::Data8(_) => None,
                value => byte_count(value),
            }
        }
        gimli::DW_TAG_typedef | gimli::DW_TAG_const_type | gimli::DW_TAG_volatile_type => {
            let Some(type_attribute) = attribute(&entry, gimli::DW_AT_type) else {
                return None;
            };
            match type_attribute {
                AttributeValue::UnitRef(inner) => aggregate_size(unit, inner, depth - 1),
                _ => None,
            }
        }
        _ => None,
    }
}

fn describes_types(unit: &Unit<EndianSlice<'_, RunTimeEndian>>) -> bool {
    let mut entries = unit.entries();
    while let Ok(Some(entry)) = entries.next_dfs() {
        if matches!(
            entry.tag(),
            gimli::DW_TAG_base_type | gimli::DW_TAG_pointer_type | gimli::DW_TAG_structure_type
        ) {
            return true;
        }
    }
    false
}

/// # Panics
///
/// Panics if the function types lock was poisoned by another thread.
pub fn function_types(image: &Image, addr: u64) -> Option<FunctionTypes> {
    let known = image
        .function_types
        .lock()
        .expect("function types lock")
        .get(&addr)
        .cloned();
    let types = known.unwrap_or_else(|| {
        let types =
            read_function_types(image, addr, TypeDetails::Complete).map(std::sync::Arc::new);
        image
            .function_types
            .lock()
            .expect("function types lock")
            .insert(addr, types.clone());
        types
    });
    types.as_deref().cloned()
}

pub fn has_promoted_parameters(image: &Image, addr: u64) -> bool {
    read_function_types(image, addr, TypeDetails::Parameters).is_some_and(|types| {
        types.params.iter().any(|(_, ty)| {
            ty.as_ref()
                .is_some_and(vlk_types::types::promoted_parameter)
        })
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TypeDetails {
    Parameters,
    Complete,
}

pub(crate) type Subprograms = rustc_hash::FxHashMap<u64, Vec<(usize, gimli::UnitOffset<usize>)>>;

fn subprograms(dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>) -> Subprograms {
    let mut found = Subprograms::default();
    let mut units = dwarf.units();
    while let Ok(Some(header)) = units.next() {
        let Some(unit_offset) = header.offset().to_debug_info_offset(&header) else {
            continue;
        };
        let Ok(unit) = dwarf.unit(header) else {
            continue;
        };
        let mut entries = unit.entries();
        while let Ok(Some(entry)) = entries.next_dfs() {
            if entry.tag() != gimli::DW_TAG_subprogram {
                continue;
            }
            if let Some(low) = resolve_low(dwarf, &unit, entry) {
                found
                    .entry(low)
                    .or_default()
                    .push((unit_offset.0, entry.offset()));
            }
        }
    }
    found
}

/// The registers the parameters of each function are in on entry, by their
/// DWARF numbers, one bit each, for the functions with parameters whose every
/// place on entry the debug information tells: no bit where all are in memory.
pub fn entry_registers(image: &Image) -> rustc_hash::FxHashMap<u64, u32> {
    let mut found = rustc_hash::FxHashMap::default();
    let dwarf = Dwarf::load(|id| -> Result<EndianSlice<'_, RunTimeEndian>, ()> {
        Ok(EndianSlice::new(section(image, id), order(image)))
    });
    let Ok(dwarf) = dwarf else { return found };
    let mut units = dwarf.units();
    while let Ok(Some(header)) = units.next() {
        let Ok(unit) = dwarf.unit(header) else {
            continue;
        };
        let mut entries = unit.entries();
        while let Ok(Some(entry)) = entries.next_dfs() {
            if entry.tag() != gimli::DW_TAG_subprogram {
                continue;
            }
            let Some(low) = resolve_low(&dwarf, &unit, entry) else {
                continue;
            };
            let (parameters, _) = parameter_entries(&unit, entry.offset());
            if parameters.is_empty() {
                continue;
            }
            // A parameter without a place may stand for others that a changed
            // copy takes instead.
            let registers: Option<u32> = parameters
                .iter()
                .map(|parameter| {
                    match locals::entry_place(image, &dwarf, &unit, entry, *parameter, low)? {
                        locals::EntryPlace::Registers(registers) => Some(registers),
                        locals::EntryPlace::Memory => Some(0),
                        locals::EntryPlace::Copied => None,
                    }
                })
                .try_fold(0, |all, registers| Some(all | registers?));
            if let Some(registers) = registers {
                *found.entry(low).or_default() |= registers;
            }
        }
    }
    found
}

fn read_function_types(image: &Image, addr: u64, details: TypeDetails) -> Option<FunctionTypes> {
    if let Some(types) = image.codeview.function_types(image, addr) {
        return Some(types);
    }
    // Go's debug information describes Go's types, which Go's own
    // conventions pass, not the platform's these types are read for.
    if image.go_code(addr) {
        return None;
    }
    let dwarf = Dwarf::load(|id| -> Result<EndianSlice<'_, RunTimeEndian>, ()> {
        Ok(EndianSlice::new(section(image, id), order(image)))
    });
    let Ok(dwarf) = dwarf else { return None };

    let candidates = image
        .subprograms
        .get_or_init(|| subprograms(&dwarf))
        .get(&addr)
        .map_or(&[][..], Vec::as_slice);
    for &(unit_offset, entry_offset) in candidates {
        let Ok(header) = dwarf
            .debug_info
            .header_from_offset(gimli::DebugInfoOffset(unit_offset))
        else {
            continue;
        };
        let Ok(unit) = dwarf.unit(header) else {
            continue;
        };
        let Ok(entry) = unit.entry(entry_offset) else {
            continue;
        };
        let entry = &entry;
        // An out-of-line copy of an inlined function, or a definition of a
        // declared one, keeps the type and the parameters at its origin. A
        // variant the compiler made of a function, named with a suffix such
        // as `.isra.0`, may take and return other than its origin does, and
        // where it returns another type says nothing of it.
        let variant = image
            .functions
            .get(&addr)
            .and_then(|function| function.name.as_deref())
            .is_some_and(|name| name.contains('.'));
        let origins_of_entry = origins(&unit, entry);
        let sources = if variant {
            &[][..]
        } else {
            &origins_of_entry[..]
        };
        let typed = |name| {
            attribute(entry, name).or_else(|| {
                sources.iter().find_map(|offset| {
                    unit.entry(*offset)
                        .ok()
                        .and_then(|origin| attribute(&origin, name))
                })
            })
        };
        let ty = typed(gimli::DW_AT_type);
        // A unit made for line numbers alone describes no type: there
        // a subprogram without one says nothing of what it returns.
        if ty.is_none() && !describes_types(&unit) {
            return None;
        }
        let of_origin = |found: &dyn Fn(gimli::UnitOffset<usize>) -> bool| {
            variant && origins_of_entry.iter().any(|offset| found(*offset))
        };
        let ret_unknown = ty.is_none()
            && of_origin(&|offset| {
                unit.entry(offset)
                    .is_ok_and(|origin| attribute(&origin, gimli::DW_AT_type).is_some())
            });
        let ret_aggregate_size = match ty {
            Some(AttributeValue::UnitRef(offset)) => aggregate_size(&unit, offset, 8),
            _ => None,
        };
        let ret_layout = match ty {
            None if ret_unknown => Err(AbiIssue::UnknownLayout),
            None => Ok(None),
            Some(AttributeValue::UnitRef(offset)) => layout::read(&unit, offset, 16).map(Some),
            _ => Err(AbiIssue::UnknownLayout),
        };
        let abi_profile = vlk_types::types::abi::profile(image.isa, image.format)
            .and_then(|profile| layout::function_profile(&unit, entry).map(|()| profile));
        // A subprogram without a type returns nothing.
        let ret = match ty {
            None if ret_unknown => None,
            None => Some(vlk_types::types::CType::Void),
            Some(value) => match value {
                AttributeValue::UnitRef(offset) => type_name(&dwarf, &unit, offset, 8),
                _ => None,
            }
            .filter(plausible_type),
        };
        let mut registers = Vec::new();
        let locals = if details == TypeDetails::Complete {
            locals::read(image, &dwarf, &unit, entry, &mut registers)
        } else {
            Vec::new()
        };
        let Some(function) = source_id(&unit, entry.offset()) else {
            continue;
        };
        let result = match ty {
            Some(AttributeValue::UnitRef(offset)) => source_id(&unit, offset),
            _ => None,
        };
        // The parameters as the copy lists them, each taking what it does not
        // say from its own origin; a copy may leave out a parameter it never
        // reads, so the longer list of the origins is the signature.
        let own = parameter_entries(&unit, entry.offset());
        let declared = sources
            .iter()
            .map(|offset| parameter_entries(&unit, *offset))
            .max_by_key(|(parameters, _)| parameters.len())
            .unwrap_or_default();
        let (listed, variadic) = if declared.0.len() > own.0.len() {
            (declared.0, declared.1 || own.1)
        } else {
            (own.0, own.1 || declared.1)
        };
        // A variant that lost a parameter, or takes a part of what it points
        // to instead, still lists it, without a place on entry.
        let changed = of_origin(&|offset| parameter_entries(&unit, offset).0.len() > listed.len())
            || variant
                && !origins_of_entry.is_empty()
                && listed.iter().any(|parameter| {
                    locals::entry_place(image, &dwarf, &unit, entry, *parameter, addr).is_none()
                });
        let mut params = Vec::new();
        let mut param_function_results = Vec::new();
        let mut param_aggregate_sizes = Vec::new();
        let mut param_layouts = Vec::new();
        let mut parameters = Vec::new();
        for offset in listed {
            let Ok(child) = unit.entry(offset) else {
                continue;
            };
            let child_origins = origins(&unit, &child);
            let inherited = |name| {
                attribute(&child, name).or_else(|| {
                    child_origins.iter().find_map(|offset| {
                        unit.entry(*offset)
                            .ok()
                            .and_then(|origin| attribute(&origin, name))
                    })
                })
            };
            let ty = inherited(gimli::DW_AT_type);
            parameters.push(match ty {
                Some(AttributeValue::UnitRef(offset)) => source_id(&unit, offset),
                _ => None,
            });
            param_aggregate_sizes.push(match ty {
                Some(AttributeValue::UnitRef(offset)) => aggregate_size(&unit, offset, 8),
                _ => None,
            });
            param_layouts.push(match ty {
                Some(AttributeValue::UnitRef(offset)) => layout::read(&unit, offset, 16),
                _ => Err(AbiIssue::UnknownLayout),
            });
            let name = inherited(gimli::DW_AT_name)
                .and_then(|value| attribute_string(&dwarf, &unit, value));
            let offset = ty.and_then(|value| match value {
                AttributeValue::UnitRef(offset) => Some(offset),
                _ => None,
            });
            param_function_results
                .push(offset.and_then(|offset| pointed_function_result(&dwarf, &unit, offset, 8)));
            let ty = offset
                .and_then(|offset| type_name(&dwarf, &unit, offset, 8))
                .filter(plausible_type);
            params.push((name, ty));
        }
        if changed {
            params = vec![(None, None); params.len().max(1)];
            param_function_results = vec![None; params.len()];
            param_aggregate_sizes = vec![None; params.len()];
            param_layouts = vec![Err(AbiIssue::UnknownLayout); params.len()];
            parameters = vec![None; params.len()];
        }
        if params.is_empty() && ret.is_none() {
            continue;
        }
        let definitions = if details == TypeDetails::Complete {
            definitions(&dwarf, &unit, abi_profile.ok())
        } else {
            Vec::new()
        };
        let (members, embedded_members, union_members) = if details == TypeDetails::Complete {
            structure_members(&dwarf, &unit, &definitions)
        } else {
            (Vec::new(), Vec::new(), Vec::new())
        };
        return Some(FunctionTypes {
            globals: if details == TypeDetails::Complete {
                globals::read(&dwarf, &unit, image)
            } else {
                Vec::new()
            },
            locals,
            registers,
            params,
            param_function_results,
            ret,
            ret_aggregate_size,
            param_aggregate_sizes,
            variadic,
            members,
            embedded_members,
            union_members,
            definitions,
            param_layouts,
            ret_layout,
            abi_profile,
            source: FunctionSource {
                function,
                parameters,
                result,
            },
        });
    }
    None
}

/// The entries `entry` takes what it does not say from: the abstract instance an
/// out-of-line copy of an inlined function refers to, or the declaration a
/// definition completes, and theirs in turn, within the unit.
fn origins(
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    entry: &gimli::DebuggingInformationEntry<EndianSlice<'_, RunTimeEndian>>,
) -> Vec<gimli::UnitOffset<usize>> {
    let next = |entry: &gimli::DebuggingInformationEntry<EndianSlice<'_, RunTimeEndian>>| {
        [gimli::DW_AT_abstract_origin, gimli::DW_AT_specification]
            .into_iter()
            .find_map(|name| match attribute(entry, name) {
                Some(AttributeValue::UnitRef(offset)) => Some(offset),
                _ => None,
            })
    };
    let mut found = Vec::new();
    let mut current = next(entry);
    while let Some(offset) = current
        && !found.contains(&offset)
        && found.len() < 8
    {
        found.push(offset);
        current = unit.entry(offset).ok().and_then(|origin| next(&origin));
    }
    found
}

/// The formal parameters directly under the subprogram at `offset`, and whether
/// it also takes unspecified ones.
fn parameter_entries(
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    offset: gimli::UnitOffset<usize>,
) -> (Vec<gimli::UnitOffset<usize>>, bool) {
    let mut parameters = Vec::new();
    let mut variadic = false;
    let Ok(mut tree) = unit.entries_tree(Some(offset)) else {
        return (parameters, variadic);
    };
    let Ok(root) = tree.root() else {
        return (parameters, variadic);
    };
    let mut children = root.children();
    while let Ok(Some(child)) = children.next() {
        match child.entry().tag() {
            gimli::DW_TAG_formal_parameter => parameters.push(child.entry().offset()),
            gimli::DW_TAG_unspecified_parameters => variadic = true,
            _ => {}
        }
    }
    (parameters, variadic)
}

/// A count or size the attribute gives as a constant; DWARF 5 gives an
/// implicit constant, one the abbreviation holds, as a signed number.
fn byte_count(value: AttributeValue<EndianSlice<'_, RunTimeEndian>>) -> Option<u64> {
    match value {
        AttributeValue::Udata(size) => Some(size),
        AttributeValue::Sdata(size) => u64::try_from(size).ok(),
        AttributeValue::Data1(size) => Some(u64::from(size)),
        AttributeValue::Data2(size) => Some(u64::from(size)),
        AttributeValue::Data4(size) => Some(u64::from(size)),
        AttributeValue::Data8(size) => Some(size),
        _ => None,
    }
}

fn type_size(
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    offset: gimli::UnitOffset<usize>,
    depth: usize,
) -> Option<u64> {
    if depth == 0 {
        return None;
    }
    let Some(entry) = unit.entry(offset).ok() else {
        return None;
    };
    let inner = || {
        let Some(type_attribute) = attribute(&entry, gimli::DW_AT_type) else {
            return None;
        };
        match type_attribute {
            AttributeValue::UnitRef(inner) => type_size(unit, inner, depth - 1),
            _ => None,
        }
    };
    match entry.tag() {
        gimli::DW_TAG_typedef
        | gimli::DW_TAG_const_type
        | gimli::DW_TAG_volatile_type
        | gimli::DW_TAG_restrict_type => inner(),
        gimli::DW_TAG_pointer_type => Some(
            attribute(&entry, gimli::DW_AT_byte_size)
                .and_then(byte_count)
                .unwrap_or(u64::from(unit.encoding().address_size)),
        ),
        gimli::DW_TAG_array_type => {
            let Some(element) = inner() else {
                return None;
            };
            let mut count = 1u64;
            let Some(mut tree) = unit.entries_tree(Some(offset)).ok() else {
                return None;
            };
            let Some(root) = tree.root().ok() else {
                return None;
            };
            let mut children = root.children();
            while let Ok(Some(child)) = children.next() {
                let child = child.entry();
                if child.tag() != gimli::DW_TAG_subrange_type {
                    continue;
                }
                let length = match attribute(child, gimli::DW_AT_count).and_then(byte_count) {
                    Some(length) => length,
                    None => {
                        let Some(value) =
                            attribute(child, gimli::DW_AT_upper_bound).and_then(byte_count)
                        else {
                            return None;
                        };
                        match value.checked_add(1) {
                            Some(value) => value,
                            None => return None,
                        }
                    }
                };
                count = match count.checked_mul(length) {
                    Some(value) => value,
                    None => return None,
                };
            }
            element.checked_mul(count)
        }
        _ => attribute(&entry, gimli::DW_AT_byte_size).and_then(byte_count),
    }
}

/// The bytes of the debug section `id`. Mach-O names it `__` and the rest of
/// its name, cut to the 16 bytes a section header holds.
pub(crate) fn section(image: &Image, id: SectionId) -> &[u8] {
    let name = id.name();
    let data = if image.format == vlk_base::target::Format::MachO {
        let name = format!("__{}", name.trim_start_matches('.'));
        image.section_data(&name[..name.len().min(16)])
    } else {
        image.section_data(name)
    };
    data.unwrap_or(&[])
}

fn attribute_string(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    value: AttributeValue<EndianSlice<'_, RunTimeEndian>>,
) -> Option<String> {
    let Some(string) = dwarf.attr_string(unit, value).ok() else {
        return None;
    };
    let text = string.to_string_lossy().into_owned();
    // A non-identifier means the string was misread, e.g. from an unrelocated
    // string offset; the caller then falls back to a synthesized name.
    plausible_name(&text).then_some(text)
}

fn plausible_name(text: &str) -> bool {
    let mut characters = text.chars();
    let starts_well = characters
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == '_');
    starts_well && text.len() <= 96 && characters.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn plausible_type(ty: &CType) -> bool {
    let text = ty.to_string();
    !text.is_empty()
        && text.len() <= 96
        && match ty {
            CType::Pointer(target) | CType::Array(target) => plausible_type(target),
            CType::Function { params, ret, .. } => {
                plausible_type(ret) && params.iter().all(plausible_type)
            }
            _ => text
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | ' ' | '*' | '[' | ']')),
        }
}

fn attribute_offset(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    value: AttributeValue<EndianSlice<'_, RunTimeEndian>>,
) -> Option<u64> {
    match value {
        AttributeValue::DebugAddrIndex(index) => dwarf.address(unit, index).ok(),
        AttributeValue::Addr(value) => Some(value),
        AttributeValue::Udata(value) => Some(value),
        AttributeValue::Data1(value) => Some(u64::from(value)),
        AttributeValue::Data2(value) => Some(u64::from(value)),
        AttributeValue::Data4(value) => Some(u64::from(value)),
        AttributeValue::Data8(value) => Some(value),
        _ => None,
    }
}

pub fn functions(image: &Image) -> Vec<DwarfFunction> {
    let dwarf = Dwarf::load(|id| -> Result<EndianSlice<'_, RunTimeEndian>, ()> {
        Ok(EndianSlice::new(section(image, id), order(image)))
    });
    let Ok(dwarf) = dwarf else {
        return Vec::new();
    };

    let mut functions = Vec::new();
    let mut units = dwarf.units();
    while let Ok(Some(header)) = units.next() {
        let Ok(unit) = dwarf.unit(header) else {
            continue;
        };
        let mut entries = unit.entries();
        while let Ok(Some(entry)) = entries.next_dfs() {
            if entry.tag() != gimli::DW_TAG_subprogram {
                continue;
            }
            let mut name = None;
            let mut linkage = None;
            let mut low = None;
            let mut high = None;
            for attribute in entry.attrs() {
                match attribute.name() {
                    gimli::DW_AT_name => {
                        name = attribute_string(&dwarf, &unit, attribute.value());
                    }
                    gimli::DW_AT_linkage_name | gimli::DW_AT_MIPS_linkage_name => {
                        linkage = attribute_string(&dwarf, &unit, attribute.value());
                    }
                    gimli::DW_AT_low_pc => {
                        low = attribute_offset(&dwarf, &unit, attribute.value());
                    }
                    // An address form gives the end; a constant form, the size.
                    gimli::DW_AT_high_pc => {
                        let value = attribute.value();
                        let address = matches!(
                            value,
                            AttributeValue::Addr(_) | AttributeValue::DebugAddrIndex(_)
                        );
                        high = attribute_offset(&dwarf, &unit, value).map(|high| (high, address));
                    }
                    _ => {}
                }
            }
            let (Some(low), Some((high, address))) = (low, high) else {
                continue;
            };
            let Some(name) = linkage.or(name) else {
                continue;
            };
            let size = if address {
                high.checked_sub(low)
            } else {
                Some(high)
            };
            let Some(size) = size.filter(|size| *size > 0 && low.checked_add(*size).is_some())
            else {
                continue;
            };
            if low == 0 {
                continue;
            }
            functions.push(DwarfFunction {
                addr: low,
                size,
                name,
            });
        }
    }
    functions.sort_by_key(|function| function.addr);
    functions.dedup_by_key(|function| function.addr);
    functions
}

fn source_id(
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    offset: gimli::UnitOffset<usize>,
) -> Option<TypeSource> {
    let Some(info_offset) = unit.header.offset().to_debug_info_offset(&unit.header) else {
        return None;
    };
    let Some(unit_offset) = info_offset.0.try_into().ok() else {
        return None;
    };
    Some(TypeSource {
        unit: unit_offset,
        die: offset.0,
    })
}

pub mod calls;
#[cfg(any(test, feature = "testing"))]
pub mod testing;
#[cfg(test)]
mod tests;
