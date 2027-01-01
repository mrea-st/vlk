use gimli::{AttributeValue, Dwarf, EndianSlice, RunTimeEndian, SectionId, Unit};
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashMap;
use std::sync::{Arc, Mutex, OnceLock};

use crate::loader::Image;
use crate::loader::qualifiers::qualified;
use vlk_types::types::abi::{LayoutKind, TypeLayout};
use vlk_types::types::calls::{FunctionSource, TypeSource};
use vlk_types::types::{Abi, AbiIssue, CType, Definition, Member};

mod aggregates;
mod globals;
pub mod go_results;

mod layout;
mod locals;
pub mod variadic;
pub mod virtual_calls;

use aggregates::{definitions, definitions_with_sources, structure_members};

type Reader<'a> = EndianSlice<'a, RunTimeEndian>;
type Entry = gimli::UnitOffset<usize>;

/// A unit whose types are read. Types that share others can expand to
/// exponentially many, so each entry read for a type counts, and past the
/// limit types are unknown.
struct Types<'a> {
    unit: Unit<Reader<'a>>,
    left: std::cell::Cell<usize>,
    /// Where the names of its types are.
    strings: Option<&'a Dwarf<Reader<'a>>>,
    long_double: Option<vlk_base::target::LongDouble>,
    /// How the target passes the 128-bit format of IEEE 754.
    quad: Option<LayoutKind>,
    /// The sizes of the vectors a register passes.
    vectors: &'static [u64],
}

impl<'a> std::ops::Deref for Types<'a> {
    type Target = Unit<Reader<'a>>;

    fn deref(&self) -> &Self::Target {
        &self.unit
    }
}

impl<'a> Types<'a> {
    /// For the types one function names.
    fn of_function(unit: Unit<Reader<'a>>) -> Self {
        Self {
            unit,
            left: (1 << 16).into(),
            strings: None,
            long_double: None,
            quad: None,
            vectors: &[],
        }
    }

    /// For all types of the unit.
    fn of_unit(unit: Unit<Reader<'a>>) -> Self {
        let left = unit.header.unit_length().saturating_mul(16).max(1 << 20);
        Self {
            unit,
            left: left.into(),
            strings: None,
            long_double: None,
            quad: None,
            vectors: &[],
        }
    }

    /// With the formats of `image`, whose debug information `dwarf` is.
    fn on(self, image: &Image, dwarf: &'a Dwarf<Reader<'a>>) -> Self {
        Self {
            strings: Some(dwarf),
            long_double: image.long_double,
            quad: LayoutKind::quad(image.isa),
            vectors: vlk_arch::arch::vector_sizes(image.isa),
            ..self
        }
    }

    /// The format of the float of 16 bytes that `name` names.
    fn wide_float(&self, name: Option<&str>) -> Option<vlk_base::target::LongDouble> {
        use vlk_base::target::LongDouble;
        match name {
            Some("_Float128" | "__float128" | "__ieee128") => Some(LongDouble::Quad),
            Some("__ibm128") => Some(LongDouble::Pair),
            _ => self.long_double,
        }
    }

    fn count(&self) -> Result<(), AbiIssue> {
        let left = self.left.get().checked_sub(1);
        self.left.set(left.ok_or(AbiIssue::UnknownLayout)?);
        Ok(())
    }

    fn entry(
        &self,
        offset: gimli::UnitOffset,
    ) -> Result<gimli::DebuggingInformationEntry<Reader<'a>>, AbiIssue> {
        self.count()?;
        self.unit.entry(offset).map_err(|_| AbiIssue::UnknownLayout)
    }

    /// The entries directly under the one at `offset`.
    fn children(
        &self,
        offset: gimli::UnitOffset,
    ) -> Result<Vec<gimli::DebuggingInformationEntry<Reader<'a>>>, AbiIssue> {
        let mut entries = self
            .unit
            .entries_at_offset(offset)
            .map_err(|_| AbiIssue::UnknownLayout)?;
        let mut next = || entries.next_dfs().map(Option::<&_>::cloned);
        let parent = next().map_err(|_| AbiIssue::UnknownLayout)?;
        let depth = parent.ok_or(AbiIssue::UnknownLayout)?.depth();
        let mut children = Vec::new();
        while let Some(entry) = next().map_err(|_| AbiIssue::UnknownLayout)? {
            if entry.depth() <= depth {
                break;
            }
            self.count()?;
            if entry.depth() == depth + 1 {
                children.push(entry);
            }
        }
        Ok(children)
    }
}

#[derive(Debug, Clone)]
pub struct DwarfFunction {
    pub addr: u64,
    pub size: u64,
    pub name: String,
}

#[derive(Debug, Clone)]
pub struct FunctionTypes {
    pub locals: Vec<vlk_types::types::DebugLocal>,
    /// Variables whose slot counts from the stack pointer as it is at the address, where
    /// only the code tells how far it has moved.
    pub locals_from_body: Vec<(u64, vlk_types::types::DebugLocal)>,
    pub registers: Vec<(RegisterIndex, String)>,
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
    pub param_layouts: Vec<Result<TypeLayout, AbiIssue>>,
    pub ret_layout: Result<Option<TypeLayout>, AbiIssue>,
    /// The convention the function follows, where its values have places.
    pub abi: Result<Abi, AbiIssue>,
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

/// The entry of the same unit that `value` refers to.
fn referred(value: AttributeValue<Reader<'_>>) -> Option<Entry> {
    match value {
        AttributeValue::UnitRef(offset) => Some(offset),
        _ => None,
    }
}

fn type_of(entry: &gimli::DebuggingInformationEntry<Reader<'_>>) -> Option<Entry> {
    attribute(entry, gimli::DW_AT_type).and_then(referred)
}

fn name_of(
    dwarf: &Dwarf<Reader<'_>>,
    unit: &Unit<Reader<'_>>,
    entry: &gimli::DebuggingInformationEntry<Reader<'_>>,
) -> Option<String> {
    attribute_string(dwarf, unit, attribute(entry, gimli::DW_AT_name)?)
}

/// Whether the entry at `offset` gives `name` as its name, in the source or for the linker.
fn is_name(dwarf: &Dwarf<Reader<'_>>, unit: &Unit<Reader<'_>>, offset: Entry, name: &str) -> bool {
    let Ok(entry) = unit.entry(offset) else {
        return false;
    };
    [
        gimli::DW_AT_linkage_name,
        gimli::DW_AT_MIPS_linkage_name,
        gimli::DW_AT_name,
    ]
    .into_iter()
    .filter_map(|at| dwarf.attr_string(unit, attribute(&entry, at)?).ok())
    .any(|text| text.slice() == name.as_bytes())
}

fn resolve_low(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    entry: &gimli::DebuggingInformationEntry<EndianSlice<'_, RunTimeEndian>>,
) -> Option<u64> {
    let value = attribute(entry, gimli::DW_AT_low_pc)?;
    match value {
        AttributeValue::DebugAddrIndex(index) => dwarf.address(unit, index).ok(),
        other => attribute_offset(dwarf, unit, other),
    }
}

/// The code `entry` covers. None where a length runs past the address space.
fn die_ranges<'a>(
    dwarf: &Dwarf<EndianSlice<'a, RunTimeEndian>>,
    unit: &Unit<EndianSlice<'a, RunTimeEndian>>,
    entry: &gimli::DebuggingInformationEntry<EndianSlice<'a, RunTimeEndian>>,
) -> Option<gimli::RangeIter<EndianSlice<'a, RunTimeEndian>>> {
    if let Some(low) = resolve_low(dwarf, unit, entry)
        && let Some(size) = attribute(entry, gimli::DW_AT_high_pc).and_then(byte_count)
    {
        low.checked_add(size)?;
    }
    dwarf.die_ranges(unit, entry).ok()
}

pub(super) fn unit_ranges<'a>(
    dwarf: &Dwarf<EndianSlice<'a, RunTimeEndian>>,
    unit: &Unit<EndianSlice<'a, RunTimeEndian>>,
) -> Option<gimli::RangeIter<EndianSlice<'a, RunTimeEndian>>> {
    let root = unit.entry(unit.header.root_offset()).ok()?;
    die_ranges(dwarf, unit, &root)
}

/// The keyword C defines the type with: a C++ class is a structure whose members have
/// other rules of access.
fn aggregate_keyword(tag: gimli::DwTag) -> Option<&'static str> {
    match tag {
        gimli::DW_TAG_structure_type | gimli::DW_TAG_class_type => Some("struct"),
        gimli::DW_TAG_union_type => Some("union"),
        _ => None,
    }
}

/// Whether the entry is another name of the type it refers to, or that type with a
/// qualifier.
fn is_alias(tag: gimli::DwTag) -> bool {
    matches!(
        tag,
        gimli::DW_TAG_typedef
            | gimli::DW_TAG_const_type
            | gimli::DW_TAG_volatile_type
            | gimli::DW_TAG_restrict_type
            | gimli::DW_TAG_atomic_type
    )
}

fn type_name(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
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
    let outer = type_of(&entry);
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
        tag @ (gimli::DW_TAG_const_type | gimli::DW_TAG_volatile_type) => {
            let ty = match outer {
                Some(offset) => type_name(dwarf, unit, offset, depth - 1)?,
                None => CType::Void,
            };
            let constant = tag == gimli::DW_TAG_const_type;
            Some(qualified(ty, if constant { "const" } else { "volatile" }))
        }
        tag if is_alias(tag) => outer.and_then(|offset| type_name(dwarf, unit, offset, depth - 1)),
        tag if let Some(keyword) = aggregate_keyword(tag) => {
            name.map(|name| CType::Named(format!("{keyword} {name}")))
        }
        gimli::DW_TAG_enumeration_type => {
            outer.and_then(|offset| type_name(dwarf, unit, offset, depth - 1))
        }
        gimli::DW_TAG_array_type if let Some(ty) = layout::vector(unit, &entry) => Some(ty),
        gimli::DW_TAG_array_type => {
            let element = outer.and_then(|offset| type_name(dwarf, unit, offset, depth - 1))?;
            Some(CType::Array(Box::new(element)))
        }
        gimli::DW_TAG_base_type => {
            let ty = CType::Named(name?);
            let size = attribute(&entry, gimli::DW_AT_byte_size).and_then(byte_count);
            if ty.is_long_double() && size == Some(8) {
                return Some(CType::Named("double".to_owned()));
            }
            let float = matches!(
                attribute(&entry, gimli::DW_AT_encoding),
                Some(AttributeValue::Encoding(gimli::DW_ATE_float))
            );
            if float
                && size == Some(16)
                && let CType::Named(name) = &ty
                && let Some(format) = unit.wide_float(Some(name))
            {
                return Some(CType::long_double(format));
            }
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
                Some(offset) => type_name(dwarf, unit, offset, depth - 1)?.unqualified(),
                None => CType::Void,
            };
            let children = unit.children(offset).ok()?;
            let variadic = children
                .iter()
                .any(|child| child.tag() == gimli::DW_TAG_unspecified_parameters);
            let params = children
                .iter()
                .filter(|child| child.tag() == gimli::DW_TAG_formal_parameter)
                .map(|parameter| {
                    let ty = type_name(dwarf, unit, type_of(parameter)?, depth - 1)?;
                    Some(ty.unqualified())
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

/// The convention a function type names, or `Cdecl` for that of the platform. The numbers
/// are those LLVM gives the conventions that DWARF leaves to its users.
fn declared_convention(
    entry: &gimli::DebuggingInformationEntry<EndianSlice<'_, RunTimeEndian>>,
) -> vlk_types::types::Convention {
    use vlk_types::types::Convention;
    match attribute(entry, gimli::DW_AT_calling_convention) {
        Some(AttributeValue::CallingConvention(gimli::DwCc(0xb1))) => Convention::Stdcall,
        Some(AttributeValue::CallingConvention(gimli::DwCc(0xb3))) => Convention::Fastcall,
        Some(AttributeValue::CallingConvention(gimli::DwCc(0xb5))) => Convention::Thiscall,
        Some(AttributeValue::CallingConvention(gimli::DwCc(0xc1))) => Convention::Win64,
        Some(AttributeValue::CallingConvention(gimli::DwCc(0xc2))) => Convention::SysV,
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
    let keyword = aggregate_keyword(entry.tag())?;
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
        if let Some(target) = type_of(entry)
            && untagged_aggregate(unit, target).is_some()
            && let Some(name) = name_of(dwarf, unit, entry)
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
    unit: &Types<'_>,
    offset: gimli::UnitOffset<usize>,
    depth: usize,
) -> Option<CType> {
    let entry = |offset| unit.entry(resolved(unit, offset, depth)?).ok();
    let pointer = entry(offset)?;
    if pointer.tag() != gimli::DW_TAG_pointer_type {
        return None;
    }
    let function = entry(type_of(&pointer)?)?;
    if function.tag() != gimli::DW_TAG_subroutine_type {
        return None;
    }
    let result = type_of(&function);
    match result {
        Some(result) => type_name(dwarf, unit, result, depth)
            .map(|ty| ty.unqualified())
            .filter(plausible_type),
        None => Some(CType::Void),
    }
}

/// The type at `offset` past its other names and its qualifiers.
fn resolved(
    unit: &Types<'_>,
    mut offset: gimli::UnitOffset<usize>,
    depth: usize,
) -> Option<gimli::UnitOffset<usize>> {
    for _ in 0..depth {
        let entry = unit.entry(offset).ok()?;
        if !is_alias(entry.tag()) {
            return Some(offset);
        }
        offset = type_of(&entry)?;
    }
    None
}

fn aggregate_size(unit: &Types<'_>, offset: gimli::UnitOffset<usize>, depth: usize) -> Option<u64> {
    let entry = unit.entry(resolved(unit, offset, depth)?).ok()?;
    aggregate_keyword(entry.tag())?;
    attribute(&entry, gimli::DW_AT_byte_size).and_then(byte_count)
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

/// What the debug information declares of the function at `addr`.
///
/// # Panics
///
/// Panics if the function types lock was poisoned by another thread.
pub fn function_types(image: &Image, addr: u64) -> Option<Arc<FunctionTypes>> {
    let functions = || {
        let functions = &image.function_types.functions;
        functions.lock().expect("function types lock")
    };
    let known = functions().get(&addr).cloned();
    known.unwrap_or_else(|| {
        let types = image
            .codeview
            .function_types(addr)
            .or_else(|| read_function_types(image, addr, TypeDetails::Complete))
            .or_else(|| super::objc::function_types(image, addr))
            .map(Arc::new);
        functions().insert(addr, types.clone());
        types
    })
}

/// What the unit of the function that `types` declares defines, read when first asked for.
///
/// # Panics
///
/// Panics if the unit types lock was poisoned by another thread.
pub fn unit_types(image: &Image, types: &FunctionTypes) -> Arc<UnitTypes> {
    let unit = types.source.function.unit;
    if unit == super::codeview::SOURCE {
        return image.codeview.unit_types();
    }
    if unit == super::objc::SOURCE {
        return super::objc::unit_types(image);
    }
    let abi = types.abi.ok();
    let shared = image
        .function_types
        .units
        .lock()
        .expect("unit types lock")
        .entry((unit, abi.is_some()))
        .or_default()
        .clone();
    shared
        .get_or_init(|| Arc::new(UnitTypes::read(image, unit, abi).unwrap_or_default()))
        .clone()
}

/// Whether the debug information declares a parameter of the function at `addr` that a call
/// without a prototype passes as another type.
///
/// # Panics
///
/// Panics if the promoted parameters lock was poisoned by another thread.
pub fn has_promoted_parameters(image: &Image, addr: u64) -> bool {
    let promoted = || {
        let promoted = &image.function_types.promoted;
        promoted.lock().expect("promoted parameters lock")
    };
    let known = promoted().get(&addr).copied();
    known.unwrap_or_else(|| {
        let types = image
            .codeview
            .function_types(addr)
            .or_else(|| read_function_types(image, addr, TypeDetails::Parameters))
            .or_else(|| super::objc::function_types(image, addr));
        let found = types.is_some_and(|types| {
            types.params.iter().any(|(_, ty)| {
                ty.as_ref()
                    .is_some_and(vlk_types::types::promoted_parameter)
            })
        });
        promoted().insert(addr, found);
        found
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TypeDetails {
    Parameters,
    Complete,
}

/// The functions with code that the debug information describes.
#[derive(Debug, Clone, Default)]
pub(crate) struct Subprograms {
    /// Those of each unit, by the unit's offset: where each is entered, and its entry.
    units: Vec<(usize, Vec<(u64, Entry)>)>,
    /// Those entered at an address, each as its unit and its entry in it.
    addresses: FxHashMap<u64, Vec<(usize, Entry)>>,
}

impl Subprograms {
    fn of<'a>(image: &'a Image, dwarf: &Dwarf<Reader<'_>>) -> &'a Self {
        image.subprograms.get_or_init(|| Self::read(dwarf))
    }

    fn at(&self, address: u64) -> &[(usize, Entry)] {
        self.addresses.get(&address).map_or(&[], Vec::as_slice)
    }

    fn read(dwarf: &Dwarf<Reader<'_>>) -> Self {
        let mut found = Self::default();
        for unit in units(dwarf) {
            let at = unit_offset(&unit.header);
            let mut functions = Vec::new();
            let mut entries = unit.entries();
            while let Ok(Some(entry)) = entries.next_dfs() {
                if entry.tag() == gimli::DW_TAG_subprogram
                    && let Ok((Some(address), _)) = calls::call_entry(dwarf, &unit, entry)
                {
                    functions.push((address, entry.offset()));
                    let same = found.addresses.entry(address).or_default();
                    same.push((at, entry.offset()));
                }
            }
            found.units.push((at, functions));
        }
        found
    }
}

/// The units that can be read, up to the first whose header cannot.
pub(super) fn units<'a>(dwarf: &Dwarf<Reader<'a>>) -> impl Iterator<Item = Unit<Reader<'a>>> {
    let mut headers = dwarf.units();
    std::iter::from_fn(move || {
        loop {
            let header = headers.next().ok()??;
            if let Ok(unit) = dwarf.unit(header) {
                return Some(unit);
            }
        }
    })
}

fn unit_at<'a>(dwarf: &Dwarf<Reader<'a>>, offset: usize) -> Option<Unit<Reader<'a>>> {
    let offset = gimli::DebugInfoOffset(offset);
    let header = dwarf.debug_info.header_from_offset(offset).ok()?;
    dwarf.unit(header).ok()
}

/// The layout of the structure or union that types of the unit at `unit` call `name`, where all
/// it defines of that name have the same and the language passes it by its layout alone.
pub fn record_layout(
    image: &Image,
    unit: u64,
    name: &str,
) -> Option<vlk_types::types::abi::TypeLayout> {
    let dwarf = load(image);
    let unit = unit_at(&dwarf, usize::try_from(unit).ok()?)?;
    layout::plain_types(&unit).ok()?;
    let unit = Types::of_unit(unit).on(image, &dwarf);
    aggregates::layout_of(&dwarf, &unit, name)
}

/// The registers the parameters of each function are in on entry, by their
/// DWARF numbers, one bit each, for the functions with parameters whose every
/// place on entry the debug information tells: no bit where all are in memory.
pub fn entry_registers(image: &Image) -> rustc_hash::FxHashMap<u64, u32> {
    let mut found = rustc_hash::FxHashMap::default();
    let dwarf = load(image);
    for (unit, functions) in &Subprograms::of(image, &dwarf).units {
        let Some(unit) = unit_at(&dwarf, *unit) else {
            continue;
        };
        for &(low, entry) in functions {
            let Ok(entry) = unit.entry(entry) else {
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
                    match locals::entry_place(image, &dwarf, &unit, &entry, *parameter, low)? {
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

/// The functions declared to follow another convention than the platform's, with it.
#[must_use]
pub fn named_conventions(
    image: &Image,
) -> rustc_hash::FxHashMap<u64, vlk_types::types::Convention> {
    let platform = vlk_types::types::Convention::of(image.isa, image.format, false);
    let mut found = rustc_hash::FxHashMap::default();
    let dwarf = load(image);
    for (unit, functions) in &Subprograms::of(image, &dwarf).units {
        let Some(unit) = unit_at(&dwarf, *unit) else {
            continue;
        };
        for &(low, entry) in functions {
            let Ok(entry) = unit.entry(entry) else {
                continue;
            };
            let named = named_convention(&unit, &entry).filter(|named| *named != platform);
            found.extend(named.map(|named| (low, named)));
        }
    }
    found
}

/// The convention that the function `entry` or the one it is a copy of names.
fn named_convention(
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    entry: &gimli::DebuggingInformationEntry<EndianSlice<'_, RunTimeEndian>>,
) -> Option<vlk_types::types::Convention> {
    use vlk_types::types::Convention;
    let own = declared_convention(entry);
    let origins = origins(unit, entry);
    let mut stated = std::iter::once(own).chain(
        (origins.iter()).filter_map(|origin| Some(declared_convention(&unit.entry(*origin).ok()?))),
    );
    stated.find(|convention| *convention != Convention::Cdecl)
}

/// How deep the types that a signature names are followed.
const DEPTH: usize = 16;

/// What the debug information tells of a value a function takes or returns.
#[derive(Clone)]
struct Value {
    ty: Option<CType>,
    aggregate_size: Option<u64>,
    layout: Result<TypeLayout, AbiIssue>,
    source: Option<TypeSource>,
}

impl Value {
    const UNKNOWN: Self = Self {
        ty: None,
        aggregate_size: None,
        layout: Err(AbiIssue::UnknownLayout),
        source: None,
    };

    fn of(dwarf: &Dwarf<Reader<'_>>, unit: &Types<'_>, ty: Entry) -> Self {
        Self {
            ty: type_name(dwarf, unit, ty, DEPTH)
                .map(|ty| ty.unqualified())
                .filter(plausible_type),
            aggregate_size: aggregate_size(unit, ty, DEPTH),
            layout: layout::read(unit, ty, DEPTH),
            source: source_id(unit, ty),
        }
    }
}

impl FunctionTypes {
    /// A function that returns `ret`, or nothing.
    fn declared(
        function: TypeSource,
        ret: Option<Value>,
        parameters: Vec<(Option<String>, Value)>,
        variadic: bool,
        abi: Result<Abi, AbiIssue>,
    ) -> Self {
        let mut types = Self {
            locals: Vec::new(),
            locals_from_body: Vec::new(),
            registers: Vec::new(),
            params: Vec::new(),
            param_function_results: Vec::new(),
            ret: ret.as_ref().map_or(Some(CType::Void), |ret| ret.ty.clone()),
            ret_aggregate_size: ret.as_ref().and_then(|ret| ret.aggregate_size),
            param_aggregate_sizes: Vec::new(),
            variadic,
            param_layouts: Vec::new(),
            ret_layout: ret.as_ref().map(|ret| ret.layout.clone()).transpose(),
            abi,
            source: FunctionSource {
                function,
                parameters: Vec::new(),
                result: ret.and_then(|ret| ret.source),
            },
        };
        for (name, value) in parameters {
            types.params.push((name, value.ty));
            types.param_aggregate_sizes.push(value.aggregate_size);
            types.param_layouts.push(value.layout);
            types.source.parameters.push(value.source);
        }
        types
    }
}

fn read_function_types(image: &Image, addr: u64, details: TypeDetails) -> Option<FunctionTypes> {
    // Go's debug information describes Go's types, which Go's own
    // conventions pass, not the platform's these types are read for.
    if image.go_code(addr) {
        return None;
    }
    let dwarf = load(image);

    for &(unit, entry_offset) in Subprograms::of(image, &dwarf).at(addr) {
        let Some(unit) = unit_at(&dwarf, unit) else {
            continue;
        };
        let unit = Types::of_function(unit).on(image, &dwarf);
        let Ok(entry) = unit.entry(entry_offset) else {
            continue;
        };
        let entry = &entry;
        // An out-of-line copy of an inlined function, or a definition of a
        // declared one, keeps the type and the parameters at its origin. A
        // variant the compiler made of a function, named with a suffix such
        // as `.isra.0`, may take and return other than its origin does, and
        // where it returns another type says nothing of it. Some languages have
        // dots in the names themselves.
        let origins_of_entry = origins(&unit, entry);
        let variant = image
            .functions
            .get(&addr)
            .and_then(|function| function.name.as_deref())
            .is_some_and(|name| {
                let mut origins = origins_of_entry.iter();
                name.contains('.') && !origins.any(|origin| is_name(&dwarf, &unit, *origin, name))
            });
        let sources = if variant {
            &[][..]
        } else {
            &origins_of_entry[..]
        };
        let stated = |name| {
            attribute(entry, name).or_else(|| {
                sources.iter().find_map(|offset| {
                    unit.entry(*offset)
                        .ok()
                        .and_then(|origin| attribute(&origin, name))
                })
            })
        };
        let ty = stated(gimli::DW_AT_type);
        // A unit made for line numbers alone describes no type: there
        // a subprogram without one says nothing of what it returns.
        if ty.is_none() && !image.function_types.describes_types(&unit) {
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
        let x86_64 = image.isa == vlk_base::target::Isa::X86_64;
        let abi = match named_convention(&unit, entry).filter(|_| x86_64) {
            Some(named) => layout::plain_types(&unit).map(|()| image.abi(named)),
            None => image
                .platform_abi()
                .and_then(|abi| layout::plain_function(&unit, entry).map(|()| abi)),
        };
        let value =
            |ty: Option<Entry>| ty.map_or(Value::UNKNOWN, |ty| Value::of(&dwarf, &unit, ty));
        // A subprogram without a type returns nothing.
        let ret = (ty.is_some() || ret_unknown).then(|| value(ty.and_then(referred)));
        let mut registers = Vec::new();
        let (locals, locals_from_body) = if details == TypeDetails::Complete {
            locals::read(image, &dwarf, &unit, entry, &mut registers)
        } else {
            Default::default()
        };
        let Some(function) = source_id(&unit, entry.offset()) else {
            continue;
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
        // to instead, still lists it, without a place on entry, as does a
        // function that no longer takes its parameters where the convention
        // puts them.
        let own_convention = stated(gimli::DW_AT_calling_convention)
            == Some(AttributeValue::CallingConvention(gimli::DW_CC_nocall));
        let changed = of_origin(&|offset| parameter_entries(&unit, offset).0.len() > listed.len())
            || (own_convention || variant && !origins_of_entry.is_empty())
                && listed.iter().any(|parameter| {
                    locals::entry_place(image, &dwarf, &unit, entry, *parameter, addr).is_none()
                });
        // The entry of a function the source does not have, such as a thunk,
        // has no name but the linker's, and need not tell what it takes.
        if ty.is_none() && listed.is_empty() && stated(gimli::DW_AT_name).is_none() {
            continue;
        }
        let mut parameters = Vec::new();
        let mut function_results = Vec::new();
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
            let ty = inherited(gimli::DW_AT_type).and_then(referred);
            let name = inherited(gimli::DW_AT_name)
                .and_then(|value| attribute_string(&dwarf, &unit, value));
            function_results
                .push(ty.and_then(|ty| pointed_function_result(&dwarf, &unit, ty, DEPTH)));
            parameters.push((name, value(ty)));
        }
        if changed {
            parameters = vec![(None, Value::UNKNOWN); parameters.len().max(1)];
            function_results = vec![None; parameters.len()];
        }
        let types = FunctionTypes::declared(function, ret, parameters, variadic, abi);
        if types.params.is_empty() && types.ret.is_none() {
            continue;
        }
        return Some(FunctionTypes {
            locals,
            locals_from_body,
            registers,
            param_function_results: function_results,
            ..types
        });
    }
    None
}

/// What the types of a unit's functions have in common.
#[derive(Debug, Default)]
pub struct UnitTypes {
    pub globals: Vec<(u64, CType, u64)>,
    pub members: Vec<Member>,
    /// The structures and unions held by value inside another, each by its
    /// path and offset in the outermost.
    pub embedded_members: Vec<Member>,
    /// The members of a union, at whatever depth, that `members` leaves out for
    /// another at the same offset.
    pub union_members: Vec<Member>,
    pub definitions: Vec<Definition>,
}

impl UnitTypes {
    fn read(image: &Image, unit: u64, abi: Option<Abi>) -> Option<Self> {
        let dwarf = load(image);
        let unit = unit_at(&dwarf, usize::try_from(unit).ok()?)?;
        let unit = Types::of_unit(unit).on(image, &dwarf);
        let definitions = definitions(&dwarf, &unit, abi);
        let members = structure_members(&dwarf, &unit, &definitions);
        Some(Self {
            globals: globals::read(&dwarf, &unit, image),
            members: members.first,
            embedded_members: members.embedded,
            union_members: members.others,
            definitions,
        })
    }
}

/// The types read so far: those of each function, and what they share with the
/// other functions of the unit, once for each convention the unit's functions have.
#[derive(Debug, Default)]
pub struct TypeCache {
    functions: Mutex<FxHashMap<u64, Option<Arc<FunctionTypes>>>>,
    /// Whether each function has a parameter that is promoted.
    promoted: Mutex<FxHashMap<u64, bool>>,
    units: Mutex<FxHashMap<(u64, bool), UnitCell>>,
    prologues: Mutex<FxHashMap<usize, Vec<u64>>>,
    /// Whether each unit describes any type.
    typed: Mutex<FxHashMap<usize, bool>>,
}

impl TypeCache {
    fn describes_types(&self, unit: &Unit<Reader<'_>>) -> bool {
        let mut typed = self.typed.lock().expect("typed units lock");
        *typed
            .entry(unit_offset(&unit.header))
            .or_insert_with(|| describes_types(unit))
    }

    /// Where the line table of `unit` ends the prologue of the function in `start..end`.
    fn prologue_end(&self, unit: &Unit<Reader<'_>>, start: u64, end: u64) -> Option<u64> {
        let key = unit.header.debug_info_offset()?.0;
        let mut prologues = self.prologues.lock().expect("prologues lock");
        let ends = prologues.entry(key).or_insert_with(|| {
            let mut ends = Vec::new();
            if let Some(program) = unit.line_program.clone() {
                let mut rows = program.rows();
                while let Ok(Some((_, row))) = rows.next_row() {
                    if row.prologue_end() {
                        ends.push(row.address());
                    }
                }
            }
            ends.sort_unstable();
            ends
        });
        let first = ends.partition_point(|at| *at < start);
        ends.get(first).copied().filter(|at| *at < end)
    }
}

type UnitCell = Arc<OnceLock<Arc<UnitTypes>>>;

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
            .find_map(|name| attribute(entry, name).and_then(referred))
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

fn type_size(unit: &Types<'_>, offset: gimli::UnitOffset<usize>, depth: usize) -> Option<u64> {
    let offset = resolved(unit, offset, depth)?;
    let entry = unit.entry(offset).ok()?;
    let size = attribute(&entry, gimli::DW_AT_byte_size).and_then(byte_count);
    match entry.tag() {
        gimli::DW_TAG_pointer_type => Some(size.unwrap_or(u64::from(unit.encoding().address_size))),
        gimli::DW_TAG_array_type => type_size(unit, type_of(&entry)?, depth - 1)?
            .checked_mul(layout::array_count(unit, offset).ok()?),
        _ => size,
    }
}

pub(super) fn load(image: &Image) -> Dwarf<Reader<'_>> {
    let Ok(dwarf) = Dwarf::load(|id| -> Result<_, std::convert::Infallible> {
        Ok(EndianSlice::new(section(image, id), order(image)))
    });
    dwarf
}

/// The bytes of the debug section `id`. Mach-O names it `__` and the rest of
/// its name, cut to the 16 bytes a section header holds.
pub(crate) fn section(image: &Image, id: SectionId) -> &[u8] {
    let name = id.name();
    let data = if image.format == vlk_base::target::Format::MachO {
        let name = format!("__{}", name.trim_start_matches('.'));
        image.section_data(&name[..name.len().min(16)])
    } else {
        // The name of a compressed one before ELF had a flag for it.
        let old = || image.section_data(&name.replacen(".debug_", ".zdebug_", 1));
        image.section_data(name).or_else(old)
    };
    data.unwrap_or(&[])
}

fn attribute_string(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    value: AttributeValue<EndianSlice<'_, RunTimeEndian>>,
) -> Option<String> {
    let string = dwarf.attr_string(unit, value).ok()?;
    let text = string.to_string_lossy().into_owned();
    // A non-identifier means the string was misread, e.g. from an unrelocated
    // string offset; the caller then falls back to a synthesized name.
    plausible_name(&text).then_some(text)
}

/// The byte offset of a member in its structure, which is 0 where none is
/// given. None where it has to be computed.
fn member_offset(entry: &gimli::DebuggingInformationEntry<Reader<'_>>) -> Option<u64> {
    attribute(entry, gimli::DW_AT_data_member_location).map_or(Some(0), byte_count)
}

fn plausible_name(text: &str) -> bool {
    let mut characters = text.chars();
    let starts_well = characters
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == '_');
    starts_well && characters.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn plausible_type(ty: &CType) -> bool {
    let text = ty.to_string();
    !text.is_empty()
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
        value => byte_count(value),
    }
}

/// The functions the debug information gives, and what of it was unreadable.
pub(crate) fn functions(image: &Image) -> (Vec<DwarfFunction>, Vec<String>) {
    let dwarf = load(image);

    let mut functions = Vec::new();
    let mut unread = Vec::new();
    let mut units = dwarf.units();
    loop {
        let header = match units.next() {
            Ok(Some(header)) => header,
            Ok(None) => break,
            Err(error) => {
                unread.push(format!("header of a unit: {error}"));
                break;
            }
        };
        let unit = match dwarf.unit(header) {
            Ok(unit) => unit,
            Err(error) => {
                unread.push(format!("unit at {:#x}: {error}", unit_offset(&header)));
                continue;
            }
        };
        let mut entries = unit.entries();
        loop {
            let entry = match entries.next_dfs() {
                Ok(Some(entry)) => entry,
                Ok(None) => break,
                Err(error) => {
                    unread.push(format!("unit at {:#x}: {error}", unit_offset(&header)));
                    break;
                }
            };
            if entry.tag() != gimli::DW_TAG_subprogram {
                continue;
            }
            // What follows the part it is entered at was split off it.
            let Some(range) = calls::entry_range(&dwarf, &unit, entry) else {
                continue;
            };
            let origins =
                calls::call_origins(&unit, entry.offset()).unwrap_or_else(|_| vec![entry.offset()]);
            let name = |names: &[gimli::DwAt]| {
                origins.iter().find_map(|origin| {
                    let entry = unit.entry(*origin).ok()?;
                    let value = names.iter().find_map(|name| attribute(&entry, *name))?;
                    attribute_string(&dwarf, &unit, value)
                })
            };
            let Some(name) = name(&[gimli::DW_AT_linkage_name, gimli::DW_AT_MIPS_linkage_name])
                .or_else(|| name(&[gimli::DW_AT_name]))
            else {
                continue;
            };
            functions.push(DwarfFunction {
                addr: range.start,
                size: range.end - range.start,
                name,
            });
        }
    }
    functions.sort_by_key(|function| function.addr);
    functions.dedup_by_key(|function| function.addr);
    (functions, unread)
}

fn unit_offset(header: &gimli::UnitHeader<Reader<'_>>) -> usize {
    header.debug_info_offset().map_or(0, |offset| offset.0)
}

fn source_id(
    unit: &Unit<EndianSlice<'_, RunTimeEndian>>,
    offset: gimli::UnitOffset<usize>,
) -> Option<TypeSource> {
    let info_offset = unit.header.offset().to_debug_info_offset(&unit.header)?;
    let unit_offset = info_offset.0.try_into().ok()?;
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
