use super::{Types, attribute, name_of, plausible_type, type_name, type_of, type_size};
use crate::loader::Image;
use crate::loader::qualifiers::assignable;
use gimli::{AttributeValue, Dwarf, EndianSlice, Operation, Register, RunTimeEndian, Unit};
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_types::types::DebugLocal;

type Reader<'a> = EndianSlice<'a, RunTimeEndian>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Location {
    /// This far from the canonical frame address.
    Cfa(i64),
    ValueRegister(Register),
    Frame(i64),
    Register(Register, i64),
}

fn expression(
    expression: gimli::Expression<Reader<'_>>,
    unit: &Unit<Reader<'_>>,
    frame_base: bool,
) -> Option<Location> {
    let mut operations = expression.operations(unit.encoding());
    let Ok(Some(operation)) = operations.next() else {
        return None;
    };
    let location = match operation {
        Operation::Register { register } if frame_base => Location::Register(register, 0),
        Operation::Register { register } => Location::ValueRegister(register),
        Operation::CallFrameCFA => return cfa_offset(&mut operations).map(Location::Cfa),
        Operation::FrameOffset { offset } => Location::Frame(offset),
        Operation::RegisterOffset {
            register, offset, ..
        } => Location::Register(register, offset),
        _ => return None,
    };
    match operations.next() {
        Ok(None) => Some(location),
        _ => None,
    }
}

/// The constant the rest of an expression adds to the address it began with.
fn cfa_offset(operations: &mut gimli::OperationIter<Reader<'_>>) -> Option<i64> {
    let offset = match operations.next().ok()? {
        None => return Some(0),
        Some(Operation::PlusConstant { value }) => i64::try_from(value).ok()?,
        Some(constant) => {
            let offset = match constant {
                Operation::SignedConstant { value } => value,
                Operation::UnsignedConstant { value } => i64::try_from(value).ok()?,
                _ => return None,
            };
            if operations.next().ok()? != Some(Operation::Plus) {
                return None;
            }
            offset
        }
    };
    operations.next().ok()?.is_none().then_some(offset)
}

fn location(
    dwarf: &Dwarf<Reader<'_>>,
    unit: &Unit<Reader<'_>>,
    value: AttributeValue<Reader<'_>>,
    start: u64,
    end: u64,
    frame_base: bool,
) -> Option<Location> {
    if let AttributeValue::Exprloc(expr) = value {
        return expression(expr, unit, frame_base);
    }
    let Ok(Some(mut list)) = dwarf.attr_locations(unit, value) else {
        return None;
    };
    // A location that changes or leaves gaps cannot name storage for the whole function.
    let mut result = None;
    let mut covered = start;
    while let Ok(Some(entry)) = list.next() {
        if entry.range.end <= covered || entry.range.begin >= end {
            continue;
        }
        if entry.range.begin > covered {
            return None;
        }
        let current = expression(entry.data, unit, frame_base)?;
        if result.is_some_and(|previous| previous != current) {
            return None;
        }
        result = Some(current);
        covered = entry.range.end;
    }
    if covered >= end { result } else { None }
}

/// Where a parameter is when its function is entered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum EntryPlace {
    /// In these registers, by their DWARF numbers, one bit each; none where
    /// a number is too large.
    Registers(u32),
    Memory,
    /// In memory that is not known to be the caller's: the function may have
    /// copied it there.
    Copied,
}

/// Where the parameter at `parameter` is on entry to `function` at `start`;
/// none where it has no place there, as one the compiler removed.
pub(super) fn entry_place<'a>(
    image: &Image,
    dwarf: &Dwarf<Reader<'a>>,
    unit: &Unit<Reader<'a>>,
    function: &gimli::DebuggingInformationEntry<Reader<'a>>,
    parameter: gimli::UnitOffset<usize>,
    start: u64,
) -> Option<EntryPlace> {
    let entry = unit.entry(parameter).ok()?;
    let value = attribute(&entry, gimli::DW_AT_location)?;
    let mut copied = false;
    let data = if let AttributeValue::Exprloc(expression) = value {
        // One place for the whole function: an argument's, or that of a copy.
        let slot = code_range(dwarf, unit, function).and_then(|(start, end)| {
            let frame = frame_base(image, dwarf, unit, function, start, end);
            slot(
                image,
                unit,
                self::expression(expression, unit, false)?,
                frame,
                start,
                end,
            )
        });
        copied = slot.is_none_or(|slot| slot.at.is_some() || slot.offset < 0);
        expression
    } else {
        let mut list = dwarf.attr_locations(unit, value).ok()??;
        std::iter::from_fn(|| list.next().ok().flatten())
            .find(|entry| entry.range.begin <= start && start < entry.range.end)?
            .data
    };
    let mut operations = data.operations(unit.encoding());
    let mut found = None;
    // A value in two registers is a piece in each.
    while let Ok(Some(operation)) = operations.next() {
        match operation {
            Operation::Register { register } => {
                let bit = 1u32.checked_shl(u32::from(register.0)).unwrap_or(0);
                found = match found {
                    Some(EntryPlace::Registers(before)) => {
                        Some(EntryPlace::Registers(before | bit))
                    }
                    _ => Some(EntryPlace::Registers(bit)),
                };
            }
            Operation::Piece { .. } => {}
            Operation::FrameOffset { .. }
            | Operation::RegisterOffset { .. }
            | Operation::CallFrameCFA
                if found.is_none() =>
            {
                // Not where the operations go on to compute a value.
                return match operations.next() {
                    Ok(None | Some(Operation::PlusConstant { .. })) if copied => {
                        Some(EntryPlace::Copied)
                    }
                    Ok(None | Some(Operation::PlusConstant { .. })) => Some(EntryPlace::Memory),
                    _ => None,
                };
            }
            _ => break,
        }
    }
    found
}

/// A place on the stack, by how far it is from the stack pointer.
#[derive(Clone, Copy)]
struct Slot {
    /// Where the stack pointer has the value meant; none for its value on entry.
    at: Option<u64>,
    offset: i64,
}

impl Slot {
    fn on_entry(offset: i64) -> Self {
        Self { at: None, offset }
    }
}

fn stack_offset(
    image: &Image,
    unit: &Unit<Reader<'_>>,
    location: Location,
    start: u64,
    end: u64,
) -> Option<Slot> {
    let Some(crate::loader::unwind::Architecture {
        stack: sp,
        entry_offset,
        ..
    }) = crate::loader::unwind::architecture(image.isa)
    else {
        return None;
    };
    let at_entry = image.stack_at_entry(start);
    match location {
        // The ABI says where it is on entry, also without an unwind table.
        Location::Cfa(offset) if at_entry != Some(false) => {
            entry_offset.checked_add(offset).map(Slot::on_entry)
        }
        _ if at_entry != Some(true) => None,
        Location::Cfa(_) | Location::Frame(_) | Location::ValueRegister(_) => None,
        Location::Register(register, offset) => {
            let rows = image
                .stack_rows
                .get_or_init(|| crate::loader::unwind::stack_rows(image));
            let rows = &rows[rows.partition_point(|row| row.end <= start)..];
            let rows = &rows[..rows.partition_point(|row| row.start < end)];
            // What is counted from the stack pointer is counted from where the function
            // moves it to, if it does.
            let moved = register == sp && rows.iter().any(|row| !row.at_entry);
            let mut heights = rows
                .iter()
                .filter(|row| row.cfa.0 == register && !(moved && row.at_entry))
                .map(|row| row.cfa.1);
            // Once the table counts from another register, it no longer says where the stack
            // pointer is.
            let lost = register == sp && rows.iter().any(|row| row.cfa.0 != sp);
            let height = match heights.next() {
                Some(height) if !lost && heights.all(|other| other == height) => height,
                // The compiler counts from the frame as the prologue leaves it: not while
                // registers are pushed, nor where arguments are pushed for a call.
                _ => {
                    let body = image.function_types.prologue_end(unit, start, end)?;
                    let row = rows
                        .iter()
                        .find(|row| (row.start..row.end).contains(&body))?;
                    if row.cfa.0 != register {
                        return (register == sp).then_some(Slot {
                            at: Some(body),
                            offset,
                        });
                    }
                    row.cfa.1
                }
            };
            let offset = entry_offset.checked_sub(height)?.checked_add(offset)?;
            Some(Slot::on_entry(offset))
        }
    }
}

/// The first range of the function's code, where it begins at its entry.
fn code_range<'a>(
    dwarf: &Dwarf<Reader<'a>>,
    unit: &Unit<Reader<'a>>,
    function: &gimli::DebuggingInformationEntry<Reader<'a>>,
) -> Option<(u64, u64)> {
    let start = super::calls::call_entry(dwarf, unit, function).ok()?.0?;
    let range = super::die_ranges(dwarf, unit, function)?.next().ok()??;
    (range.begin == start && range.end > start).then_some((start, range.end))
}

/// The place the function's frame base is the address of.
fn frame_base<'a>(
    image: &Image,
    dwarf: &Dwarf<Reader<'a>>,
    unit: &Unit<Reader<'a>>,
    function: &gimli::DebuggingInformationEntry<Reader<'a>>,
    start: u64,
    end: u64,
) -> Option<Slot> {
    let base = attribute(function, gimli::DW_AT_frame_base)?;
    let base = location(dwarf, unit, base, start, end, true)?;
    stack_offset(image, unit, base, start, end)
}

fn slot(
    image: &Image,
    unit: &Unit<Reader<'_>>,
    location: Location,
    frame: Option<Slot>,
    start: u64,
    end: u64,
) -> Option<Slot> {
    match location {
        Location::Frame(offset) => {
            let frame = frame?;
            let offset = frame.offset.checked_add(offset)?;
            Some(Slot { offset, ..frame })
        }
        other => stack_offset(image, unit, other, start, end),
    }
}

/// The variables that lie on the stack: those whose place on entry is known, and those that
/// count from the stack pointer as it is at an address, with that address.
pub fn read<'a>(
    image: &Image,
    dwarf: &Dwarf<Reader<'a>>,
    unit: &Types<'a>,
    function: &gimli::DebuggingInformationEntry<Reader<'a>>,
    registers: &mut Vec<(RegisterIndex, String)>,
) -> (Vec<DebugLocal>, Vec<(u64, DebugLocal)>) {
    let Some((start, end)) = code_range(dwarf, unit, function) else {
        return Default::default();
    };
    let frame = frame_base(image, dwarf, unit, function, start, end);
    let Ok(mut entries) = unit.entries_at_offset(function.offset()) else {
        return Default::default();
    };
    let mut locals = Vec::new();
    let mut from_body = Vec::new();
    let mut nested = None;
    while let Ok(Some(entry)) = entries.next_dfs() {
        if entry.offset() == function.offset() {
            continue;
        }
        if entry.depth() <= 0 {
            break;
        }
        if nested.is_some_and(|depth| entry.depth() > depth) {
            continue;
        }
        nested = None;
        if matches!(
            entry.tag(),
            gimli::DW_TAG_inlined_subroutine | gimli::DW_TAG_subprogram
        ) {
            nested = Some(entry.depth());
            continue;
        }
        if !matches!(
            entry.tag(),
            gimli::DW_TAG_variable | gimli::DW_TAG_formal_parameter
        ) {
            continue;
        }
        let Some(name) = name_of(dwarf, unit, entry) else {
            continue;
        };
        let Some(ty) = type_of(entry) else {
            continue;
        };
        let Some(size) = type_size(unit, ty, 16).filter(|size| *size > 0) else {
            continue;
        };
        let Some(ty) = type_name(dwarf, unit, ty, 16).filter(plausible_type) else {
            continue;
        };
        let ty = if entry.tag() == gimli::DW_TAG_formal_parameter {
            ty.unqualified()
        } else {
            assignable(ty)
        };
        let Some(location) = attribute(entry, gimli::DW_AT_location)
            .and_then(|value| location(dwarf, unit, value, start, end, false))
        else {
            continue;
        };
        if let Location::ValueRegister(register) = location {
            let register = match image.isa {
                Isa::I386 if register.0 < 8 => Some(register.0.into()),
                Isa::X86_64 => [0, 2, 1, 3, 6, 7, 5, 4, 8, 9, 10, 11, 12, 13, 14, 15]
                    .get(usize::from(register.0))
                    .copied(),
                Isa::AArch64 if register.0 < 31 => Some(register.0.into()),
                Isa::RiscV32 | Isa::RiscV64 if register.0 < 32 => {
                    vlk_arch::arch::riscv64::slot(register.0 as u8)
                }
                Isa::PowerPc | Isa::PowerPc64 if register.0 < 32 => {
                    Some(vlk_arch::arch::powerpc::slot(register.0 as u8))
                }
                _ => None,
            };
            if let Some(register) = register {
                registers.push((register, name));
            }
            continue;
        }
        let Some(slot) = slot(image, unit, location, frame, start, end) else {
            continue;
        };
        if i64::try_from(size)
            .ok()
            .and_then(|size| slot.offset.checked_add(size))
            .is_none()
        {
            continue;
        }
        let local = DebugLocal {
            name,
            ty,
            slot: slot.offset,
            size,
        };
        match slot.at {
            None => locals.push(local),
            Some(body) => from_body.push((body, local)),
        }
    }
    (locals, from_body)
}
