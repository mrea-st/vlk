//! The global offset table a linker builds for what an object reaches through one:
//! an entry for each symbol, holding the symbol's place.

use std::collections::BTreeMap;

use object::SymbolIndex;
use object::elf;
use object::read::File as ObjFile;
use object::{Object, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget};
use rustc_hash::FxHashMap;

use super::{Bases, Externals, placed_at_load, read_u32, symbol_address, write_u32};

pub(in crate::loader) struct Got {
    /// Where `bytes` are.
    pub start: u64,
    /// What `_GLOBAL_OFFSET_TABLE_` names.
    pub address: u64,
    pub slots: FxHashMap<SymbolIndex, u64>,
    pub bytes: Vec<u8>,
    /// The entries that hold the place of a symbol, each with the place.
    pub places: BTreeMap<u64, u64>,
    /// The entries of symbols other modules define, which their loader fills
    /// as it does an executable's.
    pub imports: Vec<(u64, String)>,
    /// The entries of the other symbols the object does not define, which have
    /// a place of their own: what the code does with one tells whether it is
    /// a function.
    pub outside: BTreeMap<u64, String>,
}

/// How a relocation uses the table: the entry of its symbol from the place,
/// the entry from the table's start, the table's start from the place, or the
/// symbol from the table's start.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    EntryFromPlace,
    EntryFromTable,
    TableFromPlace,
    SymbolFromTable,
    AArch64Page,
    AArch64Offset,
    RiscvHigh,
    /// The entry from the table's start, or a half of that distance.
    PowerPcEntry,
}

/// The `blrl` before the table of 32-bit PowerPC code, which finds the table by calling it.
const POWERPC_HEADER: [u8; 4] = [0x4e, 0x80, 0, 0x21];

/// Whether `symbol` names the table itself where relocations of any kind may refer to it.
pub(in crate::loader) fn names_table<'data>(
    file: &ObjFile<'data>,
    symbol: &impl ObjectSymbol<'data>,
) -> bool {
    file.architecture() == object::Architecture::PowerPc
        && symbol.is_undefined()
        && symbol.name() == Ok("_GLOBAL_OFFSET_TABLE_")
}

fn usage(architecture: object::Architecture, r_type: elf::RelocationType) -> Option<Use> {
    use object::Architecture;
    match (architecture, r_type) {
        (
            Architecture::X86_64,
            elf::R_X86_64_GOTPCREL | elf::R_X86_64_GOTPCRELX | elf::R_X86_64_REX_GOTPCRELX,
        )
        | (Architecture::Arm, elf::R_ARM_GOT_PREL) => Some(Use::EntryFromPlace),
        (Architecture::I386, elf::R_386_GOT32 | elf::R_386_GOT32X)
        | (Architecture::Arm, elf::R_ARM_GOT32) => Some(Use::EntryFromTable),
        (Architecture::I386, elf::R_386_GOTPC) | (Architecture::Arm, elf::R_ARM_GOTPC) => {
            Some(Use::TableFromPlace)
        }
        (Architecture::I386, elf::R_386_GOTOFF) | (Architecture::Arm, elf::R_ARM_GOTOFF) => {
            Some(Use::SymbolFromTable)
        }
        (Architecture::Aarch64, elf::R_AARCH64_ADR_GOT_PAGE) => Some(Use::AArch64Page),
        (Architecture::Aarch64, elf::R_AARCH64_LD64_GOT_LO12_NC) => Some(Use::AArch64Offset),
        (Architecture::Riscv32 | Architecture::Riscv64, elf::R_RISCV_GOT_HI20) => {
            Some(Use::RiscvHigh)
        }
        (
            Architecture::PowerPc,
            elf::R_PPC_GOT16 | elf::R_PPC_GOT16_LO | elf::R_PPC_GOT16_HI | elf::R_PPC_GOT16_HA,
        ) => Some(Use::PowerPcEntry),
        _ => None,
    }
}

/// Whether `relocation` reaches its symbol through the table.
pub(in crate::loader) fn reaches_through(
    architecture: object::Architecture,
    relocation: &object::Relocation,
) -> bool {
    super::elf_type(architecture, relocation, || None)
        .is_some_and(|r_type| usage(architecture, r_type).is_some())
}

/// The address code reaches by adding the table's to the field `relocation` patched at
/// `place`, where it holds a symbol's distance from the table.
pub(in crate::loader) fn reached_from_table(
    file: &ObjFile,
    got: &Got,
    bytes: &[u8],
    place: usize,
    relocation: &object::Relocation,
) -> Option<u64> {
    let r_type = super::elf_type(file.architecture(), relocation, || None)?;
    if !matches!(
        usage(file.architecture(), r_type),
        Some(Use::SymbolFromTable)
    ) {
        return None;
    }
    let field = read_u32(bytes, place)?;
    let field = if file.is_little_endian() {
        field
    } else {
        field.swap_bytes()
    };
    Some(u64::from((got.address as u32).wrapping_add(field)))
}

/// The entry a RISC-V instruction holding the high part of its distance
/// reaches, for the low part that names the instruction.
pub(in crate::loader) fn riscv_entry(got: &Got, relocation: &object::Relocation) -> Option<u64> {
    if !matches!(
        relocation.flags(),
        RelocationFlags::Elf {
            r_type: elf::R_RISCV_GOT_HI20
        }
    ) {
        return None;
    }
    let RelocationTarget::Symbol(index) = relocation.target() else {
        return None;
    };
    got.slots
        .get(&index)
        .map(|entry| entry.wrapping_add_signed(relocation.addend()))
}

fn entry_use(use_: Use) -> bool {
    matches!(
        use_,
        Use::EntryFromPlace
            | Use::EntryFromTable
            | Use::AArch64Page
            | Use::AArch64Offset
            | Use::RiscvHigh
            | Use::PowerPcEntry
    )
}

/// The table for `file`, at `address`: an entry, a pointer wide, for each symbol
/// with a place that a relocation reaches through one, in symbol order.
pub(in crate::loader) fn build(
    file: &ObjFile,
    bases: &Bases,
    externals: &Externals,
    address: u64,
) -> Got {
    let mut used: Vec<SymbolIndex> = Vec::new();
    let mut any = false;
    for section in file.sections() {
        if !bases.sections.contains_key(&section.index()) {
            continue;
        }
        for (_, relocation) in section.relocations() {
            any |= matches!(relocation.target(), RelocationTarget::Symbol(index)
                if file.symbol_by_index(index).is_ok_and(|symbol| names_table(file, &symbol)));
            let Some(r_type) = super::elf_type(file.architecture(), &relocation, || None) else {
                continue;
            };
            let Some(use_) = usage(file.architecture(), r_type) else {
                continue;
            };
            any = true;
            if entry_use(use_)
                && let RelocationTarget::Symbol(index) = relocation.target()
            {
                used.push(index);
            }
        }
    }
    used.sort_unstable_by_key(|index| index.0);
    used.dedup();
    let wide = file.is_64();
    let big = !file.is_little_endian();
    let width = if wide { 8 } else { 4 };
    let mut got = Got {
        start: address,
        address,
        slots: FxHashMap::default(),
        bytes: Vec::new(),
        places: BTreeMap::new(),
        imports: Vec::new(),
        outside: BTreeMap::new(),
    };
    if !any {
        return got;
    }
    if file.architecture() == object::Architecture::PowerPc {
        got.bytes.extend(POWERPC_HEADER);
        got.address = address.wrapping_add(4);
    }
    let header = got.bytes.len();
    for index in used {
        let Ok(symbol) = file.symbol_by_index(index) else {
            continue;
        };
        let Some(entry) = address.checked_add(got.bytes.len() as u64) else {
            break;
        };
        let place = if !placed_at_load(file, &symbol) {
            let place = symbol_address(file, &symbol, bases);
            got.places.insert(entry, place);
            place
        } else if let Some(place) = externals.places.get(&index) {
            if let Ok(name) = symbol.name() {
                got.outside.insert(entry, name.to_owned());
            }
            got.places.insert(entry, *place);
            *place
        } else {
            let Ok(name) = symbol.name() else {
                continue;
            };
            got.imports.push((entry, name.to_owned()));
            0
        };
        got.slots.insert(index, entry);
        let mut entry = if big {
            place.to_be_bytes()
        } else {
            place.to_le_bytes()
        }
        .to_vec();
        if !wide {
            entry = if big {
                entry.split_off(4)
            } else {
                entry[..4].to_vec()
            };
        }
        got.bytes.extend_from_slice(&entry);
    }
    // A table holds at least its first word, which a reference to the table
    // itself may name.
    if got.bytes.len() == header {
        got.bytes.resize(header + width, 0);
    }
    got
}

fn place(file: &ObjFile, bases: &Bases, externals: &Externals, index: SymbolIndex) -> Option<u64> {
    let symbol = file.symbol_by_index(index).ok()?;
    if placed_at_load(file, &symbol) {
        externals.places.get(&index).copied()
    } else {
        Some(symbol_address(file, &symbol, bases))
    }
}

pub(in crate::loader) struct Place {
    pub place: usize,
    pub pc: u64,
}

/// Applies a relocation that reaches through the table. Returns whether it did:
/// one of another kind, or whose symbol has no entry, leaves its place as it is.
pub(in crate::loader) fn patch(
    file: &ObjFile,
    bases: &Bases,
    externals: &Externals,
    got: &Got,
    bytes: &mut [u8],
    at: &Place,
    relocation: &object::Relocation,
) -> bool {
    let Some(r_type) = super::elf_type(file.architecture(), relocation, || None) else {
        return false;
    };
    let Some(use_) = usage(file.architecture(), r_type) else {
        return false;
    };
    let symbol = match relocation.target() {
        RelocationTarget::Symbol(index) => Some(index),
        _ => None,
    };
    let entry = symbol.and_then(|index| got.slots.get(&index).copied());
    let big = !file.is_little_endian();
    let in_field = if super::field_holds_addend(file.architecture(), relocation) {
        read_u32(bytes, at.place)
            .map(|field| if big { field.swap_bytes() } else { field })
            .map_or(0, |field| i64::from(field as i32))
    } else {
        0
    };
    let addend = relocation.addend().wrapping_add(in_field);
    let field = match use_ {
        Use::EntryFromPlace => {
            entry.map(|entry| entry.wrapping_add_signed(addend).wrapping_sub(at.pc))
        }
        Use::EntryFromTable => {
            entry.map(|entry| entry.wrapping_add_signed(addend).wrapping_sub(got.address))
        }
        Use::TableFromPlace => Some(got.address.wrapping_add_signed(addend).wrapping_sub(at.pc)),
        Use::SymbolFromTable => symbol
            .and_then(|index| place(file, bases, externals, index))
            .map(|value| value.wrapping_add_signed(addend).wrapping_sub(got.address)),
        Use::AArch64Page => {
            if let Some(entry) = entry {
                super::patch_aarch64(
                    bytes,
                    at.place,
                    at.pc,
                    entry.wrapping_add_signed(addend),
                    elf::R_AARCH64_ADR_PREL_PG_HI21,
                );
            }
            return entry.is_some();
        }
        Use::AArch64Offset => {
            if let Some(entry) = entry {
                super::patch_aarch64(
                    bytes,
                    at.place,
                    at.pc,
                    entry.wrapping_add_signed(addend),
                    elf::R_AARCH64_LDST64_ABS_LO12_NC,
                );
            }
            return entry.is_some();
        }
        Use::PowerPcEntry => {
            let half = match r_type {
                elf::R_PPC_GOT16_LO => elf::R_PPC_ADDR16_LO,
                elf::R_PPC_GOT16_HI => elf::R_PPC_ADDR16_HI,
                elf::R_PPC_GOT16_HA => elf::R_PPC_ADDR16_HA,
                _ => elf::R_PPC_ADDR16,
            };
            let patched = entry.and_then(|entry| {
                let distance = entry.wrapping_add_signed(addend).wrapping_sub(got.address);
                super::patch_powerpc(bytes, at.place, at.pc, distance, half)
            });
            return patched.is_some();
        }
        // The low part names the instruction this is at, whose entry
        // `high_parts` gives it.
        Use::RiscvHigh => {
            if let Some(entry) = entry
                && let Some(instruction) = read_u32(bytes, at.place)
            {
                let relative = entry.wrapping_add_signed(addend).wrapping_sub(at.pc);
                write_u32(bytes, at.place, super::riscv_upper(instruction, relative));
            }
            return entry.is_some();
        }
    };
    if let Some(field) = field {
        let field = field as u32;
        write_u32(
            bytes,
            at.place,
            if big { field.swap_bytes() } else { field },
        );
    }
    field.is_some()
}
