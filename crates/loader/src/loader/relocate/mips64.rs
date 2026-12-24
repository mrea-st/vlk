use std::borrow::Cow;

use object::elf::{
    R_MIPS_26, R_MIPS_64, R_MIPS_CALL16, R_MIPS_GOT_DISP, R_MIPS_GOT_OFST, R_MIPS_GOT_PAGE,
    R_MIPS_GPREL16, R_MIPS_GPREL32, R_MIPS_HI16, R_MIPS_HIGHER, R_MIPS_HIGHEST, R_MIPS_LO16,
    R_MIPS_NONE, R_MIPS_SUB, RelocationType,
};
use object::read::File as ObjFile;
use object::{Object, ObjectSection, RelocationFlags, RelocationTarget};

use super::{
    Bases, MipsTable, end_of_sections, read_u32, symbol_address, thread, write_u32, write_u64,
};

/// A 32-bit distance from the place, a GNU extension.
const R_MIPS_PC32: RelocationType = RelocationType(248);

/// A 64-bit MIPS object names up to three operations in one relocation,
/// each applied to the result of the one before; the addend is in the
/// relocation.
pub(super) fn apply(
    file: &ObjFile,
    bases: &Bases,
    externals: &super::Externals,
    addresses: &mut std::collections::BTreeMap<u64, u64>,
    unresolved: &mut std::collections::BTreeMap<u64, String>,
    bytes: &mut Cow<'_, [u8]>,
) -> Option<MipsTable> {
    let address = end_of_sections(file, bases, 16)?;
    // gp at the table's start reaches the table after it and the small
    // data before it, which a linker would place after the table instead.
    let global_pointer = address;
    let mut entries = super::Entries::new(address, 8);
    let mut outside_calls = Vec::new();
    let big = !file.is_little_endian();
    let read = |bytes: &[u8], place: usize| {
        read_u32(bytes, place).map(|word| if big { word.swap_bytes() } else { word })
    };
    let write = |bytes: &mut [u8], place: usize, word: u32| {
        write_u32(bytes, place, if big { word.swap_bytes() } else { word });
    };
    let write_field = |bytes: &mut Cow<'_, [u8]>, place: usize, field: u64| {
        if let Some(word) = read(bytes, place) {
            write(
                bytes.to_mut(),
                place,
                word & 0xffff_0000 | field as u32 & 0xffff,
            );
        }
    };
    for section in file.sections() {
        let Some(base) = bases.sections.get(&section.index()).copied() else {
            continue;
        };
        let Some((file_offset, _)) = section.file_range() else {
            continue;
        };
        let mut put = |field: u64, address: u64| {
            if section.kind() == object::SectionKind::Text {
                addresses.insert(field, address);
            }
        };
        for (offset, relocation) in section.relocations() {
            let RelocationFlags::Elf { r_type } = relocation.flags() else {
                continue;
            };
            let RelocationTarget::Symbol(index) = relocation.target() else {
                continue;
            };
            let Ok(symbol) = file.symbol_by_index(index) else {
                continue;
            };
            let Some(place) = usize::try_from(file_offset.saturating_add(offset)).ok() else {
                continue;
            };
            let pc = base.wrapping_add(offset);
            let defined = (!super::placed_at_load(file, &symbol))
                .then(|| symbol_address(file, &symbol, bases));
            // What the instruction holds the address of itself, rather than
            // through the table, may be another module's.
            let placed = defined.or_else(|| externals.places.get(&index).copied());
            let value = placed.unwrap_or(0).wrapping_add_signed(relocation.addend());
            let table_entry = |entries: &mut super::Entries| {
                if defined.is_some() {
                    entries.value(value)
                } else {
                    entries.symbol(&symbol, None)
                }
            };
            let types = [0, 8, 16].map(|shift| RelocationType(r_type.0 >> shift & 0xff));
            match types {
                // The distance from the function to gp, negated, in two
                // halves: the function's address is in t9 when it starts.
                [
                    R_MIPS_GPREL16,
                    R_MIPS_SUB,
                    high @ (R_MIPS_HI16 | R_MIPS_LO16),
                ] => {
                    let distance = global_pointer.wrapping_sub(value);
                    let field = if high == R_MIPS_HI16 {
                        distance.wrapping_add(0x8000) >> 16
                    } else {
                        distance
                    };
                    write_field(bytes, place, field);
                }
                [R_MIPS_GOT_DISP | R_MIPS_CALL16, R_MIPS_NONE, R_MIPS_NONE] => {
                    let entry = table_entry(&mut entries);
                    write_field(bytes, place, entry.wrapping_sub(global_pointer));
                }
                [R_MIPS_GOT_PAGE, R_MIPS_NONE, R_MIPS_NONE] if defined.is_some() => {
                    let page = value.wrapping_add(0x8000) & !0xffff;
                    let entry = entries.value(page);
                    write_field(bytes, place, entry.wrapping_sub(global_pointer));
                }
                [R_MIPS_GOT_OFST | R_MIPS_LO16, R_MIPS_NONE, R_MIPS_NONE] if placed.is_some() => {
                    write_field(bytes, place, value);
                    put(pc, value);
                }
                [R_MIPS_HI16, R_MIPS_NONE, R_MIPS_NONE] if placed.is_some() => {
                    write_field(bytes, place, value.wrapping_add(0x8000) >> 16);
                    put(pc, value);
                }
                [R_MIPS_HIGHER, R_MIPS_NONE, R_MIPS_NONE] if placed.is_some() => {
                    write_field(bytes, place, value.wrapping_add(0x8000_8000) >> 32);
                    put(pc, value);
                }
                [R_MIPS_HIGHEST, R_MIPS_NONE, R_MIPS_NONE] if placed.is_some() => {
                    write_field(bytes, place, value.wrapping_add(0x8000_8000_8000) >> 48);
                    put(pc, value);
                }
                [R_MIPS_GPREL16, R_MIPS_NONE, R_MIPS_NONE] if placed.is_some() => {
                    write_field(bytes, place, value.wrapping_sub(global_pointer));
                }
                [r_type, R_MIPS_NONE, R_MIPS_NONE]
                    if let Some(thread) = thread::mips(r_type, index) =>
                {
                    let field = match thread {
                        thread::Mips::Entry(entry) => entries
                            .thread(file, bases, entry)
                            .wrapping_sub(global_pointer),
                        thread::Mips::Distance { taken, low } => {
                            let Some(distance) = thread::distance(file, bases, index, taken) else {
                                continue;
                            };
                            let distance = distance.wrapping_add_signed(relocation.addend());
                            if low {
                                distance
                            } else {
                                distance.wrapping_add(0x8000) >> 16
                            }
                        }
                    };
                    write_field(bytes, place, field);
                }
                [R_MIPS_GPREL32, R_MIPS_64, R_MIPS_NONE] if placed.is_some() => {
                    let field = value.wrapping_sub(global_pointer);
                    write_u64(
                        bytes.to_mut(),
                        place,
                        if big { field.swap_bytes() } else { field },
                    );
                }
                [R_MIPS_PC32, R_MIPS_NONE, R_MIPS_NONE] if placed.is_some() => {
                    let field = value.wrapping_sub(pc) as u32;
                    write_u32(
                        bytes.to_mut(),
                        place,
                        if big { field.swap_bytes() } else { field },
                    );
                }
                [super::R_MIPS_PCHI16, R_MIPS_NONE, R_MIPS_NONE] if placed.is_some() => {
                    write_field(
                        bytes,
                        place,
                        value.wrapping_sub(pc).wrapping_add(0x8000) >> 16,
                    );
                }
                [super::R_MIPS_PCLO16, R_MIPS_NONE, R_MIPS_NONE] if placed.is_some() => {
                    write_field(bytes, place, value.wrapping_sub(pc));
                }
                [r_type, R_MIPS_NONE, R_MIPS_NONE]
                    if let Some(form) = super::pc_relative(r_type) =>
                {
                    let branch = super::mips_branch(r_type);
                    let target = if branch { defined } else { placed };
                    if target.is_some() {
                        if let Some(word) = read(bytes, place) {
                            let field = super::with_pc_offset(word, form, pc, value);
                            write(bytes.to_mut(), place, field);
                        }
                    } else if branch && relocation.addend() == super::MIPS_BRANCH_ADDEND {
                        outside_calls.push((pc, table_entry(&mut entries)));
                    } else {
                        continue;
                    }
                }
                [R_MIPS_26, R_MIPS_NONE, R_MIPS_NONE] => {
                    if defined.is_some() {
                        if let Some(word) = read(bytes, place) {
                            let field = (value >> 2) as u32 & 0x03ff_ffff;
                            write(bytes.to_mut(), place, word & 0xfc00_0000 | field);
                        }
                    } else {
                        // The instruction cannot hold a symbol another
                        // module defines: an entry stands for it.
                        outside_calls.push((pc, table_entry(&mut entries)));
                    }
                }
                _ => continue,
            }
            unresolved.remove(&pc);
        }
    }
    Some(entries.finish(big, global_pointer, outside_calls))
}
