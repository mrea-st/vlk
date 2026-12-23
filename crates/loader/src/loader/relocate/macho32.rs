//! The relocations of the objects of Mach-O's 32-bit machines. Some take two entries, and a
//! scattered one names an address where the others name a symbol or a section.

use std::borrow::Cow;

use object::macho::{self, RelocationType};
use object::read::{File as ObjFile, Object, ObjectSection, ObjectSymbol};
use object::{Architecture, SectionIndex, SymbolIndex};
use rustc_hash::FxHashMap;

use super::{
    Applied, Externals, half_of, placed_at_load, read_u32, symbol_address, thumb, with_half,
    write_u32, x86_branch_address,
};

struct Entry {
    offset: u64,
    r_type: RelocationType,
    length: u8,
    pc_relative: bool,
    /// None where the field holds what it refers to as the object places it, which the
    /// layout keeps.
    symbol: Option<SymbolIndex>,
    /// The address in the second entry.
    pair: u32,
}

/// The relocations of `section`, or none for another machine or format.
fn entries(file: &ObjFile, section: SectionIndex) -> Option<Vec<Entry>> {
    let ObjFile::MachO32(macho) = file else {
        return None;
    };
    if !matches!(file.architecture(), Architecture::Arm | Architecture::I386) {
        return None;
    }
    let endian = macho.endian();
    let machine = macho.macho_header().cputype.get(endian);
    let section = macho.section_by_index(section).ok()?;
    let mut entries: Vec<Entry> = Vec::new();
    for raw in section.macho_relocations().unwrap_or_default() {
        let entry = if raw.r_scattered(endian, machine) {
            let info = raw.scattered_info(endian);
            Entry {
                offset: info.r_address.into(),
                r_type: info.r_type,
                length: info.r_length,
                pc_relative: info.r_pcrel,
                symbol: None,
                pair: 0,
            }
        } else {
            let info = raw.info(endian);
            Entry {
                offset: info.r_address.into(),
                r_type: info.r_type,
                length: info.r_length,
                pc_relative: info.r_pcrel,
                symbol: info
                    .r_extern
                    .then_some(SymbolIndex(info.r_symbolnum as usize)),
                pair: 0,
            }
        };
        // Both machines give the second entry this type.
        if entry.r_type == macho::ARM_RELOC_PAIR {
            if let Some(first) = entries.last_mut() {
                first.pair = entry.offset as u32;
            }
        } else {
            entries.push(entry);
        }
    }
    Some(entries)
}

/// Applies the relocations of `section`, which is at `base` and whose bytes are at
/// `file_offset`, and says whether it is of such an object. The branches to symbols are left
/// out: their instructions cannot hold every target.
pub(super) fn apply(
    file: &ObjFile,
    section: &object::Section<'_, '_>,
    (base, file_offset): (u64, u64),
    bases: &FxHashMap<SectionIndex, u64>,
    externals: &Externals,
    bytes: &mut Cow<'_, [u8]>,
    applied: &mut Applied,
) -> bool {
    let Some(entries) = entries(file, section.index()) else {
        return false;
    };
    let code = section.kind() == object::SectionKind::Text;
    for entry in entries {
        let branch = if file.architecture() == Architecture::Arm {
            entry.symbol.is_some()
                && matches!(
                    entry.r_type,
                    macho::ARM_RELOC_BR24 | macho::ARM_THUMB_RELOC_BR22
                )
        } else {
            entry.pc_relative && x86_branch_address(section, base, entry.offset, bytes).is_some()
        };
        if branch {
            continue;
        }
        let pc = base.wrapping_add(entry.offset);
        let place = usize::try_from(file_offset.saturating_add(entry.offset)).ok();
        let symbol = entry.symbol.map(|index| file.symbol_by_index(index));
        let added = match &symbol {
            None => Some(0),
            Some(Ok(symbol)) if !placed_at_load(file, symbol) => {
                Some(symbol_address(file, symbol, bases) | u64::from(thumb(file, symbol)))
            }
            Some(_) => entry
                .symbol
                .and_then(|index| externals.places.get(&index).copied()),
        };
        let written = place
            .zip(added)
            .and_then(|(place, added)| patch(file.architecture(), bytes, place, &entry, added));
        match written {
            Some(Written::Address(field)) if entry.pc_relative => {
                if code {
                    let address = pc.wrapping_add(4).wrapping_add(field.into());
                    applied.addresses.insert(pc, address & 0xffff_ffff);
                }
            }
            Some(Written::Address(address)) => {
                if code {
                    applied.addresses.insert(pc, address.into());
                }
            }
            Some(Written::Distance) => {}
            None => {
                let name = symbol
                    .as_ref()
                    .and_then(|symbol| symbol.as_ref().ok()?.name().ok());
                let description = super::description(entry.r_type.0.into(), name);
                applied.unresolved.insert(pc, description);
            }
        }
    }
    true
}

enum Written {
    Address(u32),
    /// From one place in the object to another.
    Distance,
}

/// Adds `added` to what the field at `place` refers to; none for a type without a model.
fn patch(
    architecture: Architecture,
    bytes: &mut Cow<'_, [u8]>,
    place: usize,
    entry: &Entry,
    added: u64,
) -> Option<Written> {
    let arm = architecture == Architecture::Arm;
    let own = entry.symbol.is_none();
    match entry.r_type {
        // Of the same number on both machines.
        macho::ARM_RELOC_VANILLA if entry.length == 2 => {
            let field = read_u32(bytes, place)?.wrapping_add(added as u32);
            if !own {
                write_u32(bytes.to_mut(), place, field);
            }
            Some(Written::Address(field))
        }
        macho::ARM_RELOC_SECTDIFF if own => Some(Written::Distance),
        macho::ARM_RELOC_LOCAL_SECTDIFF | macho::ARM_RELOC_HALF_SECTDIFF if arm && own => {
            Some(Written::Distance)
        }
        macho::GENERIC_RELOC_LOCAL_SECTDIFF if !arm && own => Some(Written::Distance),
        // The instruction already goes where it says; the last type asks for nothing.
        macho::ARM_RELOC_BR24 | macho::ARM_THUMB_RELOC_BR22 | macho::ARM_THUMB_32BIT_BRANCH
            if arm && own =>
        {
            Some(Written::Distance)
        }
        macho::ARM_RELOC_HALF if arm => {
            let word = read_u32(bytes, place)?;
            let (high, thumb) = (entry.length & 1 != 0, entry.length & 2 != 0);
            let (half, other) = (half_of(word, thumb), entry.pair & 0xffff);
            let addend = if high {
                half << 16 | other
            } else {
                other << 16 | half
            };
            let address = addend.wrapping_add(added as u32);
            if !own {
                let half = if high {
                    address >> 16
                } else {
                    address & 0xffff
                };
                write_u32(bytes.to_mut(), place, with_half(word, thumb, half));
            }
            Some(Written::Address(address))
        }
        _ => None,
    }
}
