//! The integer registers Go's register ABI assigns a function's results, from
//! the results its debug information lists.

use gimli::{AttributeValue, Dwarf, EndianSlice, RunTimeEndian, Unit, UnitOffset};
use rustc_hash::FxHashMap;

use crate::loader::Image;
use vlk_base::target::Isa;

type Reader<'a> = EndianSlice<'a, RunTimeEndian>;

/// How many integer registers the results of the Go function at `addr`
/// fill, where its debug information describes the function, which lists
/// every parameter and result, and the type of each result is known. A
/// result that does not fit the registers left goes on the stack whole, and
/// the later ones may still take registers.
pub fn result_registers(image: &Image, addr: u64) -> Option<usize> {
    if !image.go_code(addr) {
        return None;
    }
    image
        .go_results
        .get_or_init(|| read(image))
        .get(&addr)
        .copied()
}

fn read(image: &Image) -> FxHashMap<u64, usize> {
    let mut found = FxHashMap::default();
    let limits = match image.isa {
        Isa::X86_64 => Words {
            integers: 9,
            floats: 15,
        },
        Isa::AArch64 => Words {
            integers: 16,
            floats: 16,
        },
        _ => return found,
    };
    let Ok(dwarf) = Dwarf::load(|id| -> Result<Reader<'_>, ()> {
        Ok(EndianSlice::new(
            super::section(image, id),
            super::order(image),
        ))
    }) else {
        return found;
    };
    let mut units = Vec::new();
    let mut headers = dwarf.units();
    while let Ok(Some(header)) = headers.next() {
        if let Ok(unit) = dwarf.unit(header) {
            units.push(unit);
        }
    }
    for (index, unit) in units.iter().enumerate() {
        let mut entries = unit.entries();
        let Ok(Some(root)) = entries.next_dfs() else {
            continue;
        };
        if root.attr_value(gimli::DW_AT_language)
            != Some(AttributeValue::Language(gimli::DW_LANG_Go))
        {
            continue;
        }
        let mut subprograms = Vec::new();
        while let Ok(Some(entry)) = entries.next_dfs() {
            if entry.tag() == gimli::DW_TAG_subprogram
                && let Some(AttributeValue::Addr(low)) = entry.attr_value(gimli::DW_AT_low_pc)
            {
                let listing = match entry.attr_value(gimli::DW_AT_abstract_origin) {
                    Some(AttributeValue::UnitRef(origin)) => origin,
                    _ => entry.offset(),
                };
                subprograms.push((low, listing));
            }
        }
        for (low, listing) in subprograms {
            if let Some(results) = results(&units, index, listing, limits) {
                found.insert(low, results);
            }
        }
    }
    found
}

/// The integer registers the results the subprogram at `listing` lists fill.
fn results(
    units: &[Unit<Reader<'_>>],
    index: usize,
    listing: UnitOffset,
    limits: Words,
) -> Option<usize> {
    let unit = &units[index];
    let mut tree = unit.entries_tree(Some(listing)).ok()?;
    let root = tree.root().ok()?;
    let mut children = root.children();
    let mut left = limits;
    let mut used = 0;
    while let Ok(Some(child)) = children.next() {
        let entry = child.entry();
        if entry.tag() != gimli::DW_TAG_formal_parameter
            || entry.attr_value(gimli::DW_AT_variable_parameter) != Some(AttributeValue::Flag(true))
        {
            continue;
        }
        let (at, ty) = referenced(units, index, entry.attr_value(gimli::DW_AT_type)?)?;
        let Some(words) = words(units, at, ty, 0)? else {
            continue;
        };
        if words.integers <= left.integers && words.floats <= left.floats {
            left.integers -= words.integers;
            left.floats -= words.floats;
            used += words.integers;
        }
    }
    Some(used)
}

/// The unit and the entry a reference names: one within the unit at
/// `index`, or one anywhere in the debug information, as Go's references to
/// the types of its runtime unit are.
fn referenced(
    units: &[Unit<Reader<'_>>],
    index: usize,
    value: AttributeValue<Reader<'_>>,
) -> Option<(usize, UnitOffset)> {
    match value {
        AttributeValue::UnitRef(offset) => Some((index, offset)),
        AttributeValue::DebugInfoRef(offset) => units.iter().enumerate().find_map(|(at, unit)| {
            offset
                .to_unit_offset(&unit.header)
                .map(|within| (at, within))
        }),
        _ => None,
    }
}

/// The registers a value fills.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
struct Words {
    integers: usize,
    floats: usize,
}

/// The registers a value of the type at `offset` fills: nothing inside
/// where its type is not known, and nothing within where it goes on the
/// stack, as an array of more than one element does.
fn words(
    units: &[Unit<Reader<'_>>],
    index: usize,
    offset: UnitOffset,
    depth: u8,
) -> Option<Option<Words>> {
    if depth > 16 {
        return None;
    }
    let unit = &units[index];
    let entry = unit.entry(offset).ok()?;
    let inner = || {
        entry
            .attr_value(gimli::DW_AT_type)
            .and_then(|value| referenced(units, index, value))
    };
    match entry.tag() {
        gimli::DW_TAG_typedef | gimli::DW_TAG_const_type | gimli::DW_TAG_volatile_type => {
            let (at, inner) = inner()?;
            words(units, at, inner, depth + 1)
        }
        gimli::DW_TAG_pointer_type => Some(Some(Words {
            integers: 1,
            floats: 0,
        })),
        gimli::DW_TAG_base_type => {
            let size = entry.attr_value(gimli::DW_AT_byte_size)?.udata_value()?;
            let Some(AttributeValue::Encoding(encoding)) = entry.attr_value(gimli::DW_AT_encoding)
            else {
                return None;
            };
            Some(Some(match encoding {
                _ if size == 0 => Words::default(),
                gimli::DW_ATE_float => Words {
                    integers: 0,
                    floats: 1,
                },
                gimli::DW_ATE_complex_float => Words {
                    integers: 0,
                    floats: 2,
                },
                gimli::DW_ATE_boolean
                | gimli::DW_ATE_signed
                | gimli::DW_ATE_unsigned
                | gimli::DW_ATE_signed_char
                | gimli::DW_ATE_unsigned_char
                | gimli::DW_ATE_address => Words {
                    integers: 1,
                    floats: 0,
                },
                _ => return None,
            }))
        }
        gimli::DW_TAG_structure_type => {
            let mut tree = unit.entries_tree(Some(offset)).ok()?;
            let root = tree.root().ok()?;
            let mut members = root.children();
            let mut total = Words::default();
            while let Ok(Some(member)) = members.next() {
                let member = member.entry();
                if member.tag() != gimli::DW_TAG_member {
                    continue;
                }
                let (at, ty) = referenced(units, index, member.attr_value(gimli::DW_AT_type)?)?;
                let Some(words) = words(units, at, ty, depth + 1)? else {
                    return Some(None);
                };
                total.integers += words.integers;
                total.floats += words.floats;
            }
            Some(Some(total))
        }
        gimli::DW_TAG_array_type => {
            let mut tree = unit.entries_tree(Some(offset)).ok()?;
            let root = tree.root().ok()?;
            let mut ranges = root.children();
            let Ok(Some(range)) = ranges.next() else {
                return None;
            };
            let range = range.entry();
            let count = match (
                range.attr_value(gimli::DW_AT_count),
                range.attr_value(gimli::DW_AT_upper_bound),
            ) {
                (Some(count), _) => count.udata_value()?,
                (_, Some(upper)) => upper.udata_value()?.checked_add(1)?,
                _ => return None,
            };
            match count {
                0 => Some(Some(Words::default())),
                1 => {
                    let (at, inner) = inner()?;
                    words(units, at, inner, depth + 1)
                }
                _ => Some(None),
            }
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests;
