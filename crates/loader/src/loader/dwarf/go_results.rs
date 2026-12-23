//! The registers Go's register ABI assigns a function's results, from the results its
//! debug information lists.

use gimli::{AttributeValue, EndianSlice, RunTimeEndian, UnitOffset};
use rustc_hash::FxHashMap;

use super::Types;
use crate::loader::Image;
use vlk_base::target::Isa;
use vlk_types::types::Precision;

type Reader<'a> = EndianSlice<'a, RunTimeEndian>;

/// The registers the results of the Go function at `addr` fill, where its debug information describes the function, which lists
/// every parameter and result, and the type of each result is known. A
/// result that does not fit the registers left goes on the stack whole, and
/// the later ones may still take registers.
pub fn result_registers(image: &Image, addr: u64) -> Option<&Filled> {
    if !image.go_code(addr) {
        return None;
    }
    image
        .go_facts
        .results
        .get_or_init(|| read(image))
        .get(&addr)
}

fn read(image: &Image) -> FxHashMap<u64, Filled> {
    let mut found = FxHashMap::default();
    let limits = match image.isa {
        Isa::X86_64 => (9, 15),
        Isa::AArch64 => (16, 16),
        _ => return found,
    };
    let dwarf = super::load(image);
    let units: Vec<_> = super::units(&dwarf).map(Types::of_unit).collect();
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

/// The registers the results the subprogram at `listing` lists fill, no more than the
/// integer and the float ones of `limits`.
fn results(
    units: &[Types<'_>],
    index: usize,
    listing: UnitOffset,
    limits: (usize, usize),
) -> Option<Filled> {
    let unit = &units[index];
    let mut used = Filled::default();
    for entry in &unit.children(listing).ok()? {
        if entry.tag() != gimli::DW_TAG_formal_parameter
            || entry.attr_value(gimli::DW_AT_variable_parameter) != Some(AttributeValue::Flag(true))
        {
            continue;
        }
        let (at, ty) = referenced(units, index, entry.attr_value(gimli::DW_AT_type)?)?;
        let Some(words) = words(units, at, ty, 0)? else {
            continue;
        };
        if used.integers + words.integers <= limits.0
            && used.floats.len() + words.floats.len() <= limits.1
        {
            used.add(words);
        }
    }
    Some(used)
}

/// The unit and the entry a reference names: one within the unit at
/// `index`, or one anywhere in the debug information, as Go's references to
/// the types of its runtime unit are.
fn referenced(
    units: &[Types<'_>],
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

/// The registers values fill: so many integer ones, and a float one for each precision.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Filled {
    pub integers: usize,
    pub floats: Vec<Precision>,
}

impl Filled {
    const INTEGER: Self = Self {
        integers: 1,
        floats: Vec::new(),
    };

    fn add(&mut self, other: Self) {
        self.integers += other.integers;
        self.floats.extend(other.floats);
    }
}

/// The registers a value of the type at `offset` fills: nothing inside
/// where its type is not known, and nothing within where it goes on the
/// stack, as an array of more than one element does.
fn words(
    units: &[Types<'_>],
    index: usize,
    offset: UnitOffset,
    depth: u8,
) -> Option<Option<Filled>> {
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
        gimli::DW_TAG_pointer_type => Some(Some(Filled::INTEGER)),
        gimli::DW_TAG_base_type => {
            let size = entry.attr_value(gimli::DW_AT_byte_size)?.udata_value()?;
            let Some(AttributeValue::Encoding(encoding)) = entry.attr_value(gimli::DW_AT_encoding)
            else {
                return None;
            };
            let floats = |count: usize| {
                let precision = match size / count as u64 {
                    4 => Precision::Single,
                    8 => Precision::Double,
                    _ => return None,
                };
                Some(Filled {
                    integers: 0,
                    floats: vec![precision; count],
                })
            };
            Some(Some(match encoding {
                _ if size == 0 => Filled::default(),
                gimli::DW_ATE_float => floats(1)?,
                gimli::DW_ATE_complex_float => floats(2)?,
                gimli::DW_ATE_boolean
                | gimli::DW_ATE_signed
                | gimli::DW_ATE_unsigned
                | gimli::DW_ATE_signed_char
                | gimli::DW_ATE_unsigned_char
                | gimli::DW_ATE_address => Filled::INTEGER,
                _ => return None,
            }))
        }
        gimli::DW_TAG_structure_type => {
            let mut total = Filled::default();
            for member in &unit.children(offset).ok()? {
                if member.tag() != gimli::DW_TAG_member {
                    continue;
                }
                let (at, ty) = referenced(units, index, member.attr_value(gimli::DW_AT_type)?)?;
                let Some(words) = words(units, at, ty, depth + 1)? else {
                    return Some(None);
                };
                total.add(words);
            }
            Some(Some(total))
        }
        gimli::DW_TAG_array_type => {
            let ranges = unit.children(offset).ok()?;
            let range = ranges.first()?;
            let count = match (
                range.attr_value(gimli::DW_AT_count),
                range.attr_value(gimli::DW_AT_upper_bound),
            ) {
                (Some(count), _) => count.udata_value()?,
                (_, Some(upper)) => upper.udata_value()?.checked_add(1)?,
                _ => return None,
            };
            match count {
                0 => Some(Some(Filled::default())),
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
