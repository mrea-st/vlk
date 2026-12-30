use super::{
    Types, aggregate_keyword, attribute, byte_count, is_alias, layout, member_offset, name_of,
    plausible_type, source_id, type_name, type_of, type_size, typedef_tags,
};
use crate::loader::aggregates::{
    Aggregate, Members, Padding, Part, StructureFields, Walk, arranged, definition,
};
use crate::loader::qualifiers::assignable;
use gimli::{Dwarf, EndianSlice, RunTimeEndian};
use vlk_types::types::abi::TypeLayout;
use vlk_types::types::calls::CallMember;
use vlk_types::types::{Abi, Convention, Definition};

#[cfg(test)]
mod tests;

/// The C definition of each named structure and union in the unit whose
/// members all have a known type and size; a member that is a bit-field,
/// or of an unnamed type, is left a gap of its bytes.
pub(super) fn definitions(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
    abi: Option<Abi>,
) -> Vec<Definition> {
    definitions_with_sources(dwarf, unit, abi)
        .into_iter()
        .map(|(_, definition, _)| definition)
        .collect()
}

pub(super) fn definitions_with_sources(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
    abi: Option<Abi>,
) -> Vec<(gimli::UnitOffset<usize>, Definition, Vec<CallMember>)> {
    let padding =
        if abi.is_some_and(|abi| matches!(abi.convention, Convention::Lp64 | Convention::Ilp32)) {
            Padding::Implied
        } else {
            Padding::Declared
        };
    // On x86-64 a function may name the convention that is not the platform's.
    let conventions = abi.map_or_else(Vec::new, |abi| match abi.convention {
        Convention::SysV | Convention::Win64 => vec![Convention::SysV, Convention::Win64],
        own => vec![own],
    });
    let mut found = Vec::new();
    for (offset, name, union, size) in named_aggregates(dwarf, unit) {
        let keyword = if union { "union" } else { "struct" };
        let original = layout::read(unit, offset, 16);
        let generated = layout::generated(dwarf, unit, offset, padding, 16);
        let alignment = generated.as_ref().ok().and_then(|layout| layout.alignment);
        let aggregate = Aggregate {
            union,
            size,
            alignment,
            padding,
        };
        let Some(parts) = parts(dwarf, unit, offset, aggregate, 16) else {
            continue;
        };
        let passed_alike = |convention: &Convention| {
            let (Some(abi), Ok(original), Ok(generated)) = (abi, &original, &generated) else {
                return false;
            };
            let abi = Abi {
                convention: *convention,
                ..abi
            };
            vlk_types::types::abi::compatible(abi, original, generated).is_ok()
        };
        let compatible_with = conventions.iter().copied().filter(passed_alike).collect();
        let name = format!("{keyword} {name}");
        if let Some((definition, members)) = definition(name, parts, aggregate, compatible_with) {
            found.push((offset, definition, members));
        }
    }
    found
}

/// The layout of the structure or union `name`, with its keyword, where every one the unit
/// defines under that name has the same.
pub(super) fn layout_of(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
    name: &str,
) -> Option<TypeLayout> {
    let mut layouts = named_aggregates(dwarf, unit)
        .into_iter()
        .filter(|(_, tag, union, _)| {
            let keyword = if *union { "union " } else { "struct " };
            name.strip_prefix(keyword) == Some(tag)
        })
        .map(|(offset, ..)| layout::read(unit, offset, 16).ok());
    let first = layouts.next()??;
    layouts
        .all(|other| other.as_ref() == Some(&first))
        .then_some(first)
}

/// The structures and unions the unit defines with a name and a size: the
/// offset of each, its name, whether it is a union, and its size.
fn named_aggregates(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
) -> Vec<(gimli::UnitOffset<usize>, String, bool, u64)> {
    let tags = typedef_tags(dwarf, unit);
    let mut entries = unit.entries();
    let mut aggregates = Vec::new();
    while let Ok(Some(entry)) = entries.next_dfs() {
        let Some(keyword) = aggregate_keyword(entry.tag()) else {
            continue;
        };
        // A declaration alone has no members to give.
        if attribute(entry, gimli::DW_AT_declaration).is_some() {
            continue;
        }
        let Some(name) = name_of(dwarf, unit, entry).or_else(|| tags.get(&entry.offset()).cloned())
        else {
            continue;
        };
        let Some(size) = attribute(entry, gimli::DW_AT_byte_size).and_then(byte_count) else {
            continue;
        };
        aggregates.push((entry.offset(), name, keyword == "union", size));
    }
    aggregates
}

/// The parts of the definition of the structure or union at `offset`, in order.
/// `None` when a member's type or size is unknown.
pub(super) fn parts(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
    offset: gimli::UnitOffset,
    aggregate: Aggregate,
    depth: usize,
) -> Option<Vec<Part>> {
    let mut members = Vec::new();
    for child in &unit.children(offset).ok()? {
        if child.tag() != gimli::DW_TAG_member {
            continue;
        }
        let at = if aggregate.union {
            0
        } else {
            member_offset(child)?
        };
        let ty = type_of(child)?;
        let width = type_size(unit, ty, 8)?;
        let named = name_of(dwarf, unit, child)
            .filter(|_| attribute(child, gimli::DW_AT_bit_size).is_none())
            .zip(
                type_name(dwarf, unit, ty, 8)
                    .map(assignable)
                    .filter(plausible_type),
            );
        members.push(match named {
            Some((name, spelling)) => Part::Field {
                declaration: layout::declaration(dwarf, unit, ty, &name, 16)?,
                name,
                spelling,
                ty: source_id(unit, ty)?,
                at,
                width,
                layout: layout::generated(dwarf, unit, ty, aggregate.padding, depth),
            },
            None => Part::Gap { at, width },
        });
    }
    Some(arranged(members, aggregate))
}

/// The fields the definitions of the unit's structures and unions declare.
pub(super) fn structure_members(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
    definitions: &[Definition],
) -> Members {
    let (fields, aliases) = direct_fields(dwarf, unit, definitions);
    Walk {
        fields: &fields,
        resolve: &|mut ty| {
            for _ in 0..8 {
                match aliases.get(&ty) {
                    Some(next) => ty = *next,
                    None => break,
                }
            }
            ty
        },
        describe: &|ty| {
            let spelling = type_name(dwarf, unit, ty, 8).filter(plausible_type)?;
            Some((assignable(spelling), type_size(unit, ty, 8)?))
        },
        count: &|| unit.count().ok(),
    }
    .members()
}

/// The direct fields of each structure and union of the unit, where
/// `definitions` declare them, and the type that each typedef or
/// qualified type stands for.
fn direct_fields(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
    definitions: &[Definition],
) -> (
    StructureFields<gimli::UnitOffset>,
    rustc_hash::FxHashMap<gimli::UnitOffset, gimli::UnitOffset>,
) {
    use rustc_hash::FxHashMap;
    let mut fields: StructureFields<gimli::UnitOffset> = FxHashMap::default();
    let mut aliases: FxHashMap<gimli::UnitOffset, gimli::UnitOffset> = FxHashMap::default();
    let mut by_name: FxHashMap<&str, &Definition> = FxHashMap::default();
    for definition in definitions {
        by_name.entry(&definition.name).or_insert(definition);
    }
    let mut declared = FxHashMap::default();
    let tags = typedef_tags(dwarf, unit);
    let mut entries = unit.entries();
    let mut ancestors = Vec::new();
    while let Ok(Some(entry)) = entries.next_dfs() {
        while ancestors
            .last()
            .is_some_and(|(depth, _)| *depth >= entry.depth())
        {
            ancestors.pop();
        }
        match entry.tag() {
            tag if let Some(keyword) = aggregate_keyword(tag) => {
                let name =
                    name_of(dwarf, unit, entry).or_else(|| tags.get(&entry.offset()).cloned());
                if let Some(definition) = name
                    .as_ref()
                    .and_then(|name| by_name.get(format!("{keyword} {name}").as_str()))
                {
                    declared.insert(entry.offset(), &definition.fields);
                }
                fields.insert(entry.offset(), (name, Vec::new()));
                ancestors.push((entry.depth(), entry.offset()));
            }
            tag if is_alias(tag) => {
                if let Some(target) = type_of(entry) {
                    aliases.insert(entry.offset(), target);
                }
            }
            gimli::DW_TAG_member => {
                let Some((depth, structure)) = ancestors.last() else {
                    continue;
                };
                if entry.depth() != depth + 1 || attribute(entry, gimli::DW_AT_bit_size).is_some() {
                    continue;
                }
                let Some(name) = name_of(dwarf, unit, entry) else {
                    continue;
                };
                if !declared
                    .get(structure)
                    .is_some_and(|names| names.contains(&name))
                {
                    continue;
                }
                let Some(ty) = type_of(entry) else {
                    continue;
                };
                let Some(offset) = member_offset(entry) else {
                    continue;
                };
                if let Some((_, list)) = fields.get_mut(structure) {
                    list.push((offset, name, ty));
                }
            }
            _ => {}
        }
    }
    (fields, aliases)
}
