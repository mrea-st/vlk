use super::{
    Types, attribute, byte_count, layout, member_offset, name_of, plausible_type, source_id,
    type_name, type_of, type_size, typedef_tags,
};
use gimli::{Dwarf, EndianSlice, RunTimeEndian};
use vlk_types::types::abi::TypeLayout;
use vlk_types::types::calls::CallMember;
use vlk_types::types::{Abi, AbiIssue, CType, Convention, Definition, Member};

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
            layout::Padding::Implied
        } else {
            layout::Padding::Declared
        };
    let mut found = Vec::new();
    for (offset, name, union, size) in named_aggregates(dwarf, unit) {
        let keyword = if union { "union" } else { "struct" };
        let original = layout::read(unit, offset, 16);
        let generated = layout::generated(dwarf, unit, offset, padding, 16);
        let alignment = generated.as_ref().ok().and_then(|layout| layout.alignment);
        let aggregate = Aggregate {
            offset,
            union,
            size,
            alignment,
        };
        let Some(parts) = parts(dwarf, unit, aggregate, padding, 16) else {
            continue;
        };
        let mut members = Vec::new();
        let mut call_members = Vec::new();
        let mut fields = Vec::new();
        let mut contains = Vec::new();
        for part in parts {
            match part {
                Part::Field {
                    name,
                    declaration,
                    spelling,
                    ty,
                    at,
                    width,
                    ..
                } => {
                    let Some(ty) = source_id(unit, ty) else {
                        continue;
                    };
                    let mut contained = &spelling;
                    while let CType::Array(element) = contained {
                        contained = element;
                    }
                    if let CType::Named(named) = contained
                        && (named.starts_with("struct ") || named.starts_with("union "))
                    {
                        contains.push(named.clone());
                    }
                    fields.push(name.clone());
                    members.push(declaration);
                    call_members.push(CallMember::Field {
                        name,
                        ty,
                        offset: at,
                        bytes: width,
                    });
                }
                Part::Gap { at, width } => {
                    members.push(format!("uint8_t gap_0x{at:x}[0x{width:x}];"));
                    call_members.push(CallMember::Bytes {
                        offset: at,
                        bytes: width,
                    });
                }
            }
        }
        if members.is_empty() {
            continue;
        }
        let compatible_with = abi
            .filter(|abi| {
                let (Ok(original), Ok(generated)) = (&original, &generated) else {
                    return false;
                };
                vlk_types::types::abi::compatible(*abi, original, generated).is_ok()
            })
            .map(|abi| abi.convention)
            .into_iter()
            .collect();
        found.push((
            offset,
            Definition {
                name: format!("{keyword} {name}"),
                members,
                fields,
                contains,
                size,
                alignment,
                compatible_with,
            },
            call_members,
        ));
    }
    found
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
        let union = match entry.tag() {
            gimli::DW_TAG_structure_type => false,
            gimli::DW_TAG_union_type => true,
            _ => continue,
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
        aggregates.push((entry.offset(), name, union, size));
    }
    aggregates
}

/// A part of the definition written for an aggregate.
pub(super) enum Part {
    Field {
        name: String,
        declaration: String,
        spelling: CType,
        ty: gimli::UnitOffset,
        at: u64,
        width: u64,
        /// As the definitions written for the types it names lay it out.
        layout: Result<TypeLayout, AbiIssue>,
    },
    /// Bytes no declared member covers.
    Gap { at: u64, width: u64 },
}

/// The aggregate whose members are read.
#[derive(Clone, Copy)]
pub(super) struct Aggregate {
    pub offset: gimli::UnitOffset,
    pub union: bool,
    pub size: u64,
    /// That of its definition, where it is known.
    pub alignment: Option<u64>,
}

/// The parts of the definition of `aggregate`, in order. `None` when a member's
/// type or size is unknown.
pub(super) fn parts(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
    aggregate: Aggregate,
    padding: layout::Padding,
    depth: usize,
) -> Option<Vec<Part>> {
    let Aggregate { union, size, .. } = aggregate;
    let mut parts = Vec::new();
    let mut end = 0u64;
    for child in &unit.children(aggregate.offset).ok()? {
        if child.tag() != gimli::DW_TAG_member {
            continue;
        }
        let at = if union { 0 } else { member_offset(child)? };
        let ty = type_of(child)?;
        let width = type_size(unit, ty, 8)?;
        if at < end {
            // A bit-field sharing bytes with the one before.
            continue;
        }
        let named = name_of(dwarf, unit, child)
            .filter(|_| attribute(child, gimli::DW_AT_bit_size).is_none())
            .zip(type_name(dwarf, unit, ty, 8).filter(plausible_type));
        let part = match named {
            Some((name, spelling)) => Part::Field {
                declaration: layout::declaration(dwarf, unit, ty, &name, 16)?,
                name,
                spelling,
                ty,
                at,
                width,
                layout: layout::generated(dwarf, unit, ty, padding, depth),
            },
            None if union => continue,
            None => Part::Gap {
                at,
                width: width.min(size.saturating_sub(at)),
            },
        };
        if union {
            parts.push(part);
            continue;
        }
        let (width, alignment) = match &part {
            Part::Field { width, layout, .. } => (
                *width,
                layout.as_ref().ok().and_then(|layout| layout.alignment),
            ),
            Part::Gap { width, .. } => (*width, None),
        };
        // An array without a length takes no bytes, and those before it are
        // written with what follows.
        if width == 0 {
            continue;
        }
        if at > end && !padding.implied(end, at, alignment) {
            parts.push(Part::Gap {
                at: end,
                width: at - end,
            });
        }
        parts.push(part);
        end = at.saturating_add(width);
    }
    let rest = if union {
        parts.is_empty() && size > 0
    } else {
        size > end && !padding.implied(end, size, aggregate.alignment)
    };
    if rest {
        parts.push(Part::Gap {
            at: end,
            width: size - end,
        });
    }
    Some(parts)
}

type StructureFields = rustc_hash::FxHashMap<
    gimli::UnitOffset,
    (Option<String>, Vec<(u64, String, gimli::UnitOffset)>),
>;

/// The named fields of every structure in the unit, by byte offset. A field
/// that is itself a structure or union names the fields inside it with a
/// path, as `max.x`, since an access reaches those; the second list holds
/// those structures and unions themselves, whose address a pointer to them
/// takes. Of the fields that share an offset, as in a union, the first list
/// has the first and the third list the others.
pub(super) fn structure_members(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
    definitions: &[Definition],
) -> (Vec<Member>, Vec<Member>, Vec<Member>) {
    let (fields, aliases) = direct_fields(dwarf, unit, definitions);
    let resolve = |mut ty: gimli::UnitOffset| {
        for _ in 0..8 {
            match aliases.get(&ty) {
                Some(next) => ty = *next,
                None => break,
            }
        }
        ty
    };
    let mut members = Vec::new();
    let mut embedded = Vec::new();
    let mut others = Vec::new();
    for (offset, (name, _)) in &fields {
        let Some(structure) = name else {
            continue;
        };
        let mut flat = Vec::new();
        if flatten(unit, *offset, 0, "", 0, &fields, &resolve, &mut flat).is_err() {
            continue;
        }
        let mut seen = rustc_hash::FxHashSet::default();
        for (field_offset, path, ty_offset, aggregate) in flat {
            let Some(ty) = type_name(dwarf, unit, ty_offset, 8).filter(plausible_type) else {
                continue;
            };
            let Some(width) = type_size(unit, ty_offset, 8).filter(|width| *width > 0) else {
                continue;
            };
            let Ok(offset) = i64::try_from(field_offset) else {
                continue;
            };
            let member = Member {
                structure: structure.clone(),
                offset,
                name: path,
                ty,
                width,
            };
            if aggregate {
                embedded.push(member);
            } else if seen.insert(field_offset) {
                members.push(member);
            } else {
                others.push(member);
            }
        }
    }
    for list in [&mut members, &mut embedded, &mut others] {
        list.sort_by(|a, b| (&a.structure, a.offset).cmp(&(&b.structure, b.offset)));
    }
    (members, embedded, others)
}

/// The direct fields of each structure and union of the unit, where
/// `definitions` declare them, and the type that each typedef or
/// qualified type stands for.
fn direct_fields(
    dwarf: &Dwarf<EndianSlice<'_, RunTimeEndian>>,
    unit: &Types<'_>,
    definitions: &[Definition],
) -> (
    StructureFields,
    rustc_hash::FxHashMap<gimli::UnitOffset, gimli::UnitOffset>,
) {
    use rustc_hash::FxHashMap;
    let mut fields: StructureFields = FxHashMap::default();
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
            gimli::DW_TAG_structure_type | gimli::DW_TAG_union_type => {
                let name =
                    name_of(dwarf, unit, entry).or_else(|| tags.get(&entry.offset()).cloned());
                let keyword = if entry.tag() == gimli::DW_TAG_union_type {
                    "union"
                } else {
                    "struct"
                };
                if let Some(definition) = name
                    .as_ref()
                    .and_then(|name| by_name.get(format!("{keyword} {name}").as_str()))
                {
                    declared.insert(entry.offset(), &definition.fields);
                }
                fields.insert(entry.offset(), (name, Vec::new()));
                ancestors.push((entry.depth(), entry.offset()));
            }
            gimli::DW_TAG_typedef
            | gimli::DW_TAG_const_type
            | gimli::DW_TAG_volatile_type
            | gimli::DW_TAG_restrict_type => {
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

/// Adds to `out` the fields of `structure` at `base`, each named by its
/// path from `prefix`; a field that is itself a structure is marked an
/// aggregate and followed by its own fields, to four levels.
#[expect(clippy::too_many_arguments, reason = "The recursion's own state.")]
fn flatten(
    unit: &Types<'_>,
    structure: gimli::UnitOffset,
    base: u64,
    prefix: &str,
    depth: usize,
    fields: &StructureFields,
    resolve: &dyn Fn(gimli::UnitOffset) -> gimli::UnitOffset,
    out: &mut Vec<(u64, String, gimli::UnitOffset, bool)>,
) -> Result<(), AbiIssue> {
    let Some((_, list)) = fields.get(&structure) else {
        return Ok(());
    };
    for (offset, name, ty) in list {
        unit.count()?;
        let Some(at) = base.checked_add(*offset) else {
            continue;
        };
        let path = format!("{prefix}{name}");
        let inner = resolve(*ty);
        if fields.contains_key(&inner) && depth < 4 {
            out.push((at, path.clone(), *ty, true));
            flatten(
                unit,
                inner,
                at,
                &format!("{path}."),
                depth + 1,
                fields,
                resolve,
                out,
            )?;
        } else {
            out.push((at, path, *ty, false));
        }
    }
    Ok(())
}
