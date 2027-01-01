use std::collections::BTreeMap;

use rustc_hash::FxHashMap;

use crate::render::unit::Definition;

use super::{CType, Ctx, FunctionIr, layouts};

/// A structure's definition: on one line when short, else a member a line. An array
/// inside it holds the elements that fit before the next member, and the bytes left over
/// are a gap; one last in a structure of no known size is a flexible array member.
/// `known` holds the structures of the elements of its arrays.
pub fn structure_definition(
    structure: &vlk_types::types::Structure,
    known: &[vlk_types::types::Structure],
    pointer: u8,
) -> String {
    let mut members = Vec::new();
    let mut end = 0;
    let cells = vlk_types::types::unions::cells(&structure.fields, pointer);
    let places: Vec<(u64, u64)> = cells
        .iter()
        .map(|(offset, _, fields)| match fields.as_slice() {
            [(_, CType::Array(element))] => (*offset, element_alignment(element, known, pointer)),
            fields => (*offset, cell_alignment(fields, pointer)),
        })
        .collect();
    for (offset, size, fields) in &cells {
        let (offset, size) = (*offset, *size);
        if offset > end {
            members.push(format!("uint8_t gap_0x{end:x}[0x{:x}];", offset - end));
        }
        let name = structure.member(offset);
        match fields.as_slice() {
            [(_, CType::Array(element))] => {
                let stride = element_size(element, known, pointer).unwrap_or(1);
                match vlk_analysis::analysis::extent(structure, offset, stride) {
                    Some(count) => {
                        members.push(layouts::member(
                            element,
                            &format!("{name}[{count}]"),
                            pointer,
                        ));
                        end = offset.saturating_add(stride * count);
                    }
                    None => {
                        members.push(layouts::member(element, &format!("{name}[]"), pointer));
                        end = offset;
                    }
                }
                continue;
            }
            [(_, ty)] => members.push(layouts::member(ty, &name, pointer)),
            _ => members.push(format!(
                "union {{ {} }} {name};",
                vlk_types::types::unions::members(
                    u8::try_from(size).unwrap_or(8),
                    &union_views(offset, fields)
                )
                .join(" ")
            )),
        }
        end = offset.saturating_add(size);
    }
    if let Some(size) = structure.size
        && size > end
    {
        members.push(format!("uint8_t gap_0x{end:x}[0x{:x}];", size - end));
    }
    let packed = layouts::misplaced(&places, structure.size);
    defined(&format!("struct {}", structure.name), &members, packed)
}

fn cell_alignment(fields: &[(u64, CType)], pointer: u8) -> u64 {
    fields
        .iter()
        .map(|(_, ty)| layouts::scalar_alignment(ty, pointer))
        .max()
        .unwrap_or(1)
}

fn element_alignment(element: &CType, known: &[vlk_types::types::Structure], pointer: u8) -> u64 {
    let Some(structure) = element
        .structure()
        .and_then(|name| known.iter().find(|structure| structure.name == name))
    else {
        return layouts::scalar_alignment(element, pointer);
    };
    let places: Vec<(u64, u64)> = vlk_types::types::unions::cells(&structure.fields, pointer)
        .iter()
        .filter(|(_, _, fields)| !matches!(fields.as_slice(), [(_, CType::Array(_))]))
        .map(|(offset, _, fields)| (*offset, cell_alignment(fields, pointer)))
        .collect();
    if layouts::misplaced(&places, structure.size) {
        return 1;
    }
    places.iter().map(|(_, align)| *align).max().unwrap_or(1)
}

/// The size of an element of an array inside a recovered structure.
pub fn element_size(
    element: &CType,
    known: &[vlk_types::types::Structure],
    pointer: u8,
) -> Option<u64> {
    if element.is_pointer() {
        return Some(u64::from(pointer));
    }
    match element.structure() {
        Some(name) => {
            (known.iter())
                .find(|structure| structure.name == name)?
                .size
        }
        None => element.integer().map(|(bits, _)| u64::from(bits / 8)),
    }
}

/// The accesses a structure's cell at `start` shares: each field's offset
/// into the cell, width and sign.
pub(super) fn union_views(start: u64, fields: &[(u64, CType)]) -> Vec<(i64, CType)> {
    fields
        .iter()
        .filter_map(|(offset, ty)| {
            let ty = match ty.integer() {
                Some((bits, signed)) => CType::int(u8::try_from(bits / 8).ok()?, signed),
                None => ty.precision().map(|_| ty.clone())?,
            };
            Some((i64::try_from(offset.checked_sub(start)?).ok()?, ty))
        })
        .collect()
}

pub(super) fn defined(name: &str, members: &[String], packed: bool) -> String {
    let end = if packed {
        "} __attribute__((packed));"
    } else {
        "};"
    };
    let line = format!("{name} {{ {} {end}", members.join(" "));
    if line.len() <= super::super::lines::WIDTH {
        return format!("{line}\n");
    }
    let mut text = format!("{name} {{\n");
    for member in members {
        text.push_str(&format!("    {member}\n"));
    }
    format!("{text}{end}\n")
}

/// The definitions from the debug info that the printed code needs to
/// compile: those reached by member access, held by value, as by the data of `held`, or
/// sized for pointer arithmetic, after those they hold by value in turn.
pub(super) fn debug_definitions(
    ir: &FunctionIr,
    code: &str,
    held: &std::collections::BTreeSet<String>,
    ctx: &Ctx<'_>,
) -> Vec<Definition> {
    if ir.types.definitions.is_empty() {
        return Vec::new();
    }
    let named = |name: &str| {
        code.match_indices(name).any(|(at, _)| {
            !code[at + name.len()..].starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
        })
    };
    let accessed: rustc_hash::FxHashSet<&str> = super::identifiers(code)
        .filter_map(|(place, name)| (place == super::Place::Member).then_some(name))
        .collect();
    let printed = ctx.members_printed.borrow();
    // The records whose members the finished code has: the printer drops some of what
    // it prints. A member inside another is named by its path.
    let reached: rustc_hash::FxHashSet<&str> = printed
        .iter()
        .filter(|(_, member)| {
            member
                .split(['.', '['])
                .next()
                .is_some_and(|member| accessed.contains(member))
        })
        .map(|(structure, _)| structure.as_str())
        .collect();
    let needed =
        |definition: &vlk_types::types::Definition| {
            held.contains(&definition.name)
                || named(&definition.name)
                    && (definition.name.strip_prefix("struct ").is_some_and(|name| {
                        ctx.arrays.contains_key(name) || reached.contains(name)
                    }) || code.match_indices(&definition.name).any(|(at, name)| {
                        let after = &code[at + name.len()..];
                        after.starts_with("){")
                            || after
                                .strip_prefix(' ')
                                .is_some_and(|after| !after.starts_with('*'))
                    }))
        };
    let mut known: FxHashMap<&str, &vlk_types::types::Definition> = FxHashMap::default();
    for definition in &ir.types.definitions {
        known.entry(&definition.name).or_insert(definition);
    }
    let mut members: FxHashMap<&str, Vec<&vlk_types::types::Member>> = FxHashMap::default();
    for member in &ir.types.members {
        members.entry(&member.structure).or_default().push(member);
    }
    let members_of = |definition: &vlk_types::types::Definition| {
        definition
            .name
            .strip_prefix("struct ")
            .and_then(|tag| members.get(tag))
            .into_iter()
            .flatten()
            .copied()
    };
    let mut placed: BTreeMap<&str, &vlk_types::types::Definition> = BTreeMap::new();
    let mut pending: Vec<_> = ir
        .types
        .definitions
        .iter()
        .rev()
        .filter(|definition| needed(definition))
        .collect();
    while let Some(definition) = pending.pop() {
        if placed.contains_key(definition.name.as_str()) {
            continue;
        }
        placed.insert(&definition.name, definition);
        let accessed = members_of(definition)
            .filter(|member| accessed.contains(member.name.as_str()))
            .filter_map(|member| vlk_prototypes::prototypes::record_name(&member.ty));
        pending.extend(
            (definition.contains.iter().map(String::as_str))
                .chain(accessed)
                .filter_map(|name| known.get(name).copied()),
        );
    }
    let layouts = layouts::Layouts::new(
        &ir.types.definitions,
        (ir.types.members.iter())
            .chain(&ir.types.embedded_members)
            .chain(&ir.types.union_members),
        vlk_arch::arch::pointer_bytes(ir.isa),
        layouts::most_scalar_alignment(ir.isa, ctx.symbols.target_format),
    );
    placed
        .values()
        .filter(|definition| !ctx.symbols.user_definitions.contains(&definition.name))
        .map(|definition| {
            let (lines, packed) = layouts.declared(definition);
            let text = defined(&definition.name, &lines, packed);
            let types = members_of(definition).map(|member| &member.ty);
            Definition::record(
                &definition.name,
                text.trim_end(),
                definition.contains.iter().cloned(),
            )
            .holding(types)
        })
        .collect()
}
