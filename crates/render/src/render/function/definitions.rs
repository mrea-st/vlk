use super::{CType, FunctionIr, FxHashMap, layouts, naming};

/// Removes each structure definition nothing else in `out` names, and
/// sets the others apart as sections.
pub(super) fn drop_unused_structures(
    mut out: String,
    definitions: Vec<(String, String)>,
) -> String {
    // The definition is the one place a structure nothing uses is named.
    for (name, definition) in definitions {
        if out.matches(&format!("struct {name} ")).count() == 1 {
            out = out.replacen(&definition, "", 1);
        } else {
            out = out.replacen(&definition, &super::super::prelude::section(&definition), 1);
        }
    }
    out
}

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
        let name = format!("f_{offset:x}");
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
    let CType::Named(name) = element else {
        return layouts::scalar_alignment(element, pointer);
    };
    let Some(structure) = name
        .strip_prefix("struct ")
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
    match element {
        CType::Named(name) => {
            let name = name.strip_prefix("struct ")?;
            known
                .iter()
                .find(|structure| structure.name == name)
                .and_then(|structure| structure.size)
        }
        CType::Pointer(_) => Some(u64::from(pointer)),
        other => other.integer().map(|(bits, _)| u64::from(bits / 8)),
    }
}

/// The accesses a structure's cell at `start` shares: each field's offset
/// into the cell, width and sign.
pub(super) fn union_views(start: u64, fields: &[(u64, CType)]) -> Vec<(i64, u8, bool)> {
    fields
        .iter()
        .filter_map(|(offset, ty)| {
            let (bits, signed) = ty.integer()?;
            let width = u8::try_from(bits / 8).ok()?;
            let offset = i64::try_from(offset.checked_sub(start)?).ok()?;
            Some((offset, width, signed))
        })
        .collect()
}

pub(super) fn defined(name: &str, members: &[String], packed: bool) -> String {
    let end = if packed {
        super::super::prelude::PACKED_END
    } else {
        "};"
    };
    let line = format!("{name} {{ {} {end}", members.join(" "));
    if line.len() <= MAX_INLINE_STRUCTURE_LENGTH {
        return format!("{line}\n");
    }
    let mut text = format!("{name} {{\n");
    for member in members {
        text.push_str(&format!("    {member}\n"));
    }
    format!("{text}{end}\n")
}

/// The definitions from the debug info that the printed code needs to
/// compile: those reached by member access, held by value, or sized for
/// pointer arithmetic, after those they hold by value in turn.
pub(super) fn debug_definitions(
    ir: &FunctionIr,
    code: &str,
    arrays: &FxHashMap<String, naming::Layout>,
    user_definitions: &rustc_hash::FxHashSet<String>,
) -> String {
    let named = |name: &str| {
        code.match_indices(name).any(|(at, _)| {
            !code[at + name.len()..].starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
        })
    };
    let needed = |definition: &vlk_types::types::Definition| {
        named(&definition.name)
            && (definition
                .name
                .strip_prefix("struct ")
                .is_some_and(|name| arrays.contains_key(name))
                || definition.fields.iter().any(|field| {
                    code.contains(&format!("->{field}")) || code.contains(&format!(".{field}"))
                })
                || code
                    .match_indices(&format!("{} ", definition.name))
                    .any(|(at, _)| !code[at + definition.name.len() + 1..].starts_with('*')))
    };
    let mut ordered: Vec<&vlk_types::types::Definition> = Vec::new();
    fn place<'a>(
        definition: &'a vlk_types::types::Definition,
        all: &'a [vlk_types::types::Definition],
        members: &[vlk_types::types::Member],
        code: &str,
        ordered: &mut Vec<&'a vlk_types::types::Definition>,
        visited: &mut rustc_hash::FxHashSet<String>,
        depth: usize,
    ) {
        if depth > 8 || !visited.insert(definition.name.clone()) {
            return;
        }
        for inner in &definition.contains {
            if let Some(inner) = all.iter().find(|candidate| candidate.name == *inner) {
                place(inner, all, members, code, ordered, visited, depth + 1);
            }
        }
        for member in members {
            if definition.name.strip_prefix("struct ") != Some(member.structure.as_str())
                || !code.contains(&format!("->{}", member.name))
            {
                continue;
            }
            let Some(name) = vlk_prototypes::prototypes::record_name(&member.ty) else {
                continue;
            };
            if let Some(inner) = all.iter().find(|candidate| candidate.name == name) {
                place(inner, all, members, code, ordered, visited, depth + 1);
            }
        }
        ordered.push(definition);
    }
    let mut visited = rustc_hash::FxHashSet::default();
    for definition in ir
        .definitions
        .iter()
        .filter(|definition| needed(definition))
    {
        place(
            definition,
            &ir.definitions,
            &ir.members,
            code,
            &mut ordered,
            &mut visited,
            0,
        );
    }
    let mut forwards = Vec::new();
    for definition in &ordered {
        if !definition
            .members
            .iter()
            .any(|member| member.contains("(*"))
        {
            continue;
        }
        for member in &definition.members {
            let words: Vec<&str> = member
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .filter(|word| !word.is_empty())
                .collect();
            for pair in words.windows(2) {
                if matches!(pair[0], "struct" | "union") {
                    forwards.push(format!("{} {};\n", pair[0], pair[1]));
                }
            }
        }
    }
    forwards.sort();
    forwards.dedup();
    let layouts = layouts::Layouts {
        definitions: &ir.definitions,
        members: (ir.members.iter())
            .chain(&ir.embedded_members)
            .chain(&ir.union_members)
            .collect(),
        pointer: vlk_arch::arch::pointer_bytes(ir.isa),
    };
    let declarations: String = ordered
        .iter()
        .filter(|definition| !user_definitions.contains(&definition.name))
        .map(|definition| {
            let (mut members, packed) = layouts.declared(definition);
            if let Some(alignment) = definition.alignment
                && alignment.is_power_of_two()
                && !definition.compatible_profiles.is_empty()
                && let Some(first) = members.first_mut()
            {
                *first = format!("__attribute__((aligned({alignment}))) {first}");
            }
            let text = defined(&definition.name, &members, packed);
            if definition.name.starts_with("struct go_")
                || vlk_prototypes::prototypes::is_library_record(definition)
                || code.contains("; /* address: 0x")
            {
                super::super::prelude::section(&format!("{text}\n"))
            } else {
                text
            }
        })
        .collect();
    if forwards.is_empty() {
        declarations
    } else {
        format!(
            "{}{declarations}",
            super::super::prelude::section(&forwards.concat())
        )
    }
}

pub(super) const MAX_INLINE_STRUCTURE_LENGTH: usize = 100;
