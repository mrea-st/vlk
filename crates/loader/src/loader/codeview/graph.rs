use super::records::leaf;
use super::types::{Tag, Types, source};
use vlk_types::types::abi::LayoutKind;
use vlk_types::types::calls::{CallType, TypeGraph};
use vlk_types::types::{AbiIssue, CType};

pub fn read(types: &Types) -> TypeGraph {
    let mut graph = TypeGraph::default();
    let mut budget = types.budget();
    let type_indices = (0..0x1000).chain(types.records.keys().copied());
    for index in type_indices {
        let spelling = types.spelling(index, 16);
        let layout = types
            .layout_with_budget(index, 16, &mut budget)
            .ok_or(AbiIssue::UnknownLayout);
        if spelling.is_none() && layout.is_err() {
            continue;
        }
        let mut described = CallType {
            tag: gimli::DW_TAG_base_type.0,
            name: spelling.as_ref().map(ToString::to_string),
            size: layout.as_ref().ok().map(|layout| layout.size),
            encoding: None,
            complete: layout.is_ok(),
            layout,
            dimensions: Vec::new(),
            enumerators: Vec::new(),
            references: Vec::new(),
            members: Vec::new(),
            pointer: false,
            aggregate: false,
            spelling,
        };
        let inner = types.record(index).and_then(|(_, mut data)| data.u32());
        let tagged = types.tagged(index);
        match (types.record(index).map(|(kind, _)| kind), tagged) {
            (Some(leaf::MODIFIER), _) => {
                described.tag = gimli::DW_TAG_const_type.0;
                described.references.extend(inner.map(source));
            }
            (Some(leaf::ARRAY), _) => {
                described.tag = gimli::DW_TAG_array_type.0;
                described.references.extend(inner.map(source));
                if let Ok(layout) = &described.layout
                    && let LayoutKind::Array { count, .. } = layout.kind
                {
                    described.dimensions.push(count);
                }
            }
            (_, Some(tagged)) if tagged.tag == Tag::Enumeration => {
                described.tag = gimli::DW_TAG_enumeration_type.0;
                let complete = types.complete(index).and_then(|index| types.tagged(index));
                let underlying = complete.and_then(|complete| complete.underlying);
                described.references.extend(underlying.map(source));
                match types.enumerators(index) {
                    Some(found) => described.enumerators = found,
                    None => described.complete = false,
                }
            }
            (_, Some(tagged)) => {
                described.aggregate = true;
                described.tag = match tagged.tag {
                    Tag::Union => gimli::DW_TAG_union_type.0,
                    _ => gimli::DW_TAG_structure_type.0,
                };
                let complete = types.complete(index);
                let fields = complete
                    .and_then(|complete| types.tagged(complete))
                    .and_then(|complete| types.contents(&complete));
                for field in fields.map_or_else(Vec::new, |contents| contents.fields) {
                    described.references.push(source(field.ty));
                    described.members.push((field.name, source(field.ty)));
                }
                if let Some((definition, members)) =
                    complete.and_then(|complete| types.definitions().get(&complete))
                {
                    graph.definitions.insert(source(index), definition.clone());
                    graph
                        .generated_members
                        .insert(source(index), members.clone());
                }
            }
            _ if matches!(&described.layout, Ok(layout) if layout.kind == LayoutKind::Pointer) => {
                described.tag = gimli::DW_TAG_pointer_type.0;
                described.pointer = true;
                let target = inner.unwrap_or(index & 0xff);
                described.references.push(source(target));
            }
            _ => {
                described.encoding = match &described.spelling {
                    Some(CType::Int { signed: true, .. }) => {
                        Some(u16::from(gimli::DW_ATE_signed.0))
                    }
                    Some(CType::Int { signed: false, .. }) => {
                        Some(u16::from(gimli::DW_ATE_unsigned.0))
                    }
                    Some(CType::Named(text)) if matches!(text.as_str(), "float" | "double") => {
                        Some(u16::from(gimli::DW_ATE_float.0))
                    }
                    _ => None,
                };
            }
        }
        graph.types.insert(source(index), described);
    }
    graph
}
