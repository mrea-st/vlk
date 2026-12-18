use super::{CType, FunctionIr, FunctionSymbols, abi, sanitize, type_of, vacant_name};
use crate::render::interface::Interface;

pub(super) fn definition_heading(
    ir: &FunctionIr,
    interface: &Interface,
    symbols: &FunctionSymbols<'_>,
    name: &str,
    results: usize,
    logical: Option<&abi::Plan>,
    reserved: &mut impl super::super::names::Taken,
) -> String {
    let return_type = if results > 0 {
        CType::Named(super::super::results::type_name(results))
    } else {
        interface.ret_type.clone()
    };
    let unused = symbols.unused_parameters.get(&ir.addr).filter(|_| {
        interface.params.is_empty()
            && interface.stack_params.is_empty()
            && ir.declared_signature.is_none()
    });
    let parameters = match unused {
        Some(types) => unused_signature(&types.params, reserved),
        None => logical.map_or_else(|| signature(ir, interface), abi::Plan::signature),
    };
    format!(
        "{} {{\n",
        declaration(&return_type, &format!("{}({parameters})", sanitize(name)))
    )
}

/// One member per width from the widest, `union { int64_t as_i64; uint32_t as_u32[2]; }
/// f_8`, and one packed structure per layer of accesses that do not overlap.
pub(super) fn union_declaration(field: &super::super::locals::Local, name: &str) -> String {
    let mut views: Vec<(i64, u8, bool)> = Vec::new();
    let mut layers: std::collections::BTreeMap<&str, Vec<&super::super::locals::Local>> =
        std::collections::BTreeMap::new();
    for view in &field.views {
        let Some(path) = view
            .name
            .strip_prefix(field.name.as_str())
            .and_then(|path| path.strip_prefix('.'))
        else {
            continue;
        };
        if let Some((layer, _)) = path.split_once('.') {
            layers.entry(layer).or_default().push(view);
            continue;
        }
        views.push((
            view.slot.saturating_sub(field.slot),
            view.width,
            view.signed,
        ));
    }
    let mut members = vlk_types::types::unions::members(field.width, &views);
    for (layer, mut fields) in layers {
        fields.sort_by_key(|view| view.slot);
        let mut parts = Vec::new();
        let mut end = 0;
        for view in fields {
            let offset = view.slot.saturating_sub(field.slot);
            if offset > end {
                parts.push(format!("uint8_t gap_{end:x}[0x{:x}];", offset - end));
            }
            let Some(member) = view.name.rsplit('.').next() else {
                continue;
            };
            parts.push(format!("{} {member};", type_of(view.width, view.signed)));
            end = offset.saturating_add(i64::from(view.width));
        }
        members.push(format!(
            "struct __attribute__((packed)) {{ {} }} {layer};",
            parts.join(" ")
        ));
    }
    format!("union {{ {} }} {name}", members.join(" "))
}

/// `name` declared as `ty`, the star of a pointer next to the name.
pub(crate) fn declaration(ty: &CType, name: &str) -> String {
    ty.declaration(name)
}

pub(super) fn signature(ir: &FunctionIr, interface: &Interface) -> String {
    let declare = declaration;
    // Parameters in the caller's frame take their declared places among the
    // register ones.
    let mut registers = interface.params.iter();
    let mut parts = Vec::new();
    for position in 0..interface.params.len() + interface.stack_params.len() {
        match interface
            .stack_params
            .iter()
            .find(|param| param.position == position)
        {
            Some(param) => parts.push(declare(&param.ty, &param.name)),
            None => {
                if let Some(param) = registers.next() {
                    parts.push(declare(&param.ty, &param.name));
                }
            }
        }
    }
    if ir.variadic {
        parts.push("...".to_owned());
    }
    if parts.is_empty() {
        return "void".to_owned();
    }
    parts.join(", ")
}

pub(super) fn unused_signature(
    types: &[CType],
    reserved: &mut impl super::super::names::Taken,
) -> String {
    if types.is_empty() {
        return "void".into();
    }
    types
        .iter()
        .enumerate()
        .map(|(position, ty)| {
            let name = vacant_name(&format!("unused_arg_{position}"), reserved);
            declaration(ty, &name)
        })
        .collect::<Vec<_>>()
        .join(", ")
}
