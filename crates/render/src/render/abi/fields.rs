use super::{Capture, Plan};
use vlk_ir::ir::FunctionIr;
use vlk_types::types::RegisterClass;

pub(super) fn captures(ir: &FunctionIr, plan: &mut Plan) {
    for capture in &mut plan.captures {
        if capture.field.is_some() {
            continue;
        }
        let ty = plan.params[capture.parameter].1.to_string();
        capture.parts = integer_members(ir, &ty, &capture.piece);
        // A word typed as the member it holds reads as that member.
        if capture.parts.is_empty()
            && capture.ty != vlk_types::types::CType::U64
            && let Some(member) = ty.strip_prefix("struct ").and_then(|structure| {
                ir.members.iter().find(|member| {
                    member.structure == structure
                        && member.offset == capture.piece.object_offset as i64
                        && member.width == capture.piece.bytes
                        && member.ty == capture.ty
                })
            })
        {
            capture.parts = vec![member.clone()];
        }
    }
    if let Some(result) = &mut plan.result
        && result.fields.is_empty()
        && !result.indirect
    {
        result.parts = result
            .pieces
            .iter()
            .map(|(piece, _)| integer_members(ir, &result.ty.to_string(), piece))
            .collect();
    }
}

fn integer_members(
    ir: &FunctionIr,
    ty: &str,
    piece: &vlk_types::types::AbiPiece,
) -> Vec<vlk_types::types::Member> {
    if piece.bytes > 8 {
        return Vec::new();
    }
    let Some(structure) = ty.strip_prefix("struct ") else {
        return Vec::new();
    };
    let Some(definition) = ir
        .definitions
        .iter()
        .find(|definition| definition.name == ty)
    else {
        return Vec::new();
    };
    if ir
        .definitions
        .iter()
        .filter(|definition| definition.name == ty)
        .count()
        != 1
        || !vlk_analysis::analysis::layouts::usable(ir, definition, structure)
    {
        return Vec::new();
    }
    let Some(end) = piece.object_offset.checked_add(piece.bytes) else {
        return Vec::new();
    };
    let mut members: Vec<_> = ir
        .members
        .iter()
        .filter(|member| {
            member.structure == structure
                && member.offset >= 0
                && member.offset as u64 >= piece.object_offset
                && (member.offset as u64)
                    .checked_add(member.width)
                    .is_some_and(|stop| stop <= end)
        })
        .cloned()
        .collect();
    members.sort_by_key(|member| member.offset);
    let mut offset = piece.object_offset;
    let complete = members.iter().all(|member| {
        if member.offset as u64 != offset
            || matches!(&member.ty, vlk_types::types::CType::Named(name) if name.split_whitespace().any(|word| matches!(word, "bool" | "_Bool")))
            || !member
                .ty
                .integer()
                .is_some_and(|(bits, _)| u64::from(bits) == member.width * 8)
            || vlk_types::types::sanitize(&member.name) != member.name
            || vlk_types::types::reserved_identifier(&member.name)
        {
            return false;
        }
        offset = offset.saturating_add(member.width);
        true
    });
    if complete && offset == end {
        members
    } else {
        Vec::new()
    }
}

/// The two members of the structure `ty`, when it is two 32-bit integer
/// fields in eight bytes and every parameter of the plan has that type.
fn word_pair_members<'ir>(
    ir: &'ir FunctionIr,
    plan: &Plan,
    ty: &vlk_types::types::CType,
) -> Option<Vec<&'ir vlk_types::types::Member>> {
    let ty = ty.to_string();
    let Some(definition) = ir
        .definitions
        .iter()
        .find(|definition| definition.name == ty)
    else {
        return None;
    };
    if !ty.starts_with("struct ")
        || definition.size != 8
        || definition.alignment != Some(4)
        || definition.fields.len() != 2
        || definition.members.len() != 2
        || !definition.contains.is_empty()
        || plan.params.iter().any(|(_, arg)| arg.to_string() != ty)
    {
        return None;
    }
    let mut members: Vec<_> = ir
        .members
        .iter()
        .filter(|member| Some(member.structure.as_str()) == ty.strip_prefix("struct "))
        .collect();
    members.sort_by_key(|member| member.offset);
    if members.len() != 2
        || members.iter().enumerate().any(|(index, member)| {
            member.offset != index as i64 * 4
                || member.width != 4
                || member.ty.integer().map(|(bits, _)| bits) != Some(32)
                || member.name != definition.fields[index]
                || vlk_types::types::sanitize(&member.name) != member.name
                || vlk_types::types::reserved_identifier(&member.name)
        })
    {
        return None;
    }
    Some(members)
}

// Limit projection to a complete straight-line copy and construction. No address
// or intermediate object survives this pattern, so neither can escape.
fn projectable<'ir>(
    ir: &'ir FunctionIr,
    plan: &Plan,
) -> Option<Vec<&'ir vlk_types::types::Member>> {
    let Some(result) = &plan.result else {
        return None;
    };
    if result.indirect
        || result.pieces.len() != 1
        || !plan.pointers.is_empty()
        || plan.captures.len() != plan.params.len()
        || plan.params.is_empty()
    {
        return None;
    }
    let Some(members) = word_pair_members(ir, plan, &result.ty) else {
        return None;
    };
    let Some(signature) = &ir.declared_signature else {
        return None;
    };
    let Ok(abi) = &signature.abi else { return None };
    if abi.arguments.iter().chain(&abi.result).any(|value| {
        !value.aggregate
            || value.size != 8
            || value.alignment != 4
            || value.defined_bits != [(0, 64)]
    }) {
        return None;
    }
    if plan
        .captures
        .iter()
        .map(|capture| &capture.piece)
        .chain(result.pieces.iter().map(|(piece, _)| piece))
        .any(|piece| {
            piece.object_offset != 0
                || piece.bytes != 8
                || piece.class != Some(RegisterClass::Integer)
        })
    {
        return None;
    }
    Some(members)
}

/// Reads each 32-bit field of the arguments as a variable of its own
/// where the body only joins such fields into the result's.
pub(super) fn project(
    ir: &mut FunctionIr,
    plan: &mut Plan,
    mut reserved: super::super::names::Names<'_>,
) {
    let Some(members) = projectable(ir, plan) else {
        return;
    };
    let fields: Vec<String> = members.iter().map(|member| member.name.clone()).collect();
    let registers: Vec<u16> = plan
        .captures
        .iter()
        .map(|capture| capture.register)
        .collect();
    let Some(words) = vlk_analysis::passes::word_pairs::project(ir, &registers) else {
        return;
    };
    reserved.extend(plan.reserved_names());
    let mut captures = Vec::new();
    for (capture, pair) in plan.captures.iter().zip(&words) {
        for (field, register) in fields.iter().zip(pair) {
            let base = format!("{}_{}", capture.object, field);
            if vlk_types::types::reserved_identifier(&base) {
                reserved.insert(base.clone());
            }
            captures.push(Capture {
                register: *register,
                name: super::vacant_name(&base, &mut reserved),
                object: capture.object.clone(),
                piece: capture.piece.clone(),
                ty: vlk_types::types::CType::U32,
                parameter: capture.parameter,
                field: Some(field.clone()),
                parts: Vec::new(),
                direct: None,
            });
        }
    }
    plan.result
        .as_mut()
        .expect("the result was required before projecting its fields")
        .fields = fields;
    plan.captures = captures;
}
