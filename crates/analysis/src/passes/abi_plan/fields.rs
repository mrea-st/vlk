use super::{Capture, Plan};
use vlk_ir::ir::FunctionIr;
use vlk_types::types::{AbiPiece, CType};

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
                ir.types.members.iter().find(|member| {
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
        && !result.indirect
    {
        result.parts = result
            .pieces
            .iter()
            .map(|piece| integer_members(ir, &result.ty.to_string(), piece))
            .collect();
    }
}

fn integer_members(ir: &FunctionIr, ty: &str, piece: &AbiPiece) -> Vec<vlk_types::types::Member> {
    if piece.bytes > 8 {
        return Vec::new();
    }
    let Some(structure) = ty.strip_prefix("struct ") else {
        return Vec::new();
    };
    let Some(definition) = ir
        .types
        .definitions
        .iter()
        .find(|definition| definition.name == ty)
    else {
        return Vec::new();
    };
    if ir
        .types
        .definitions
        .iter()
        .filter(|definition| definition.name == ty)
        .count()
        != 1
        || !crate::types::layouts::usable(ir, definition, structure)
    {
        return Vec::new();
    }
    let Some(end) = piece.object_offset.checked_add(piece.bytes) else {
        return Vec::new();
    };
    let mut members: Vec<_> = ir
        .types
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
            || member.ty.is_bool()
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

/// The bytes of each member from the start of the word of `word` bytes that holds `piece`,
/// and its width.
fn places(
    members: &[vlk_types::types::Member],
    piece: &AbiPiece,
    word: u64,
    big_endian: bool,
) -> Vec<(u64, u8)> {
    let start = piece.start(word, big_endian);
    members
        .iter()
        .map(|member| {
            let offset = start + member.offset as u64 - piece.object_offset;
            (offset, member.width as u8)
        })
        .collect()
}

/// Reads each member of a word through a variable of its own where the body reads the
/// word a member at a time, or copies it to the frame, and each member of a returned word
/// from its own place in the frame.
pub(super) fn split(ir: &mut FunctionIr, plan: &mut Plan) {
    let word = if plan.words { 4 } else { 8 };
    let mut captures = Vec::new();
    let mut split = false;
    for capture in std::mem::take(&mut plan.captures) {
        let members = &capture.parts;
        let variables = (members.len() > 1 && capture.piece.bytes <= word)
            .then(|| {
                let places = places(members, &capture.piece, word, ir.big_endian);
                crate::passes::word_members::split(ir, capture.register, word as u8, &places)
            })
            .flatten();
        let Some(variables) = variables else {
            captures.push(capture);
            continue;
        };
        split = true;
        for (register, member) in variables.into_iter().zip(members) {
            captures.push(Capture {
                register,
                piece: capture.piece.clone(),
                ty: CType::int(
                    member.width as u8,
                    member.ty.integer().is_some_and(|(_, signed)| signed),
                ),
                parameter: capture.parameter,
                field: Some(member.clone()),
                parts: Vec::new(),
                direct: false,
                extension: None,
                float: None,
            });
        }
    }
    plan.captures = captures;
    if let Some(result) = &plan.result {
        for (number, (piece, members)) in result.pieces.iter().zip(&result.parts).enumerate() {
            if members.len() > 1 && piece.bytes == word {
                let places = places(members, piece, word, ir.big_endian);
                split |=
                    crate::passes::word_members::split_returned(ir, number, word as u8, &places);
            }
        }
    }
    if split {
        crate::passes::memory::forward_stored_values(ir);
        crate::passes::frame::drop_dead_frame_stores(ir);
    }
}
