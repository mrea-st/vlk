//! The storage of a signature on a 32-bit ARM target, where the analysis
//! has already given each register a value arrives in a parameter of its
//! own: a scalar keeps that parameter and each register word of an
//! aggregate is captured from the logical parameter.

use crate::lift::pairs32::PARAMETER_BASE;
use vlk_ir::ir::FunctionIr;
use vlk_types::types::{AbiLocation, Param, Passing, ValueAbi};

use super::{Capture, Fixed, Storage, abi_objects};

pub(super) fn storage(
    ir: &FunctionIr,
    arguments: &[ValueAbi],
) -> Option<(Storage, Vec<Param>, Vec<Fixed>)> {
    let mut storage = Storage::default();
    let mut kept = Vec::new();
    let mut fixed = Vec::new();
    for (position, value) in arguments.iter().enumerate() {
        let Passing::Direct(pieces) = &value.passing else {
            return None;
        };
        if !value.aggregate {
            let found = match pieces.as_slice() {
                [piece] => match piece.location {
                    AbiLocation::Register(index) => ir
                        .params
                        .iter()
                        .find(|param| param.index == index)
                        .map(|param| Some(param.clone())),
                    AbiLocation::Stack(_) => ir
                        .stack_params
                        .iter()
                        .find(|param| param.position == position)
                        .map(|_| None),
                },
                [first, _] => match first.location {
                    AbiLocation::Register(index) => ir
                        .params
                        .iter()
                        .find(|param| param.index == PARAMETER_BASE + index)
                        .map(|param| Some(param.clone())),
                    AbiLocation::Stack(_) => return None,
                },
                _ => return None,
            };
            if let Some(param) = found {
                fixed.push(Fixed {
                    position,
                    register: param.as_ref().map(|param| param.index),
                });
                kept.extend(param);
            }
            continue;
        }
        let mut tail: Option<(u64, i64)> = None;
        for piece in pieces {
            match piece.location {
                AbiLocation::Register(register) => {
                    // A word the body never reads has no parameter.
                    let Some(param) = ir.params.iter().find(|param| param.index == register) else {
                        continue;
                    };
                    storage.captures.push(Capture {
                        register,
                        piece: piece.clone(),
                        ty: param.ty.clone(),
                        parameter: position,
                        field: None,
                        parts: Vec::new(),
                        direct: false,
                    });
                }
                AbiLocation::Stack(offset) => {
                    let base = offset.checked_sub(i64::try_from(piece.object_offset).ok()?)?;
                    match tail {
                        Some((_, previous)) if previous != base => return None,
                        Some((start, _)) if start <= piece.object_offset => {}
                        _ => tail = Some((piece.object_offset, base)),
                    }
                }
            }
        }
        if let Some((start, base)) = tail {
            storage.objects.push(abi_objects::Object {
                offset: start,
                size: value.size.checked_sub(start)?,
                defined_bits: value
                    .defined_bits
                    .iter()
                    .filter_map(|&(offset, count)| {
                        let end = offset + count;
                        let low = offset.max(start * 8);
                        (low < end).then(|| (low - start * 8, end - low))
                    })
                    .collect(),
                source: abi_objects::Source::Stack(base.checked_add(i64::try_from(start).ok()?)?),
                output: false,
            });
            storage.pointer_parameters.push(Some(position));
        }
    }
    Some((storage, kept, fixed))
}
