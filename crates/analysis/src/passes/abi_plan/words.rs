//! The storage of a signature on a target of 32-bit words, where the analysis
//! has already given each register a value arrives in a parameter of its
//! own: a scalar keeps that parameter and each register word of an
//! aggregate is captured from the logical parameter.

use vlk_ir::ir::{FunctionIr, PARAMETER_BASE};
use vlk_types::types::{AbiLocation, Param, Passing, ValueAbi};

use super::{Capture, Fixed, Home, Storage};

pub(super) fn storage(
    ir: &FunctionIr,
    arguments: &[ValueAbi],
    homes: &[Home],
) -> Option<(Storage, Vec<Param>, Vec<Fixed>)> {
    let mut storage = Storage::default();
    let mut kept = Vec::new();
    let mut fixed = Vec::new();
    for (position, value) in arguments.iter().enumerate() {
        let pieces = match &value.passing {
            Passing::Direct(pieces) => pieces,
            Passing::Indirect { pointer, .. } => {
                storage.objects.push(super::in_memory(value, *pointer));
                storage.pointer_parameters.push(Some(position));
                continue;
            }
        };
        if !value.aggregate {
            let found = match pieces.as_slice() {
                [piece] => match piece.location {
                    AbiLocation::Register(index) => ir
                        .declaration
                        .params
                        .iter()
                        .find(|param| param.index == index)
                        .map(|param| Some(param.clone())),
                    AbiLocation::Stack(_) => ir
                        .declaration
                        .stack_params
                        .iter()
                        .find(|param| param.position == position)
                        .map(|_| None),
                },
                [first, _] => match first.location {
                    AbiLocation::Register(index) => ir
                        .declaration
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
        for piece in pieces {
            match piece.location {
                AbiLocation::Register(register) => {
                    // A word the body never reads has no parameter.
                    let Some(param) = ir
                        .declaration
                        .params
                        .iter()
                        .find(|param| param.index == register)
                    else {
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
                        extension: None,
                        float: None,
                    });
                }
                AbiLocation::Stack(_) => {}
            }
        }
        if let Some(tail) = super::stack_tail(
            value,
            pieces,
            homes.iter().any(|home| home.parameter == position),
        )? {
            storage.objects.push(tail);
            storage.pointer_parameters.push(Some(position));
        }
    }
    Some((storage, kept, fixed))
}
