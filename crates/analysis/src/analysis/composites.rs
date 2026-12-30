//! Calls under the 64-bit conventions of functions declared to take or return a
//! structure, a union or a scalar of 16 bytes: the call
//! passes the words of each argument in the order of the declaration, after
//! the address of a result returned in memory, and leaves the registers of
//! the result. A callee nothing declares is passed and returns the vectors its
//! code shows whole.

use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{BinOp, Call, CallOutput, Expr, RegRef, Stmt};
use vlk_loader::loader::Image;
use vlk_program::program::{Program, Summary, WideValues};
use vlk_types::types::{
    AbiLocation, AbiPiece, CallKind, Convention, Passing, RegisterClass, SignatureAbi, ValueAbi,
};

use crate::analysis::wide_values;

pub(super) fn call(program: &Program, stmt: &mut Stmt, summaries: crate::lift::Summaries<'_>) {
    let Some(call) = stmt.call_mut() else {
        return;
    };
    let Call {
        kind,
        target: Some(target),
        through: None,
        convention,
        args,
        floats_named,
        ..
    } = call
    else {
        return;
    };
    let Some(signature) = crate::analysis::abi::composite_call(program, *target) else {
        if let Some(args) = args
            && let Some(values) = widen(program, &summaries(*target), *target, args)
            && !values.results.is_empty()
        {
            let results = values.results.iter();
            let outputs =
                results.flat_map(|(low, ty)| wide_values::outputs(program.image().isa, *low, ty));
            call.set_outputs(outputs.collect());
        }
        return;
    };
    let Ok(abi) = &signature.abi else { return };
    let unnamed = |values: &[Expr]| {
        if signature.variadic {
            further(
                args.take(),
                values,
                abi.result.as_ref(),
                convention.arguments(),
            )
        } else {
            Vec::new()
        }
    };
    let Some(values) = passed(program.image(), *kind, *convention, abi, unnamed) else {
        return;
    };
    let returned: Vec<RegisterIndex> = match abi.result.as_ref().map(|result| &result.passing) {
        None => Vec::new(),
        Some(Passing::Direct(pieces)) => pieces
            .iter()
            .filter_map(|piece| match piece.location {
                AbiLocation::Register(register) => Some(register),
                AbiLocation::Stack(_) => None,
            })
            .collect(),
        Some(Passing::Indirect {
            returned_pointer, ..
        }) => returned_pointer.iter().copied().collect(),
    };
    *args = Some(values);
    *floats_named = true;
    let outputs = returned
        .into_iter()
        .map(|register| CallOutput {
            register,
            dest: RegRef {
                index: register,
                width: vlk_arch::arch::register_bits(program.image().isa, register),
            },
        })
        .collect();
    call.set_outputs(outputs);
}

/// What a call passes to a function whose parameters and result `abi` places: the words of
/// each parameter, those that `further` adds to them, and the address of a result in memory,
/// before all others or, where it has a register of its own, after them.
pub(super) fn passed(
    image: &Image,
    kind: CallKind,
    convention: Convention,
    abi: &SignatureAbi,
    further: impl FnOnce(&[Expr]) -> Vec<Expr>,
) -> Option<Vec<Expr>> {
    let mut values = Vec::new();
    for argument in &abi.arguments {
        match &argument.passing {
            Passing::Direct(pieces) => {
                for piece in pieces {
                    values.push(piece_value(image, kind, convention, argument, piece)?);
                }
            }
            Passing::Indirect { pointer, .. } => {
                values.push(word(image, kind, convention, *pointer)?);
            }
        }
    }
    values.extend(further(&values));
    if let Some(Passing::Indirect { pointer, .. }) = abi.result.as_ref().map(|value| &value.passing)
    {
        let at = if convention.indirect_result().is_some() {
            values.len()
        } else {
            0
        };
        values.insert(at, word(image, kind, convention, *pointer)?);
    }
    Some(values)
}

/// Those of the arguments counted for a call of a variadic function that its declaration
/// does not name: not the address of `result`, and past the last of `named` in `registers`
/// and on the stack. One left out before a value of two passes nothing.
pub(super) fn further(
    counted: Option<Vec<Expr>>,
    named: &[Expr],
    result: Option<&ValueAbi>,
    registers: &[RegisterIndex],
) -> Vec<Expr> {
    // Those on the stack are loads from the stack pointer or past it.
    let place = |addr: &Expr| match addr {
        Expr::Bin { rhs, .. } => match **rhs {
            Expr::Const(offset, _) => Some(offset),
            _ => None,
        },
        _ => Some(0),
    };
    let mut known = rustc_hash::FxHashSet::default();
    let mut last = None;
    for value in named {
        vlk_ir::ir::visit::collect_reads(value, &mut known);
        let loads = vlk_ir::ir::visit::loads(value).into_iter();
        last = last.max(loads.filter_map(|(addr, _)| place(addr)).max());
    }
    if let Some(Passing::Indirect {
        pointer: AbiLocation::Register(register),
        ..
    }) = result.map(|result| &result.passing)
    {
        known.insert(*register);
    }
    let taken = registers.iter().rposition(|it| known.contains(it));
    known.extend(&registers[..taken.unwrap_or(0)]);
    let mut counted = counted.unwrap_or_default();
    counted.retain(|arg| match arg {
        Expr::Reg { index, .. } => !known.contains(index),
        Expr::Load { addr, .. } => place(addr).is_none_or(|at| Some(at) > last),
        _ => true,
    });
    counted
}

/// Gives each argument that fills a vector register all its slots.
fn widen(
    program: &Program,
    summary: &Summary,
    target: u64,
    args: &mut Vec<Expr>,
) -> Option<std::sync::Arc<WideValues>> {
    let given = &summary.arguments.as_ref()?.values;
    let values = wide_values::of(program, target)?;
    let params = wide_values::parameters(program.image(), summary, &values)?;
    if args.len() != given.len() {
        return None;
    }
    let mut passed = Vec::new();
    for (register, ty, _) in &params {
        if ty.is_quad() || ty.vector_bytes().is_some() {
            let slots = wide_values::slots(program.image().isa, *register, ty);
            passed.extend(slots.into_iter().map(|slot| Expr::reg(slot, 64)));
        } else {
            let at = given.iter().position(|value| {
                matches!(&value.passing, Passing::Direct(pieces)
                    if pieces[0].location == AbiLocation::Register(*register))
            });
            // The summary leaves out a float the callee does not read.
            passed.push(at.map_or_else(|| Expr::reg(*register, 64), |at| args[at].clone()));
        }
    }
    *args = passed;
    Some(values)
}

fn word(
    image: &Image,
    kind: CallKind,
    convention: Convention,
    location: AbiLocation,
) -> Option<Expr> {
    match location {
        AbiLocation::Register(register) => Some(Expr::reg(register, 64)),
        AbiLocation::Stack(offset) => stack_word(image, kind, convention, offset, 8),
    }
}

fn stack_word(
    image: &Image,
    kind: CallKind,
    convention: Convention,
    offset: i64,
    width: u8,
) -> Option<Expr> {
    let offset = kind.stack_offset(image.isa, convention, offset)?;
    Some(Expr::Load {
        addr: Box::new(Expr::bin(
            BinOp::Add,
            Expr::reg(vlk_arch::arch::stack_pointer(image.isa), 64),
            Expr::number(offset as u64),
        )),
        width,
        signed: false,
    })
}

fn piece_value(
    image: &Image,
    kind: CallKind,
    convention: Convention,
    value: &ValueAbi,
    piece: &AbiPiece,
) -> Option<Expr> {
    let big_endian = image.byte_order() == Some(object::Endianness::Big);
    match piece.location {
        // A PowerPC register holds a float as a double.
        AbiLocation::Register(register)
            if piece.class == Some(RegisterClass::Simd)
                && (piece.bytes == 8 || image.isa.powerpc()) =>
        {
            Some(Expr::reg(register, 64))
        }
        AbiLocation::Register(register) if piece.class == Some(RegisterClass::Simd) => {
            Some(Expr::reg(register, piece.bytes as u8 * 8))
        }
        // A big-endian register holds the last word of a structure in its
        // upper bytes.
        AbiLocation::Register(register) if value.aggregate && piece.bytes <= 4 && !big_endian => {
            Some(Expr::reg(register, 32))
        }
        AbiLocation::Stack(offset) if piece.bytes.is_power_of_two() && !big_endian => {
            stack_word(image, kind, convention, offset, piece.bytes as u8)
        }
        // Its slot's word, which a narrow scalar ends.
        AbiLocation::Stack(offset) => {
            stack_word(image, kind, convention, offset.div_euclid(8) * 8, 8)
        }
        AbiLocation::Register(register) => Some(Expr::reg(register, 64)),
    }
}
