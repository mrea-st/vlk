//! Calls under the 64-bit conventions of functions declared to return a
//! structure or a union, or to take or return a scalar of 16 bytes: the call
//! passes the words of each argument in the order of the declaration, after
//! the address of a result returned in memory, and leaves the registers of
//! the result. A callee nothing declares is passed and returns what its code
//! shows of 16 bytes in vector registers in both halves.

use vlk_ir::ir::{BinOp, Call, CallOutput, Expr, RegRef, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::{Program, Summary};
use vlk_types::types::{
    AbiLocation, AbiPiece, CallKind, Convention, Passing, RegisterClass, ValueAbi,
};

use crate::analysis::wide_values;

pub(super) fn call(program: &Program, stmt: &mut Stmt, summaries: super::Summaries<'_>) {
    let StmtKind::Call(Call {
        kind,
        target: Some(target),
        through: None,
        convention,
        args,
        floats_named,
        outputs,
        clobbers,
        ..
    }) = &mut stmt.kind
    else {
        return;
    };
    let Some(signature) = crate::analysis::abi::composite_result(program, *target) else {
        if let Some(args) = args
            && let Some(register) = widen(program, &summaries(*target), *target, args)
        {
            *outputs = wide_values::halves(program.image().isa, register);
            if let Some(clobbers) = clobbers {
                for output in outputs.iter() {
                    clobbers.insert(output.register);
                }
            }
        }
        return;
    };
    let Ok(abi) = &signature.abi else { return };
    let mut values = Vec::new();
    for argument in &abi.arguments {
        let passed: Option<Vec<Expr>> = match &argument.passing {
            Passing::Direct(pieces) => pieces
                .iter()
                .map(|piece| piece_value(program.image(), *kind, *convention, argument, piece))
                .collect(),
            Passing::Indirect { pointer, .. } => {
                word(program.image(), *kind, *convention, *pointer).map(|value| vec![value])
            }
        };
        let Some(passed) = passed else { return };
        values.extend(passed);
    }
    let returned: Vec<u16> = match abi.result.as_ref().map(|result| &result.passing) {
        None => Vec::new(),
        Some(Passing::Direct(pieces)) => pieces
            .iter()
            .filter_map(|piece| match piece.location {
                AbiLocation::Register(register) => Some(register),
                AbiLocation::Stack(_) => None,
            })
            .collect(),
        Some(Passing::Indirect {
            pointer,
            returned_pointer,
        }) => {
            let Some(address) = word(program.image(), *kind, *convention, *pointer) else {
                return;
            };
            let at = if convention.indirect_result().is_some() {
                values.len()
            } else {
                0
            };
            values.insert(at, address);
            returned_pointer.iter().copied().collect()
        }
    };
    *args = Some(values);
    *floats_named = true;
    if let Some(clobbers) = clobbers {
        for register in &returned {
            clobbers.insert(*register);
        }
    }
    *outputs = returned
        .into_iter()
        .map(|register| CallOutput {
            register,
            dest: RegRef {
                index: register,
                width: vlk_arch::arch::register_bits(program.image().isa, register),
            },
        })
        .collect();
}

/// Gives each argument of 16 bytes in a vector register its upper half. The register the
/// call returns such a value in.
fn widen(program: &Program, summary: &Summary, target: u64, args: &mut Vec<Expr>) -> Option<u16> {
    let given = &summary.arguments.as_ref()?.values;
    let values = wide_values::of(program, target)?;
    let params = wide_values::parameters(program.image(), summary, &values)?;
    if args.len() != given.len() {
        return None;
    }
    let mut passed = Vec::new();
    for (register, ty, _) in &params {
        if ty.is_quad() || ty.is_vector() {
            let upper = wide_values::upper_half(program.image().isa, *register);
            passed.extend([*register, upper].map(|half| Expr::reg(half, 64)));
        } else {
            let at = given.iter().position(|value| {
                matches!(&value.passing, Passing::Direct(pieces)
                    if pieces[0].location == AbiLocation::Register(*register))
            })?;
            passed.push(args[at].clone());
        }
    }
    *args = passed;
    values.result.as_ref().map(|(register, _)| *register)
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
