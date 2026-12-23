//! Calls under the 64-bit conventions of functions declared to return a
//! structure, a union or a 16-byte integer: the call passes the words of
//! each argument in the order of the declaration, after the address of a
//! result returned in memory, and leaves the registers of the result.

use vlk_ir::ir::{BinOp, Call, CallOutput, Expr, RegRef, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::Program;
use vlk_types::types::{
    AbiLocation, AbiPiece, CallKind, Convention, Passing, RegisterClass, ValueAbi,
};

pub(super) fn call(program: &Program, stmt: &mut Stmt) {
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
        return;
    };
    let Ok(abi) = &signature.abi else { return };
    let Some(result) = &abi.result else { return };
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
    let returned: Vec<u16> = match &result.passing {
        Passing::Direct(pieces) => pieces
            .iter()
            .filter_map(|piece| match piece.location {
                AbiLocation::Register(register) => Some(register),
                AbiLocation::Stack(_) => None,
            })
            .collect(),
        Passing::Indirect {
            pointer,
            returned_pointer,
        } => {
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
            Expr::Const(offset as u64),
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
        AbiLocation::Register(register)
            if piece.class == Some(RegisterClass::Simd)
                && (piece.bytes == 8 || convention == Convention::Elfv2) =>
        {
            Some(super::pairs32::result_register(
                convention,
                register,
                piece.bytes,
            ))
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
