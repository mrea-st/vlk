//! The general registers of the machines without 32-bit register names, whose
//! 32-bit registers hold a word zero-extended.

use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr};

pub(super) const WORD: u64 = 0xffff_ffff;

pub(super) fn low(value: Expr) -> Expr {
    match value {
        Expr::Const(value) => Expr::constant(value & WORD),
        value => Expr::bin(BinOp::And, value, Expr::constant(WORD)),
    }
}

/// The low `bytes` of `value`, sign-extended.
pub(super) fn sign_extend(value: Expr, bytes: u8) -> Expr {
    if let Expr::Const(value) = value {
        let past = 64 - 8 * u32::from(bytes);
        return Expr::constant(((value << past) as i64 >> past) as u64);
    }
    Expr::SignExtend {
        value: Box::new(value),
        width: bytes,
    }
}

/// `value` plus `offset`, a negative one read as a subtraction.
pub(super) fn offset_by(value: Expr, offset: i64) -> Expr {
    match offset {
        0 => value,
        _ if offset < 0 => Expr::bin(BinOp::Sub, value, Expr::constant(offset.unsigned_abs())),
        _ => Expr::bin(BinOp::Add, value, Expr::constant(offset as u64)),
    }
}

/// What a register of `isa` holds: 32 bits of a 32-bit one, but the whole of
/// the stack and frame pointers, which the stack analysis follows.
pub(super) fn read(isa: Isa, index: u16) -> Expr {
    let whole = vlk_arch::arch::pointer_bytes(isa) == 8
        || vlk_arch::arch::frame_registers(isa).contains(&index);
    Expr::reg(index, if whole { 64 } else { 32 })
}

/// Whether `value`, written to a 32-bit register, is a frame address: one the
/// stack or frame pointer gives the stack pointer, or the stack pointer gives
/// the frame pointer.
pub(super) fn is_frame_address(isa: Isa, index: u16, value: &Expr) -> bool {
    let base = match value {
        Expr::Bin { lhs, .. } => lhs.as_ref(),
        value => value,
    };
    let Expr::Reg {
        index: base,
        width: 64,
    } = base
    else {
        return false;
    };
    let frame = vlk_arch::arch::frame_registers(isa);
    let stack = vlk_arch::arch::stack_pointer(isa);
    frame.contains(&index) && frame.contains(base) && (index == stack || *base == stack)
}
