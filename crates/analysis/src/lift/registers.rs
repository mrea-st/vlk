//! The general registers of the machines without 32-bit register names, whose
//! 32-bit registers hold a word zero-extended.

use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr};

pub(super) const WORD: u64 = 0xffff_ffff;

pub(super) fn low(value: Expr) -> Expr {
    match value {
        Expr::Const(..) => value.low(32),
        value => Expr::bin(BinOp::And, value, Expr::number(WORD)),
    }
}

/// The low `bytes` of `value`, sign-extended.
pub(super) fn sign_extend(value: Expr, bytes: u8) -> Expr {
    if let Expr::Const(value, _) = value {
        let past = 64 - 8 * u32::from(bytes);
        return Expr::number(((value << past) as i64 >> past) as u64);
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
        _ if offset < 0 => Expr::bin(BinOp::Sub, value, Expr::number(offset.unsigned_abs())),
        _ => Expr::bin(BinOp::Add, value, Expr::number(offset as u64)),
    }
}

/// What a register of `isa` holds: 32 bits of a 32-bit one, but the whole of
/// the stack and frame pointers, which the stack analysis follows.
pub(super) fn read(isa: Isa, index: RegisterIndex) -> Expr {
    let whole = vlk_arch::arch::pointer_bytes(isa) == 8
        || vlk_arch::arch::frame_registers(isa).contains(&index);
    Expr::reg(index, if whole { 64 } else { 32 })
}

/// The value `read` gives, as an operation takes it whose result depends on the
/// bits past a word, as an order, a right shift or a division does: of a
/// register of a 32-bit machine only 32 bits, the stack and frame pointers
/// included, which may hold any number.
pub(super) fn operand(isa: Isa, value: Expr) -> Expr {
    match value {
        Expr::Reg { index, .. } => Expr::reg(index, vlk_arch::arch::pointer_bytes(isa) * 8),
        value => value,
    }
}

/// What the register `index` keeps of `value`: on a 32-bit machine its low 32
/// bits, or the whole of a frame address.
pub(super) fn kept(isa: Isa, index: RegisterIndex, value: Expr) -> Expr {
    if vlk_arch::arch::pointer_bytes(isa) == 8 || is_frame_address(isa, index, &value) {
        value
    } else {
        low(value)
    }
}

/// Whether `value`, written to a 32-bit register, is a frame address: one the
/// stack or frame pointer gives the stack pointer, or the stack pointer gives
/// the frame pointer.
fn is_frame_address(isa: Isa, index: RegisterIndex, value: &Expr) -> bool {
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
