use super::{
    BinOp, Cond, Expr, FlagUpdate, Flags, Lifter, Operand, Operation, RegRef, SizeCode, Stmt, a64,
};
use vlk_ir::ir::semantics::mask;

#[cfg(test)]
mod smt_tests;

pub(super) fn extend_shift(
    style: a64::ShiftStyle,
    amount: u64,
    value: Expr,
    size: SizeCode,
) -> Expr {
    use a64::ShiftStyle as S;
    let width = register_bits(size);
    let amount = Expr::constant(amount);
    let zero_extended = |value, bits| Expr::bin(BinOp::And, value, Expr::constant(mask(bits)));
    let sign_extended = |value, width| Expr::SignExtend {
        value: Box::new(value),
        width,
    };
    let (op, value) = match style {
        S::LSL => (BinOp::Shl, value),
        S::LSR => (BinOp::Shr, value),
        S::ASR => (BinOp::Sar, value),
        S::ROR => {
            let rotated = super::rotate(value, amount, width, true);
            return match size {
                SizeCode::X => rotated,
                SizeCode::W => zero_extended(rotated, 32),
            };
        }
        S::UXTB => (BinOp::Shl, zero_extended(value, 8)),
        S::UXTH => (BinOp::Shl, zero_extended(value, 16)),
        S::UXTW => (BinOp::Shl, zero_extended(value, 32)),
        S::UXTX => (BinOp::Shl, value),
        S::SXTB => (BinOp::Shl, sign_extended(value, 1)),
        S::SXTH => (BinOp::Shl, sign_extended(value, 2)),
        S::SXTW => (BinOp::Shl, sign_extended(value, 4)),
        S::SXTX => (BinOp::Shl, sign_extended(value, 8)),
    };
    Expr::bin(op, value, amount)
}

fn register_bits(size: SizeCode) -> u8 {
    match size {
        SizeCode::X => 64,
        SizeCode::W => 32,
    }
}

pub(super) fn register_width(operand: Operand) -> Option<u8> {
    match operand {
        Operand::Register(size, _) | Operand::RegisterOrSP(size, _) => Some(register_bits(size)),
        _ => None,
    }
}

/// The register an instruction writes; none for the zero register.
pub(super) fn destination(operand: Operand) -> Option<RegRef> {
    match operand {
        Operand::Register(_, 31) => None,
        Operand::Register(size, index) | Operand::RegisterOrSP(size, index) => Some(RegRef {
            index,
            width: register_bits(size),
        }),
        _ => None,
    }
}

/// An operation of two operands, the second inverted for `bic`, `orn` and `eon`.
pub(super) fn lift_alu(
    lifter: &mut Lifter,
    ops: [Operand; 4],
    op: BinOp,
    inverted: bool,
    flags: FlagUpdate,
) -> Option<()> {
    let width = register_width(ops[0])?;
    let lhs = lifter.operand(ops[1], width)?;
    let mut rhs = lifter.operand(ops[2], width)?;
    if inverted {
        rhs = Expr::bin(BinOp::Xor, rhs, Expr::constant(u64::MAX));
    }
    let value = Expr::bin(op, lhs.clone(), rhs.clone());
    if matches!(flags, FlagUpdate::Set) {
        lifter.out.set_flags(Some(match op {
            BinOp::Add => Flags::sum(lhs, rhs),
            BinOp::And => Flags::logic_at(value.clone(), u32::from(width)),
            _ => Flags::difference(lhs, rhs),
        }));
    }
    lifter.put(ops[0], value)
}

pub(super) fn lift_mul_high(lifter: &mut Lifter, ops: [Operand; 4], op: BinOp) -> Option<()> {
    let (a, b) = (lifter.operand(ops[1], 64)?, lifter.operand(ops[2], 64)?);
    lifter.put(ops[0], Expr::bin(op, a, b))
}

/// The operands of a product: as wide as the result, or 32 bits extended to it.
#[derive(Clone, Copy)]
pub(super) enum Factors {
    Whole,
    Unsigned,
    Signed,
}

/// `madd` and its relatives: the last operand and the product of the other two
/// added, or the product subtracted from it.
pub(super) fn lift_multiply(
    lifter: &mut Lifter,
    ops: [Operand; 4],
    factors: Factors,
    subtract: bool,
) -> Option<()> {
    let width = register_width(ops[0])?;
    let factor = |operand| {
        let value = match factors {
            Factors::Whole => return lifter.operand(operand, width),
            Factors::Unsigned | Factors::Signed => lifter.operand(operand, 32)?,
        };
        Some(match factors {
            Factors::Signed => Expr::SignExtend {
                value: Box::new(value),
                width: 4,
            },
            _ => value,
        })
    };
    let product = Expr::bin(BinOp::Mul, factor(ops[1])?, factor(ops[2])?);
    let base = lifter.operand(ops[3], width)?;
    let value = if subtract {
        Expr::bin(BinOp::Sub, base, product)
    } else {
        Expr::bin(BinOp::Add, product, base)
    };
    lifter.put(ops[0], value)
}

/// `extr`: the register pair `rn:rm` shifted right by `lsb`, which with
/// `rn` equal to `rm` is `ror`.
pub(super) fn lift_extract(lifter: &mut Lifter, ops: [Operand; 4]) -> Option<()> {
    let width = register_width(ops[0])?;
    let high = lifter.operand(ops[1], width)?;
    let low = lifter.operand(ops[2], width)?;
    let width = u64::from(width);
    let lsb = immediate(ops[3])? % width;
    let value = if lsb == 0 {
        low
    } else {
        Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::Shr, low, Expr::constant(lsb)),
            Expr::bin(BinOp::Shl, high, Expr::constant(width - lsb)),
        )
    };
    lifter.put(ops[0], value)
}

/// `rev`, `rev16` and `rev32`: the bytes reversed within each `chunk` bytes.
pub(super) fn lift_reverse(
    lifter: &mut Lifter,
    ops: [Operand; 4],
    chunk: Option<u8>,
) -> Option<()> {
    let width = register_width(ops[0])?;
    let value = lifter.operand(ops[1], width)?;
    let chunk = chunk.unwrap_or(width / 8);
    lifter.put(ops[0], super::reverse_bytes(value, width, chunk))
}

/// `clz`, `cls` and `rbit`. Leading sign bits are the leading zeros of the
/// value with each bit compared to the one above it, less the sign itself.
pub(super) fn lift_count(
    lifter: &mut Lifter,
    ops: [Operand; 4],
    opcode: a64::Opcode,
) -> Option<()> {
    let bits = register_width(ops[0])?;
    let value = lifter.operand(ops[1], bits)?;
    let count = |op, value| Expr::apply(op, vec![value]);
    let result = match opcode {
        a64::Opcode::CLZ => count(Operation::CountLeadingZeros(bits), value),
        a64::Opcode::RBIT => count(Operation::ReverseBits(bits), value),
        a64::Opcode::CLS => {
            let neighbours = Expr::bin(
                BinOp::Xor,
                value.clone(),
                Expr::bin(BinOp::Sar, value, Expr::constant(1)),
            );
            Expr::bin(
                BinOp::Sub,
                count(Operation::CountLeadingZeros(bits), neighbours),
                Expr::constant(1),
            )
        }
        _ => return None,
    };
    lifter.put(ops[0], result)
}

/// `ccmp` and `ccmn`: compare (or add, for `ccmn`) when the condition holds,
/// and otherwise set the flags to the immediate.
pub(super) fn lift_conditional_compare(
    lifter: &mut Lifter,
    ops: [Operand; 4],
    sum: bool,
) -> Option<()> {
    let earlier = lifter.earlier_condition(ops[3]);
    let width = register_width(ops[0])?;
    let (a, b) = (
        lifter.operand(ops[0], width)?,
        lifter.operand(ops[1], width)?,
    );
    let nzcv = immediate(ops[2])?;
    let compare = if sum {
        Flags::sum(a, b)
    } else {
        Flags::difference(a, b)
    };
    lifter.out.set_flags(compare.chosen_by(earlier, nzcv as u8));
    Some(())
}

/// `adc`, `sbc` and their flag-setting forms: a sum with the carry, or a
/// difference less its complement.
pub(super) fn lift_with_carry(
    lifter: &mut Lifter,
    ops: [Operand; 4],
    subtract: bool,
    flags: FlagUpdate,
) -> Option<()> {
    let width = register_width(ops[0])?;
    let (a, b) = (
        lifter.operand(ops[1], width)?,
        lifter.operand(ops[2], width)?,
    );
    let carry = lifter
        .test(Cond::Cs)
        .select(Expr::constant(1), Expr::constant(0));
    let Some(carry) = carry else {
        if matches!(flags, FlagUpdate::Set) {
            lifter.out.set_flags(None);
        }
        lifter
            .out
            .stmts
            .push(Stmt::unsupported("carry not modelled here"));
        return Some(());
    };
    // The carry may read registers that keep the earlier flags' operands,
    // which keeping the new flags' operands overwrites.
    let carry = lifter.hold(carry);
    let value = if subtract {
        let borrow = Expr::bin(BinOp::Xor, carry.clone(), Expr::constant(1));
        Expr::bin(
            BinOp::Sub,
            Expr::bin(BinOp::Sub, a.clone(), b.clone()),
            borrow,
        )
    } else {
        Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Add, a.clone(), b.clone()),
            carry.clone(),
        )
    };
    if matches!(flags, FlagUpdate::Set) {
        lifter.out.set_flags(Some(if subtract {
            Flags::subtract_with_carry(a, b, carry)
        } else {
            let bits = u32::from(width);
            let result = match width {
                64 => &value,
                _ => &Expr::bin(BinOp::And, value.clone(), Expr::constant(mask(bits))),
            };
            super::flags::add_with_carry(&a, &b, carry, result, bits)
        }));
    }
    // The zero register as destination keeps only the flags, as
    // `sbcs xzr` after a compare of the lower words does.
    lifter.put(ops[0], value)
}

/// `bfm`: bits of the source replace a field of the destination, which
/// keeps its other bits (`bfi`, `bfxil`).
pub(super) fn lift_bitfield_insert(lifter: &mut Lifter, ops: [Operand; 4]) -> Option<()> {
    let bits = register_width(ops[0])?;
    let old = lifter.operand(ops[0], bits)?;
    let source = lifter.operand(ops[1], bits)?;
    let width = u64::from(bits);
    let (immr, imms) = (
        immediate(ops[2])? & (width - 1),
        immediate(ops[3])? & (width - 1),
    );
    // `imms >= immr` moves bits immr..=imms to the bottom; otherwise the low
    // imms + 1 bits move up to width - immr.
    let (field, from, to) = if imms >= immr {
        (imms - immr + 1, immr, 0)
    } else {
        (imms + 1, 0, width - immr)
    };
    let ones = mask(field as u32);
    let moved = Expr::bin(
        BinOp::Shl,
        Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Shr, source, Expr::constant(from)),
            Expr::constant(ones),
        ),
        Expr::constant(to),
    );
    let kept = Expr::bin(
        BinOp::And,
        old,
        Expr::constant(!(ones << to) & mask(u32::from(bits))),
    );
    lifter.put(ops[0], Expr::bin(BinOp::Or, kept, moved))
}

pub(super) fn immediate(operand: Operand) -> Option<u64> {
    match operand {
        Operand::Immediate(value) => Some(value.into()),
        Operand::Imm16(value) => Some(value.into()),
        Operand::Imm64(value) => Some(value),
        Operand::ImmShift(value, shift) => Some(u64::from(value) << shift),
        _ => None,
    }
}

pub(super) fn lift_mov(lifter: &mut Lifter, ops: [Operand; 4], invert: bool) -> Option<()> {
    let width = register_width(ops[0])?;
    let value = immediate(ops[1])?;
    let value = if invert {
        !value & mask(width.into())
    } else {
        value
    };
    lifter.put(ops[0], Expr::constant(value))
}

pub(super) fn lift_movk(lifter: &mut Lifter, ops: [Operand; 4]) -> Option<()> {
    let width = register_width(ops[0])?;
    let (value, shift) = match ops[1] {
        Operand::ImmShift(value, shift) => (u64::from(value), shift),
        Operand::Immediate(value) => (value.into(), 0),
        _ => return None,
    };
    let keep = Expr::bin(
        BinOp::And,
        lifter.operand(ops[0], width)?,
        Expr::constant(!(0xffff_u64 << shift) & mask(width.into())),
    );
    let inserted = Expr::constant(value << shift);
    lifter.put(ops[0], Expr::bin(BinOp::Or, keep, inserted))
}

/// `ubfm` and `sbfm`. With `imms >= immr` bits `immr..=imms` go to the bottom (`ubfx`,
/// `sbfx`, `sxtw`, a shift right where they reach the top), otherwise the low
/// `imms + 1` bits go to `width - immr` (`ubfiz`, `sbfiz`, a shift left where they do).
pub(super) fn lift_bitfield(lifter: &mut Lifter, ops: [Operand; 4], signed: bool) -> Option<()> {
    let bits = register_width(ops[0])?;
    let source = lifter.operand(ops[1], bits)?;
    let width = u64::from(bits);
    let (immr, imms) = (
        immediate(ops[2])? & (width - 1),
        immediate(ops[3])? & (width - 1),
    );
    let value = if imms == width - 1 {
        let op = if signed { BinOp::Sar } else { BinOp::Shr };
        Expr::bin(op, source, Expr::constant(immr))
    } else if imms + 1 == immr {
        Expr::bin(BinOp::Shl, source, Expr::constant(width - immr))
    } else if imms >= immr {
        let low = Expr::bin(BinOp::Shr, source, Expr::constant(immr));
        field(low, imms - immr + 1, width, signed)
    } else {
        Expr::bin(
            BinOp::Shl,
            field(source, imms + 1, width, signed),
            Expr::constant(width - immr),
        )
    };
    lifter.put(ops[0], value)
}

/// The low `bits` of `value`, extended to `width`.
fn field(value: Expr, bits: u64, width: u64, signed: bool) -> Expr {
    if !signed {
        return Expr::bin(BinOp::And, value, Expr::constant(mask(bits as u32)));
    }
    if matches!(bits, 8 | 16 | 32) {
        return Expr::SignExtend {
            value: Box::new(value),
            width: (bits / 8) as u8,
        };
    }
    let up = Expr::constant(width - bits);
    Expr::bin(BinOp::Sar, Expr::bin(BinOp::Shl, value, up.clone()), up)
}

/// A shift by a register, which counts modulo the width; `None` rotates right.
pub(super) fn lift_variable_shift(
    lifter: &mut Lifter,
    ops: [Operand; 4],
    op: Option<BinOp>,
) -> Option<()> {
    let width = register_width(ops[0])?;
    let value = lifter.operand(ops[1], width)?;
    let amount = Expr::bin(
        BinOp::And,
        lifter.operand(ops[2], width)?,
        Expr::constant(u64::from(width) - 1),
    );
    let value = match op {
        Some(op) => Expr::bin(op, value, amount),
        None => super::rotate(value, amount, width, true),
    };
    lifter.put(ops[0], value)
}

/// `csel`, `csinc`, `csinv` and `csneg`: the first operand where the condition holds,
/// otherwise the second as it is, plus one, inverted or negated.
pub(super) fn lift_conditional_select(
    lifter: &mut Lifter,
    ops: [Operand; 4],
    opcode: a64::Opcode,
) -> Option<()> {
    let width = register_width(ops[0])?;
    let Operand::ConditionCode(code) = ops[3] else {
        return None;
    };
    let then = lifter.operand(ops[1], width)?;
    let other = lifter.operand(ops[2], width)?;
    let ones = Expr::constant(mask(width.into()));
    let els = match opcode {
        a64::Opcode::CSEL => other,
        a64::Opcode::CSINC => Expr::bin(BinOp::Add, other, Expr::constant(1)),
        a64::Opcode::CSINV => Expr::bin(BinOp::Xor, other, ones),
        a64::Opcode::CSNEG => Expr::bin(BinOp::Sub, Expr::constant(0), other),
        _ => return None,
    };
    let test = lifter.test_code(code);
    let Some(dest) = destination(ops[0]) else {
        return Some(());
    };
    // `cset` encodes the inverted condition with zero as the true value;
    // swap back so the condition matches the comparison.
    if opcode != a64::Opcode::CSEL && then == Expr::Const(0) && els != Expr::Const(0) {
        lifter.select(dest, test.invert(), els, then);
    } else {
        lifter.select(dest, test, then, els);
    }
    Some(())
}
