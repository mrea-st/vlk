//! The BMI1 and BMI2 instructions and `movbe`, which name their destination apart from
//! their sources.

use super::{
    BinOp, Cond, Expr, Flags, Instruction, Lifter, Mnemonic, Operation, RDX, hold, operand,
    operand_width, write_operand,
};
use crate::lift::flags::{ADJUST, OVERFLOW, PARITY, SIGN};
use vlk_ir::ir::semantics::mask;

pub(super) fn lift(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    let width = operand_width(instruction, 0)?;
    let bits = u64::from(width);
    let one = || Expr::constant(1);
    let zero = || Expr::constant(0);
    let binary = |op, lhs: &Expr, rhs: &Expr| Expr::bin(op, lhs.clone(), rhs.clone());
    let value = match instruction.mnemonic() {
        Mnemonic::Andn => {
            let (kept, source) = (operand(instruction, 1)?, operand(instruction, 2)?);
            let inverted = Expr::bin(BinOp::Xor, kept, Expr::constant(mask(u32::from(width))));
            let value = Expr::bin(BinOp::And, inverted, source);
            let flags = Flags::logic_at(value.clone(), u32::from(width));
            lifter.set_flags(flags.without(PARITY | ADJUST));
            value
        }
        // The lowest one alone, everything up to it, and all but it. Only `blsi` sets
        // the carry for a source that has one.
        Mnemonic::Blsi | Mnemonic::Blsmsk | Mnemonic::Blsr => {
            let source = operand(instruction, 1)?;
            let below = binary(BinOp::Sub, &source, &one());
            let (value, carry) = match instruction.mnemonic() {
                Mnemonic::Blsi => (
                    Expr::bin(
                        BinOp::And,
                        binary(BinOp::Sub, &zero(), &source),
                        source.clone(),
                    ),
                    Cond::Ne,
                ),
                Mnemonic::Blsmsk => (Expr::bin(BinOp::Xor, below, source.clone()), Cond::Eq),
                _ => (Expr::bin(BinOp::And, below, source.clone()), Cond::Eq),
            };
            let carry = Expr::truth(carry, source, zero());
            result(lifter, instruction, value, carry);
            return Some(());
        }
        // Bytes 0 and 1 of the control give the field's start and length; bits past
        // the source are zero.
        Mnemonic::Bextr => {
            let (source, control) = (operand(instruction, 1)?, operand(instruction, 2)?);
            let start = binary(BinOp::And, &control, &Expr::constant(0xff));
            let length = Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Shr, control, Expr::constant(8)),
                Expr::constant(0xff),
            );
            let shifted = below(&start, bits, binary(BinOp::Shr, &source, &start), zero());
            let field = low_bits(shifted, &length, bits);
            let flags = Flags::logic_at(field.clone(), u32::from(width));
            lifter.set_flags(flags.without(SIGN | PARITY | ADJUST));
            field
        }
        Mnemonic::Bzhi => {
            let (source, index) = (operand(instruction, 1)?, operand(instruction, 2)?);
            let index = Expr::bin(BinOp::And, index, Expr::constant(0xff));
            let carry = Expr::truth(Cond::Cs, index.clone(), Expr::constant(bits));
            result(lifter, instruction, low_bits(source, &index, bits), carry);
            return Some(());
        }
        Mnemonic::Pext | Mnemonic::Pdep => {
            let op = if instruction.mnemonic() == Mnemonic::Pext {
                Operation::GatherBits
            } else {
                Operation::ScatterBits
            };
            let (source, chosen) = (operand(instruction, 1)?, operand(instruction, 2)?);
            Expr::apply(op, vec![source, chosen])
        }
        Mnemonic::Shlx | Mnemonic::Shrx | Mnemonic::Sarx => {
            let op = match instruction.mnemonic() {
                Mnemonic::Shlx => BinOp::Shl,
                Mnemonic::Shrx => BinOp::Shr,
                _ => BinOp::Sar,
            };
            let (source, count) = (operand(instruction, 1)?, operand(instruction, 2)?);
            Expr::bin(
                op,
                source,
                Expr::bin(BinOp::And, count, Expr::constant(bits - 1)),
            )
        }
        Mnemonic::Rorx => {
            let (source, count) = (operand(instruction, 1)?, operand(instruction, 2)?);
            super::rotate(source, count, width, true)
        }
        // The low half goes to the second operand and the high half, last, to the first.
        Mnemonic::Mulx => {
            let (a, b) = (Lifter::read_reg(RDX, width), operand(instruction, 2)?);
            let (low, high) = if width == 64 {
                (binary(BinOp::Mul, &a, &b), Expr::bin(BinOp::MulHigh, a, b))
            } else {
                let product = Expr::bin(BinOp::Mul, a, b);
                let high = binary(BinOp::Shr, &product, &Expr::constant(bits));
                (product, high)
            };
            let high = hold(lifter, high);
            write_operand(lifter, instruction, 1, low);
            high
        }
        Mnemonic::Movbe => {
            let source = operand(instruction, 1)?;
            super::reverse_bytes(source, width, width / 8)
        }
        _ => return None,
    };
    write_operand(lifter, instruction, 0, value);
    Some(())
}

/// Writes `value` with the zero and sign flags of it, the carry given and the overflow
/// clear.
fn result(lifter: &mut Lifter, instruction: &Instruction, value: Expr, carry: Expr) {
    let width = operand_width(instruction, 0).map_or(64, u32::from);
    let value = if width < 64 {
        Expr::bin(BinOp::And, value, Expr::constant(mask(width)))
    } else {
        value
    };
    let clear = Flags::overflow(Expr::constant(0));
    let flags = Flags::shift(value.clone(), carry).without(PARITY | ADJUST);
    lifter.set_flags(flags.keeping(OVERFLOW, Some(&clear)));
    write_operand(lifter, instruction, 0, value);
}

/// `then` where the byte `index` is below `bits`, and `els` elsewhere.
fn below(index: &Expr, bits: u64, then: Expr, els: Expr) -> Expr {
    Expr::Select {
        cond: Cond::Cc,
        lhs: Box::new(index.clone()),
        rhs: Box::new(Expr::constant(bits)),
        then: Box::new(then),
        els: Box::new(els),
    }
}

/// The low `count` bits of `value`, all of them where `count` is at least `bits`.
fn low_bits(value: Expr, count: &Expr, bits: u64) -> Expr {
    let ones = Expr::bin(
        BinOp::Sub,
        Expr::bin(BinOp::Shl, Expr::constant(1), count.clone()),
        Expr::constant(1),
    );
    let kept = Expr::bin(BinOp::And, value.clone(), ones);
    below(count, bits, kept, value)
}
