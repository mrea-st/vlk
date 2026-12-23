//! The dot product of pairs of bfloats, added to singles.

use iced_x86::OpKind;
use vlk_ir::ir::{BinOp, Cond};

use super::super::{Expr, Lifter, Mnemonic, Operation, Precision};
use super::form::{Form, lane, packed};
use crate::lift::lanes::flushed;

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    if form.ins.mnemonic() != Mnemonic::Vdpbf16ps {
        return None;
    }
    let sums = form.read(0)?;
    let first = form.read_each(lifter, 1, 32)?;
    let mut second = form.read_each(lifter, 2, 32)?;
    if form.ins.op_kind(2) == OpKind::Memory && form.mask.is_none() {
        second = second
            .into_iter()
            .map(|slot| form.hold(lifter, slot))
            .collect();
    }
    let added = |sums: &[Expr], single: fn(Expr) -> Expr| {
        let lanes = (0..2 * form.parts)
            .map(|index| {
                let [a, b] = [&first, &second].map(|slots| single(lane(slots, index, 32)));
                sum(a, b, lane(sums, index, 32))
            })
            .collect();
        packed(lanes, 32)
    };
    // A bfloat is the upper half of a single.
    let upper = |pair| Expr::bin(BinOp::And, pair, Expr::number(0xffff_0000));
    let lower = |pair| {
        let low = Expr::bin(BinOp::And, pair, Expr::number(0xffff));
        Expr::bin(BinOp::Shl, low, Expr::number(16))
    };
    let sums: Vec<Expr> = added(&sums, upper)
        .into_iter()
        .map(|slot| form.hold(lifter, slot))
        .collect();
    form.write(lifter, added(&sums, lower), 32)
}

/// The product of two bfloats, given as singles, added to a single, rounded once to nearest,
/// ties to even. Subnormal operands count as zeros, and so does a result that is below the
/// normal singles when it is rounded as if the exponent had no bound.
fn sum(a: Expr, b: Expr, addend: Expr) -> Expr {
    use Precision::{Double, Single};
    // Halfway between the least normal single and the number before it with as many digits.
    const LEAST: u64 = 0x380f_ffff_f000_0000;
    let and = |value, bits| Expr::bin(BinOp::And, value, Expr::number(bits));
    let args = [a, b, addend].map(flushed);
    let rounded = Expr::apply(Operation::FloatMulAdd(Single), args.to_vec());
    let widen = Operation::FloatConvert {
        from: Single,
        to: Double,
    };
    // The product has sixteen digits, so a sum other than the bound is too far from it for a
    // double to be rounded there.
    let sum = Expr::apply(
        Operation::FloatMulAdd(Double),
        args.map(|value| Expr::apply(widen, vec![value])).to_vec(),
    );
    Expr::select(
        Cond::Cc,
        64,
        and(sum, u64::MAX >> 1),
        Expr::number(LEAST),
        and(rounded.clone(), 0x8000_0000),
        rounded,
    )
}
