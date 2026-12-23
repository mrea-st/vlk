//! The extremes and the class of a float as IEEE 754-2008 has them, computed from
//! registers that hold its bits.

use vlk_ir::ir::{BinOp, Cond, Expr, Operation};
use vlk_types::types::Precision;

/// `then` where `test` is not zero, else `els`.
pub(super) fn choose(test: Expr, then: Expr, els: Expr) -> Expr {
    Expr::select(Cond::Ne, 64, test, Expr::number(0), then, els)
}

/// The fraction bits of a precision, and the ones of its exponent.
pub(super) fn layout(p: Precision) -> (u64, u64) {
    match p {
        Precision::Single => (23, 0xff),
        Precision::Double => (52, 0x7ff),
    }
}

pub(super) fn nan(p: Precision, value: &Expr) -> Expr {
    Expr::apply(
        Operation::FloatUnordered(p),
        vec![value.clone(), value.clone()],
    )
}

pub(super) fn default_nan(p: Precision) -> Expr {
    Expr::number(match p {
        Precision::Single => 0x7fc0_0000,
        Precision::Double => 0x7ff8_0000_0000_0000,
    })
}

/// The one of `values` whose key is the smaller or the larger, or `same` where
/// neither key is less than the other.
pub(super) fn by_key(
    p: Precision,
    larger: bool,
    keys: [&Expr; 2],
    values: [&Expr; 2],
    same: Expr,
) -> Expr {
    let less =
        |x: &Expr, y: &Expr| Expr::apply(Operation::FloatLess(p), vec![x.clone(), y.clone()]);
    let [a, b] = keys;
    let [first, second] = if larger {
        [values[1], values[0]]
    } else {
        values
    };
    choose(
        less(a, b),
        first.clone(),
        choose(less(b, a), second.clone(), same),
    )
}

/// The smaller or the larger of two numbers; of the two zeros the negative one is
/// the smaller.
pub(super) fn extreme(p: Precision, larger: bool, a: &Expr, b: &Expr) -> Expr {
    // Equal operands differ at most in the sign of a zero.
    let equal = Expr::bin(
        if larger { BinOp::And } else { BinOp::Or },
        a.clone(),
        b.clone(),
    );
    by_key(p, larger, [a, b], [a, b], equal)
}

/// `ordered` where `a` and `b` are both numbers: a NaN loses to a number, and two
/// give the default one.
pub(super) fn unless_nan(p: Precision, a: Expr, b: Expr, ordered: Expr) -> Expr {
    choose(
        nan(p, &a),
        choose(nan(p, &b), default_nan(p), b.clone()),
        choose(nan(p, &b), a, ordered),
    )
}

/// The class of a float as one bit. `bits` numbers those of the negative infinity,
/// normal, subnormal and zero, of the positive zero, subnormal, normal and infinity,
/// and of the signaling and the quiet NaN.
pub(super) fn class(p: Precision, value: &Expr, bits: [u8; 10]) -> Expr {
    let (fraction_bits, exponent_ones) = layout(p);
    let field = |shift: u64, mask: u64| {
        Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Shr, value.clone(), Expr::number(shift)),
            Expr::number(mask),
        )
    };
    let sign = field(
        fraction_bits + if p == Precision::Single { 8 } else { 11 },
        1,
    );
    let exponent = field(fraction_bits, exponent_ones);
    let fraction = field(0, (1 << fraction_bits) - 1);
    let quiet = field(fraction_bits - 1, 1);
    let is = |field: &Expr, constant: u64| {
        Expr::holds(Cond::Eq, 64, field.clone(), Expr::number(constant))
    };
    let bit = |class: usize| Expr::number(1u64 << bits[class]);
    let signed = |negative: usize| choose(sign.clone(), bit(negative), bit(7 - negative));
    choose(
        is(&exponent, exponent_ones),
        choose(is(&fraction, 0), signed(0), choose(quiet, bit(9), bit(8))),
        choose(
            is(&exponent, 0),
            choose(is(&fraction, 0), signed(3), signed(2)),
            signed(1),
        ),
    )
}
