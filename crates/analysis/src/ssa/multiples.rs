//! Multiples of a term by constants.

use vlk_ir::ir::visit::low_bits;
use vlk_ir::ir::{BinOp, Expr};

/// `x` without a mask to 32 bits it does not need: a value that already
/// fits.
pub(crate) fn low32(expr: &Expr) -> &Expr {
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) && fits32(lhs) => lhs,
        other => other,
    }
}

pub(crate) fn fits32(expr: &Expr) -> bool {
    crate::ssa::ranges::of(expr).hi <= 0xffff_ffff
}

/// What gives the low 32 bits of `expr`, also under extensions from them.
pub(crate) fn word_source(expr: &Expr) -> &Expr {
    match low_bits(expr, 32) {
        Expr::SignExtend { value, width: 4.. } => word_source(value),
        low => low,
    }
}

/// The term `expr` is a constant multiple of, and the constant; where only
/// the low 32 bits count, `word`, through masks to them and extensions.
pub(crate) fn multiple(expr: &Expr, word: bool) -> (&Expr, u64) {
    if word {
        let low = word_source(expr);
        if !std::ptr::eq(low, expr) {
            return multiple(low, word);
        }
    } else if !std::ptr::eq(low32(expr), expr) {
        return multiple(low32(expr), word);
    }
    let Expr::Bin { op, lhs, rhs, .. } = expr else {
        return (expr, 1);
    };
    let (value, factor) = match (op, lhs.as_ref(), rhs.as_ref()) {
        (BinOp::Mul, value, Expr::Const(factor, _))
        | (BinOp::Mul, Expr::Const(factor, _), value) => (value, *factor),
        (BinOp::Shl, value, Expr::Const(amount, _)) => (value, 1u64 << (amount & 63)),
        _ => return (expr, 1),
    };
    let (term, scale) = multiple(value, word);
    (term, scale.wrapping_mul(factor))
}

/// `(x * 2^k) >> n` as `x >> (n - k)`, where the product loses none of its bits
/// with `x` at most what `highest` says.
pub(crate) fn shifted_back(expr: &Expr, highest: impl Fn(&Expr) -> Option<u64>) -> Option<Expr> {
    let Expr::Bin {
        op: BinOp::Shr,
        lhs,
        rhs,
        ..
    } = expr
    else {
        return None;
    };
    let Expr::Const(amount @ 0..64, _) = **rhs else {
        return None;
    };
    let (term, scale) = multiple(lhs, false);
    if scale < 2 || !scale.is_power_of_two() {
        return None;
    }
    highest(term)?.checked_mul(scale)?;
    let left = amount.checked_sub(u64::from(scale.trailing_zeros()))?;
    Some(Expr::bin(BinOp::Shr, term.clone(), Expr::number(left)))
}
