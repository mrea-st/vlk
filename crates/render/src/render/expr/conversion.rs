//! Whether a float-to-integer conversion meets only inputs that round into
//! the integer type, where a C cast is defined and gives the same value.

use super::operation::unmasked_float;
use super::{Ctx, value_range};
use vlk_ir::ir::semantics::{fold, mask};
use vlk_ir::ir::{Expr, Operation};
use vlk_types::types::Precision;

pub(super) fn representable(arg: &Expr, op: Operation, ctx: &Ctx<'_>) -> bool {
    let Operation::FloatToInt {
        signed,
        bits,
        from,
        rounding,
        ..
    } = op
    else {
        return false;
    };
    let Some((lo, hi)) = bounds(arg, from, ctx) else {
        return false;
    };
    let rounded = |value| fold(Operation::FloatRound(from, rounding), &[value]);
    let (Some(lo), Some(hi)) = (rounded(lo), rounded(hi)) else {
        return false;
    };
    let (low, high) = crate::render::float_conversions::integer_range(signed, bits);
    number(lo, from) >= low && number(hi, from) < high
}

fn number(bits: u64, precision: Precision) -> f64 {
    match precision {
        Precision::Single => f64::from(f32::from_bits(bits as u32)),
        Precision::Double => f64::from_bits(bits),
    }
}

/// The least and greatest value of a float that is never a NaN, as bits of
/// `precision`. Rounding keeps order, so an operation that keeps or reverses
/// the order of each operand takes its bounds from those of its operands.
fn bounds(expr: &Expr, precision: Precision, ctx: &Ctx<'_>) -> Option<(u64, u64)> {
    let expr = unmasked_float(expr, precision).unwrap_or(expr);
    let ordered = |a: u64, b: u64| {
        if number(a, precision) <= number(b, precision) {
            (a, b)
        } else {
            (b, a)
        }
    };
    match expr {
        Expr::Const(bits, _) => {
            let bits = bits & mask(u32::from(precision.bits()));
            (!number(bits, precision).is_nan()).then_some((bits, bits))
        }
        Expr::Select(select) => {
            let (a, b) = (
                bounds(&select.then, precision, ctx)?,
                bounds(&select.els, precision, ctx)?,
            );
            Some((ordered(a.0, b.0).0, ordered(a.1, b.1).1))
        }
        Expr::Apply { op, args } if op.result_precision() == Some(precision) => {
            let op = *op;
            match op {
                Operation::IntToFloat { signed, bits, .. } => {
                    let (lo, hi) = integer_bounds(&args[0], signed, bits, ctx);
                    Some((fold(op, &[lo])?, fold(op, &[hi])?))
                }
                Operation::FloatConvert { from, .. } => {
                    let (lo, hi) = bounds(&args[0], from, ctx)?;
                    Some((fold(op, &[lo])?, fold(op, &[hi])?))
                }
                Operation::FloatRound(..) => {
                    let (lo, hi) = bounds(&args[0], precision, ctx)?;
                    Some((fold(op, &[lo])?, fold(op, &[hi])?))
                }
                Operation::FloatNegate(_) | Operation::FloatNegateNumber(_) => {
                    let (lo, hi) = bounds(&args[0], precision, ctx)?;
                    Some((fold(op, &[hi])?, fold(op, &[lo])?))
                }
                Operation::FloatAbs(_) => {
                    let (lo, hi) = bounds(&args[0], precision, ctx)?;
                    let (lo_abs, hi_abs) = (fold(op, &[lo])?, fold(op, &[hi])?);
                    if number(lo, precision) >= 0.0 {
                        Some((lo_abs, hi_abs))
                    } else if number(hi, precision) <= 0.0 {
                        Some((hi_abs, lo_abs))
                    } else {
                        Some((0, ordered(lo_abs, hi_abs).1))
                    }
                }
                Operation::FloatAdd(_)
                | Operation::FloatSub(_)
                | Operation::FloatMul(_)
                | Operation::FloatDiv(_) => {
                    let a = bounds(&args[0], precision, ctx)?;
                    let b = bounds(&args[1], precision, ctx)?;
                    // Infinite operands, or a divisor that may be zero, can
                    // give a NaN between bounds that do not.
                    let finite = [a.0, a.1, b.0, b.1]
                        .iter()
                        .all(|&bits| number(bits, precision).is_finite());
                    let divides_by_zero = matches!(op, Operation::FloatDiv(_))
                        && number(b.0, precision) <= 0.0
                        && number(b.1, precision) >= 0.0;
                    if !finite || divides_by_zero {
                        return None;
                    }
                    let mut corners = [(a.0, b.0), (a.0, b.1), (a.1, b.0), (a.1, b.1)]
                        .into_iter()
                        .map(|(x, y)| fold(op, &[x, y]));
                    let first = corners.next()??;
                    corners.try_fold((first, first), |(lo, hi), value| {
                        let value = value?;
                        Some((ordered(lo, value).0, ordered(hi, value).1))
                    })
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// The least and greatest integer of `bits` an operand holds, each as its
/// bits extended to 64.
fn integer_bounds(expr: &Expr, signed: bool, bits: u8, ctx: &Ctx<'_>) -> (u64, u64) {
    let bits = u32::from(bits);
    let positive = if signed { mask(bits - 1) } else { mask(bits) };
    if let Some(fact) = value_range(expr, ctx)
        && fact.hi <= positive
    {
        return (fact.lo, fact.hi);
    }
    let extended_from = match expr {
        Expr::SignExtend { width, .. }
        | Expr::Load {
            width,
            signed: true,
            ..
        } => u32::from(*width) * 8,
        _ => bits,
    };
    if signed {
        let from = extended_from.min(bits);
        (!mask(from - 1), mask(from - 1))
    } else {
        (0, positive)
    }
}
