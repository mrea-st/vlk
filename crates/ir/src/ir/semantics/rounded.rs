//! The arithmetic of singles and doubles in every rounding.

use super::exact::Exact;
use super::extended::{Format, exact, quiet, round};
use crate::ir::{Operation, RoundedOperation, Rounding};
use vlk_types::types::Precision;

/// The operation on floats, and an integer, as bits, rounded to the format of its result;
/// none where it gives no number.
pub(super) fn apply(operation: RoundedOperation, rounding: Rounding, args: &[u64]) -> Option<u64> {
    let float = |index: usize, precision| exact(args[index], precision);
    let result = match operation {
        RoundedOperation::Add(p) => float(0, p).sum(float(1, p)),
        RoundedOperation::Subtract(p) => float(0, p).sum(float(1, p).negated()),
        RoundedOperation::Multiply(p) => float(0, p).product(float(1, p)),
        RoundedOperation::Divide(p) => float(0, p).quotient(float(1, p)),
        RoundedOperation::SquareRoot(p) => float(0, p).root(),
        RoundedOperation::MultiplyAdd(p) => float(0, p).product(float(1, p)).sum(float(2, p)),
        RoundedOperation::Scale(p) => scaled(p, args),
        RoundedOperation::Narrow => float(0, Precision::Double),
        RoundedOperation::ToHalf(p) => float(0, p),
        RoundedOperation::FromInteger { signed, bits, .. } => {
            Exact::integer(args[0], signed, bits.into())
        }
    };
    let format = operation.result().map_or(Format::HALF, Format::from);
    round(result, format, rounding)
}

/// The first operand times two to the power of the largest integer not above the second.
fn scaled(precision: Precision, args: &[u64]) -> Exact {
    let value = exact(args[0], precision);
    let power = match precision {
        Precision::Double => f64::from_bits(args[1]),
        Precision::Single => f32::from_bits(args[1] as u32).into(),
    };
    if power.is_nan() {
        return Exact::Invalid;
    }
    if power.is_finite() {
        // Every number is past the range, or below it, long before this.
        return value.scaled(power.floor().clamp(-5000.0, 5000.0) as i32);
    }
    let factor = if power > 0.0 {
        Exact::Infinity { negative: false }
    } else {
        Exact::Zero {
            negative: Some(false),
        }
    };
    if matches!(value, Exact::Invalid) && quiet(args[0], precision) == args[0] {
        factor
    } else {
        value.product(factor)
    }
}

/// The NaN of a scaling that gives no number, which is that of the product with the factor.
pub(super) fn invalid_scale(precision: Precision, args: &[u64]) -> u64 {
    let below = match precision {
        Precision::Double => f64::NEG_INFINITY.to_bits(),
        Precision::Single => f32::NEG_INFINITY.to_bits().into(),
    };
    let factor = if args[1] == below { 0 } else { args[1] };
    super::apply(Operation::FloatMul(precision), &[args[0], factor])
}

/// `2 - a * b`, or half of `3 - a * b`, rounded once; none where either is a NaN.
pub(super) fn reciprocal_step(
    precision: Precision,
    square_root: bool,
    args: &[u64],
) -> Option<u64> {
    let [a, b] = [0, 1].map(|index| exact(args[index], precision));
    if matches!(a, Exact::Invalid) || matches!(b, Exact::Invalid) {
        return None;
    }
    let product = match a.product(b) {
        // An infinity times zero.
        Exact::Invalid => Exact::Zero { negative: None },
        product => product,
    };
    let (from, power) = if square_root { (3, -1) } else { (2, 0) };
    let step = Exact::integer(from, false, 64).sum(product.negated());
    round(step.scaled(power), precision, Rounding::NearestEven)
}

#[cfg(test)]
mod tests;
