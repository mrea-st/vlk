//! The arithmetic of singles and doubles in every rounding.

use super::exact::Exact;
use super::extended::{exact, round};
use crate::ir::{RoundedOperation, Rounding};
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
        RoundedOperation::Narrow => float(0, Precision::Double),
        RoundedOperation::FromInteger { signed, bits, .. } => {
            Exact::integer(args[0], signed, bits.into())
        }
    };
    round(result, operation.result(), rounding)
}

#[cfg(test)]
mod tests;
