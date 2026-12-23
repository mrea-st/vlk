//! What the x87 instructions compute from 80-bit values, exactly: the
//! arithmetic rounds to the 64 bits of the format, to nearest, ties to even.

use super::SPECIAL;
use crate::ir::semantics::exact::{Exact, Layout, rounds_up};
use crate::ir::semantics::mask;
use crate::ir::{ExtendedArithmetic, Rounding};

type Extended = (u64, u64);

const DEFAULT_NAN: Extended = (3 << 62, 0xffff);
/// The power of two the lowest bit of a significand counts, for an exponent
/// field of zero.
const LOWEST: i32 = -16383 - 63;

enum Value {
    /// No value has the encoding, and an operation on it gives the default NaN.
    Unsupported,
    NaN,
    Infinity,
    Zero,
    /// `significand * 2^power`, the significand's top bit set.
    Finite {
        significand: u64,
        power: i32,
    },
}

fn value((significand, top): Extended) -> Value {
    let exponent = top & SPECIAL;
    if exponent != 0 && significand >> 63 == 0 {
        return Value::Unsupported;
    }
    if exponent == SPECIAL {
        return if significand << 1 == 0 {
            Value::Infinity
        } else {
            Value::NaN
        };
    }
    if significand == 0 {
        return Value::Zero;
    }
    let zeros = significand.leading_zeros();
    Value::Finite {
        significand: significand << zeros,
        power: exponent.max(1) as i32 + LOWEST - zeros as i32,
    }
}

fn negative((_, top): Extended) -> bool {
    top >> 15 & 1 == 1
}

fn signed(negative: bool, exponent: u64) -> u64 {
    u64::from(negative) << 15 | exponent
}

/// The value of an encoding, invalid for a NaN and for one that has none.
pub(super) fn exact(source: Extended) -> Exact {
    let negative = negative(source);
    match value(source) {
        Value::Unsupported | Value::NaN => Exact::Invalid,
        Value::Infinity => Exact::Infinity { negative },
        Value::Zero => Exact::Zero {
            negative: Some(negative),
        },
        Value::Finite { significand, power } => Exact::Finite {
            negative,
            wide: significand.into(),
            power,
        },
    }
}

/// The NaN an operation on `values`, one of them a NaN, gives.
fn propagated(values: &[Extended]) -> Extended {
    let quiet = |value: Extended| value.0 >> 62 & 1 == 1;
    let nans = || {
        values
            .iter()
            .copied()
            .filter(|value| matches!(self::value(*value), Value::NaN))
    };
    // A quiet NaN wins over a signalling one, then the larger significand, then
    // the positive one.
    let mixed = nans().any(quiet) && !nans().all(quiet);
    let (significand, top) = nans()
        .filter(|value| !mixed || quiet(*value))
        .max_by_key(|value| (value.0, !negative(*value)))
        .expect("one of the values is a NaN");
    (significand | 1 << 62, top & 0xffff)
}

pub(in crate::ir::semantics) fn arithmetic(op: ExtendedArithmetic, args: &[u64]) -> Extended {
    const LAYOUT: Layout = Layout {
        digits: 64,
        lowest: LOWEST + 1,
        special: SPECIAL,
    };
    let count = if op == ExtendedArithmetic::Sqrt { 1 } else { 2 };
    let values: Vec<Extended> = args
        .chunks(2)
        .take(count)
        .map(|halves| (halves[0], halves[1]))
        .collect();
    let any = |is: fn(&Value) -> bool| values.iter().any(|operand| is(&value(*operand)));
    if any(|value| matches!(value, Value::Unsupported)) {
        return DEFAULT_NAN;
    }
    if any(|value| matches!(value, Value::NaN)) {
        return propagated(&values);
    }
    let [a, b] = [0, count - 1].map(|index| exact(values[index]));
    let result = match op {
        ExtendedArithmetic::Add => a.sum(b),
        ExtendedArithmetic::Sub => a.sum(b.negated()),
        ExtendedArithmetic::Mul => a.product(b),
        ExtendedArithmetic::Div => a.quotient(b),
        ExtendedArithmetic::Sqrt => a.root(),
    };
    result
        .rounded(&LAYOUT, Rounding::NearestEven)
        .map_or(DEFAULT_NAN, |number| {
            let top = signed(number.negative, number.exponent);
            (number.significand, top)
        })
}

/// The signed 64-bit integer of `bits`, which the format holds exactly.
pub(in crate::ir::semantics) fn from_integer(bits: u64) -> Extended {
    let value = bits as i64;
    let magnitude = value.unsigned_abs();
    if magnitude == 0 {
        return (0, 0);
    }
    let zeros = magnitude.leading_zeros();
    (
        magnitude << zeros,
        signed(value < 0, u64::from(16383 + 63 - zeros)),
    )
}

/// The signed integer of `bits` bits, or the lowest one where the value has none.
pub(in crate::ir::semantics) fn to_integer(
    significand: u64,
    top: u64,
    bits: u8,
    rounding: Rounding,
) -> u64 {
    let source = (significand, top);
    let lowest = 1u64 << (bits - 1);
    let (significand, power) = match value(source) {
        Value::Zero => return 0,
        Value::Finite { significand, power } => (significand, power),
        _ => return lowest,
    };
    let sign = negative(source);
    if power > 0 {
        return lowest;
    }
    let dropped = power.unsigned_abs();
    let wide = u128::from(significand) << 63;
    // Past 66 places nothing is left that rounding could see.
    let wide = if dropped > 66 {
        1
    } else {
        wide >> dropped | u128::from(wide & ((1 << dropped) - 1) != 0)
    };
    let (kept, rest) = (wide >> 63, wide & ((1 << 63) - 1));
    let half = 1 << 62;
    let kept = kept + u128::from(rounds_up(rounding, sign, kept, rest, half));
    let limit = u128::from(lowest);
    if kept > limit || kept == limit && !sign {
        return lowest;
    }
    let kept = kept as u64;
    (if sign { kept.wrapping_neg() } else { kept }) & mask(u32::from(bits))
}

pub(in crate::ir::semantics) fn unordered(a: Extended, b: Extended) -> bool {
    [a, b]
        .into_iter()
        .any(|side| matches!(value(side), Value::NaN | Value::Unsupported))
}

/// Whether `a` is below `b`, or with `equal` whether they are the same number.
pub(in crate::ir::semantics) fn compare(a: Extended, b: Extended, equal: bool) -> bool {
    if unordered(a, b) {
        return false;
    }
    // The order of the magnitudes, whatever way a small one is encoded.
    let key = |side: Extended| {
        let magnitude = match value(side) {
            Value::Zero => 0,
            Value::Finite { .. } | Value::Infinity => {
                i128::from((side.1 & SPECIAL).max(1)) << 64 | i128::from(side.0)
            }
            Value::NaN | Value::Unsupported => unreachable!("the values are ordered"),
        };
        if negative(side) {
            -magnitude
        } else {
            magnitude
        }
    };
    if equal {
        key(a) == key(b)
    } else {
        key(a) < key(b)
    }
}

#[cfg(test)]
mod tests;
