//! What the x87 instructions compute from 80-bit values, exactly: the
//! arithmetic rounds to the 64 bits of the format, to nearest, ties to even.

use super::SPECIAL;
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

fn infinity(negative: bool) -> Extended {
    (1 << 63, signed(negative, SPECIAL))
}

fn zero(negative: bool) -> Extended {
    (0, signed(negative, 0))
}

/// `wide * 2^power` rounded; `wide` is not zero, and its lowest bit stands for
/// any part below it.
fn rounded(negative: bool, wide: u128, power: i32) -> Extended {
    let zeros = wide.leading_zeros();
    let wide = wide << zeros;
    // The power of the lowest of the 64 bits kept.
    let power = power - zeros as i32 + 64;
    let below = (LOWEST + 1 - power).max(0) as u32;
    let dropped = 64 + below;
    if dropped > 128 {
        return zero(negative);
    }
    let (kept, rest) = if dropped == 128 {
        (0, wide)
    } else {
        ((wide >> dropped) as u64, wide & ((1 << dropped) - 1))
    };
    let half = 1u128 << (dropped - 1);
    let up = rest > half || rest == half && kept & 1 == 1;
    let (kept, carried) = kept.overflowing_add(u64::from(up));
    let (kept, power) = if carried {
        (1 << 63, power + 1)
    } else {
        (kept, power + below as i32)
    };
    let exponent = if kept >> 63 == 0 { 0 } else { power - LOWEST };
    if exponent >= SPECIAL as i32 {
        return infinity(negative);
    }
    (kept, signed(negative, exponent as u64))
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
    let a = (args[0], args[1]);
    if op == ExtendedArithmetic::Sqrt {
        return square_root(a);
    }
    let mut b = (args[2], args[3]);
    let values = (value(a), value(b));
    if matches!(values, (Value::Unsupported, _) | (_, Value::Unsupported)) {
        return DEFAULT_NAN;
    }
    if matches!(values, (Value::NaN, _) | (_, Value::NaN)) {
        return propagated(&[a, b]);
    }
    let sign = negative(a) != negative(b);
    match op {
        ExtendedArithmetic::Sub => {
            b.1 ^= 0x8000;
            sum(a, b)
        }
        ExtendedArithmetic::Mul => match values {
            (Value::Infinity, Value::Zero) | (Value::Zero, Value::Infinity) => DEFAULT_NAN,
            (Value::Infinity, _) | (_, Value::Infinity) => infinity(sign),
            (
                Value::Finite {
                    significand: x,
                    power: p,
                },
                Value::Finite {
                    significand: y,
                    power: q,
                },
            ) => rounded(sign, u128::from(x) * u128::from(y), p + q),
            _ => zero(sign),
        },
        ExtendedArithmetic::Div => match values {
            (Value::Infinity, Value::Infinity) | (Value::Zero, Value::Zero) => DEFAULT_NAN,
            (Value::Infinity, _) | (_, Value::Zero) => infinity(sign),
            (
                Value::Finite {
                    significand: x,
                    power: p,
                },
                Value::Finite {
                    significand: y,
                    power: q,
                },
            ) => {
                let y = u128::from(y);
                let whole = u128::from(x) << 64;
                let further = (whole % y) << 2;
                let quotient = ((whole / y) << 2) | (further / y);
                let quotient = quotient << 1 | u128::from(further % y != 0);
                rounded(sign, quotient, p - q - 67)
            }
            _ => zero(sign),
        },
        _ => sum(a, b),
    }
}

fn sum(a: Extended, b: Extended) -> Extended {
    let (x, p, y, q) = match (value(a), value(b)) {
        (Value::Infinity, Value::Infinity) if negative(a) != negative(b) => return DEFAULT_NAN,
        (Value::Infinity, _) => return infinity(negative(a)),
        (_, Value::Infinity) => return infinity(negative(b)),
        (Value::Zero, Value::Zero) => return zero(negative(a) && negative(b)),
        (
            Value::Finite {
                significand: x,
                power: p,
            },
            Value::Finite {
                significand: y,
                power: q,
            },
        ) => (x, p, y, q),
        (Value::Finite { significand, power }, _) => {
            return rounded(negative(a), u128::from(significand), power);
        }
        (_, Value::Finite { significand, power }) => {
            return rounded(negative(b), u128::from(significand), power);
        }
        _ => unreachable!("neither value is a NaN"),
    };
    let ((x, p, sign), (y, q, other)) = if p >= q {
        ((x, p, negative(a)), (y, q, negative(b)))
    } else {
        ((y, q, negative(b)), (x, p, negative(a)))
    };
    // One bit is left for a carry, and 63 below the larger value.
    let x = u128::from(x) << 63;
    let y = u128::from(y) << 63;
    let apart = (p - q) as u32;
    let y = if apart > 126 {
        1
    } else {
        y >> apart | u128::from(y & ((1 << apart) - 1) != 0)
    };
    let power = p - 63;
    if sign == other {
        rounded(sign, x + y, power)
    } else if x == y {
        zero(false)
    } else if x > y {
        rounded(sign, x - y, power)
    } else {
        rounded(other, y - x, power)
    }
}

fn square_root(a: Extended) -> Extended {
    let (significand, power) = match value(a) {
        Value::Unsupported => return DEFAULT_NAN,
        Value::NaN => return propagated(&[a]),
        Value::Zero => return zero(negative(a)),
        _ if negative(a) => return DEFAULT_NAN,
        Value::Infinity => return infinity(false),
        Value::Finite { significand, power } => (significand, power),
    };
    let shift = 63 + (power + 1).rem_euclid(2);
    let wide = u128::from(significand) << shift;
    let root = wide.isqrt();
    let rest = wide - root * root;
    // The root is never halfway: past `root + 1/2` when the rest exceeds it.
    let below = match rest {
        0 => 0,
        rest if rest > root => 3,
        _ => 1,
    };
    rounded(false, root << 2 | below, (power - shift) / 2 - 2)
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
    let up = match rounding {
        Rounding::NearestEven => rest > half || rest == half && kept & 1 == 1,
        Rounding::Down => sign && rest != 0,
        Rounding::Up => !sign && rest != 0,
        Rounding::TowardZero => false,
        Rounding::NearestAway => rest >= half,
    };
    let kept = kept + u128::from(up);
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
