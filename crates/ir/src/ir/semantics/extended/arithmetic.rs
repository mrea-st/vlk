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
    let count = op.values();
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
        ExtendedArithmetic::Round(rounding) => return integral(values[0], rounding),
        ExtendedArithmetic::Scale => scaled(a, values[1]),
        ExtendedArithmetic::PartialRemainder { nearest } => partial_remainder(a, b, nearest).0,
        ExtendedArithmetic::Exponent => match value(values[0]) {
            Value::Finite { power, .. } => return from_integer(i64::from(power + 63) as u64),
            of => Exact::Infinity {
                negative: matches!(of, Value::Zero),
            },
        },
        ExtendedArithmetic::Fraction => match value(values[0]) {
            Value::Finite { significand, .. } => {
                return (significand, signed(negative(values[0]), 0x3fff));
            }
            _ => return values[0],
        },
        // The caller asks `Operation::is_approximate` first.
        ExtendedArithmetic::Approximate(_) => Exact::Invalid,
    };
    result
        .rounded(&LAYOUT, Rounding::NearestEven)
        .map_or(DEFAULT_NAN, |number| {
            let top = signed(number.negative, number.exponent);
            (number.significand, top)
        })
}

/// `source` times two to the power of `by`, a number, without its fraction.
fn scaled(source: Exact, by: Extended) -> Exact {
    // More takes any value past the numbers of the format.
    const MOST: u128 = 1 << 16;
    let down = negative(by);
    match value(by) {
        Value::Infinity if down => source.product(Exact::Zero {
            negative: Some(false),
        }),
        Value::Infinity => source.product(Exact::Infinity { negative: false }),
        Value::Finite { significand, power } => {
            let whole = if power > 0 {
                MOST
            } else {
                magnitude(significand, power, down, Rounding::TowardZero).min(MOST)
            } as i32;
            source.scaled(if down { -whole } else { whole })
        }
        _ => source,
    }
}

/// What `fprem`, or with `nearest` `fprem1`, leaves of `a`, and the condition bits.
fn partial_remainder(a: Exact, b: Exact, nearest: bool) -> (Exact, u64) {
    let (
        Exact::Finite {
            negative,
            wide: x,
            power: p,
        },
        Exact::Finite {
            wide: y, power: q, ..
        },
    ) = (a, b)
    else {
        let none = matches!(a, Exact::Invalid | Exact::Infinity { .. })
            || matches!(b, Exact::Invalid | Exact::Zero { .. });
        return (if none { Exact::Invalid } else { a }, 0);
    };
    let left = |rest: u128, power: i32, flipped: bool| {
        if rest == 0 {
            Exact::Zero {
                negative: Some(negative),
            }
        } else {
            Exact::Finite {
                negative: negative != flipped,
                wide: rest,
                power,
            }
        }
    };
    let apart = p - q;
    if apart >= 64 {
        // The manual leaves open how far one instruction goes, from 32 to 63 places.
        let places = 32 + apart % 32;
        return (left((x << places) % y, p - places, false), 0x400);
    }
    if apart < -1 {
        return (a, 0);
    }
    let power = p.min(q);
    let (x, y) = (x << (p - power), y << (q - power));
    let (quotient, rest) = (x / y, x % y);
    let up = nearest && (2 * rest > y || 2 * rest == y && quotient & 1 == 1);
    let quotient = (quotient + u128::from(up)) as u64;
    let rest = if up { y - rest } else { rest };
    let status = (quotient >> 2 & 1) << 8 | (quotient & 1) << 9 | (quotient >> 1 & 1) << 14;
    (left(rest, power, up), status)
}

pub(in crate::ir::semantics) fn remainder_status(a: Extended, b: Extended, nearest: bool) -> u64 {
    partial_remainder(exact(a), exact(b), nearest).1
}

/// The condition bits `fxam` gives.
pub(in crate::ir::semantics) fn class(source: Extended) -> u64 {
    let kind = match value(source) {
        Value::Unsupported => 0,
        Value::NaN => 0x100,
        Value::Finite { .. } if source.1 & SPECIAL != 0 => 0x400,
        Value::Infinity => 0x500,
        Value::Zero => 0x4000,
        Value::Finite { .. } => 0x4400,
    };
    kind | u64::from(negative(source)) << 9
}

/// The signed 64-bit integer of `bits`, which the format holds exactly.
pub(in crate::ir::semantics) fn from_integer(bits: u64) -> Extended {
    let value = bits as i64;
    whole(value < 0, value.unsigned_abs())
}

fn whole(negative: bool, magnitude: u64) -> Extended {
    if magnitude == 0 {
        return (0, signed(negative, 0));
    }
    let zeros = magnitude.leading_zeros();
    (
        magnitude << zeros,
        signed(negative, u64::from(16383 + 63 - zeros)),
    )
}

/// The number `source` rounded to an integer, a zero with its sign.
fn integral(source: Extended, rounding: Rounding) -> Extended {
    match value(source) {
        Value::Finite { significand, power } if power < 0 => {
            let negative = negative(source);
            let magnitude = magnitude(significand, power, negative, rounding);
            whole(negative, magnitude as u64)
        }
        _ => source,
    }
}

/// The integer next to `significand * 2^power`, where `power` is not above zero.
fn magnitude(significand: u64, power: i32, negative: bool, rounding: Rounding) -> u128 {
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
    kept + u128::from(rounds_up(rounding, negative, kept, rest, half))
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
    let kept = magnitude(significand, power, sign, rounding);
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
