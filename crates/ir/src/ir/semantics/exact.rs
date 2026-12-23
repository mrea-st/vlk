//! What sums, products, quotients and roots of binary floats are before they are rounded,
//! and the rounding to a format.

use super::mask;
use crate::ir::Rounding;

#[derive(Debug, Clone, Copy)]
pub(super) enum Exact {
    /// The result of an operation that has none, or no number.
    Invalid,
    Infinity {
        negative: bool,
    },
    /// Where two values cancel, the rounding gives the sign.
    Zero {
        negative: Option<bool>,
    },
    /// `wide * 2^power`. `wide` is not zero; past the first 64 bits, its lowest bit stands
    /// for any part below it.
    Finite {
        negative: bool,
        wide: u128,
        power: i32,
    },
}

/// The numbers a format has.
pub(super) struct Layout {
    /// The bits of a significand, the integer bit included.
    pub(super) digits: u32,
    /// The power of two its lowest bit counts for the smallest exponent.
    pub(super) lowest: i32,
    /// The largest exponent field, of the infinities and NaNs.
    pub(super) special: u64,
}

/// A number of a format: the significand, the integer bit included, and the exponent field.
pub(super) struct Number {
    pub(super) negative: bool,
    pub(super) significand: u64,
    pub(super) exponent: u64,
}

/// Whether what lies below the lowest digit, `rest`, takes the magnitude `kept` to the next
/// one; `half` is what lies halfway.
pub(super) fn rounds_up(
    rounding: Rounding,
    negative: bool,
    kept: u128,
    rest: u128,
    half: u128,
) -> bool {
    match rounding {
        Rounding::NearestEven => rest > half || rest == half && kept & 1 == 1,
        Rounding::NearestAway => rest >= half,
        Rounding::TowardZero => false,
        Rounding::Down => negative && rest != 0,
        Rounding::Up => !negative && rest != 0,
    }
}

impl Exact {
    /// The integer in the low `bits` of `value`.
    pub(super) fn integer(value: u64, signed: bool, bits: u32) -> Self {
        let value = value & mask(bits);
        let negative = signed && value >> (bits - 1) == 1;
        let magnitude = if negative {
            value.wrapping_neg() & mask(bits)
        } else {
            value
        };
        if magnitude == 0 {
            return Self::Zero {
                negative: Some(false),
            };
        }
        Self::Finite {
            negative,
            wide: magnitude.into(),
            power: 0,
        }
    }

    pub(super) fn negated(self) -> Self {
        match self {
            Self::Invalid => self,
            Self::Infinity { negative } => Self::Infinity {
                negative: !negative,
            },
            Self::Zero { negative } => Self::Zero {
                negative: negative.map(|negative| !negative),
            },
            Self::Finite {
                negative,
                wide,
                power,
            } => Self::Finite {
                negative: !negative,
                wide,
                power,
            },
        }
    }

    fn negative(self) -> bool {
        match self {
            Self::Invalid => false,
            Self::Infinity { negative } | Self::Finite { negative, .. } => negative,
            Self::Zero { negative } => negative == Some(true),
        }
    }

    /// The same times a power of two.
    pub(super) fn scaled(self, by: i32) -> Self {
        match self {
            Self::Finite {
                negative,
                wide,
                power,
            } => Self::Finite {
                negative,
                wide,
                power: power + by,
            },
            other => other,
        }
    }

    pub(super) fn sum(self, other: Self) -> Self {
        let (x, y) = match (self, other) {
            (Self::Invalid, _) | (_, Self::Invalid) => return Self::Invalid,
            (Self::Infinity { negative }, Self::Infinity { negative: other }) => {
                return if negative == other {
                    self
                } else {
                    Self::Invalid
                };
            }
            (Self::Infinity { .. }, _) => return self,
            (_, Self::Infinity { .. }) => return other,
            (Self::Zero { negative }, Self::Zero { negative: other }) => {
                return Self::Zero {
                    negative: negative.filter(|_| negative == other),
                };
            }
            (_, Self::Zero { .. }) => return self,
            (Self::Zero { .. }, _) => return other,
            (
                Self::Finite {
                    negative,
                    wide,
                    power,
                },
                Self::Finite {
                    negative: other,
                    wide: second,
                    power: second_power,
                },
            ) => (
                (negative, below_carry(wide, power)),
                (other, below_carry(second, second_power)),
            ),
        };
        let ((sign, (x, power)), (other, (y, lower))) =
            if x.1.1 >= y.1.1 { (x, y) } else { (y, x) };
        let apart = power.abs_diff(lower);
        let y = if apart > 126 { 1 } else { shifted(y, apart) };
        let (negative, wide) = if sign == other {
            (sign, x + y)
        } else if x == y {
            return Self::Zero { negative: None };
        } else {
            (sign != (y > x), x.abs_diff(y))
        };
        Self::Finite {
            negative,
            wide,
            power,
        }
    }

    /// The product of two values of at most 64 bits.
    pub(super) fn product(self, other: Self) -> Self {
        let negative = self.negative() != other.negative();
        match (self, other) {
            (Self::Invalid, _)
            | (_, Self::Invalid)
            | (Self::Infinity { .. }, Self::Zero { .. })
            | (Self::Zero { .. }, Self::Infinity { .. }) => Self::Invalid,
            (Self::Infinity { .. }, _) | (_, Self::Infinity { .. }) => Self::Infinity { negative },
            (Self::Zero { .. }, _) | (_, Self::Zero { .. }) => Self::Zero {
                negative: Some(negative),
            },
            (
                Self::Finite {
                    wide: x, power: p, ..
                },
                Self::Finite {
                    wide: y, power: q, ..
                },
            ) => Self::Finite {
                negative,
                wide: x * y,
                power: p + q,
            },
        }
    }

    /// The quotient of two values whose top bit is that of 64.
    pub(super) fn quotient(self, other: Self) -> Self {
        let negative = self.negative() != other.negative();
        match (self, other) {
            (Self::Invalid, _)
            | (_, Self::Invalid)
            | (Self::Infinity { .. }, Self::Infinity { .. })
            | (Self::Zero { .. }, Self::Zero { .. }) => Self::Invalid,
            (Self::Infinity { .. }, _) | (_, Self::Zero { .. }) => Self::Infinity { negative },
            (Self::Zero { .. }, _) | (_, Self::Infinity { .. }) => Self::Zero {
                negative: Some(negative),
            },
            (
                Self::Finite {
                    wide: x, power: p, ..
                },
                Self::Finite {
                    wide: y, power: q, ..
                },
            ) => {
                let whole = x << 64;
                let further = (whole % y) << 2;
                let quotient = ((whole / y) << 2) | (further / y);
                Self::Finite {
                    negative,
                    wide: quotient << 1 | u128::from(further % y != 0),
                    power: p - q - 67,
                }
            }
        }
    }

    /// The square root of a value whose top bit is that of 64.
    pub(super) fn root(self) -> Self {
        let (wide, power) = match self {
            Self::Zero { .. } | Self::Infinity { negative: false } => return self,
            Self::Finite {
                negative: false,
                wide,
                power,
            } => (wide, power),
            _ => return Self::Invalid,
        };
        let shift = 63 + (power + 1).rem_euclid(2);
        let wide = wide << shift;
        let root = wide.isqrt();
        let rest = wide - root * root;
        // The root is never halfway: past `root + 1/2` when the rest exceeds it.
        let below = match rest {
            0 => 0,
            rest if rest > root => 3,
            _ => 1,
        };
        Self::Finite {
            negative: false,
            wide: root << 2 | below,
            power: (power - shift) / 2 - 2,
        }
    }

    pub(super) fn rounded(self, layout: &Layout, rounding: Rounding) -> Option<Number> {
        let &Layout {
            digits,
            lowest,
            special,
        } = layout;
        let infinity = |negative| Number {
            negative,
            significand: 1 << (digits - 1),
            exponent: special,
        };
        let (negative, wide, power) = match self {
            Self::Invalid => return None,
            Self::Infinity { negative } => return Some(infinity(negative)),
            Self::Zero { negative } => {
                return Some(Number {
                    negative: negative.unwrap_or(rounding == Rounding::Down),
                    significand: 0,
                    exponent: 0,
                });
            }
            Self::Finite {
                negative,
                wide,
                power,
            } => (negative, wide, power),
        };
        let zeros = wide.leading_zeros();
        let wide = wide << zeros;
        // The power of the lowest digit, which is no lower than the format's.
        let power = power - zeros as i32 + (128 - digits) as i32;
        let below = (lowest - power).max(0);
        let power = power + below;
        let dropped = 128 - digits + below as u32;
        let (kept, rest, half) = match dropped {
            ..128 => (
                wide >> dropped,
                wide & ((1 << dropped) - 1),
                1 << (dropped - 1),
            ),
            128 => (0, wide, 1 << 127),
            _ => (0, 1, 2),
        };
        let kept = kept + u128::from(rounds_up(rounding, negative, kept, rest, half));
        let (kept, power) = if kept >> digits == 0 {
            (kept, power)
        } else {
            (kept >> 1, power + 1)
        };
        let exponent = if kept >> (digits - 1) == 0 {
            0
        } else {
            (power - lowest + 1) as u64
        };
        if exponent < special {
            return Some(Number {
                negative,
                significand: kept as u64,
                exponent,
            });
        }
        // Past the largest number, which a rounding toward it gives.
        Some(if rounds_up(rounding, negative, 1, 1, 1) {
            infinity(negative)
        } else {
            Number {
                negative,
                significand: mask(digits),
                exponent: special - 1,
            }
        })
    }
}

/// The same value with its highest bit the second of 128, which leaves one for a carry.
fn below_carry(wide: u128, power: i32) -> (u128, i32) {
    match wide.leading_zeros() {
        0 => (shifted(wide, 1), power + 1),
        zeros => (wide << (zeros - 1), power - (zeros as i32 - 1)),
    }
}

/// `wide` without its lowest `by` bits, which the lowest of the others then stands for.
fn shifted(wide: u128, by: u32) -> u128 {
    wide >> by | u128::from(wide & ((1 << by) - 1) != 0)
}
