//! The x87 80-bit format in integer arithmetic: the 64-bit significand, whose top bit is
//! the integer bit, and a word of the sign above a 15-bit exponent.

use super::mask;
use vlk_types::types::Precision;

pub(super) mod arithmetic;

const SPECIAL: u64 = 0x7fff;

struct Format {
    fraction_bits: u32,
    /// The largest exponent field, of the infinities and NaNs.
    special: u64,
    sign_shift: u32,
    /// How much larger an exponent field is in the extended format.
    rebias: i32,
}

impl Format {
    fn of(precision: Precision) -> Self {
        match precision {
            Precision::Single => Format {
                fraction_bits: 23,
                special: 0xff,
                sign_shift: 31,
                rebias: 16383 - 127,
            },
            Precision::Double => Format {
                fraction_bits: 52,
                special: 0x7ff,
                sign_shift: 63,
                rebias: 16383 - 1023,
            },
        }
    }

    fn quiet_bit(&self) -> u64 {
        1 << (self.fraction_bits - 1)
    }

    fn infinity(&self) -> u64 {
        self.special << self.fraction_bits
    }
}

/// The significand and the sign with the exponent of `bits`; a NaN becomes quiet
/// where `quiet` says so.
pub(super) fn widen(bits: u64, precision: Precision, quiet: bool) -> (u64, u64) {
    let format = Format::of(precision);
    let sign = (bits >> format.sign_shift & 1) << 15;
    let exponent = bits >> format.fraction_bits & format.special;
    let fraction = (bits & mask(format.fraction_bits)) << (63 - format.fraction_bits);
    if exponent == format.special {
        let quiet = u64::from(quiet && fraction != 0) << 62;
        return (1 << 63 | quiet | fraction, sign | SPECIAL);
    }
    if exponent != 0 {
        let exponent = exponent as i32 + format.rebias;
        return (1 << 63 | fraction, sign | exponent as u64);
    }
    if fraction == 0 {
        return (0, sign);
    }
    // A subnormal: its leading bit becomes the integer bit.
    let zeros = fraction.leading_zeros();
    let exponent = 1 + format.rebias - zeros as i32;
    (fraction << zeros, sign | exponent as u64)
}

/// The value rounded to nearest, ties to even.
pub(super) fn round(significand: u64, top: u64, precision: Precision) -> u64 {
    let format = Format::of(precision);
    let sign = (top >> 15 & 1) << format.sign_shift;
    let exponent = top & SPECIAL;
    if exponent != 0 && significand >> 63 == 0 {
        // No value has this encoding: the processor gives its default NaN.
        return 1 << format.sign_shift | format.infinity() | format.quiet_bit();
    }
    if exponent == SPECIAL {
        let fraction = (significand & mask(63)) >> (63 - format.fraction_bits);
        return if significand << 1 == 0 {
            sign | format.infinity()
        } else {
            sign | format.infinity() | format.quiet_bit() | fraction
        };
    }
    if significand == 0 {
        return sign;
    }
    let zeros = significand.leading_zeros();
    let significand = u128::from(significand << zeros);
    let exponent = exponent.max(1) as i32 - zeros as i32 - format.rebias;
    if exponent >= format.special as i32 {
        return sign | format.infinity();
    }
    let dropped = 63 - format.fraction_bits + (1 - exponent).max(0) as u32;
    if dropped > 64 {
        return sign;
    }
    let kept = (significand >> dropped) as u64;
    let rest = significand & ((1 << dropped) - 1);
    let half = 1 << (dropped - 1);
    let rounded = kept + u64::from(rest > half || (rest == half && kept & 1 == 1));
    // The integer bit adds one to the exponent field, as does a carry out of the fraction.
    let field = (exponent.max(1) - 1) as u64;
    sign | ((field << format.fraction_bits) + rounded)
}

/// The same bits, a NaN made quiet.
pub(super) fn quiet(bits: u64, precision: Precision) -> u64 {
    let format = Format::of(precision);
    let bits = bits & mask(format.sign_shift + 1);
    if bits & mask(format.sign_shift) > format.infinity() {
        bits | format.quiet_bit()
    } else {
        bits
    }
}

#[cfg(test)]
mod tests;
