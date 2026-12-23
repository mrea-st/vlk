//! The x87 80-bit format in integer arithmetic: the 64-bit significand, whose top bit is
//! the integer bit, and a word of the sign above a 15-bit exponent.

use super::exact::{Exact, Layout};
use super::mask;
use crate::ir::Rounding;
use vlk_types::types::Precision;

pub(super) mod arithmetic;

const SPECIAL: u64 = 0x7fff;

#[derive(Clone, Copy)]
pub(super) struct Format {
    fraction_bits: u32,
    /// The largest exponent field, of the infinities and NaNs.
    special: u64,
    sign_shift: u32,
    /// How much larger an exponent field is in the extended format.
    rebias: i32,
}

impl From<Precision> for Format {
    fn from(precision: Precision) -> Self {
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
}

impl Format {
    pub(super) const HALF: Self = Self {
        fraction_bits: 10,
        special: 0x1f,
        sign_shift: 15,
        rebias: 16383 - 15,
    };

    fn quiet_bit(&self) -> u64 {
        1 << (self.fraction_bits - 1)
    }

    fn infinity(&self) -> u64 {
        self.special << self.fraction_bits
    }
}

/// The significand and the sign with the exponent of `bits`; a NaN becomes quiet
/// where `quiet` says so.
pub(super) fn widen(bits: u64, format: impl Into<Format>, quiet: bool) -> (u64, u64) {
    let format = format.into();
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

/// A float in another format, rounded so where it has no such number; a NaN is made quiet
/// and keeps the top of its payload.
pub(super) fn convert(
    bits: u64,
    from: impl Into<Format>,
    to: impl Into<Format>,
    rounding: Rounding,
) -> u64 {
    let (significand, top) = widen(bits, from, true);
    narrow(significand, top, to, rounding)
}

pub(super) fn narrow(
    significand: u64,
    top: u64,
    format: impl Into<Format>,
    rounding: Rounding,
) -> u64 {
    let format = format.into();
    let sign = (top >> 15 & 1) << format.sign_shift;
    let exponent = top & SPECIAL;
    if exponent != 0 && significand >> 63 == 0 {
        // No value has this encoding: the processor gives its default NaN.
        return 1 << format.sign_shift | format.infinity() | format.quiet_bit();
    }
    let fraction = (significand & mask(63)) >> (63 - format.fraction_bits);
    round(arithmetic::exact((significand, top)), format, rounding)
        .unwrap_or(sign | format.infinity() | format.quiet_bit() | fraction)
}

pub(super) fn exact(bits: u64, precision: Precision) -> Exact {
    arithmetic::exact(widen(bits, precision, false))
}

/// The bits of the float `exact` rounds to; none where it is no number.
pub(super) fn round(exact: Exact, format: impl Into<Format>, rounding: Rounding) -> Option<u64> {
    let format = format.into();
    let bias = 16383 - format.rebias;
    let layout = Layout {
        digits: format.fraction_bits + 1,
        lowest: 1 - bias - format.fraction_bits as i32,
        special: format.special,
    };
    let number = exact.rounded(&layout, rounding)?;
    // The integer bit adds one to the exponent field.
    let field = number.exponent.saturating_sub(1) << format.fraction_bits;
    Some(u64::from(number.negative) << format.sign_shift | (field + number.significand))
}

/// The same bits, a NaN made quiet.
pub(super) fn quiet(bits: u64, precision: Precision) -> u64 {
    let format = Format::from(precision);
    let bits = bits & mask(format.sign_shift + 1);
    if bits & mask(format.sign_shift) > format.infinity() {
        bits | format.quiet_bit()
    } else {
        bits
    }
}

#[cfg(test)]
mod tests;
