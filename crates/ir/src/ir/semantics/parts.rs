//! The exponent and the significand of a float, the estimate of its reciprocal, and the
//! choices x86 makes by its class.

use super::{estimate, mask};
use crate::ir::{ChosenSign, SignificandInterval};
use vlk_types::types::Precision;

/// Where the parts of a float of a format are.
struct Layout {
    fraction: u32,
    bias: i32,
    sign: u64,
    infinity: u64,
    quiet: u64,
}

impl Layout {
    fn new(precision: Precision) -> Self {
        let bits = u32::from(precision.bits());
        let fraction = match precision {
            Precision::Single => 23,
            Precision::Double => 52,
        };
        let sign = 1 << (bits - 1);
        Self {
            fraction,
            bias: (1 << (bits - fraction - 2)) - 1,
            sign,
            infinity: (sign - 1) & !mask(fraction),
            quiet: 1 << (fraction - 1),
        }
    }

    fn magnitude(&self, value: u64) -> u64 {
        value & (self.sign - 1)
    }

    fn nan(&self, value: u64) -> bool {
        self.magnitude(value) > self.infinity
    }

    fn signaling(&self, value: u64) -> bool {
        self.nan(value) && value & self.quiet == 0
    }

    /// The exponent of a number other than zero, and its fraction were it not subnormal.
    fn normal(&self, value: u64) -> (i32, u64) {
        let (field, fraction) = (
            self.magnitude(value) >> self.fraction,
            value & mask(self.fraction),
        );
        if field != 0 {
            return (field as i32 - self.bias, fraction);
        }
        let shift = fraction.leading_zeros() - (63 - self.fraction);
        (
            1 - shift as i32 - self.bias,
            fraction << shift & mask(self.fraction),
        )
    }
}

/// The bit of the fraction that tells a quiet NaN from a signaling one.
pub(super) fn quiet_bit(precision: Precision) -> u64 {
    Layout::new(precision).quiet
}

fn encoded(precision: Precision, value: f64) -> u64 {
    match precision {
        Precision::Single => (value as f32).to_bits().into(),
        Precision::Double => value.to_bits(),
    }
}

pub(super) fn exponent(precision: Precision, value: u64) -> u64 {
    let layout = Layout::new(precision);
    if layout.nan(value) {
        return value | layout.quiet;
    }
    match layout.magnitude(value) {
        0 => layout.sign | layout.infinity,
        magnitude if magnitude == layout.infinity => magnitude,
        _ => encoded(precision, layout.normal(value).0.into()),
    }
}

pub(super) fn significand(
    precision: Precision,
    interval: SignificandInterval,
    (positive, refused): (bool, bool),
    value: u64,
) -> u64 {
    let layout = Layout::new(precision);
    if layout.nan(value) {
        return value | layout.quiet;
    }
    let magnitude = layout.magnitude(value);
    let sign = value & layout.sign;
    if refused && sign != 0 && magnitude != 0 {
        return layout.sign | layout.infinity | layout.quiet;
    }
    let scaled = if magnitude == 0 || magnitude == layout.infinity {
        encoded(precision, 1.0)
    } else {
        let (exponent, fraction) = layout.normal(value);
        let halved = match interval {
            SignificandInterval::OneToTwo => false,
            SignificandInterval::HalfToTwo => exponent & 1 != 0,
            SignificandInterval::HalfToOne => true,
            SignificandInterval::ThreeQuartersToThreeHalves => fraction & layout.quiet != 0,
        };
        encoded(precision, if halved { 0.5 } else { 1.0 }) | fraction
    };
    if positive { scaled } else { sign | scaled }
}

pub(super) fn chosen(
    precision: Precision,
    (larger, absolute, sign): (bool, bool, ChosenSign),
    args: &[u64],
) -> u64 {
    let layout = Layout::new(precision);
    let (a, b) = (args[0], args[1]);
    if let Some(signaling) = [a, b].into_iter().find(|value| layout.signaling(*value)) {
        return signaling | layout.quiet;
    }
    let negative = |value: u64| value & layout.sign != 0;
    let smaller = if absolute && layout.magnitude(a) != layout.magnitude(b) {
        layout.magnitude(a) < layout.magnitude(b)
    } else if !absolute && negative(a) && negative(b) {
        a > b
    } else {
        negative(a) || !negative(b) && a < b
    };
    let chosen = if layout.nan(b) || !layout.nan(a) && smaller != larger {
        a
    } else {
        b
    };
    let magnitude = layout.magnitude(chosen);
    match sign {
        ChosenSign::First => a & layout.sign | magnitude,
        ChosenSign::Chosen => chosen,
        ChosenSign::Positive => magnitude,
        ChosenSign::Negative => layout.sign | magnitude,
    }
}

pub(super) fn reciprocal_estimate(
    precision: Precision,
    (square_root, flushed): (bool, bool),
    value: u64,
) -> u64 {
    let layout = Layout::new(precision);
    let (magnitude, sign) = (layout.magnitude(value), value & layout.sign);
    let default_nan = layout.infinity | layout.quiet;
    if layout.nan(value) {
        return if flushed {
            default_nan
        } else {
            value | layout.quiet
        };
    }
    let least = if flushed {
        1 << layout.fraction
    } else if square_root {
        1
    } else {
        // The reciprocal of a smaller one is out of range.
        1 << (layout.fraction - 2)
    };
    if magnitude < least {
        return sign | layout.infinity;
    }
    if square_root && sign != 0 {
        return default_nan;
    }
    if magnitude == layout.infinity {
        return sign;
    }
    let (exponent, fraction) = layout.normal(value);
    let unused = layout.fraction - 8;
    let top = (fraction >> unused) as u32;
    // For the square root an odd exponent scales the operand to [1/2, 1), an even one to
    // [1/4, 1/2).
    let (scaled, power) = if !square_root {
        (256 | top, -1 - exponent)
    } else if exponent & 1 != 0 {
        (256 | top, (-1 - exponent) / 2)
    } else {
        (128 | top >> 1, -exponent / 2 - 1)
    };
    let significand = u64::from(estimate(scaled, square_root)) << unused;
    match power + layout.bias {
        power @ 1.. => {
            sign | (power as u64) << layout.fraction | significand & mask(layout.fraction)
        }
        _ if flushed => sign,
        power => sign | significand >> (1 - power),
    }
}

/// The numbers a fix-up gives for 9 to 13 in its table; the two after them are the largest
/// of the format, of either sign.
pub const FIXED: [f64; 5] = [-1.0, 1.0, 0.5, 90.0, std::f64::consts::FRAC_PI_2];

pub(super) fn fixed(precision: Precision, args: &[u64]) -> u64 {
    let layout = Layout::new(precision);
    let (old, value, table) = (args[0], args[1], args[2]);
    let negative = value & layout.sign != 0;
    let class = match layout.magnitude(value) {
        magnitude if magnitude > layout.infinity => u32::from(layout.signaling(value)),
        0 => 2,
        _ if value == encoded(precision, 1.0) => 3,
        magnitude if magnitude == layout.infinity => 5 - u32::from(negative),
        _ => 7 - u32::from(negative),
    };
    let nan = layout.infinity | layout.quiet;
    match table >> (4 * class) & 15 {
        0 => old,
        1 => value,
        2 => value | nan,
        3 => layout.sign | nan,
        4 => layout.sign | layout.infinity,
        5 => layout.infinity,
        6 => value & layout.sign | layout.infinity,
        7 => layout.sign,
        8 => 0,
        response @ (14 | 15) => ((response & 1) * layout.sign) | (layout.infinity - 1),
        response => encoded(precision, FIXED[response as usize - 9]),
    }
}
