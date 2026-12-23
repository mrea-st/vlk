use super::{narrow, quiet, widen};
use crate::ir::Rounding;
use vlk_types::types::Precision::{self, Double, Single};

/// The sign bit's place, the exponent field's width, the fraction's width
/// and the exponent bias of the two formats.
fn layout(precision: Precision) -> (u32, u32, u32, i32) {
    match precision {
        Single => (31, 8, 23, 127),
        Double => (63, 11, 52, 1023),
    }
}

/// The magnitude `m * 2^q` a float's bits encode. The bits of an infinity
/// give the power of two past the largest value, which is where rounding to
/// nearest starts to give one.
fn magnitude(bits: u64, precision: Precision) -> (u64, i32) {
    let (_, exponent_bits, fraction_bits, bias) = layout(precision);
    let field = (bits >> fraction_bits) & ((1 << exponent_bits) - 1);
    let fraction = bits & ((1 << fraction_bits) - 1);
    let scale = bias + fraction_bits as i32;
    if field == 0 {
        (fraction, 1 - scale)
    } else {
        (fraction | 1 << fraction_bits, field as i32 - scale)
    }
}

/// The magnitude of an extended value: the significand is an integer of 63
/// fraction bits, and the exponent field of zero counts as one.
fn extended_magnitude(significand: u64, top: u64) -> (u64, i32) {
    let field = (top & 0x7fff) as i32;
    (significand, field.max(1) - 16383 - 63)
}

/// Two magnitudes as multiples of one power of two.
fn aligned(a: (u64, i32), b: (u64, i32)) -> (u128, u128) {
    let unit = a.1.min(b.1);
    let scaled = |(value, power): (u64, i32)| {
        let shift = (power - unit) as u32;
        assert!(value == 0 || shift < u128::from(value).leading_zeros());
        if value == 0 {
            0
        } else {
            u128::from(value) << shift
        }
    };
    (scaled(a), scaled(b))
}

fn is_nan(bits: u64, precision: Precision) -> bool {
    let (_, exponent_bits, fraction_bits, _) = layout(precision);
    (bits >> fraction_bits) & ((1 << exponent_bits) - 1) == (1 << exponent_bits) - 1
        && bits & ((1 << fraction_bits) - 1) != 0
}

/// Every exponent of the format with fractions at and beside its ends, both signs.
fn floats(precision: Precision) -> impl Iterator<Item = u64> {
    let (sign, exponent_bits, fraction_bits, _) = layout(precision);
    let ones = (1u64 << fraction_bits) - 1;
    let fractions = [
        0,
        1,
        2,
        3,
        ones / 2,
        ones / 2 + 1,
        ones / 2 + 2,
        ones - 1,
        ones,
        ones / 3,
    ];
    (0..1u64 << exponent_bits).flat_map(move |field| {
        fractions.into_iter().flat_map(move |fraction| {
            [0, 1].map(|negative| negative << sign | field << fraction_bits | fraction)
        })
    })
}

fn check_widening(bits: u64, precision: Precision) {
    let (sign, exponent_bits, fraction_bits, _) = layout(precision);
    let (significand, top) = widen(bits, precision, true);
    assert_eq!(top >> 15, bits >> sign, "{bits:#x}");
    let field = (bits >> fraction_bits) & ((1 << exponent_bits) - 1);
    let fraction = bits & ((1 << fraction_bits) - 1);
    if field == (1 << exponent_bits) - 1 {
        assert_eq!(top & 0x7fff, 0x7fff, "{bits:#x}");
        let payload = fraction << (63 - fraction_bits);
        let expected = if fraction == 0 {
            1 << 63
        } else {
            3 << 62 | payload
        };
        assert_eq!(significand, expected, "{bits:#x}");
        let kept = widen(bits, precision, false);
        assert_eq!(kept, (1 << 63 | payload, top), "{bits:#x}");
        assert_eq!(
            narrow(kept.0, kept.1, precision, Rounding::NearestEven),
            quiet(bits, precision)
        );
    } else {
        assert_eq!(widen(bits, precision, false), (significand, top));
        // The integer bit is clear in a zero alone: every other value is normal.
        assert_eq!(significand >> 63 == 0, field == 0 && fraction == 0);
        assert_eq!(significand == 0, top & 0x7fff == 0);
        let (wide, narrow) = aligned(
            extended_magnitude(significand, top),
            magnitude(bits, precision),
        );
        assert_eq!(wide, narrow, "{bits:#x}");
    }
    let mut back = bits;
    if is_nan(bits, precision) {
        back |= 1 << (fraction_bits - 1);
    }
    assert_eq!(quiet(bits, precision), back, "{bits:#x}");
    assert_eq!(
        narrow(significand, top, precision, Rounding::NearestEven),
        back,
        "{bits:#x}"
    );
}

#[test]
fn widening_is_exact_and_rounding_undoes_it() {
    for precision in [Single, Double] {
        floats(precision).for_each(|bits| check_widening(bits, precision));
    }
}

#[test]
#[ignore = "checks all 2^32 singles"]
fn every_single_widens_exactly_and_rounds_back() {
    (0..=u32::MAX).for_each(|bits| check_widening(u64::from(bits), Single));
}

#[test]
fn widened_values_have_their_published_encodings() {
    for (bits, precision, expected) in [
        // 1.5, -2.0, the smallest normal and subnormal, infinity, a quiet and
        // two signalling NaNs, and negative zero.
        (0x3ff8_0000_0000_0000, Double, (0xc000 << 48, 0x3fff)),
        (0xc000_0000_0000_0000, Double, (0x8000 << 48, 0xc000)),
        (0x0010_0000_0000_0000, Double, (0x8000 << 48, 0x3c01)),
        (0x0000_0000_0000_0001, Double, (0x8000 << 48, 0x3bcd)),
        (0x7ff0_0000_0000_0000, Double, (0x8000 << 48, 0x7fff)),
        (0x7ff8_0000_0000_0000, Double, (0xc000 << 48, 0x7fff)),
        (
            0x7ff0_0000_0000_0001,
            Double,
            (0xc000_0000_0000_0800, 0x7fff),
        ),
        (0xfff4_0000_0000_0000, Double, (0xe000 << 48, 0xffff)),
        (0x8000_0000_0000_0000, Double, (0, 0x8000)),
        (0x3fc0_0000, Single, (0xc000 << 48, 0x3fff)),
        (0x0080_0000, Single, (0x8000 << 48, 0x3f81)),
        (0x0000_0001, Single, (0x8000 << 48, 0x3f6a)),
        (0x7f80_0001, Single, (0xc000_0100_0000_0000, 0x7fff)),
    ] {
        assert_eq!(widen(bits, precision, true), expected, "{bits:#x}");
    }
}

/// Rounds `significand` and `top`, a finite value, and compares the result
/// with the two floats beside it.
fn check_rounding(significand: u64, top: u64, precision: Precision) {
    let (sign, exponent_bits, fraction_bits, bias) = layout(precision);
    let result = narrow(significand, top, precision, Rounding::NearestEven);
    let context = format!("{significand:#x} {top:#x}: {result:#x}");
    assert_eq!(result >> sign, top >> 15 & 1, "{context}");
    let result = result & ((1 << sign) - 1);
    let infinity = ((1u64 << exponent_bits) - 1) << fraction_bits;
    let exact = extended_magnitude(significand, top);
    // The power of two of the leading bit, when there is one.
    let leading = exact.1 + 63 - significand.leading_zeros() as i32;
    if significand == 0 || leading < -bias - fraction_bits as i32 {
        assert_eq!(result, 0, "{context}");
        return;
    }
    if leading > bias {
        assert_eq!(result, infinity, "{context}");
        return;
    }
    assert!(result <= infinity, "{context}");
    // In units of the last place of the exact value, which is the finer one.
    let distance = |bits: u64| {
        let float = magnitude(bits, precision);
        assert!(float.1 >= exact.1, "{context}");
        let (exact, float) = aligned(exact, float);
        exact.abs_diff(float)
    };
    for beside in [result.checked_sub(1), Some(result + 1)] {
        let Some(beside) = beside.filter(|bits| *bits <= infinity) else {
            continue;
        };
        let (near, far) = (distance(result), distance(beside));
        assert!(
            near < far || (near == far && result & 1 == 0),
            "{context}, beside {beside:#x}"
        );
    }
}

#[test]
fn rounding_gives_the_nearest_float() {
    let mut seed = 0x1234_5678_9abc_def0u64;
    let mut random = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for precision in [Single, Double] {
        let (_, _, fraction_bits, bias) = layout(precision);
        let lost = 63 - fraction_bits;
        // Every exponent around the format's range, and the ends of the wider one.
        let near = 16383 - bias - 80..=16383 + bias + 3;
        for exponent in (0..3).chain(near).chain(0x7ffc..0x7fff) {
            let half = 1u64 << (lost - 1);
            let mut significands = vec![1 << 63, u64::MAX];
            // A half and one either side of it, past an even and an odd float.
            for kept in [1u64 << 63, 1 << 63 | 1 << lost, u64::MAX << lost] {
                significands.extend([1, half - 1, half, half + 1].map(|rest| kept | rest));
            }
            // The same places for a result with fewer bits, a subnormal.
            for bit in 0..64 {
                let half = 1u64 << bit;
                significands.extend([half, half | 1, half | half >> 1, half.wrapping_sub(1)]);
            }
            significands.extend((0..8).map(|_| random()));
            for significand in significands {
                // With the integer bit clear, only the exponent zero has a value.
                let significand = if exponent == 0 {
                    significand
                } else {
                    significand | 1 << 63
                };
                for sign in [0, 0x8000] {
                    check_rounding(significand, sign | exponent as u64, precision);
                }
            }
        }
    }
}

#[test]
fn rounding_handles_the_ends_of_the_range_and_every_unusual_encoding() {
    let top = 1u64 << 63;
    for (significand, exponent, single, double) in [
        // Half the smallest subnormal ties to zero; past it, up to the smallest.
        (top, 0x3f69, 0, 0x3690_0000_0000_0000),
        (top | 1, 0x3f69, 1, 0x3690_0000_0000_0000),
        (top, 0x3bcc, 0, 0),
        (top | 1, 0x3bcc, 0, 1),
        (u64::MAX, 0x3bcb, 0, 0),
        // Just below the smallest normal, up to it.
        (u64::MAX, 0x3f80, 0x0080_0000, 0x3810_0000_0000_0000),
        (u64::MAX, 0x3c00, 0, 0x0010_0000_0000_0000),
        // The largest value, the halfway point to infinity and just below it.
        (
            0xffff_ff00 << 32,
            0x407e,
            0x7f7f_ffff,
            0x47ef_ffff_e000_0000,
        ),
        (
            0xffff_ff80 << 32,
            0x407e,
            0x7f80_0000,
            0x47ef_ffff_f000_0000,
        ),
        (
            0xffff_ff7f_ffff_ffff,
            0x407e,
            0x7f7f_ffff,
            0x47ef_ffff_f000_0000,
        ),
        (
            0xffff_ffff_ffff_fc00,
            0x43fe,
            0x7f80_0000,
            0x7ff0_0000_0000_0000,
        ),
        (
            0xffff_ffff_ffff_fbff,
            0x43fe,
            0x7f80_0000,
            0x7fef_ffff_ffff_ffff,
        ),
        // A value that would round up twice on its way through a double.
        (
            0x8000_0080_0000_0001,
            0x3fff,
            0x3f80_0001,
            0x3ff0_0000_1000_0000,
        ),
        // Infinity; NaNs, signalling and quiet, keep the top of the payload.
        (top, 0x7fff, 0x7f80_0000, 0x7ff0_0000_0000_0000),
        (top | 1, 0x7fff, 0x7fc0_0000, 0x7ff8_0000_0000_0000),
        (0xa000 << 48, 0xffff, 0xffe0_0000, 0xfffc_0000_0000_0000),
        (
            0xc000_0100_0000_0800,
            0x7fff,
            0x7fc0_0001,
            0x7ff8_0000_2000_0001,
        ),
        // A denormal, and a pseudo-denormal worth the smallest normal.
        (1, 0, 0, 0),
        (top, 0x8000, 0x8000_0000, 1 << 63),
        // An unnormal, a pseudo-infinity and a pseudo-NaN are no values.
        (1, 0x3fff, 0xffc0_0000, 0xfff8_0000_0000_0000),
        (0, 0x0001, 0xffc0_0000, 0xfff8_0000_0000_0000),
        (0, 0x7fff, 0xffc0_0000, 0xfff8_0000_0000_0000),
        (1 << 62, 0x7fff, 0xffc0_0000, 0xfff8_0000_0000_0000),
    ] {
        assert_eq!(
            narrow(significand, exponent, Single, Rounding::NearestEven),
            single,
            "{significand:#x} {exponent:#x}"
        );
        assert_eq!(
            narrow(significand, exponent, Double, Rounding::NearestEven),
            double,
            "{significand:#x} {exponent:#x}"
        );
        // The bits above the sign are no part of the value.
        assert_eq!(
            narrow(
                significand,
                exponent | 0xabcd << 16,
                Double,
                Rounding::NearestEven
            ),
            double
        );
    }
}
