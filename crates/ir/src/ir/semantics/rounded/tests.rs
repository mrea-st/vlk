use super::apply;
use crate::ir::semantics;
use crate::ir::{Operation, RoundedOperation, Rounding};
use vlk_types::types::Precision::{self, Double, Single};

fn operations() -> Vec<RoundedOperation> {
    use RoundedOperation::*;
    let mut operations = vec![Narrow];
    for precision in [Single, Double] {
        operations.extend(
            [Add, Subtract, Multiply, Divide, SquareRoot, MultiplyAdd]
                .map(|operation: fn(Precision) -> RoundedOperation| operation(precision)),
        );
        for (signed, bits) in [(false, 32), (true, 32), (false, 64), (true, 64)] {
            operations.push(FromInteger {
                signed,
                bits,
                to: precision,
            });
        }
    }
    operations
}

/// Bits whose exponents are near each other, near the ends of the range or anywhere, and
/// whose fractions are full, short or all ones.
fn operand(state: &mut u64, precision: Precision) -> u64 {
    let mut next = || {
        *state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x14);
        *state ^ *state >> 29
    };
    let (fraction_bits, special) = match precision {
        Single => (23, 0xff),
        Double => (52, 0x7ff),
    };
    let exponent = match next() % 6 {
        0 => next() % 3,
        1 => special - next() % 3,
        2 => next() % (special + 1),
        _ => special / 2 - 30 + next() % 60,
    };
    let fraction = match next() % 4 {
        0 => next() & next() & next(),
        1 => u64::MAX << (next() % 60),
        2 => (next() % 4) << (fraction_bits - 2),
        _ => next(),
    } & semantics::mask(fraction_bits);
    let sign = next() % 2;
    sign << (precision.bits() - 1) | exponent << fraction_bits | fraction
}

fn number(bits: u64, precision: Precision) -> f64 {
    match precision {
        Single => f64::from(f32::from_bits(bits as u32)),
        Double => f64::from_bits(bits),
    }
}

/// To the nearest it is what the processor computes; the roundings down and up are that and
/// its neighbour, or both are it where it is exact, and the one toward zero is one of them.
#[test]
fn every_rounding_is_next_to_the_nearest() {
    let mut state = 1;
    for operation in operations() {
        let nearest = operation.nearest();
        let to = operation.result().expect("a single or a double");
        for _ in 0..20_000 {
            let args: Vec<u64> = (0..nearest.arity().expect("a fixed count"))
                .map(|_| operand(&mut state, nearest.argument_precision().unwrap_or(Double)))
                .collect();
            let expected = semantics::apply(nearest, &args);
            let rounded = |rounding| apply(operation, rounding, &args);
            let context = format!("{operation:?} of {args:x?}");
            if number(expected, to).is_nan() {
                assert_eq!(rounded(Rounding::NearestEven), None, "{context}");
                continue;
            }
            assert_eq!(rounded(Rounding::NearestEven), Some(expected), "{context}");
            let [down, up, zero] = [Rounding::Down, Rounding::Up, Rounding::TowardZero]
                .map(|rounding| rounded(rounding).expect("a number"));
            let next = |bits: u64| match to {
                Single => u64::from(f32::from_bits(bits as u32).next_up().to_bits()),
                Double => f64::from_bits(bits).next_up().to_bits(),
            };
            let [low, high] = [down, up].map(|bits| number(bits, to));
            assert!(
                low == high || number(next(down), to) == high,
                "{context}: {down:x} {up:x}"
            );
            assert!([down, up].contains(&expected), "{context}: {down:x} {up:x}");
            let toward_zero = if number(expected, to).is_sign_negative() {
                up
            } else {
                down
            };
            if low != 0.0 || high != 0.0 {
                assert_eq!(zero, toward_zero, "{context}");
            }
        }
    }
}

/// The table of special cases in the manual, and results at the ends of the range.
#[test]
fn scaling_takes_the_power_down_to_an_integer() {
    let scale = |a: f64, b: f64, rounding| {
        let op = Operation::FloatScale(Double).rounded(rounding);
        f64::from_bits(semantics::apply(op, &[a.to_bits(), b.to_bits()]))
    };
    let nearest = |a, b| scale(a, b, Rounding::NearestEven);
    let (infinity, nan) = (f64::INFINITY, f64::NAN);
    for (a, b, expected) in [
        (1.5, 2.9, 6.0),
        (1.5, -0.1, 0.75),
        (-3.0, 1e300, -infinity),
        (-3.0, -infinity, -0.0),
        (-0.0, 1e300, -0.0),
        (-0.0, -infinity, -0.0),
        (-infinity, -1e300, -infinity),
        (-infinity, infinity, -infinity),
        (nan, infinity, infinity),
        (nan, -infinity, 0.0),
        (f64::from_bits(1), 2097.0, 2f64.powi(1023)),
    ] {
        assert_eq!(nearest(a, b).to_bits(), expected.to_bits(), "{a} by {b}");
    }
    let signaling = f64::from_bits(0x7ff0_0000_0000_0001);
    for (a, b) in [
        (nan, 1.0),
        (1.0, nan),
        (infinity, nan),
        (0.0, infinity),
        (infinity, -infinity),
        (signaling, infinity),
        (signaling, -infinity),
    ] {
        assert!(nearest(a, b).is_nan(), "{a} by {b}");
    }
    let least = f64::from_bits(1);
    assert_eq!(scale(1.0, -5000.0, Rounding::Up), least);
    assert_eq!(scale(-1.0, -5000.0, Rounding::Up).to_bits(), 1 << 63);
    assert_eq!(scale(1.0, 5000.0, Rounding::TowardZero), f64::MAX);
    // Halfway between the least number and twice that.
    assert_eq!(scale(1.5, -1074.0, Rounding::NearestEven), 2.0 * least);
    assert_eq!(scale(1.5, -1074.0, Rounding::Down), least);
}

#[test]
fn halves_round_as_the_direction_says() {
    use Rounding::*;
    let every = |value: f64| {
        [NearestEven, NearestAway, TowardZero, Down, Up].map(|rounding| {
            let half = Operation::FloatToHalf(Double).rounded(rounding);
            semantics::apply(half, &[value.to_bits()])
        })
    };
    // Halfway between one and the next half, past the largest, and below the least.
    let one = 0x3c00;
    let halfway = 1.0 + 2f64.powi(-11);
    assert_eq!(every(halfway), [one, one + 1, one, one, one + 1]);
    let sign = 0x8000;
    assert_eq!(
        every(-halfway),
        [one, one + 1, one, one + 1, one].map(|half| sign | half)
    );
    assert_eq!(every(65520.0), [0x7c00, 0x7c00, 0x7bff, 0x7bff, 0x7c00]);
    assert_eq!(every(65519.0), [0x7bff, 0x7bff, 0x7bff, 0x7bff, 0x7c00]);
    assert_eq!(every(-1e-300), [sign, sign, sign, sign | 1, sign]);
    assert_eq!(every(f64::NAN), [0x7e00; 5]);
}

#[test]
fn halves_ends_and_cancelled_sums_round_as_the_direction_says() {
    use Rounding::*;
    let every = |operation, args: &[f64]| {
        let args: Vec<u64> = args.iter().map(|value| value.to_bits()).collect();
        [NearestEven, NearestAway, TowardZero, Down, Up]
            .map(|rounding| f64::from_bits(apply(operation, rounding, &args).expect("a number")))
    };
    let half = f64::EPSILON / 2.0;
    let after = 1.0 + f64::EPSILON;
    let add = RoundedOperation::Add(Double);
    assert_eq!(every(add, &[1.0, half]), [1.0, after, 1.0, 1.0, after]);
    assert_eq!(
        every(add, &[-1.0, -half]),
        [-1.0, -after, -1.0, -after, -1.0]
    );
    let multiply = RoundedOperation::Multiply(Double);
    let infinity = f64::INFINITY;
    assert_eq!(
        every(multiply, &[f64::MAX, 2.0]),
        [infinity, infinity, f64::MAX, f64::MAX, infinity]
    );
    let least = f64::from_bits(1);
    assert_eq!(
        every(multiply, &[least, -0.25]),
        [0.0, 0.0, 0.0, -least, 0.0]
    );
    let signs = every(RoundedOperation::Subtract(Double), &[3.0, 3.0]).map(f64::is_sign_negative);
    assert_eq!(signs, [false, false, false, true, false]);
}
