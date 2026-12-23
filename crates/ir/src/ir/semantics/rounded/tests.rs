use super::apply;
use crate::ir::semantics;
use crate::ir::{RoundedOperation, Rounding};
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
        let to = operation.result();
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
