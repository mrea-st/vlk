use super::{literal, name, valid_inputs};
use vlk_ir::ir::semantics::fold;
use vlk_ir::ir::{Limit, Operation, Rounding, Unrepresentable};
use vlk_types::types::Precision;

const ROUNDINGS: [Rounding; 5] = [
    Rounding::TowardZero,
    Rounding::NearestEven,
    Rounding::NearestAway,
    Rounding::Down,
    Rounding::Up,
];

fn conversions() -> Vec<Operation> {
    let mut operations = Vec::new();
    for from in [Precision::Single, Precision::Double] {
        for rounding in ROUNDINGS {
            for bits in [8, 16, 32, 64] {
                for signed in [false, true] {
                    operations.push(Operation::FloatToInt {
                        signed,
                        bits,
                        from,
                        invalid: Unrepresentable::saturating(Limit::Zero),
                        rounding,
                    });
                }
            }
        }
    }
    operations
}

fn number(bits: u64, precision: Precision) -> f64 {
    match precision {
        Precision::Single => f64::from(f32::from_bits(bits as u32)),
        Precision::Double => f64::from_bits(bits),
    }
}

fn bits(value: f64, precision: Precision) -> u64 {
    match precision {
        Precision::Single => u64::from((value as f32).to_bits()),
        Precision::Double => value.to_bits(),
    }
}

/// The neighbouring float toward positive infinity, or toward negative
/// infinity with `down`.
fn next(value: f64, precision: Precision, down: bool) -> f64 {
    match precision {
        Precision::Single => f64::from(if down {
            (value as f32).next_down()
        } else {
            (value as f32).next_up()
        }),
        Precision::Double => {
            if down {
                value.next_down()
            } else {
                value.next_up()
            }
        }
    }
}

#[test]
fn valid_inputs_are_the_outermost_floats_rounding_into_the_type() {
    for op in conversions() {
        let Operation::FloatToInt {
            signed,
            bits: width,
            from,
            rounding,
            ..
        } = op
        else {
            unreachable!()
        };
        let width = i32::from(width);
        let (low, high) = if signed {
            (-(2f64.powi(width - 1)), 2f64.powi(width - 1))
        } else {
            (0.0, 2f64.powi(width))
        };
        let rounded = |value: f64| {
            number(
                fold(Operation::FloatRound(from, rounding), &[bits(value, from)]).unwrap(),
                from,
            )
        };
        let (least, greatest) = valid_inputs(op);
        let (least, greatest) = (number(least, from), number(greatest, from));
        assert!(rounded(least) >= low, "{op:?}: {least}");
        assert!(rounded(next(least, from, true)) < low, "{op:?}: {least}");
        assert!(rounded(greatest) < high, "{op:?}: {greatest}");
        assert!(
            rounded(next(greatest, from, false)) >= high,
            "{op:?}: {greatest}"
        );
    }
}

#[test]
fn bounds_of_common_conversions() {
    let truncating = |from, bits, signed| {
        let (least, greatest) = valid_inputs(Operation::FloatToInt {
            signed,
            bits,
            from,
            invalid: Unrepresentable::constant(Limit::Least),
            rounding: Rounding::TowardZero,
        });
        (literal(least, from), literal(greatest, from))
    };
    assert_eq!(
        truncating(Precision::Double, 32, true),
        (
            "-0x1.00000001fffffp31".to_owned(),
            "0x1.fffffffffffffp30".to_owned()
        )
    );
    assert_eq!(
        truncating(Precision::Single, 32, true),
        ("-0x1p31f".to_owned(), "0x1.fffffep30f".to_owned())
    );
    assert_eq!(
        truncating(Precision::Double, 64, false),
        (
            "-0x1.fffffffffffffp-1".to_owned(),
            "0x1.fffffffffffffp63".to_owned()
        )
    );
    assert_eq!(literal(0, Precision::Double), "0.0");
    assert_eq!(literal(1, Precision::Double), "0x0.0000000000001p-1022");
}

#[test]
fn names_say_the_type_rounding_and_results() {
    let named = |signed, rounding, invalid| {
        name(Operation::FloatToInt {
            signed,
            bits: 32,
            from: Precision::Double,
            invalid,
            rounding,
        })
        .unwrap()
    };
    assert_eq!(
        named(
            true,
            Rounding::TowardZero,
            Unrepresentable::saturating(Limit::Zero)
        ),
        "vlk_int32_from_double_sat"
    );
    assert_eq!(
        named(
            false,
            Rounding::Down,
            Unrepresentable::saturating(Limit::Greatest)
        ),
        "vlk_uint32_from_double_floor_sat_nan_max"
    );
    assert_eq!(
        named(
            true,
            Rounding::NearestEven,
            Unrepresentable::constant(Limit::Least)
        ),
        "vlk_int32_from_double_rint_or_min"
    );
    assert_eq!(
        named(
            true,
            Rounding::TowardZero,
            Unrepresentable {
                nan: Limit::Zero,
                below: Limit::Greatest,
                above: Limit::Least,
            }
        ),
        "vlk_int32_from_double_nan_zero_below_max_above_min"
    );
}
