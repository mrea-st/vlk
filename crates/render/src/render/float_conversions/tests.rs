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
fn literals_spell_floats_exactly_in_hexadecimal() {
    for (value, precision, spelling) in [
        (
            (-2_147_483_649.0f64).next_up(),
            Precision::Double,
            "-0x1.00000001fffffp31",
        ),
        (-2_147_483_648.0, Precision::Single, "-0x1p31f"),
        (
            2_147_483_648.0f32.next_down().into(),
            Precision::Single,
            "0x1.fffffep30f",
        ),
        (
            (-1.0f64).next_up(),
            Precision::Double,
            "-0x1.fffffffffffffp-1",
        ),
        (0.0, Precision::Double, "0.0"),
        (
            f64::from_bits(1),
            Precision::Double,
            "0x0.0000000000001p-1022",
        ),
    ] {
        assert_eq!(
            literal(bits(value, precision), precision),
            spelling,
            "{value}"
        );
    }
}

#[test]
fn names_are_distinct_identifiers_for_distinct_conversions() {
    const LIMITS: [Limit; 3] = [Limit::Zero, Limit::Least, Limit::Greatest];
    let mut names = std::collections::HashMap::new();
    for op in conversions() {
        let Operation::FloatToInt {
            signed,
            bits,
            from,
            rounding,
            ..
        } = op
        else {
            unreachable!()
        };
        for nan in LIMITS {
            for below in LIMITS {
                for above in LIMITS {
                    let op = Operation::FloatToInt {
                        signed,
                        bits,
                        from,
                        invalid: Unrepresentable { nan, below, above },
                        rounding,
                    };
                    let name = name(op).unwrap();
                    assert!(
                        name.starts_with("vlk_")
                            && name
                                .bytes()
                                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_'),
                        "{name}"
                    );
                    if let Some(other) = names.insert(name.clone(), op) {
                        panic!("{name}: {op:?} and {other:?}");
                    }
                }
            }
        }
    }
    assert_eq!(
        name(Operation::FloatToInt {
            signed: false,
            bits: 32,
            from: Precision::Double,
            invalid: Unrepresentable::saturating(Limit::Greatest),
            rounding: Rounding::Down,
        })
        .unwrap(),
        "vlk_uint32_from_double_floor_sat_nan_max"
    );
}
