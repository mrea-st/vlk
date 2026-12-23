use super::*;
use ExtendedArithmetic::{Add, Div, Mul, Sqrt, Sub};

const ONE: Extended = (1 << 63, 0x3fff);
const INFINITY: Extended = (1 << 63, 0x7fff);
const ZERO: Extended = (0, 0);

fn negated((significand, top): Extended) -> Extended {
    (significand, top ^ 0x8000)
}

fn apply(op: ExtendedArithmetic, a: Extended, b: Extended) -> Extended {
    arithmetic(op, &[a.0, a.1, b.0, b.1])
}

/// The results are the exact ones, computed with fractions and rounded to 64
/// bits by the format's definition.
#[test]
fn arithmetic_rounds_the_exact_result() {
    #[rustfmt::skip]
    let cases = [
        (Div, [0xffffffffffffffff, 0x436a, 0xffffffffffffffff, 0x3fff], [0x8000000000000000, 0x436a]),
        (Div, [0xb7cb41daab79e6cc, 0xc040, 0x79441b5ee70c4b07, 0x0], [0x8000000000000000, 0xffff]),
        (Div, [0x8000000000000000, 0xbff5, 0x8000000000000001, 0x4040], [0xfffffffffffffffe, 0xbfb3]),
        (Div, [0x8000000000000001, 0x4008, 0x8000000000000000, 0x403e], [0x8000000000000001, 0x3fc9]),
        (Mul, [0xedbda382064f768e, 0xfffd, 0xedf3730000000000, 0x4040], [0x8000000000000000, 0xffff]),
        (Sub, [0x8000000000000001, 0x8001, 0xb993726683a85125, 0x8001], [0x3993726683a85124, 0x0]),
        (Div, [0x7227a3878f2528fc, 0x0, 0x8000000000000000, 0x4040], [0x0, 0x0]),
        (Sqrt, [0xb8454f69ea8bce21, 0x403e, 0x0, 0x0], [0xd931b58963d0d3f1, 0x401e]),
        (Sub, [0xffffffffffffffff, 0xbfff, 0x84f8700000000000, 0x8001], [0xffffffffffffffff, 0xbfff]),
        (Sub, [0xc25f058faac9e3a, 0x8000, 0x9a6040a84dd5f400, 0xbfff], [0x9a6040a84dd5f400, 0x3fff]),
        (Mul, [0xfa74fc53c906be5e, 0x403e, 0x98a2d422bbd1c53, 0x0], [0x9554c36448a0cba5, 0x3d]),
        (Div, [0xd8ead4f29e849eac, 0xc000, 0xf7894d276b358ed0, 0x3fff], [0xe055854156898329, 0xbfff]),
        (Div, [0x69c9fa8f10917891, 0x0, 0xc005be4a34cf26ba, 0xb9a2], [0x8d09161002e1944f, 0x865d]),
        (Div, [0x8000000000000000, 0x4000, 0x8000000000000001, 0x3ffe], [0xfffffffffffffffe, 0x4000]),
        (Sqrt, [0xcb52360000000000, 0x403e, 0x0, 0x0], [0xe42528c2ea32fb53, 0x401e]),
        (Mul, [0x8000000000000000, 0xc040, 0xd088330000000000, 0x3fe3], [0xd088330000000000, 0xc024]),
        (Add, [0x519457e14ce95682, 0x8000, 0x1108c0fe8fa74bba, 0x0], [0x408b96e2bd420ac8, 0x8000]),
        (Mul, [0xe1e77d606c064f97, 0x4040, 0x8000000000000001, 0xc040], [0xe1e77d606c064f99, 0xc081]),
        (Sub, [0x8000000000000000, 0xbfe3, 0x8000000000000001, 0x2], [0x8000000000000000, 0xbfe3]),
        (Sub, [0xe40ec60000000000, 0x4040, 0x8000000000000001, 0x403f], [0xa40ec60000000000, 0x4040]),
        (Add, [0x69b8e355338ba05a, 0x0, 0x8000000000000001, 0xc040], [0x8000000000000001, 0xc040]),
        (Mul, [0xfefbca0000000000, 0xce21, 0x8438b80000000000, 0xbffe], [0x83b2528129300000, 0x4e21]),
        (Add, [0xf0dcda0000000000, 0x3ffe, 0x8000000000000000, 0xc000], [0x8791930000000000, 0xbfff]),
        (Sub, [0xffffffffffffffff, 0x8001, 0x8000000000000001, 0x7ffd], [0x8000000000000001, 0xfffd]),
        (Add, [0xffffffffffffffff, 0x8001, 0x8000000000000001, 0x403f], [0x8000000000000001, 0x403f]),
        (Mul, [0xcfaf900000000000, 0xbfb9, 0x8000000000000001, 0x3fff], [0xcfaf900000000002, 0xbfb9]),
        (Mul, [0x831790697c9e1941, 0x4040, 0x8e2c020000000000, 0x3ffe], [0x919b365b08c3e04f, 0x403f]),
        (Add, [0xd60e9cbce6c1d939, 0x7ffe, 0x8000000000000001, 0x403f], [0xd60e9cbce6c1d939, 0x7ffe]),
        (Div, [0xffffffffffffffff, 0x3ffe, 0xcd23e80000000000, 0xfffe], [0x27ef03e9581ad4e6, 0x8000]),
        (Mul, [0x8000000000000001, 0xc03e, 0xd77e5b0000000000, 0xa8d], [0xd77e5b0000000002, 0x8acc]),
        (Sub, [0xbb3cf9b576cd0f0c, 0xbfff, 0xa0decbb68cb63068, 0x2], [0xbb3cf9b576cd0f0c, 0xbfff]),
        (Mul, [0x8901444ede2f43a6, 0x1, 0xe72302740c7e45ed, 0x3fff], [0xf765c23f3e207673, 0x1]),
        (Sqrt, [0xdff7630000000000, 0x3fff, 0x0, 0x0], [0xa950bbdd31e7b21c, 0x3fff]),
        (Sub, [0xca778117e58097cf, 0xbfff, 0x8000000000000000, 0x3ffe], [0x853bc08bf2c04be8, 0xc000]),
        (Sub, [0x759c1bda9a5447bc, 0x0, 0xd77bb80000000000, 0xbffe], [0xd77bb80000000000, 0x3ffe]),
        (Add, [0x8000000000000001, 0xfffe, 0x8000000000000000, 0xc000], [0x8000000000000001, 0xfffe]),
        (Div, [0xffffffffffffffff, 0x8002, 0xa070620bc052cc4b, 0x8002], [0xcc3d57e77e652fbb, 0x3fff]),
        (Div, [0xffffffffffffffff, 0x4000, 0xffffffffffffffff, 0xd8be], [0x8000000000000000, 0xa741]),
        (Add, [0xfa687b0000000000, 0xbfff, 0x8000000000000000, 0xfffe], [0x8000000000000000, 0xfffe]),
        (Mul, [0x8000000000000001, 0xfffe, 0x8000000000000001, 0xc000], [0x8000000000000000, 0x7fff]),
    ];
    for (op, args, [significand, top]) in cases {
        assert_eq!(
            arithmetic(op, &args),
            (significand, top),
            "{op:?} {args:x?}"
        );
    }
}

/// With 64 bits, more than twice those of a single and two, rounding twice is
/// the same as rounding once.
#[test]
fn single_operations_agree_with_the_machine() {
    use vlk_types::types::Precision::Single;
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        f32::from_bits((state >> 20) as u32)
    };
    for _ in 0..200_000 {
        let (a, b) = (next(), next());
        let wide = |value: f32| super::super::widen(u64::from(value.to_bits()), Single, true);
        for (op, expected) in [
            (Add, a + b),
            (Sub, a - b),
            (Mul, a * b),
            (Div, a / b),
            (Sqrt, a.sqrt()),
        ] {
            let (significand, top) = apply(op, wide(a), wide(b));
            let result = f32::from_bits(super::super::narrow(significand, top, Single) as u32);
            assert!(
                result.to_bits() == expected.to_bits() || result.is_nan() && expected.is_nan(),
                "{op:?} {a:e} {b:e}: {result:e}, not {expected:e}"
            );
        }
    }
}

#[test]
fn special_values_follow_the_manual() {
    let quiet = (0xc000_0000_0000_1234, 0x7fff);
    let signalling = (0xa000_0000_0000_0000, 0x7fff);
    let unsupported = (1, 0x3fff);
    for (op, a, b, expected) in [
        (Sub, INFINITY, INFINITY, DEFAULT_NAN),
        (Add, INFINITY, INFINITY, INFINITY),
        (Mul, INFINITY, ZERO, DEFAULT_NAN),
        (Div, ZERO, ZERO, DEFAULT_NAN),
        (Div, INFINITY, INFINITY, DEFAULT_NAN),
        (Div, negated(ONE), ZERO, negated(INFINITY)),
        (Div, ONE, negated(INFINITY), negated(ZERO)),
        (Add, ONE, unsupported, DEFAULT_NAN),
        (Add, quiet, unsupported, DEFAULT_NAN),
        (Sub, ONE, ONE, ZERO),
        (Add, negated(ZERO), negated(ZERO), negated(ZERO)),
        (Add, ZERO, negated(ZERO), ZERO),
        (Add, ONE, quiet, quiet),
        (Add, signalling, ONE, (0xe000_0000_0000_0000, 0x7fff)),
        (Mul, signalling, quiet, quiet),
        (
            Mul,
            quiet,
            (0xd000_0000_0000_0000, 0xffff),
            (0xd000_0000_0000_0000, 0xffff),
        ),
        (Mul, negated(quiet), quiet, quiet),
        (Sub, ONE, quiet, quiet),
        (Sqrt, negated(ONE), ZERO, DEFAULT_NAN),
        (Sqrt, negated(ZERO), ZERO, negated(ZERO)),
        (Sqrt, INFINITY, ZERO, INFINITY),
        (Sqrt, negated(INFINITY), ZERO, DEFAULT_NAN),
    ] {
        assert_eq!(apply(op, a, b), expected, "{op:?} {a:x?} {b:x?}");
    }
}

#[test]
fn integers_convert_as_the_manual_says() {
    use Rounding::{Down, NearestEven, TowardZero, Up};
    for value in [0, 1, -1, 7, i64::MAX, i64::MIN, i64::MIN + 1, 1 << 53 | 1] {
        let (significand, top) = from_integer(value as u64);
        for rounding in [Down, NearestEven, TowardZero, Up] {
            assert_eq!(to_integer(significand, top, 64, rounding), value as u64);
        }
    }
    assert_eq!(from_integer(1), ONE);
    let half = |value: f64| {
        super::super::widen(value.to_bits(), vlk_types::types::Precision::Double, true)
    };
    for (value, nearest, zero, down, up) in [
        (0.5, 0, 0, 0, 1),
        (1.5, 2, 1, 1, 2),
        (2.5, 2, 2, 2, 3),
        (-0.5, 0, 0, -1, 0),
        (-1.5, -2, -1, -2, -1),
        (-2.75, -3, -2, -3, -2),
        (1e-300, 0, 0, 0, 1),
        (-1e-300, 0, 0, -1, 0),
        (2_147_483_647.0, i32::MAX, i32::MAX, i32::MAX, i32::MAX),
        (2_147_483_647.5, i32::MIN, i32::MAX, i32::MAX, i32::MIN),
        (-2_147_483_648.5, i32::MIN, i32::MIN, i32::MIN, i32::MIN),
        (-2_147_483_649.0, i32::MIN, i32::MIN, i32::MIN, i32::MIN),
        (1e300, i32::MIN, i32::MIN, i32::MIN, i32::MIN),
        (f64::NAN, i32::MIN, i32::MIN, i32::MIN, i32::MIN),
    ] {
        let (significand, top) = half(value);
        for (rounding, expected) in [
            (NearestEven, nearest),
            (TowardZero, zero),
            (Down, down),
            (Up, up),
        ] {
            assert_eq!(
                to_integer(significand, top, 32, rounding) as u32 as i32,
                expected,
                "{value} {rounding:?}"
            );
        }
    }
    let (significand, top) = half(-32769.0);
    assert_eq!(to_integer(significand, top, 16, TowardZero), 0x8000);
}

#[test]
fn comparisons_order_the_numbers() {
    let tiny = (1, 0);
    let ordered = [
        negated(INFINITY),
        negated(ONE),
        negated(tiny),
        ZERO,
        tiny,
        (1 << 63, 1),
        ONE,
        (1 << 63 | 1, 0x3fff),
        INFINITY,
    ];
    for (i, a) in ordered.into_iter().enumerate() {
        for (j, b) in ordered.into_iter().enumerate() {
            assert_eq!(compare(a, b, false), i < j, "{a:x?} < {b:x?}");
            assert_eq!(compare(a, b, true), i == j, "{a:x?} == {b:x?}");
            assert!(!unordered(a, b));
        }
    }
    assert!(compare(ZERO, negated(ZERO), true));
    // A denormal with the integer bit set is the smallest normal number.
    assert!(compare((1 << 63, 0), (1 << 63, 1), true));
    for nan in [DEFAULT_NAN, (1, 0x3fff)] {
        assert!(unordered(ONE, nan) && !compare(ONE, nan, false) && !compare(nan, nan, true));
    }
}
