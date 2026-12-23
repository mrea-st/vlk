use super::{apply, fold};
use crate::ir::{AesRound, BinOp, Estimated, Expr, Operation};

#[test]
fn undefined_values_are_not_evaluated_as_constants() {
    let value = Expr::apply(Operation::Undefined, Vec::new());
    assert_eq!(super::evaluate(&value, &|_| None), None);
    let sum = Expr::bin(BinOp::Add, value, Expr::number(0x44c));
    assert_eq!(super::evaluate(&sum, &|_| None), None);
}

#[test]
fn result_groups_keep_every_value_when_their_children_fold() {
    for last in [2, 3] {
        assert_eq!(fold(Operation::Results, &[7, last]), None);
        assert_eq!(apply(Operation::Results, &[7, last]), 7);
    }
}

#[test]
fn wide_lanes_keep_the_carry_of_an_average_and_the_high_product() {
    use crate::ir::LaneOp::{Average, MulHighSigned, MulHighUnsigned};
    let lanes = |op, a, b| apply(Operation::Lanes(op, 64), &[a, b]);
    assert_eq!(lanes(Average, u64::MAX, u64::MAX), u64::MAX);
    assert_eq!(lanes(Average, u64::MAX, 0), 1 << 63);
    assert_eq!(lanes(Average, u64::MAX - 1, 0), (1 << 63) - 1);
    assert_eq!(lanes(MulHighUnsigned, u64::MAX, u64::MAX), u64::MAX - 1);
    assert_eq!(lanes(MulHighUnsigned, 1 << 32, 1 << 32), 1);
    assert_eq!(lanes(MulHighSigned, u64::MAX, u64::MAX), 0);
    assert_eq!(lanes(MulHighSigned, u64::MAX, 1), u64::MAX);
    assert_eq!(lanes(MulHighSigned, 1 << 63, 1 << 63), 1 << 62);
    let pair = |op, bits, a, b| apply(Operation::Lanes(op, bits), &[a, b]);
    assert_eq!(pair(Average, 32, u64::MAX, u64::MAX), u64::MAX);
    assert_eq!(pair(MulHighSigned, 32, u64::MAX, u64::MAX), 0);
    assert_eq!(
        pair(MulHighUnsigned, 32, u64::MAX, u64::MAX),
        0xffff_fffe_ffff_fffe
    );
}

#[test]
fn products_without_carries_give_the_published_value_and_split_at_every_width() {
    use crate::ir::LaneOp::{MulCarryless, MulHighCarryless};
    let product = |bits, a, b| {
        [MulCarryless, MulHighCarryless].map(|half| apply(Operation::Lanes(half, bits), &[a, b]))
    };
    let (a, b) = (0x6374_6f72_5d53_475d, 0x5b47_7565_726f_6e5d);
    assert_eq!(
        product(64, a, b),
        [0x9296_33d5_d36f_0451, 0x1d4d_84c8_5c34_40c0]
    );
    // (x + 1)^2 is x^2 + 1, and the highest powers multiply to the highest but one.
    assert_eq!(product(8, 0x8003, 0x8003), [0x0005, 0x4000]);
    assert_eq!(
        product(32, u64::MAX, 1 << 63 | 1),
        [0x8000_0000_ffff_ffff, 0x7fff_ffff_0000_0000]
    );
}

#[test]
fn crc32_steps_give_the_check_values() {
    // The checksums of "123456789", from an all-ones start, inverted.
    for (castagnoli, check) in [(false, 0xcbf4_3926), (true, 0xe306_9283)] {
        let crc = b"123456789".iter().fold(0xffff_ffff, |crc, byte| {
            apply(
                Operation::Crc32 {
                    castagnoli,
                    bits: 8,
                },
                &[crc, u64::from(*byte)],
            )
        });
        assert_eq!(crc ^ 0xffff_ffff, check);
    }
}

#[test]
fn the_extreme_of_two_singles_reads_and_gives_their_bits_alone() {
    let above = 0xdead_beef << 32;
    let single = |value: f32| u64::from(value.to_bits());
    let quiet = single(f32::NAN);
    for (larger, numbers, first, second, expected) in [
        (true, false, single(1.0), single(2.0), single(2.0)),
        (false, false, single(1.0), single(2.0), single(1.0)),
        (true, false, single(-0.0), single(0.0), single(0.0)),
        (false, false, single(0.0), single(-0.0), single(-0.0)),
        (true, true, quiet, single(3.0), single(3.0)),
        (true, true, single(3.0), quiet, single(3.0)),
    ] {
        let extreme = Operation::FloatExtreme {
            precision: vlk_types::types::Precision::Single,
            larger,
            numbers,
        };
        assert_eq!(apply(extreme, &[above | first, above | second]), expected);
    }
}

#[test]
fn halves_round_trip_and_round_to_the_nearest_half() {
    use vlk_types::types::Precision::{Double, Single};
    for half in 0..=u16::MAX {
        for precision in [Single, Double] {
            let nan = half & 0x7c00 == 0x7c00 && half & 0x3ff != 0;
            let quiet = Operation::HalfToFloat {
                to: precision,
                quiet: true,
            };
            let kept = Operation::HalfToFloat {
                to: precision,
                quiet: false,
            };
            let wide = apply(quiet, &[u64::from(half)]);
            let unquieted = apply(kept, &[u64::from(half)]);
            let expected = u64::from(if nan { half | 0x200 } else { half });
            for wide in [wide, unquieted] {
                assert_eq!(apply(Operation::FloatToHalf(precision), &[wide]), expected);
            }
            assert_eq!(apply(Operation::FloatQuiet(precision), &[unquieted]), wide);
            assert_eq!(unquieted == wide, !nan || half & 0x200 != 0);
        }
    }
    let widen = Operation::HalfToFloat {
        to: Double,
        quiet: true,
    };
    let value = |half: u64| f64::from_bits(apply(widen, &[half]));
    let mut seed = 0x1234_5678_9abc_def0u64;
    for index in 0..400_000 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        // Mostly singles within the halves' range and around its ends.
        let bits = if index % 2 == 0 {
            (seed as u32 & 0x87ff_ffff) | 0x3000_0000
        } else {
            seed as u32
        };
        let single = f32::from_bits(bits);
        let half = apply(Operation::FloatToHalf(Single), &[u64::from(bits)]);
        let from_double = apply(
            Operation::FloatToHalf(Double),
            &[f64::from(single).to_bits()],
        );
        if single.is_nan() {
            assert_eq!(
                half,
                u64::from(bits >> 16 & 0x8000 | 0x7e00 | (bits >> 13 & 0x1ff))
            );
            continue;
        }
        assert_eq!(half, from_double);
        let exact = f64::from(single);
        let sign = half & 0x8000;
        let magnitude = half & 0x7fff;
        if magnitude == 0x7c00 {
            assert!(exact.abs() >= 65520.0, "{single}");
            continue;
        }
        assert!(magnitude < 0x7c00 && (exact == 0.0 || (sign != 0) == (exact < 0.0)));
        let error = (value(half) - exact).abs();
        for neighbour in [magnitude.wrapping_sub(1), magnitude + 1] {
            if neighbour >= 0x7c00 {
                continue;
            }
            let other = (value(sign | neighbour) - exact).abs();
            assert!(
                error < other || (error == other && magnitude & 1 == 0),
                "{single}: {half:#x}"
            );
        }
    }
}

#[test]
fn estimates_match_the_manuals_real_arithmetic() {
    for a in 256..512u32 {
        let q = f64::from(a);
        let r = 1.0 / ((q + 0.5) / 512.0);
        assert_eq!(super::estimate(a, false), (256.0 * r + 0.5).floor() as u32);
    }
    for a in 128..512u32 {
        let r = if a < 256 {
            1.0 / ((f64::from(a) + 0.5) / 512.0).sqrt()
        } else {
            1.0 / ((f64::from(a / 2) + 0.5) / 256.0).sqrt()
        };
        assert_eq!(super::estimate(a, true), (256.0 * r + 0.5).floor() as u32);
    }
    let apply_to = |square_root, of, value: u32| {
        apply(
            Operation::ReciprocalEstimate { square_root, of },
            &[u64::from(value)],
        ) as u32
    };
    let estimate = |square_root, float, value| {
        let of = if float {
            Estimated::Single { flushed: true }
        } else {
            Estimated::Fraction
        };
        apply_to(square_root, of, value)
    };
    let single = |value: f32| value.to_bits();
    assert_eq!(estimate(false, true, single(1.0)), single(0.998_046_9));
    assert_eq!(estimate(false, true, single(-2.0)), single(-0.499_023_44));
    assert_eq!(estimate(true, true, single(1.0)), single(0.998_046_9));
    assert_eq!(estimate(true, true, single(2.0)), single(0.705_078_1));
    assert_eq!(estimate(true, true, single(4.0)), single(0.499_023_44));
    for (square_root, value, result) in [
        (false, 0x8000_0001, 0x7f80_0000 | 0x8000_0000),
        (false, 0x7e80_0000, 0),
        (false, 0xff80_0000, 0x8000_0000),
        (false, 0x7f80_0001, 0x7fc0_0000),
        (true, 0x8000_0000, 0xff80_0000),
        (true, 0xbf80_0000, 0x7fc0_0000),
        (true, 0x7f80_0000, 0),
        (true, 0x0000_0001, 0x7f80_0000),
    ] {
        assert_eq!(estimate(square_root, true, value), result, "{value:#x}");
    }
    assert_eq!(estimate(false, false, 0x7fff_ffff), u32::MAX);
    assert_eq!(estimate(false, false, 0x8000_0000), 511 << 23);
    assert_eq!(estimate(true, false, 0x3fff_ffff), u32::MAX);
    assert_eq!(estimate(true, false, 0x4000_0000), 511 << 23);

    // Without flushing, a subnormal is the number it is, as an operand and as a result.
    let gradual = |square_root, value| {
        let of = Estimated::Single { flushed: false };
        apply_to(square_root, of, value)
    };
    for (square_root, value, result) in [
        (false, 1f64.to_bits(), 0.998_046_875f64.to_bits()),
        (false, 0x8003_ffff_ffff_ffff, 0xfff0_0000_0000_0000),
        // 2^-1024, whose reciprocal is in range, and 2^1022, whose is subnormal.
        (false, 0x0004_0000_0000_0000, 2046 << 52 | 255 << 44),
        (false, 0x7fd0_0000_0000_0000, 511 << 43),
        (false, 0xfff0_0000_0000_0001, 0xfff8_0000_0000_0001),
        (true, 4f64.to_bits(), 0.499_023_437_5f64.to_bits()),
        (true, 0x8000_0000_0000_0001, 0x7ff8_0000_0000_0000),
        // 2^-1074.
        (true, 0x0000_0000_0000_0001, 1559 << 52 | 255 << 44),
    ] {
        let of = Estimated::Double;
        let op = Operation::ReciprocalEstimate { square_root, of };
        assert_eq!(apply(op, &[value]), result, "{value:#x}");
    }
    for (square_root, value, result) in [
        (false, single(1.0), single(0.998_046_9)),
        (false, 0x0000_0000, 0x7f80_0000),
        (false, 0x801f_ffff, 0xff80_0000),
        // 2^-128 and 2^-127, whose reciprocals are in range.
        (false, 0x0020_0000, 254 << 23 | 255 << 15),
        (false, 0x8040_0000, 0x8000_0000 | 253 << 23 | 255 << 15),
        // 2^126 and 2^127, whose reciprocals are subnormal.
        (false, 0x7e80_0000, 511 << 14),
        (false, 0xff00_0000, 0x8000_0000 | 511 << 13),
        (false, 0xff80_0000, 0x8000_0000),
        (false, 0xff80_0001, 0xffc0_0001),
        (true, 0x8000_0000, 0xff80_0000),
        (true, 0x8000_0001, 0x7fc0_0000),
        (true, 0x7f80_0001, 0x7fc0_0001),
        // 2^-126, 2^-128 and 2^-149.
        (true, 0x0080_0000, 189 << 23 | 255 << 15),
        (true, 0x0020_0000, 190 << 23 | 255 << 15),
        (true, 0x0000_0001, 201 << 23 | (361 - 256) << 15),
    ] {
        assert_eq!(gradual(square_root, value), result, "{value:#x}");
    }
}

#[test]
fn aes_rounds_match_the_published_example() {
    // The state 0x7b5b5465_73745665_63746f72_5d53475d and the round key
    // 0x48692853_68617929_5b477565_726f6e5d, round by round.
    let args = [
        0x6374_6f72_5d53_475d,
        0x7b5b_5465_7374_5665,
        0x5b47_7565_726f_6e5d,
        0x4869_2853_6861_7929,
    ];
    let round = |round, high| apply(Operation::Aes { round, high }, &args);
    let whole = |kind| (u128::from(round(kind, true)) << 64) | u128::from(round(kind, false));
    assert_eq!(
        whole(AesRound::Encrypt),
        0xa831_1c2f_9fdb_a3c5_8b10_4b58_ded7_e595
    );
    assert_eq!(
        whole(AesRound::EncryptLast),
        0xc7fb_881e_938c_5964_177e_c425_53fd_c611
    );
    assert_eq!(
        whole(AesRound::Decrypt),
        0x138a_c342_faea_2787_b58e_b95e_b730_392a
    );
    assert_eq!(
        whole(AesRound::DecryptLast),
        0xc5a3_91ef_6b31_7f95_d410_637b_72a5_93d0
    );
}

#[test]
fn mixed_aes_columns_match_the_published_ones_and_their_inverse() {
    let columns = [0x4553_13db_5c22_0af2u64, 0x0101_0101_c6c6_c6c6];
    let mixed = [0xbca1_4d8e_9d58_dc9fu64, 0x0101_0101_c6c6_c6c6];
    let mix = |round, state: [u64; 2]| {
        [false, true].map(|high| apply(Operation::Aes { round, high }, &[state[0], state[1], 0, 0]))
    };
    assert_eq!(mix(AesRound::MixColumns, columns), mixed);
    assert_eq!(mix(AesRound::InverseMixColumns, mixed), columns);
}

#[test]
fn the_sign_of_a_number_alone_is_flipped() {
    use vlk_types::types::Precision::{Double, Single};
    let negated = |precision, value| apply(Operation::FloatNegateNumber(precision), &[value]);
    assert_eq!(negated(Double, 1.5f64.to_bits()), (-1.5f64).to_bits());
    assert_eq!(negated(Double, 0), 1 << 63);
    for nan in [0x7ff0_0000_0000_0001, 0xfff8_0000_0000_0000] {
        assert_eq!(negated(Double, nan), nan);
    }
    let above = 7 << 32;
    let single = |value: f32| u64::from(value.to_bits());
    assert_eq!(negated(Single, above | single(1.5)), single(-1.5));
    assert_eq!(negated(Single, above | 0xffc0_0001), 0xffc0_0001);
}

/// Sums computed with exact fractions, and the same by the constant folding of a compiler.
#[test]
fn quadruple_floats_are_added_and_rounded_to_nearest() {
    let sum = |a: u128, b: u128| {
        let args = [a as u64, (a >> 64) as u64, b as u64, (b >> 64) as u64];
        let half = |high| u128::from(apply(Operation::QuadAdd { high }, &args));
        half(true) << 64 | half(false)
    };
    for (a, b, expected) in [
        (
            0x3fff_0000_0000_0000_0000_0000_0000_0000,
            0x3fff_0000_0000_0000_0000_0000_0000_0000,
            0x4000_0000_0000_0000_0000_0000_0000_0000,
        ),
        (
            0x3fff_0000_0000_0000_0000_0000_0000_0000,
            0x3f8e_0000_0000_0000_0000_0000_0000_0000,
            0x3fff_0000_0000_0000_0000_0000_0000_0000,
        ),
        (
            0x3fff_0000_0000_0000_0000_0000_0000_0001,
            0x3f8e_0000_0000_0000_0000_0000_0000_0000,
            0x3fff_0000_0000_0000_0000_0000_0000_0002,
        ),
        (
            0x3fff_0000_0000_0000_0000_0000_0000_0000,
            0x3f8e_0000_0000_0000_0000_0000_0000_0001,
            0x3fff_0000_0000_0000_0000_0000_0000_0001,
        ),
        (
            0x3fff_0000_0000_0000_0000_0000_0000_0000,
            0xbf8d_0000_0000_0000_0000_0000_0000_0000,
            0x3fff_0000_0000_0000_0000_0000_0000_0000,
        ),
        (
            0x3fff_0000_0000_0000_0000_0000_0000_0000,
            0xbf8d_0000_0000_0000_0000_0000_0000_0001,
            0x3ffe_ffff_ffff_ffff_ffff_ffff_ffff_ffff,
        ),
        (
            0x3fff_0000_0000_0000_0000_0000_0000_0001,
            0xbfff_0000_0000_0000_0000_0000_0000_0000,
            0x3f8f_0000_0000_0000_0000_0000_0000_0000,
        ),
        (
            0x7ffe_ffff_ffff_ffff_ffff_ffff_ffff_ffff,
            0x7f8d_0000_0000_0000_0000_0000_0000_0000,
            0x7fff_0000_0000_0000_0000_0000_0000_0000,
        ),
        (
            0x7ffe_ffff_ffff_ffff_ffff_ffff_ffff_ffff,
            0x7f8c_0000_0000_0000_0000_0000_0000_0000,
            0x7ffe_ffff_ffff_ffff_ffff_ffff_ffff_ffff,
        ),
        (
            0x0000_ffff_ffff_ffff_ffff_ffff_ffff_ffff,
            0x0000_0000_0000_0000_0000_0000_0000_0001,
            0x0001_0000_0000_0000_0000_0000_0000_0000,
        ),
        (
            0x0001_0000_0000_0000_0000_0000_0000_0000,
            0x8000_0000_0000_0000_0000_0000_0000_0001,
            0x0000_ffff_ffff_ffff_ffff_ffff_ffff_ffff,
        ),
        (
            0x3fff_0000_0000_0000_0000_0000_0000_0000,
            0x8000_0000_0000_0000_0000_0000_0000_0001,
            0x3fff_0000_0000_0000_0000_0000_0000_0000,
        ),
        (
            0x0000_0000_0000_0000_0000_0000_0000_0003,
            0x8000_0000_0000_0000_0000_0000_0000_0005,
            0x8000_0000_0000_0000_0000_0000_0000_0002,
        ),
        (
            0x4004_3456_7342_4534_5543_849a_bcde_f000,
            0x3fff_edcb_a524_4987_2455_6346_5432_1f00,
            0x4004_43c4_d06b_6780_8e66_2fb4_ef80_80f8,
        ),
        (
            0xbfff_cb91_5bc8_fbbc_bde5_c099_4164_d839,
            0xc026_a6eb_bd69_fe29_d76d_4330_f144_6bea,
            0xc026_a6eb_bd6a_01c0_fa24_d528_6ac0_376b,
        ),
        (
            0xbfff_c6a5_7733_0bdb_d721_0dff_076c_e2ef,
            0x400e_e6a1_0d46_4138_a623_3255_3fc1_ea36,
            0x400e_e69d_7ffb_52d2_8e6b_8413_23c3_db5c,
        ),
        (
            0x3fff_3f1f_de52_7100_7814_e8a2_5f2d_d97f,
            0x3fa3_3fd4_92ed_cf45_1a1a_fe87_8b33_e968,
            0x3fff_3f1f_de52_7100_7814_e8a2_5f41_d6c8,
        ),
        (
            0xbfff_2e9c_478c_281d_687c_966c_377b_9aa2,
            0xc042_28db_63b2_29f1_c406_9545_de11_cc9d,
            0xc042_28db_63b2_29f1_c406_bb19_6703_51a1,
        ),
    ] {
        assert_eq!(sum(a, b), expected, "{a:#x} + {b:#x}");
        assert_eq!(sum(b, a), expected, "{b:#x} + {a:#x}");
        let sign = 1 << 127;
        assert_eq!(sum(a ^ sign, b ^ sign), expected ^ sign, "-{a:#x} - {b:#x}");
    }
    let (infinity, negative, zero) = (0x7fff << 112, 0xffff << 112, 1 << 127);
    let quiet = 1 << 111;
    for (a, b, expected) in [
        (infinity, negative, infinity | quiet),
        (infinity, zero, infinity),
        (1, negative, negative),
        (negative | 1, infinity | 2, negative | quiet | 1),
        (infinity, negative | quiet | 5, negative | quiet | 5),
        (0, zero, 0),
        (zero, zero, zero),
        (infinity - 1, zero | (infinity - 1), 0),
    ] {
        assert_eq!(sum(a, b), expected, "{a:#x} + {b:#x}");
    }
}
