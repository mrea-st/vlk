//! Advanced SIMD estimates, Newton-Raphson steps, fused multiply-adds,
//! half-precision conversions and saturating shifts by an immediate, and the
//! floating-point status register,
//! lifted from assembled instructions and checked against the manual's
//! pseudocode written out here: through the interpreter and through the
//! printed C compiled and run on the host.

use crate::common;

use rustc_hash::FxHashSet;
use std::cmp::Ordering;
use std::fmt::Write as _;
use std::process::Command;

use vlk::eval;
use vlk::ir::Stmt;
use vlk::service::Binary;

const DEFAULT_NAN: u32 = 0x7fc0_0000;

/// Zeros, subnormals, the smallest normals, infinities, NaNs, the ends of
/// the half range and of the estimates' ranges, and ordinary values.
const SINGLES: [u32; 40] = [
    0,
    0x8000_0000,
    1,
    0x807f_ffff,
    0x0080_0000,
    0x8080_0000,
    0x3f80_0000,
    0xbf80_0000,
    0x4000_0000,
    0x4040_0000,
    0x3fc0_0000,
    0x7f7f_ffff,
    0xff7f_ffff,
    0x7f80_0000,
    0xff80_0000,
    0x7fc0_0001,
    0x7f80_0001,
    0xffc0_1234,
    0x477f_e000,
    0x477f_f000,
    0x477f_efff,
    0x3380_0000,
    0x3300_0000,
    0x3300_0001,
    0xb87f_c000,
    0x3f7f_ffff,
    0x7e80_0000,
    0x7e7f_ffff,
    0x3080_0000,
    0xb080_0000,
    0x1f80_0001,
    0x2000_0001,
    0x5f80_0000,
    0x0100_0000,
    0x1234_5678,
    0xc0a0_0000,
    0x3eaa_aaab,
    0x4000_0000 | 0x7f_ffff,
    0xc000_0001,
    0xffff_ffff,
];

/// Halves: zeros, subnormals, the ends of the normals, infinities and NaNs.
const HALVES: [u32; 14] = [
    0, 0x8000, 1, 0x3ff, 0x400, 0x83ff, 0x3c00, 0xbc00, 0x7bff, 0x7c00, 0xfc00, 0x7c01, 0x7e00,
    0xfdff,
];

fn flush(x: u32) -> u32 {
    if x & 0x7f80_0000 == 0 {
        x & 0x8000_0000
    } else {
        x
    }
}

fn nan(x: u32) -> bool {
    f32::from_bits(x).is_nan()
}

fn infinite(x: u32) -> bool {
    x & 0x7fff_ffff == 0x7f80_0000
}

fn zero(x: u32) -> bool {
    x & 0x7fff_ffff == 0
}

/// A normal or zero single as a signed integer times a power of two.
fn term(x: u32) -> (i128, i32) {
    if zero(x) {
        return (0, 0);
    }
    let magnitude = i128::from(x & 0x7f_ffff | 0x80_0000);
    let exponent = ((x >> 23) & 255) as i32 - 150;
    (if x >> 31 == 1 { -magnitude } else { magnitude }, exponent)
}

/// The sign of an exact sum of terms, in 32-bit digits.
fn sign_of_sum(terms: &[(i128, i32)]) -> Ordering {
    let lowest = terms.iter().map(|term| term.1).min().expect("terms");
    let highest = terms.iter().map(|term| term.1).max().expect("terms");
    let mut digits = vec![0i128; ((highest - lowest) / 32 + 4) as usize];
    for &(value, exponent) in terms {
        let shift = exponent - lowest;
        digits[(shift / 32) as usize] += value << (shift % 32);
    }
    for index in 0..digits.len() - 1 {
        let carry = digits[index] >> 32;
        digits[index] -= carry << 32;
        digits[index + 1] += carry;
    }
    let top = *digits.last().expect("digits");
    if top != 0 {
        return top.cmp(&0);
    }
    if digits.iter().any(|digit| *digit != 0) {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

/// FPMulAdd(addend, op1, op2) under the standard FPSCR value.
fn fused(addend: u32, op1: u32, op2: u32) -> u32 {
    let (c, a, b) = (flush(addend), flush(op1), flush(op2));
    if nan(a) || nan(b) || nan(c) || (infinite(a) && zero(b)) || (zero(a) && infinite(b)) {
        return DEFAULT_NAN;
    }
    let sign = |x: u32| x >> 31;
    let product_infinite = infinite(a) || infinite(b);
    let product_sign = sign(a) ^ sign(b);
    if infinite(c) && product_infinite && sign(c) != product_sign {
        return DEFAULT_NAN;
    }
    if infinite(c) {
        return c;
    }
    if product_infinite {
        return product_sign << 31 | 0x7f80_0000;
    }
    if zero(c) && (zero(a) || zero(b)) && sign(c) == product_sign {
        return c;
    }
    let (pa, pb) = (term(a), term(b));
    let product = (pa.0 * pb.0, pa.1 + pb.1);
    let addend = term(c);
    let negative = match sign_of_sum(&[product, addend]) {
        Ordering::Equal => return 0,
        Ordering::Less => true,
        Ordering::Greater => false,
    };
    let flip = |(value, exponent): (i128, i32)| (if negative { -value } else { value }, exponent);
    if sign_of_sum(&[flip(product), flip(addend), (-1, -126)]) == Ordering::Less {
        return u32::from(negative) << 31;
    }
    let f = f32::from_bits;
    f(a).mul_add(f(b), f(c)).to_bits()
}

/// `FPRecipStep` and `FPRSqrtStep`: 2 - op1 * op2, or (3 - op1 * op2) / 2.
fn step(op1: u32, op2: u32, square_root: bool) -> u32 {
    let (a, b) = (flush(op1), flush(op2));
    if nan(a) || nan(b) {
        return DEFAULT_NAN;
    }
    let product = if (infinite(a) && zero(b)) || (zero(a) && infinite(b)) {
        0.0
    } else {
        let exact = f64::from(f32::from_bits(a)) * f64::from(f32::from_bits(b));
        if exact.abs() < 2f64.powi(-126) {
            (0.0f32).copysign(exact as f32)
        } else {
            exact as f32
        }
    };
    let result = if square_root {
        ((3.0 - f64::from(product)) / 2.0) as f32
    } else {
        2.0 - product
    };
    if result.is_nan() {
        DEFAULT_NAN
    } else {
        result.to_bits()
    }
}

/// The manual's `RecipEstimate` and `RecipSqrtEstimate` on a real in [0.5, 1),
/// or in [0.25, 1) for the square root: 256 to 511 for 1 to 511/256.
fn estimate(a: f64, square_root: bool) -> u32 {
    let r = if !square_root {
        let q = (a * 512.0).floor();
        1.0 / ((q + 0.5) / 512.0)
    } else if a < 0.5 {
        let q = (a * 512.0).floor();
        1.0 / ((q + 0.5) / 512.0).sqrt()
    } else {
        let q = (a * 256.0).floor();
        1.0 / ((q + 0.5) / 256.0).sqrt()
    };
    (256.0 * r + 0.5).floor() as u32
}

fn float_estimate(operand: u32, square_root: bool) -> u32 {
    let x = flush(operand);
    let sign = x & 0x8000_0000;
    let exponent = (x >> 23) & 255;
    let fraction = f64::from(x & 0x7f_ffff) / f64::from(1 << 23);
    if nan(x) {
        return DEFAULT_NAN;
    }
    if !square_root {
        if infinite(x) {
            return sign;
        }
        if zero(x) {
            return sign | 0x7f80_0000;
        }
        if exponent >= 253 {
            return sign;
        }
        let s = estimate((1.0 + fraction) / 2.0, false);
        return sign | (253 - exponent) << 23 | (s - 256) << 15;
    }
    if zero(x) {
        return sign | 0x7f80_0000;
    }
    if sign != 0 {
        return DEFAULT_NAN;
    }
    if infinite(x) {
        return 0;
    }
    let scaled = if exponent & 1 == 0 {
        (1.0 + fraction) / 2.0
    } else {
        (1.0 + fraction) / 4.0
    };
    ((380 - exponent) / 2) << 23 | (estimate(scaled, true) - 256) << 15
}

fn integer_estimate(x: u32, square_root: bool) -> u32 {
    let lowest = if square_root { 1 << 30 } else { 1 << 31 };
    if x < lowest {
        return u32::MAX;
    }
    estimate(f64::from(x) / 2f64.powi(32), square_root) << 23
}

fn half_value(half: u32) -> f64 {
    let magnitude = half & 0x7fff;
    let value = if magnitude < 0x400 {
        f64::from(magnitude) * 2f64.powi(-24)
    } else {
        (1.0 + f64::from(magnitude & 0x3ff) / 1024.0) * 2f64.powi((magnitude >> 10) as i32 - 15)
    };
    if half & 0x8000 != 0 { -value } else { value }
}

/// The half nearest to a value, ties to the even one, or an infinity from
/// 65520 on.
fn nearest_half(value: f64) -> u32 {
    let sign = if value.is_sign_negative() { 0x8000 } else { 0 };
    let magnitude = value.abs();
    if magnitude >= 65520.0 {
        return sign | 0x7c00;
    }
    let halves: Vec<u32> = (0..0x7c00).collect();
    let below = halves.partition_point(|half| half_value(*half) <= magnitude) as u32 - 1;
    let above = below + 1;
    let (low, high) = (magnitude - half_value(below), half_value(above) - magnitude);
    sign | if low < high || (low == high && below & 1 == 0) {
        below
    } else {
        above
    }
}

/// A single to a half: with `standard` under the standard FPSCR value, which
/// flushes the single and gives the default NaN, otherwise keeping the top of
/// a NaN's payload.
fn single_to_half(x: u32, standard: bool) -> u32 {
    if nan(x) {
        return if standard {
            0x7e00
        } else {
            (x >> 16) & 0x8000 | 0x7e00 | (x >> 13) & 0x1ff
        };
    }
    let x = if standard { flush(x) } else { x };
    nearest_half(f64::from(f32::from_bits(x)))
}

fn double_to_half(x: u64) -> u32 {
    if f64::from_bits(x).is_nan() {
        return (x >> 48) as u32 & 0x8000 | 0x7e00 | (x >> 42) as u32 & 0x1ff;
    }
    nearest_half(f64::from_bits(x))
}

fn half_nan(half: u32) -> bool {
    half & 0x7c00 == 0x7c00 && half & 0x3ff != 0
}

fn half_to_single(half: u32, standard: bool) -> u32 {
    let half = half & 0xffff;
    if half_nan(half) {
        return if standard {
            DEFAULT_NAN
        } else {
            (half & 0x8000) << 16 | DEFAULT_NAN | (half & 0x1ff) << 13
        };
    }
    if half & 0x7fff == 0x7c00 {
        return (half & 0x8000) << 16 | 0x7f80_0000;
    }
    (half_value(half) as f32).to_bits()
}

fn half_to_double(half: u32) -> u64 {
    let half = half & 0xffff;
    if half_nan(half) {
        return u64::from(half & 0x8000) << 48
            | 0x7ff8_0000_0000_0000
            | u64::from(half & 0x1ff) << 42;
    }
    if half & 0x7fff == 0x7c00 {
        return u64::from(half & 0x8000) << 48 | 0x7ff0_0000_0000_0000;
    }
    half_value(half).to_bits()
}

fn folded(value: u64) -> u32 {
    (value ^ value >> 32) as u32
}

/// The lanes of `bits` bits of a D register, as integers.
fn integer_lanes(value: u64, bits: u32, signed: bool) -> Vec<i128> {
    (0..64 / bits)
        .map(|index| {
            let lane = (value >> (index * bits)) as u128 & ((1u128 << bits) - 1);
            if signed && lane >> (bits - 1) == 1 {
                lane as i128 - (1i128 << bits)
            } else {
                lane as i128
            }
        })
        .collect()
}

/// `SatQ(i, N, unsigned)`: the lane and whether it saturated.
fn sat_q(value: i128, bits: u32, unsigned: bool) -> (u64, bool) {
    let (low, high) = if unsigned {
        (0, (1i128 << bits) - 1)
    } else {
        (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
    };
    let held = value.clamp(low, high);
    ((held as u64) & (u64::MAX >> (64 - bits)), held != value)
}

/// Saturated lanes packed into a D register, and whether any saturated.
fn packed(lanes: impl Iterator<Item = (u64, bool)>, bits: u32) -> (u64, bool) {
    lanes
        .enumerate()
        .fold((0, false), |(value, any), (index, (lane, saturated))| {
            (value | lane << (index as u32 * bits), any || saturated)
        })
}

/// The source and result lanes of a saturating shift.
#[derive(Clone, Copy)]
enum Lanes {
    Signed,
    Unsigned,
    SignedToUnsigned,
}

impl Lanes {
    fn signed_source(self) -> bool {
        !matches!(self, Self::Unsigned)
    }

    fn unsigned_result(self) -> bool {
        !matches!(self, Self::Signed)
    }
}

/// VQSHL and VQSHLU by an immediate.
fn saturating_left(value: u64, bits: u32, amount: u32, kind: Lanes) -> (u64, bool) {
    let lanes = integer_lanes(value, bits, kind.signed_source());
    packed(
        lanes
            .into_iter()
            .map(|lane| sat_q(lane << amount, bits, kind.unsigned_result())),
        bits,
    )
}

/// VQSHRN, VQRSHRN, VQSHRUN and VQRSHRUN of the Q register `low`, `high`
/// to lanes of `bits` bits.
fn saturating_narrow(
    [low, high]: [u64; 2],
    bits: u32,
    amount: u32,
    round: bool,
    kind: Lanes,
) -> (u64, bool) {
    let rounding = if round { 1i128 << (amount - 1) } else { 0 };
    let signed = kind.signed_source();
    let lanes = integer_lanes(low, 2 * bits, signed)
        .into_iter()
        .chain(integer_lanes(high, 2 * bits, signed));
    packed(
        lanes.map(|lane| sat_q((lane + rounding) >> amount, bits, kind.unsigned_result())),
        bits,
    )
}

struct Case {
    code: &'static str,
    arity: usize,
    expected: fn(&[u32]) -> u32,
}

const CASES: &[Case] = &[
    Case {
        code: "vdup.32 d0, r0\nvdup.32 d1, r1\nvdup.32 d2, r2\nvfma.f32 d2, d0, d1\nvmov r0, s4",
        arity: 3,
        expected: |x| fused(x[2], x[0], x[1]),
    },
    Case {
        code: "vdup.32 q0, r0\nvdup.32 q1, r1\nvdup.32 q2, r2\nvfms.f32 q2, q0, q1\nvmov r0, s11",
        arity: 3,
        expected: |x| fused(x[2], x[0] ^ 0x8000_0000, x[1]),
    },
    Case {
        code: "vdup.32 d0, r0\nvdup.32 d1, r1\nvrecps.f32 d2, d0, d1\nvmov r0, s5",
        arity: 2,
        expected: |x| step(x[0], x[1], false),
    },
    Case {
        code: "vdup.32 q0, r0\nvdup.32 q1, r1\nvrsqrts.f32 q2, q0, q1\nvmov r0, s10",
        arity: 2,
        expected: |x| step(x[0], x[1], true),
    },
    Case {
        code: "vdup.32 d0, r0\nvrecpe.f32 d1, d0\nvmov r0, s3",
        arity: 1,
        expected: |x| float_estimate(x[0], false),
    },
    Case {
        code: "vdup.32 q0, r0\nvrsqrte.f32 q1, q0\nvmov r0, s7",
        arity: 1,
        expected: |x| float_estimate(x[0], true),
    },
    Case {
        code: "vdup.32 d0, r0\nvrecpe.u32 d1, d0\nvmov r0, s2",
        arity: 1,
        expected: |x| integer_estimate(x[0], false),
    },
    Case {
        code: "vdup.32 q0, r0\nvrsqrte.u32 q1, q0\nvmov r0, s5",
        arity: 1,
        expected: |x| integer_estimate(x[0], true),
    },
    Case {
        code: "vmov d0, r0, r1\nvmov d1, r1, r0\nvcvt.f16.f32 d2, q0\nvmov r0, s4",
        arity: 2,
        expected: |x| single_to_half(x[0], true) | single_to_half(x[1], true) << 16,
    },
    Case {
        code: "vmov d0, r0, r1\nvmov d1, r1, r0\nvcvt.f16.f32 d2, q0\nvmov r0, s5",
        arity: 2,
        expected: |x| single_to_half(x[1], true) | single_to_half(x[0], true) << 16,
    },
    Case {
        code: "vmov d0, r0, r1\nvcvt.f32.f16 q1, d0\nvmov r0, s5",
        arity: 2,
        expected: |x| half_to_single(x[0] >> 16, true),
    },
    Case {
        code: "vmov d0, r0, r1\nvcvt.f32.f16 q1, d0\nvmov r0, s6",
        arity: 2,
        expected: |x| half_to_single(x[1], true),
    },
    Case {
        code: "vmov s0, r0\nvcvtb.f32.f16 s1, s0\nvmov r0, s1",
        arity: 1,
        expected: |x| half_to_single(x[0], false),
    },
    Case {
        code: "vmov s0, r0\nvcvtt.f32.f16 s0, s0\nvmov r0, s0",
        arity: 1,
        expected: |x| half_to_single(x[0] >> 16, false),
    },
    Case {
        code: "vmov s0, r0\nvmov s1, r1\nvcvtb.f16.f32 s1, s0\nvmov r0, s1",
        arity: 2,
        expected: |x| x[1] & 0xffff_0000 | single_to_half(x[0], false),
    },
    Case {
        code: "vmov s0, r0\nvmov s1, r1\nvcvtt.f16.f32 s1, s0\nvmov r0, s1",
        arity: 2,
        expected: |x| x[1] & 0xffff | single_to_half(x[0], false) << 16,
    },
    Case {
        code: "vmov s0, r0\nvcvtb.f64.f16 d1, s0\nvmov r0, r1, d1\neor r0, r0, r1",
        arity: 1,
        expected: |x| folded(half_to_double(x[0])),
    },
    Case {
        code: "vmov s0, r0\nvcvtt.f64.f16 d1, s0\nvmov r0, r1, d1\neor r0, r0, r1",
        arity: 1,
        expected: |x| folded(half_to_double(x[0] >> 16)),
    },
    Case {
        code: "vmov d1, r0, r1\nvmov s0, r2\nvcvtt.f16.f64 s0, d1\nvmov r0, s0",
        arity: 3,
        expected: |x| x[2] & 0xffff | double_to_half(u64::from(x[1]) << 32 | u64::from(x[0])) << 16,
    },
    Case {
        code: "vmov d1, r0, r1\nvmov s0, r2\nvcvtb.f16.f64 s0, d1\nvmov r0, s0",
        arity: 3,
        expected: |x| x[2] & 0xffff_0000 | double_to_half(u64::from(x[1]) << 32 | u64::from(x[0])),
    },
    Case {
        code: "vmov d0, r0, r1\nvqshl.s8 d1, d0, #3\nvmov r0, r1, d1\neor r0, r0, r1",
        arity: 2,
        expected: |x| folded(saturating_left(word_pair(x, 0), 8, 3, Lanes::Signed).0),
    },
    Case {
        code: "vmov d0, r0, r1\nvmov d1, r1, r0\nvqshlu.s16 q1, q0, #5\nvmov r0, r1, d3\neor r0, r0, r1",
        arity: 2,
        expected: |x| {
            let swapped = u64::from(x[0]) << 32 | u64::from(x[1]);
            folded(saturating_left(swapped, 16, 5, Lanes::SignedToUnsigned).0)
        },
    },
    Case {
        code: "vmov d0, r0, r1\nvqshl.u32 d1, d0, #31\nvmov r0, r1, d1\neor r0, r0, r1",
        arity: 2,
        expected: |x| folded(saturating_left(word_pair(x, 0), 32, 31, Lanes::Unsigned).0),
    },
    Case {
        code: "vmov d0, r0, r1\nvqshl.s64 d1, d0, #17\nvmov r0, r1, d1\neor r0, r0, r1",
        arity: 2,
        expected: |x| folded(saturating_left(word_pair(x, 0), 64, 17, Lanes::Signed).0),
    },
    Case {
        code: "vmov d0, r0, r1\nvqshlu.s64 d1, d0, #0\nvmov r0, r1, d1\neor r0, r0, r1",
        arity: 2,
        expected: |x| folded(saturating_left(word_pair(x, 0), 64, 0, Lanes::SignedToUnsigned).0),
    },
    Case {
        code: "vmov d0, r0, r1\nvmov d1, r1, r0\nvqshrn.s16 d2, q0, #3\nvmov r0, r1, d2\neor r0, r0, r1",
        arity: 2,
        expected: |x| {
            let swapped = u64::from(x[0]) << 32 | u64::from(x[1]);
            folded(saturating_narrow([word_pair(x, 0), swapped], 8, 3, false, Lanes::Signed).0)
        },
    },
    Case {
        code: "vmov d0, r0, r1\nvmov d1, r1, r0\nvqrshrn.u32 d2, q0, #16\nvmov r0, r1, d2\neor r0, r0, r1",
        arity: 2,
        expected: |x| {
            let swapped = u64::from(x[0]) << 32 | u64::from(x[1]);
            folded(saturating_narrow([word_pair(x, 0), swapped], 16, 16, true, Lanes::Unsigned).0)
        },
    },
    Case {
        code: "vmov d0, r0, r1\nvmov d1, r1, r0\nvqshrun.s64 d2, q0, #1\nvmov r0, r1, d2\neor r0, r0, r1",
        arity: 2,
        expected: |x| {
            let swapped = u64::from(x[0]) << 32 | u64::from(x[1]);
            folded(
                saturating_narrow(
                    [word_pair(x, 0), swapped],
                    32,
                    1,
                    false,
                    Lanes::SignedToUnsigned,
                )
                .0,
            )
        },
    },
    Case {
        code: "vmov d0, r0, r1\nvmov d1, r1, r0\nvqrshrun.s16 d2, q0, #8\nvmov r0, r1, d2\neor r0, r0, r1",
        arity: 2,
        expected: |x| {
            let swapped = u64::from(x[0]) << 32 | u64::from(x[1]);
            folded(
                saturating_narrow(
                    [word_pair(x, 0), swapped],
                    8,
                    8,
                    true,
                    Lanes::SignedToUnsigned,
                )
                .0,
            )
        },
    },
];

/// The arguments each case runs with.
fn inputs(arity: usize) -> Vec<Vec<u32>> {
    let halves: Vec<u32> = HALVES
        .iter()
        .flat_map(|low| HALVES.iter().map(move |high| low | high << 16))
        .collect();
    let words: Vec<u32> = SINGLES
        .iter()
        .copied()
        .chain(halves.iter().copied())
        .chain([
            0x7fff_ffff,
            0x4000_0000,
            0x3fff_ffff,
            0xc000_0000,
            0x8123_4567,
        ])
        .collect();
    match arity {
        1 => words.into_iter().map(|x| vec![x]).collect(),
        2 => SINGLES
            .iter()
            .chain(&halves[..20])
            .flat_map(|a| SINGLES.iter().map(move |b| vec![*a, *b]))
            .collect(),
        _ => {
            const ADDENDS: [u32; 10] = [
                0,
                0x8000_0000,
                1,
                0x0080_0000,
                0x8080_0000,
                0x3f80_0000,
                0x7f80_0000,
                0xff80_0000,
                0x7fc0_0001,
                0x7f7f_ffff,
            ];
            let mut all = Vec::new();
            for a in &SINGLES[..24] {
                for b in &SINGLES[..24] {
                    all.extend(ADDENDS.iter().map(|c| vec![*a, *b, *c]));
                }
            }
            // Exact values just below and just above the smallest normal,
            // which round to it, and exact cancellations.
            all.extend([
                vec![0x0080_0000, 0xb080_0000, 0x0080_0000],
                vec![0x0080_0000, 0x3080_0000, 0x0080_0000],
                vec![0x8080_0000, 0x3080_0000, 0x8080_0000],
                vec![0x2000_0001, 0x2000_0001, 0x8080_0000],
                vec![0x3f80_0000, 0x3f80_0000, 0xbf80_0000],
                vec![0x3f80_0001, 0x3f7f_ffff, 0xbf80_0000],
                vec![0x1fff_ffff, 0x2000_0001, 0x8080_0000],
                vec![0x0100_0000, 0x3f00_0001, 0x8080_0000],
            ]);
            all
        }
    }
}

#[test]
fn advanced_simd_float_instructions_match_the_pseudocode_and_printed_c() {
    let scratch = common::root().join("target/arm32-float-instructions");
    std::fs::create_dir_all(&scratch).unwrap();
    for (mode, big) in [
        ("arm", false),
        ("thumb", false),
        ("arm", true),
        ("thumb", true),
    ] {
        let mut assembly =
            format!(".syntax unified\n.arch armv8-a\n.fpu neon-fp-armv8\n.{mode}\n.text\n");
        for (index, case) in CASES.iter().enumerate() {
            if mode == "thumb" {
                assembly.push_str(".thumb_func\n");
            }
            writeln!(
                assembly,
                ".global case_{index}\n.type case_{index}, %function\ncase_{index}:\n{}\nbx lr\n.size case_{index}, .-case_{index}",
                case.code
            )
            .unwrap();
        }
        let mode_name = format!("{mode}{}", if big { "-be" } else { "" });
        let mode = mode_name.as_str();
        let source = scratch.join(format!("{mode}.s"));
        let object = scratch.join(format!("{mode}.o"));
        std::fs::write(&source, assembly).unwrap();
        // Big-endian code is linked with its instructions little-endian, as
        // Armv7 runs it.
        let output = if big {
            Command::new("clang")
                .args([
                    "--target=armebv7a-linux-gnueabihf",
                    "-nostdlib",
                    "-shared",
                    "-fuse-ld=lld",
                    "-Wl,--be8",
                ])
                .arg(&source)
                .arg("-o")
                .arg(&object)
                .output()
                .unwrap()
        } else {
            Command::new("clang")
                .args(["--target=armv7a-linux-gnueabihf", "-c"])
                .arg(&source)
                .arg("-o")
                .arg(&object)
                .output()
                .unwrap()
        };
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let mut binary = Binary::open(&object).unwrap();
        let mut code = String::new();
        let mut checks = String::new();
        for (index, case) in CASES.iter().enumerate() {
            let name = format!("case_{index}");
            let function = binary.find(&name).unwrap().clone();
            let mut ir = binary.analysis(function.addr, None).unwrap().ir.clone();
            ir.blocks = vlk::lift::lift(
                binary.program(),
                function.addr,
                function.size.unwrap(),
                &FxHashSet::default(),
            )
            .unwrap();
            assert!(
                !ir.blocks
                    .iter()
                    .flat_map(|block| &block.stmts)
                    .any(|stmt| matches!(stmt, Stmt::Unsupported { .. })),
                "{mode} {name}: {}",
                ir.render()
            );
            let printed = binary.decompile(function.addr, None, None).unwrap();
            assert!(!printed.contains("unsupported"), "{printed}");
            code.push_str(&printed);
            let parameters = ir.params.len();
            let mut table = String::new();
            for arguments in inputs(case.arity) {
                let expected = (case.expected)(&arguments);
                let registers: Vec<(u16, u64)> = arguments
                    .iter()
                    .enumerate()
                    .map(|(register, value)| (register as u16, u64::from(*value)))
                    .collect();
                let setup = eval::Setup {
                    seed: 0,
                    convention: eval::Convention {
                        arguments: &[0, 1, 2, 3],
                        clobbered: &[0, 1, 2, 3, 12, 14],
                    },
                    registers: &registers,
                    memory: &[],
                    step_limit: 1000,
                };
                let result = eval::run(&ir, &setup);
                assert!(
                    matches!(result, eval::Outcome::Return { value, .. } if value as u32 == expected),
                    "{mode} {name}({arguments:#x?}): {result:?}, expected {expected:#x}\n{}",
                    ir.render()
                );
                let mut row: Vec<String> = arguments.iter().map(|x| format!("{x:#x}u")).collect();
                row.resize(3, "0".into());
                writeln!(table, "        {{ {}, {expected:#x}u }},", row.join(", ")).unwrap();
            }
            let arguments = ["c[0]", "c[1]", "c[2]"][..parameters].join(", ");
            writeln!(
                checks,
                "    {{\n        static const uint32_t cases[][4] = {{\n{table}        }};\n        for (size_t i = 0; i < sizeof cases / sizeof *cases; i++) {{\n            const uint32_t *c = cases[i];\n            if ((uint32_t){name}({arguments}) != c[3]) return {};\n        }}\n    }}",
                index + 1
            )
            .unwrap();
        }
        let program = format!(
            "#include <stddef.h>\n{}int main(void) {{\n{checks}    return 0;\n}}\n",
            vlk::render::combine(&code)
        );
        let source = scratch.join(format!("{mode}.c"));
        std::fs::write(&source, program).unwrap();
        for level in ["-O0", "-O2"] {
            let executable = scratch.join(format!("{mode}{level}"));
            let output = Command::new("clang")
                .args([
                    "-fwrapv",
                    "-ffp-contract=off",
                    "-fno-strict-aliasing",
                    "-Werror=implicit-function-declaration",
                    level,
                ])
                .arg(&source)
                .arg("-lm")
                .arg("-o")
                .arg(&executable)
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let status = Command::new(&executable).status().unwrap();
            assert!(status.success(), "{mode} {level}: {status}");
        }
    }
}

fn saturating_byte_sum(a: u64, b: u64) -> bool {
    (0..8).any(|lane| {
        let byte = |value: u64| i16::from((value >> (8 * lane)) as i8);
        !(-128..=127).contains(&(byte(a) + byte(b)))
    })
}

fn word_pair(x: &[u32], first: usize) -> u64 {
    u64::from(x[first]) | u64::from(x[first + 1]) << 32
}

/// FPSCR's flags after a VCMP.
fn compare_flags(a: f32, b: f32) -> u32 {
    match a.partial_cmp(&b) {
        None => 0x3,
        Some(Ordering::Less) => 0x8,
        Some(Ordering::Equal) => 0x6,
        Some(Ordering::Greater) => 0x2,
    }
}

struct StatusCase {
    code: &'static str,
    /// The result from the arguments and the status register on entry.
    expected: fn(&[u32], u32) -> u32,
}

const STATUS_CASES: &[StatusCase] = &[
    StatusCase {
        code: "vmov d0, r0, r1\nvmov d1, r2, r3\nvqadd.s8 d0, d0, d1\nvmrs r0, fpscr",
        expected: |x, status| {
            status | u32::from(saturating_byte_sum(word_pair(x, 0), word_pair(x, 2))) << 27
        },
    },
    StatusCase {
        code: "vmov d0, r0, r1\nvmov d1, r2, r3\nvqmovun.s32 d2, q0\nvmrs r0, fpscr",
        expected: |x, status| status | u32::from(x.iter().any(|lane| *lane > 0xffff)) << 27,
    },
    StatusCase {
        code: "vmov d0, r0, r1\nvmov d1, r2, r3\nvqdmulh.s16 d2, d0, d1\nvmrs r0, fpscr",
        expected: |x, status| {
            let lanes = |value: u64| (0..4).map(move |lane| (value >> (16 * lane)) as u16);
            let both = lanes(word_pair(x, 0))
                .zip(lanes(word_pair(x, 2)))
                .any(|(a, b)| a == 0x8000 && b == 0x8000);
            status | u32::from(both) << 27
        },
    },
    StatusCase {
        code: "vmov d0, r0, r1\nvqshlu.s8 d1, d0, #2\nvmrs r0, fpscr",
        expected: |x, status| {
            status
                | u32::from(saturating_left(word_pair(x, 0), 8, 2, Lanes::SignedToUnsigned).1) << 27
        },
    },
    StatusCase {
        code: "vmov d0, r0, r1\nvqshl.u16 d1, d0, #9\nvmrs r0, fpscr",
        expected: |x, status| {
            status | u32::from(saturating_left(word_pair(x, 0), 16, 9, Lanes::Unsigned).1) << 27
        },
    },
    StatusCase {
        code: "vmov d0, r0, r1\nvmov d1, r2, r3\nvqrshrn.s32 d2, q0, #7\nvmrs r0, fpscr",
        expected: |x, status| {
            let saturated = saturating_narrow(
                [word_pair(x, 0), word_pair(x, 2)],
                16,
                7,
                true,
                Lanes::Signed,
            )
            .1;
            status | u32::from(saturated) << 27
        },
    },
    StatusCase {
        code: "vmov d0, r0, r1\nvmov d1, r2, r3\nvqshrun.s16 d2, q0, #2\nvmrs r0, fpscr",
        expected: |x, status| {
            let saturated = saturating_narrow(
                [word_pair(x, 0), word_pair(x, 2)],
                8,
                2,
                false,
                Lanes::SignedToUnsigned,
            )
            .1;
            status | u32::from(saturated) << 27
        },
    },
    StatusCase {
        code: "vmov s0, r0\nvmov s1, r1\nvcmp.f32 s0, s1\ncmp r2, #0\nbeq 1f\nadd r3, r3, #1\n1:\nvmrs r0, fpscr\nadd r0, r0, r3",
        expected: |x, status| {
            let flags = compare_flags(f32::from_bits(x[0]), f32::from_bits(x[1]));
            (status & 0x0fff_ffff | flags << 28)
                .wrapping_add(x[3])
                .wrapping_add(u32::from(x[2] != 0))
        },
    },
    StatusCase {
        code: "vmov s0, r0\nvmov s1, r1\nvcmp.f32 s0, s1\ncmp r2, #0\nbeq 1f\nadd r3, r3, #1\n1:\nvmrs APSR_nzcv, fpscr\nmov r0, #0\nmovgt r0, #1\nmovvs r0, #2\nmoveq r0, #3\nmovmi r0, #4",
        expected: |x, _| match compare_flags(f32::from_bits(x[0]), f32::from_bits(x[1])) {
            0x8 => 4,
            0x6 => 3,
            0x3 => 2,
            _ => 1,
        },
    },
    StatusCase {
        code: "vmsr fpscr, r0\nvmrs r0, fpscr",
        expected: |x, _| x[0],
    },
    StatusCase {
        code: "vmrs APSR_nzcv, fpscr\nmov r0, #0\nmovge r0, #1\nmovcs r0, #2\nmoveq r0, #3",
        expected: |_, status| {
            let (n, z, c, v) = (
                status >> 31 & 1,
                status >> 30 & 1,
                status >> 29 & 1,
                status >> 28 & 1,
            );
            if z == 1 {
                3
            } else if c == 1 {
                2
            } else {
                u32::from(n == v)
            }
        },
    },
    StatusCase {
        code: "vmrs r3, fpscr\nvmov d0, r0, r1\nvqadd.s32 d0, d0, d0\nvmrs r0, fpscr\nvmsr fpscr, r3",
        expected: |x, status| {
            let doubled = |word: u32| i64::from(word as i32) * 2;
            let saturated = [x[0], x[1]]
                .iter()
                .any(|word| i32::try_from(doubled(*word)).is_err());
            status | u32::from(saturated) << 27
        },
    },
    StatusCase {
        code: "vmov s0, r0\nmov r1, #0x00400000\nvmsr fpscr, r1\nvcvtr.s32.f32 s0, s0\nvmov r0, s0",
        expected: |x, _| {
            let value = f64::from(f32::from_bits(x[0]));
            if value.is_nan() {
                0
            } else {
                value.ceil().clamp(f64::from(i32::MIN), f64::from(i32::MAX)) as i32 as u32
            }
        },
    },
];

/// The status register's reads and writes, its flags and saturation flag,
/// through the interpreter with a status register beside it.
#[test]
fn status_register_reads_and_writes_match_the_architecture() {
    let scratch = common::root().join("target/arm32-float-status");
    std::fs::create_dir_all(&scratch).unwrap();
    for mode in ["arm", "thumb"] {
        let mut assembly =
            format!(".syntax unified\n.cpu cortex-a15\n.fpu neon-vfpv4\n.{mode}\n.text\n");
        for (index, case) in STATUS_CASES.iter().enumerate() {
            if mode == "thumb" {
                assembly.push_str(".thumb_func\n");
            }
            writeln!(
                assembly,
                ".global case_{index}\n.type case_{index}, %function\ncase_{index}:\n{}\nbx lr\n.size case_{index}, .-case_{index}",
                case.code
            )
            .unwrap();
        }
        let source = scratch.join(format!("{mode}.s"));
        let object = scratch.join(format!("{mode}.o"));
        std::fs::write(&source, assembly).unwrap();
        let output = Command::new("clang")
            .args([
                "--target=armv7a-linux-gnueabihf",
                "-c",
                "-Wa,-mimplicit-it=always",
            ])
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let mut binary = Binary::open(&object).unwrap();
        let mut checked = 0;
        for (index, case) in STATUS_CASES.iter().enumerate() {
            let name = format!("case_{index}");
            let function = binary.find(&name).unwrap().clone();
            let ir = binary.analysis(function.addr, None).unwrap().ir.clone();
            let printed = binary.decompile(function.addr, None, None).unwrap();
            assert!(!printed.contains("unsupported"), "{printed}");
            for status in [0, 0x0800_0000, 0xf800_0000, 0x6000_0000, 0x3000_0000] {
                for a in SINGLES {
                    for b in [
                        0,
                        1,
                        0x7fff_ffff,
                        0x8000_0000,
                        0x3f80_0000,
                        0x7fc0_0000,
                        0x8080_8080,
                    ] {
                        let arguments = [a, b, a.rotate_left(8), b ^ 0x0101_0101];
                        let expected = (case.expected)(&arguments, status);
                        let registers: Vec<(u16, u64)> = arguments
                            .iter()
                            .enumerate()
                            .map(|(register, value)| (register as u16, u64::from(*value)))
                            .collect();
                        let setup = eval::Setup {
                            seed: 0,
                            convention: eval::Convention {
                                arguments: &[0, 1, 2, 3],
                                clobbered: &[0, 1, 2, 3, 12, 14],
                            },
                            registers: &registers,
                            memory: &[],
                            step_limit: 1000,
                        };
                        let register = std::cell::Cell::new(status);
                        let source = |instruction, inputs: &[u64]| match instruction {
                            vlk::ir::MachineInstruction::ArmFloatStatus { write: true } => {
                                register.set(inputs[0] as u32);
                                Ok(Vec::new())
                            }
                            vlk::ir::MachineInstruction::ArmFloatStatus { write: false } => {
                                Ok(vec![u64::from(register.get())])
                            }
                            _ => Err("unexpected machine instruction"),
                        };
                        let result = eval::run_with_machine(&ir, &setup, &source);
                        assert!(
                            matches!(result, eval::Outcome::Return { value, .. } if value as u32 == expected),
                            "{mode} {name}({arguments:#x?}) with {status:#x}: {result:?}, expected {expected:#x}\n{}",
                            ir.render()
                        );
                        checked += 1;
                    }
                }
            }
        }
        assert!(checked > 2000, "{checked}");
    }
}
