//! Where meaning depends on width: an operand's width comes from its expression, and
//! signed operations and comparisons act at the wider of their operands' widths, as the
//! instruction they came from did.

use super::{BinOp, Cond, Expr, LaneOp, Operation, Rounding};
use vlk_types::types::Precision;

pub fn mask(bits: u32) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

pub fn sign_extend(value: u64, bits: u32) -> i64 {
    if bits >= 64 {
        value as i64
    } else {
        let shift = 64 - bits;
        ((value << shift) as i64) >> shift
    }
}

/// The width, in bits, at which an expression's value is meaningful; 0 for a constant.
pub fn width(expr: &Expr) -> u32 {
    match expr {
        Expr::Reg { width, .. } => u32::from(*width),
        Expr::Const(_) => 0,
        Expr::Load { width, signed, .. } => {
            if *signed {
                64
            } else {
                u32::from(*width) * 8
            }
        }
        Expr::SignExtend { .. } => 64,
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } => match rhs.as_ref() {
            // A mask the width of a register reads that register's low part;
            // any other mask leaves the operation as wide as its operand, so
            // `x & 7` is not a 3-bit value whose top bit is a sign.
            Expr::Const(value @ (0xff | 0xffff | 0xffff_ffff)) => value.count_ones(),
            _ => width(lhs).max(width(rhs)),
        },
        Expr::Bin { lhs, rhs, .. } => width(lhs).max(width(rhs)),
        Expr::Select { then, els, .. } => width(then).max(width(els)),
        Expr::Apply { op, args } => match op {
            _ if let Some(precision) = op.result_precision() => u32::from(precision.bits()),
            Operation::FloatToInt { bits, .. } => u32::from(*bits),
            Operation::Lanes(..)
            | Operation::InterleaveLow(_)
            | Operation::InterleaveHigh(_)
            | Operation::Widen { .. }
            | Operation::Narrow(_)
            | Operation::Aes { .. }
            | Operation::Pack { .. }
            | Operation::MultiplyAddPairs
            | Operation::SumAbsoluteDifferences
            | Operation::Permute { .. }
            | Operation::Gf2Affine(_)
            | Operation::Compress { .. }
            | Operation::LaneMask(_)
            | Operation::Results => 64,
            Operation::SumLanesLong { bits, .. } => 2 * u32::from(*bits),
            Operation::Crc32 { .. } | Operation::ReciprocalEstimate { .. } => 32,
            Operation::HalfToFloat(precision) => u32::from(precision.bits()),
            Operation::FloatToHalf(_) => 16,
            Operation::WideDivide { bits, .. } => u32::from(*bits),
            Operation::SignBits(bits) => 64 / u32::from(*bits),
            // A count of up to 64 bits, with no sign.
            Operation::CountLeadingZeros(_)
            | Operation::CountTrailingZeros(_)
            | Operation::PopCount(_) => 8,
            Operation::SumLanes(bits) => u32::from(*bits),
            Operation::ReverseBits(bits) => u32::from(*bits),
            // A truth value or a count is small and never negative.
            _ => args.first().map_or(64, width).max(1),
        },
    }
}

pub fn operand_width(lhs: &Expr, rhs: &Expr) -> u32 {
    match width(lhs).max(width(rhs)) {
        0 => 64,
        bits => bits,
    }
}

pub fn holds(cond: Cond, a: u64, b: u64, bits: u32) -> bool {
    let (a, b) = (a & mask(bits), b & mask(bits));
    let (sa, sb) = (sign_extend(a, bits), sign_extend(b, bits));
    let difference = a.wrapping_sub(b) & mask(bits);
    let negative = sign_extend(difference, bits) < 0;
    let overflow = ((a ^ b) & (a ^ difference)) >> (bits - 1) & 1 == 1;
    match cond {
        Cond::Eq => a == b,
        Cond::Ne => a != b,
        Cond::Cs => a >= b,
        Cond::Cc => a < b,
        Cond::Hi => a > b,
        Cond::Ls => a <= b,
        Cond::Ge => sa >= sb,
        Cond::Lt => sa < sb,
        Cond::Gt => sa > sb,
        Cond::Le => sa <= sb,
        Cond::Mi => negative,
        Cond::Pl => !negative,
        Cond::Vs => overflow,
        Cond::Vc => !overflow,
    }
}

/// The value of an expression whose registers `register` gives, or None
/// when it reads memory, an unknown register, or divides by zero.
pub fn evaluate(expr: &Expr, register: &dyn Fn(u16) -> Option<u64>) -> Option<u64> {
    Some(match expr {
        Expr::Reg { index, width } => {
            let Some(raw) = register(*index) else {
                return None;
            };
            raw & mask(u32::from(*width))
        }
        Expr::Const(value) => *value,
        Expr::Load { .. } => return None,
        Expr::SignExtend { value, width } => {
            let Some(operand) = evaluate(value, register) else {
                return None;
            };
            sign_extend(operand, u32::from(*width) * 8) as u64
        }
        Expr::Select {
            cond,
            lhs,
            rhs,
            then,
            els,
        } => {
            let bits = operand_width(lhs, rhs);
            let Some(left) = evaluate(lhs, register) else {
                return None;
            };
            let Some(right) = evaluate(rhs, register) else {
                return None;
            };
            if holds(*cond, left, right, bits) {
                match evaluate(then, register) {
                    Some(value) => value,
                    None => return None,
                }
            } else {
                match evaluate(els, register) {
                    Some(value) => value,
                    None => return None,
                }
            }
        }
        Expr::Apply { op, args } => {
            let Some(values) = args
                .iter()
                .map(|arg| evaluate(arg, register))
                .collect::<Option<Vec<u64>>>()
            else {
                return None;
            };
            return fold(*op, &values);
        }
        Expr::Bin { op, lhs, rhs } => {
            let Some(a) = evaluate(lhs, register) else {
                return None;
            };
            let Some(b) = evaluate(rhs, register) else {
                return None;
            };
            let bits = operand_width(lhs, rhs);
            return scalar(*op, a, b, bits);
        }
    })
}

pub fn scalar(op: BinOp, a: u64, b: u64, bits: u32) -> Option<u64> {
    Some(match op {
        BinOp::Add => a.wrapping_add(b),
        BinOp::Sub => a.wrapping_sub(b),
        BinOp::Mul => a.wrapping_mul(b),
        BinOp::MulHigh => ((u128::from(a) * u128::from(b)) >> 64) as u64,
        BinOp::MulHighS => ((i128::from(a as i64) * i128::from(b as i64)) >> 64) as u64,
        BinOp::And => a & b,
        BinOp::Or => a | b,
        BinOp::Xor => a ^ b,
        BinOp::Shl => a.wrapping_shl(b as u32),
        BinOp::Shr => a.wrapping_shr(b as u32),
        BinOp::Sar => (sign_extend(a, bits).wrapping_shr(b as u32) as u64) & mask(bits),
        BinOp::DivU | BinOp::ModU if b == 0 => return None,
        BinOp::DivU => a / b,
        BinOp::ModU => a % b,
        BinOp::DivS | BinOp::ModS => {
            let (sa, sb) = (sign_extend(a, bits), sign_extend(b, bits));
            if sb == 0 {
                return None;
            }
            let result = if op == BinOp::DivS {
                sa.wrapping_div(sb)
            } else {
                sa.wrapping_rem(sb)
            };
            result as u64 & mask(bits)
        }
    })
}

/// `op` on constant arguments, unless the result is a NaN, whose bit pattern
/// the processor running vlk would choose. The undefined value stays
/// what it is.
pub fn fold(op: Operation, args: &[u64]) -> Option<u64> {
    if faults(op, args) || matches!(op, Operation::Undefined | Operation::Results) {
        return None;
    }
    let value = apply(op, args);
    let nan = match op {
        Operation::FloatAdd(p)
        | Operation::FloatSub(p)
        | Operation::FloatMul(p)
        | Operation::FloatDiv(p)
        | Operation::FloatSqrt(p)
        | Operation::FloatRound(p, _)
        | Operation::FloatMulAdd(p)
        | Operation::FloatConvert { to: p, .. } => match p {
            Precision::Double => f64::from_bits(value).is_nan(),
            Precision::Single => f32::from_bits(value as u32).is_nan(),
        },
        _ => false,
    };
    (!nan).then_some(value)
}

fn lanes(op: LaneOp, bits: u32, a: u64, b: u64) -> u64 {
    let ones = mask(bits);
    (0..64 / bits).fold(0, |out, index| {
        let shift = index * bits;
        let (x, y) = ((a >> shift) & ones, (b >> shift) & ones);
        let (sx, sy) = (sign_extend(x, bits), sign_extend(y, bits));
        let truth = |holds: bool| if holds { ones } else { 0 };
        let lane = match op {
            LaneOp::Add => x.wrapping_add(y),
            LaneOp::Sub => x.wrapping_sub(y),
            LaneOp::Mul => x.wrapping_mul(y),
            LaneOp::Equal => truth(x == y),
            LaneOp::GreaterSigned => truth(sx > sy),
            LaneOp::GreaterUnsigned => truth(x > y),
            LaneOp::GreaterEqualSigned => truth(sx >= sy),
            LaneOp::GreaterEqualUnsigned => truth(x >= y),
            LaneOp::MinSigned => {
                if sx <= sy {
                    x
                } else {
                    y
                }
            }
            LaneOp::MinUnsigned => x.min(y),
            LaneOp::MaxSigned => {
                if sx >= sy {
                    x
                } else {
                    y
                }
            }
            LaneOp::MaxUnsigned => x.max(y),
            // The count is the second argument itself, not a lane of it.
            LaneOp::ShiftLeft if b < u64::from(bits) => x << b,
            LaneOp::ShiftRight if b < u64::from(bits) => x >> b,
            LaneOp::ShiftLeft | LaneOp::ShiftRight => 0,
            LaneOp::ShiftRightSigned => (sx >> b.min(u64::from(bits) - 1)) as u64,
            LaneOp::ShiftVariableUnsigned => {
                let shift = y as i8;
                if u32::from(shift.unsigned_abs()) >= bits {
                    0
                } else if shift >= 0 {
                    x << shift as u32
                } else {
                    x >> u32::from(shift.unsigned_abs())
                }
            }
            LaneOp::AddSaturatingSigned => clamp_signed(sx.saturating_add(sy), bits),
            LaneOp::SubSaturatingSigned => clamp_signed(sx.saturating_sub(sy), bits),
            LaneOp::AddSaturatingUnsigned => x.saturating_add(y).min(ones),
            LaneOp::SubSaturatingUnsigned => x.saturating_sub(y),
            LaneOp::Average => ((u128::from(x) + u128::from(y) + 1) >> 1) as u64,
            LaneOp::MulHighSigned => ((i128::from(sx) * i128::from(sy)) >> bits) as u64,
            LaneOp::MulHighUnsigned => ((u128::from(x) * u128::from(y)) >> bits) as u64,
            LaneOp::PopCount => u64::from(x.count_ones()),
            LaneOp::CountLeadingZeros => u64::from(x.leading_zeros() - (64 - bits)),
        };
        out | (lane & ones) << shift
    })
}

fn clamp_signed(value: i64, bits: u32) -> u64 {
    if bits >= 64 {
        return value as u64;
    }
    let limit = 1i64 << (bits - 1);
    value.clamp(-limit, limit - 1) as u64
}

fn pack(from: u32, unsigned: bool, low: u64, high: u64) -> u64 {
    let narrow = from / 2;
    let per_half = 64 / from;
    (0..2 * per_half).fold(0, |out, index| {
        let half = if index < per_half { low } else { high };
        let lane = sign_extend((half >> ((index % per_half) * from)) & mask(from), from);
        let held = if unsigned {
            lane.clamp(0, mask(narrow) as i64) as u64
        } else {
            clamp_signed(lane, narrow) & mask(narrow)
        };
        out | held << (index * narrow)
    })
}

fn round(value: f64, rounding: Rounding) -> f64 {
    match rounding {
        Rounding::TowardZero => value.trunc(),
        Rounding::NearestEven => value.round_ties_even(),
        Rounding::NearestAway => value.round(),
        Rounding::Down => value.floor(),
        Rounding::Up => value.ceil(),
    }
}

pub fn argument_bits(op: Operation) -> u32 {
    u32::from(match op {
        Operation::FloatAdd(p)
        | Operation::FloatSub(p)
        | Operation::FloatMul(p)
        | Operation::FloatDiv(p)
        | Operation::FloatSqrt(p)
        | Operation::FloatNegate(p)
        | Operation::FloatAbs(p)
        | Operation::FloatRound(p, _)
        | Operation::FloatMulAdd(p)
        | Operation::FloatEqual(p)
        | Operation::FloatLess(p)
        | Operation::FloatLessEqual(p)
        | Operation::FloatUnordered(p)
        | Operation::FloatToInt { from: p, .. }
        | Operation::FloatConvert { from: p, .. }
        | Operation::FloatToHalf(p) => p.bits(),
        Operation::HalfToFloat(_) => 16,
        Operation::ReciprocalEstimate { .. } => 32,
        Operation::Lanes(..)
        | Operation::InterleaveLow(_)
        | Operation::InterleaveHigh(_)
        | Operation::Widen { .. }
        | Operation::Narrow(_)
        | Operation::SignBits(_)
        | Operation::SumLanes(_)
        | Operation::Aes { .. }
        | Operation::Pack { .. }
        | Operation::MultiplyAddPairs
        | Operation::SumAbsoluteDifferences
        | Operation::SumLanesLong { .. }
        | Operation::Crc32 { .. }
        | Operation::Permute { .. }
        | Operation::Gf2Affine(_)
        | Operation::Compress { .. }
        | Operation::LaneMask(_)
        | Operation::Results
        | Operation::Undefined => 64,
        Operation::WideDivide { bits, .. } => bits,
        Operation::IntToFloat { bits, .. }
        | Operation::CountLeadingZeros(bits)
        | Operation::CountTrailingZeros(bits)
        | Operation::PopCount(bits)
        | Operation::ReverseBits(bits) => bits,
    })
}

/// Whether `op` on `args` faults instead of giving a value: a wide division
/// by zero, or one whose quotient does not fit.
pub fn faults(op: Operation, args: &[u64]) -> bool {
    let Operation::WideDivide { signed, bits, .. } = op else {
        return false;
    };
    wide_division(signed, u32::from(bits), args).is_none()
}

fn wide_division(signed: bool, bits: u32, args: &[u64]) -> Option<(u64, u64)> {
    let part = |value: u64| u128::from(value & mask(bits));
    let dividend = (part(args[0]) << bits) | part(args[1]);
    let divisor = part(args[2]);
    if divisor == 0 {
        return None;
    }
    if signed {
        let extend = |value: u128, width: u32| ((value << (128 - width)) as i128) >> (128 - width);
        let dividend = extend(dividend, 2 * bits);
        let divisor = extend(divisor, bits);
        let Some(quotient) = dividend.checked_div(divisor) else {
            return None;
        };
        let limit = 1i128 << (bits - 1);
        if quotient < -limit || quotient >= limit {
            return None;
        }
        let remainder = dividend % divisor;
        Some((quotient as u64 & mask(bits), remainder as u64 & mask(bits)))
    } else {
        let quotient = dividend / divisor;
        if quotient >> bits != 0 {
            return None;
        }
        Some((quotient as u64, (dividend % divisor) as u64))
    }
}

/// The value of `op` on `args`, which hold floats as bit patterns.
pub fn apply(op: Operation, args: &[u64]) -> u64 {
    let single = |bits: u64| f32::from_bits(bits as u32);
    let double = f64::from_bits;
    let arithmetic =
        |precision: Precision, f: fn(f64, f64) -> f64, g: fn(f32, f32) -> f32| match precision {
            Precision::Double => f(double(args[0]), double(args[1])).to_bits(),
            Precision::Single => u64::from(g(single(args[0]), single(args[1])).to_bits()),
        };
    let compare = |precision: Precision, f: fn(f64, f64) -> bool| {
        // Widening a single is exact, so comparing as doubles decides the same.
        let (a, b) = match precision {
            Precision::Double => (double(args[0]), double(args[1])),
            Precision::Single => (f64::from(single(args[0])), f64::from(single(args[1]))),
        };
        u64::from(f(a, b))
    };
    let float = |precision: Precision, value: u64| match precision {
        Precision::Double => double(value),
        Precision::Single => f64::from(single(value)),
    };
    match op {
        Operation::FloatAdd(p) => arithmetic(p, |a, b| a + b, |a, b| a + b),
        Operation::FloatSub(p) => arithmetic(p, |a, b| a - b, |a, b| a - b),
        Operation::FloatMul(p) => arithmetic(p, |a, b| a * b, |a, b| a * b),
        Operation::FloatDiv(p) => arithmetic(p, |a, b| a / b, |a, b| a / b),
        Operation::FloatNegate(Precision::Double) => args[0] ^ (1 << 63),
        Operation::FloatNegate(Precision::Single) => (args[0] ^ (1 << 31)) & mask(32),
        Operation::FloatAbs(Precision::Double) => args[0] & !(1 << 63),
        Operation::FloatAbs(Precision::Single) => args[0] & mask(31),
        Operation::FloatSqrt(Precision::Double) => double(args[0]).sqrt().to_bits(),
        Operation::FloatSqrt(Precision::Single) => u64::from(single(args[0]).sqrt().to_bits()),
        Operation::FloatMulAdd(Precision::Double) => double(args[0])
            .mul_add(double(args[1]), double(args[2]))
            .to_bits(),
        Operation::FloatMulAdd(Precision::Single) => u64::from(
            single(args[0])
                .mul_add(single(args[1]), single(args[2]))
                .to_bits(),
        ),
        Operation::FloatEqual(p) => compare(p, |a, b| a == b),
        Operation::FloatLess(p) => compare(p, |a, b| a < b),
        Operation::FloatLessEqual(p) => compare(p, |a, b| a <= b),
        Operation::FloatUnordered(p) => compare(p, |a, b| a.is_nan() || b.is_nan()),
        Operation::IntToFloat { signed, bits, to } => {
            let value = args[0] & mask(u32::from(bits));
            match (signed, to) {
                (true, Precision::Double) => (sign_extend(value, u32::from(bits)) as f64).to_bits(),
                (false, Precision::Double) => (value as f64).to_bits(),
                (true, Precision::Single) => {
                    u64::from((sign_extend(value, u32::from(bits)) as f32).to_bits())
                }
                (false, Precision::Single) => u64::from((value as f32).to_bits()),
            }
        }
        Operation::FloatRound(precision, rounding) => match precision {
            Precision::Double => round(double(args[0]), rounding).to_bits(),
            // Rounding a single as a double gives the same integral value.
            Precision::Single => {
                u64::from((round(f64::from(single(args[0])), rounding) as f32).to_bits())
            }
        },
        Operation::FloatToInt {
            signed,
            bits,
            from,
            invalid,
            rounding,
        } => {
            let value = float(from, args[0]);
            let bits = u32::from(bits);
            let (low, high) = if signed {
                (-(2f64.powi(bits as i32 - 1)), 2f64.powi(bits as i32 - 1))
            } else {
                (0.0, 2f64.powi(bits as i32))
            };
            let truncated = round(value, rounding);
            let result = if value.is_nan() {
                invalid.nan.value(signed, bits)
            } else if truncated < low {
                invalid.below.value(signed, bits)
            } else if truncated >= high {
                invalid.above.value(signed, bits)
            } else if signed {
                truncated as i64 as u64
            } else {
                truncated as u64
            };
            result & mask(bits)
        }
        Operation::FloatConvert { from, to } => {
            let value = float(from, args[0]);
            match to {
                Precision::Double => value.to_bits(),
                Precision::Single => u64::from((value as f32).to_bits()),
            }
        }
        Operation::Lanes(op, bits) => lanes(op, u32::from(bits), args[0], args[1]),
        Operation::InterleaveLow(bits) | Operation::InterleaveHigh(bits) => {
            let bits = u32::from(bits);
            let start = if matches!(op, Operation::InterleaveLow(_)) {
                0
            } else {
                32
            };
            let lane = mask(bits);
            (0..32 / bits).fold(0, |out, index| {
                let take = |value: u64| (value >> (start + index * bits)) & lane;
                out | take(args[0]) << (2 * index * bits)
                    | take(args[1]) << ((2 * index + 1) * bits)
            })
        }
        Operation::Widen { bits, signed, high } => {
            let bits = u32::from(bits);
            let start = if high { 32 } else { 0 };
            (0..32 / bits).fold(0, |out, index| {
                let lane = (args[0] >> (start + index * bits)) & mask(bits);
                let wide = if signed {
                    sign_extend(lane, bits) as u64 & mask(2 * bits)
                } else {
                    lane
                };
                out | wide << (2 * index * bits)
            })
        }
        Operation::Narrow(from) => {
            let from = u32::from(from);
            let per_half = 64 / from;
            (0..2 * per_half).fold(0, |out, index| {
                let half = if index < per_half { args[0] } else { args[1] };
                let lane = (half >> ((index % per_half) * from)) & mask(from / 2);
                out | lane << (index * from / 2)
            })
        }
        Operation::SignBits(bits) => {
            let bits = u32::from(bits);
            (0..64 / bits).fold(0, |out, index| {
                out | ((args[0] >> ((index + 1) * bits - 1)) & 1) << index
            })
        }
        Operation::SumLanes(bits) => {
            let bits = u32::from(bits);
            let sum = |value: u64| {
                (0..64 / bits).fold(0u64, |sum, index| {
                    sum.wrapping_add((value >> (index * bits)) & mask(bits))
                })
            };
            sum(args[0]).wrapping_add(sum(args[1])) & mask(bits)
        }
        Operation::CountLeadingZeros(bits) => {
            let value = args[0] & mask(u32::from(bits));
            u64::from(value.leading_zeros()) - (64 - u64::from(bits))
        }
        Operation::CountTrailingZeros(bits) => {
            let value = args[0] & mask(u32::from(bits));
            u64::from(value.trailing_zeros().min(u32::from(bits)))
        }
        Operation::PopCount(bits) => u64::from((args[0] & mask(u32::from(bits))).count_ones()),
        Operation::ReverseBits(bits) => {
            (args[0] & mask(u32::from(bits))).reverse_bits() >> (64 - u32::from(bits))
        }
        Operation::Pack { from, unsigned } => pack(u32::from(from), unsigned, args[0], args[1]),
        Operation::MultiplyAddPairs => (0..2).fold(0, |out, pair| {
            let lane = |value: u64, index: u32| sign_extend((value >> (16 * index)) & 0xffff, 16);
            let sum = lane(args[0], 2 * pair) * lane(args[1], 2 * pair)
                + lane(args[0], 2 * pair + 1) * lane(args[1], 2 * pair + 1);
            out | (sum as u64 & 0xffff_ffff) << (32 * pair)
        }),
        Operation::SumLanesLong { bits, signed } => {
            let bits = u32::from(bits);
            let sum = [args[0], args[1]].iter().fold(0i64, |sum, half| {
                (0..64 / bits).fold(sum, |sum, index| {
                    let lane = (half >> (index * bits)) & mask(bits);
                    sum + if signed {
                        sign_extend(lane, bits)
                    } else {
                        lane as i64
                    }
                })
            });
            sum as u64 & mask(2 * bits)
        }
        Operation::Results => args.first().copied().unwrap_or(0),
        Operation::Undefined => 0,
        Operation::Crc32 { castagnoli, bits } => {
            let polynomial: u32 = if castagnoli { 0x82f6_3b78 } else { 0xedb8_8320 };
            let mut crc = args[0] as u32;
            let input_bits = args[1] & mask(u32::from(bits));
            for index in 0..u32::from(bits) {
                let bit = ((input_bits >> index) as u32 ^ crc) & 1;
                crc = (crc >> 1) ^ if bit != 0 { polynomial } else { 0 };
            }
            u64::from(crc)
        }
        Operation::SumAbsoluteDifferences => (0..8).fold(0, |sum, index| {
            let byte = |value: u64| (value >> (8 * index)) & 0xff;
            sum + byte(args[0]).abs_diff(byte(args[1]))
        }),
        Operation::WideDivide {
            signed,
            remainder,
            bits,
        } => match wide_division(signed, u32::from(bits), args) {
            Some((_, rest)) if remainder => rest,
            Some((quotient, _)) => quotient,
            None => 0,
        },
        Operation::Permute { bits, tables } => {
            let bits = u32::from(bits);
            let count = u64::from(tables) * 64 / u64::from(bits);
            (0..64 / bits).fold(0, |out, lane| {
                let chosen = (args[0] >> (lane * bits)) & (count - 1);
                let position = chosen * u64::from(bits);
                let value = (args[1 + (position / 64) as usize] >> (position % 64)) & mask(bits);
                out | value << (lane * bits)
            })
        }
        Operation::Gf2Affine(constant) => (0..8).fold(0, |out, byte| {
            let x = (args[0] >> (8 * byte)) & 0xff;
            let transformed = (0..8).fold(0, |value, bit| {
                let row = (args[1] >> (8 * (7 - bit))) & 0xff;
                value | (u64::from((row & x).count_ones() & 1) << bit)
            });
            out | ((transformed ^ u64::from(constant)) << (8 * byte))
        }),
        Operation::Compress {
            bits,
            parts,
            position,
        } => {
            let bits = u32::from(bits);
            let per_part = 64 / bits;
            let selected: Vec<u64> = (0..u32::from(parts) * per_part)
                .filter(|lane| (args[0] >> lane) & 1 == 1)
                .map(|lane| {
                    (args[1 + (lane / per_part) as usize] >> ((lane % per_part) * bits))
                        & mask(bits)
                })
                .collect();
            let fallback = args[1 + usize::from(parts)];
            (0..per_part).fold(0, |out, lane| {
                let value = selected
                    .get((u32::from(position) * per_part + lane) as usize)
                    .copied()
                    .unwrap_or((fallback >> (lane * bits)) & mask(bits));
                out | value << (lane * bits)
            })
        }
        Operation::LaneMask(bits) => {
            let bits = u32::from(bits);
            (0..64 / bits)
                .filter(|lane| (args[0] >> lane) & 1 == 1)
                .fold(0, |out, lane| out | mask(bits) << (lane * bits))
        }
        Operation::HalfToFloat(precision) => {
            let value = half_to_double(args[0] as u16);
            match precision {
                Precision::Double => value,
                Precision::Single => u64::from(narrow_exactly(value)),
            }
        }
        Operation::FloatToHalf(precision) => u64::from(double_to_half(match precision {
            Precision::Double => args[0],
            Precision::Single => widen(args[0] as u32),
        })),
        Operation::ReciprocalEstimate {
            square_root,
            float: false,
        } => u64::from(integer_estimate(args[0] as u32, square_root)),
        Operation::ReciprocalEstimate {
            square_root,
            float: true,
        } => u64::from(float_estimate(args[0] as u32, square_root)),
        Operation::Aes { round, high } => {
            let state = u128::from(args[0]) | (u128::from(args[1]) << 64);
            let key = u128::from(args[2]) | (u128::from(args[3]) << 64);
            let result = aes_round(round, state) ^ key;
            if high {
                (result >> 64) as u64
            } else {
                result as u64
            }
        }
    }
}

/// A single as a double, NaNs keeping their payload.
fn widen(single: u32) -> u64 {
    let value = f32::from_bits(single);
    if value.is_nan() {
        u64::from(single >> 31) << 63 | 0x7ff8_0000_0000_0000 | u64::from(single & 0x3f_ffff) << 29
    } else {
        f64::from(value).to_bits()
    }
}

/// A double a single holds exactly, NaNs keeping the top of their payload.
fn narrow_exactly(double: u64) -> u32 {
    let value = f64::from_bits(double);
    if value.is_nan() {
        ((double >> 63) as u32) << 31 | 0x7fc0_0000 | ((double >> 29) as u32 & 0x3f_ffff)
    } else {
        (value as f32).to_bits()
    }
}

fn half_to_double(half: u16) -> u64 {
    let sign = u64::from(half >> 15) << 63;
    let exponent = i32::from((half >> 10) & 31);
    let fraction = u64::from(half & 0x3ff);
    match exponent {
        31 if fraction == 0 => sign | 0x7ff0_0000_0000_0000,
        31 => sign | 0x7ff8_0000_0000_0000 | (fraction & 0x1ff) << 42,
        0 => sign | (fraction as f64 * 2f64.powi(-24)).to_bits(),
        _ => sign | ((exponent - 15 + 1023) as u64) << 52 | fraction << 42,
    }
}

/// A double rounded to nearest, ties to even, to half precision.
fn double_to_half(double: u64) -> u16 {
    let sign = ((double >> 48) & 0x8000) as u16;
    let exponent = ((double >> 52) & 0x7ff) as i32;
    let fraction = double & mask(52);
    if exponent == 0x7ff {
        return if fraction == 0 {
            sign | 0x7c00
        } else {
            sign | 0x7e00 | ((fraction >> 42) & 0x1ff) as u16
        };
    }
    if exponent == 0 {
        return sign;
    }
    let power = exponent - 1023;
    let significand = fraction | 1 << 52;
    // Halves below 2^-14 are multiples of 2^-24.
    let dropped = 42 + (-14 - power).max(0);
    if dropped > 54 {
        return sign;
    }
    let kept = significand >> dropped;
    let rest = significand & mask(dropped as u32);
    let half = 1 << (dropped - 1);
    let rounded = kept + u64::from(rest > half || (rest == half && kept & 1 == 1));
    if power < -14 {
        // Rounding up to 2^-10 units gives the smallest normal half.
        return sign | rounded as u16;
    }
    let (rounded, power) = if rounded == 1 << 11 {
        (1 << 10, power + 1)
    } else {
        (rounded, power)
    };
    if power > 15 {
        return sign | 0x7c00;
    }
    sign | ((power + 15) as u16) << 10 | (rounded & 0x3ff) as u16
}

/// The 8-bit estimate, from 256 to 511 for 1 to 511/256, of the reciprocal
/// of `a` / 512, for `a` from 256 to 511, or with `square_root` of the
/// reciprocal square root of `a` / 512, for `a` from 128 to 511, where `a`
/// is the top bits of a fraction.
pub fn estimate(a: u32, square_root: bool) -> u32 {
    if !square_root {
        let b: u32 = (1 << 19) / (2 * a + 1);
        return b.div_ceil(2);
    }
    // Twice the operand plus one, in units of 1/1024: past 1/2 only to 1/256.
    let a = if a < 256 {
        2 * a + 1
    } else {
        2 * ((a & !1) + 1)
    };
    let mut b: u64 = 512;
    while u64::from(a) * (b + 1) * (b + 1) < 1 << 28 {
        b += 1;
    }
    b.div_ceil(2) as u32
}

/// An operand below 1/2, or below 1/4 for the square root, saturates.
fn integer_estimate(value: u32, square_root: bool) -> u32 {
    let top = value >> 23;
    if top < if square_root { 128 } else { 256 } {
        u32::MAX
    } else {
        estimate(top, square_root) << 23
    }
}

fn float_estimate(value: u32, square_root: bool) -> u32 {
    const DEFAULT_NAN: u32 = 0x7fc0_0000;
    let sign = value & 0x8000_0000;
    let exponent = (value >> 23) & 255;
    let fraction = value & 0x7f_ffff;
    let infinity = 0x7f80_0000;
    if exponent == 255 && fraction != 0 {
        return DEFAULT_NAN;
    }
    if exponent == 0 {
        return sign | infinity;
    }
    if !square_root {
        if exponent >= 253 {
            return sign;
        }
        let estimate = estimate(256 | fraction >> 15, false);
        return sign | (253 - exponent) << 23 | (estimate & 255) << 15;
    }
    if sign != 0 {
        return DEFAULT_NAN;
    }
    if exponent == 255 {
        return 0;
    }
    // An even exponent scales the operand to [1/2, 1), an odd one to [1/4, 1/2).
    let scaled = if exponent & 1 == 0 {
        256 | fraction >> 15
    } else {
        128 | fraction >> 16
    };
    let estimate = estimate(scaled, true);
    ((380 - exponent) / 2) << 23 | (estimate & 255) << 15
}

/// The AES S-box, or its inverse: each byte's multiplicative inverse in
/// GF(2^8), then the affine map.
fn aes_sbox(inverse: bool) -> &'static [u8; 256] {
    static FORWARD: std::sync::OnceLock<[u8; 256]> = std::sync::OnceLock::new();
    static BACKWARD: std::sync::OnceLock<[u8; 256]> = std::sync::OnceLock::new();
    let forward = FORWARD.get_or_init(|| {
        let mut table = [0u8; 256];
        for (value, entry) in table.iter_mut().enumerate() {
            let inverse = (1..=255u8)
                .find(|candidate| gf_multiply(value as u8, *candidate) == 1)
                .unwrap_or(0);
            let mut out = inverse;
            for shift in 1..5 {
                out ^= inverse.rotate_left(shift);
            }
            *entry = out ^ 0x63;
        }
        table
    });
    if !inverse {
        return forward;
    }
    BACKWARD.get_or_init(|| {
        let mut table = [0u8; 256];
        for (value, image) in forward.iter().enumerate() {
            table[usize::from(*image)] = value as u8;
        }
        table
    })
}

/// The product in GF(2^8) under AES's polynomial.
fn gf_multiply(mut a: u8, mut b: u8) -> u8 {
    let mut product = 0;
    while b != 0 {
        if b & 1 != 0 {
            product ^= a;
        }
        a = (a << 1) ^ if a & 0x80 != 0 { 0x1b } else { 0 };
        b >>= 1;
    }
    product
}

/// One AES round before its key: the state's bytes in column order, the
/// rows shifted, the bytes substituted and, but in the last round, each
/// column mixed.
fn aes_round(round: crate::ir::AesRound, state: u128) -> u128 {
    use crate::ir::AesRound;
    let bytes = state.to_le_bytes();
    let decrypt = matches!(round, AesRound::Decrypt | AesRound::DecryptLast);
    let sbox = aes_sbox(decrypt);
    let mut shifted = [0u8; 16];
    for column in 0..4 {
        for row in 0..4 {
            let from = if decrypt {
                (column + 4 - row) % 4
            } else {
                (column + row) % 4
            };
            shifted[row + 4 * column] = sbox[usize::from(bytes[row + 4 * from])];
        }
    }
    if round == AesRound::MixColumns {
        shifted = bytes;
    }
    if matches!(round, AesRound::EncryptLast | AesRound::DecryptLast) {
        return u128::from_le_bytes(shifted);
    }
    let matrix: [[u8; 4]; 4] = if decrypt {
        [
            [14, 11, 13, 9],
            [9, 14, 11, 13],
            [13, 9, 14, 11],
            [11, 13, 9, 14],
        ]
    } else {
        [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]]
    };
    let mut mixed = [0u8; 16];
    for column in 0..4 {
        for row in 0..4 {
            mixed[row + 4 * column] = (0..4).fold(0, |sum, term| {
                sum ^ gf_multiply(matrix[row][term], shifted[term + 4 * column])
            });
        }
    }
    u128::from_le_bytes(mixed)
}

#[cfg(test)]
mod tests {
    use super::{apply, fold};
    use crate::ir::{AesRound, BinOp, Expr, Operation};

    #[test]
    fn undefined_values_are_not_evaluated_as_constants() {
        let value = Expr::apply(Operation::Undefined, Vec::new());
        assert_eq!(super::evaluate(&value, &|_| None), None);
        let sum = Expr::bin(BinOp::Add, value, Expr::Const(0x44c));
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
    fn halves_round_trip_and_round_to_the_nearest_half() {
        use vlk_types::types::Precision::{Double, Single};
        for half in 0..=u16::MAX {
            for precision in [Single, Double] {
                let wide = apply(Operation::HalfToFloat(precision), &[u64::from(half)]);
                let back = apply(Operation::FloatToHalf(precision), &[wide]);
                let nan = half & 0x7c00 == 0x7c00 && half & 0x3ff != 0;
                assert_eq!(back, u64::from(if nan { half | 0x200 } else { half }));
            }
        }
        let value = |half: u64| f64::from_bits(apply(Operation::HalfToFloat(Double), &[half]));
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
        let estimate = |square_root, float, value: u32| {
            apply(
                Operation::ReciprocalEstimate { square_root, float },
                &[u64::from(value)],
            ) as u32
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
}
