//! What an expression means: every operation and comparison acts on as many low bits of
//! its operands as it says.

mod exact;
mod extended;
mod parts;
mod quad;
mod rounded;
mod strings;

use extended::Format;
pub use parts::FIXED;
use vlk_arch::arch::RegisterIndex;

use super::{
    BinOp, Cond, Estimated, Expr, ExtendedOp, LaneOp, Operation, Origin, RoundedOperation,
    Rounding, Select, StringFunction,
};
use rustc_hash::FxHashMap;
use vlk_types::types::Precision;

#[inline]
pub fn mask(bits: u32) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

#[inline]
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
        Expr::Const(..) => 0,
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
            ..
        } => match rhs.as_ref() {
            // A mask the width of a register reads that register's low part;
            // any other mask leaves the operation as wide as its operand, so
            // `x & 7` is not a 3-bit value whose top bit is a sign.
            Expr::Const(value @ (0xff | 0xffff | 0xffff_ffff), _) => value.count_ones(),
            _ => width(lhs).max(width(rhs)),
        },
        Expr::Bin {
            width: bits @ ..64, ..
        } => u32::from(*bits),
        Expr::Bin { lhs, rhs, .. } => width(lhs).max(width(rhs)),
        Expr::Select(select) => width(&select.then).max(width(&select.els)),
        Expr::Apply { op, args } => match op {
            _ if let Some(precision) = op.result_precision() => u32::from(precision.bits()),
            Operation::FloatToInt { bits, .. } => u32::from(*bits),
            Operation::Lanes(..)
            | Operation::InterleaveLow(_)
            | Operation::InterleaveHigh(_)
            | Operation::Widen { .. }
            | Operation::Narrow(_)
            | Operation::Aes { .. }
            | Operation::Sha1 { .. }
            | Operation::Sha256 { .. }
            | Operation::CompareStrings(_)
            | Operation::QuadAdd { .. }
            | Operation::Pack { .. }
            | Operation::MultiplyAddPairs
            | Operation::SumAbsoluteDifferences
            | Operation::Permute { .. }
            | Operation::Lookup { .. }
            | Operation::Gf2Affine(_)
            | Operation::Compress { .. }
            | Operation::Expand { .. }
            | Operation::LaneMask(_)
            | Operation::GatherBits
            | Operation::ScatterBits
            | Operation::FromDecimal
            | Operation::ToDecimal
            | Operation::Results
            | Operation::LongDouble
            | Operation::VaList
            | Operation::VaListAddress
            | Operation::String(StringFunction::Length | StringFunction::Find)
            | Operation::ExtendSignificand { .. }
            | Operation::ReciprocalEstimate {
                of: Estimated::Double,
                ..
            } => 64,
            Operation::String(StringFunction::Compare | StringFunction::CompareCounted) => 32,
            Operation::SumLanesLong { bits, .. } => 2 * u32::from(*bits),
            Operation::Crc32 { .. } | Operation::ReciprocalEstimate { .. } => 32,
            Operation::HalfToFloat { to, .. } => u32::from(to.bits()),
            Operation::FloatToHalf(_) | Operation::Rounded { .. } | Operation::ExtendTop(_) => 16,
            Operation::Extended(op) => match op {
                ExtendedOp::Significand(_) | ExtendedOp::IntegerSignificand => 64,
                ExtendedOp::Top(_) | ExtendedOp::IntegerTop => 16,
                ExtendedOp::ToInteger { bits, .. } => u32::from(*bits),
                ExtendedOp::Equal
                | ExtendedOp::Less
                | ExtendedOp::LessEqual
                | ExtendedOp::Unordered => 1,
                ExtendedOp::Relation | ExtendedOp::RemainderStatus { .. } | ExtendedOp::Class => 16,
            },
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

/// The width, in bits, that holds every value of `expr` as an unsigned number, where each
/// register in `known` holds no more than the bits given for it.
pub fn value_width_in(expr: &Expr, known: &FxHashMap<RegisterIndex, u32>) -> u32 {
    let bits = |expr| value_width_in(expr, known);
    match expr {
        Expr::Reg { index, width } => {
            u32::from(*width).min(known.get(index).copied().unwrap_or(64))
        }
        // No place is known to be nearer than an address can be.
        Expr::Const(value, origin) if origin.is_place() => {
            if *value <= mask(32) {
                32
            } else {
                64
            }
        }
        Expr::Const(value, _) => 64 - value.leading_zeros(),
        Expr::Load { width, signed, .. } => {
            if *signed {
                64
            } else {
                u32::from(*width) * 8
            }
        }
        Expr::SignExtend { value, width } => {
            let zero = bits(value);
            if zero < u32::from(*width) * 8 {
                zero
            } else {
                64
            }
        }
        Expr::Bin {
            op,
            width,
            lhs,
            rhs,
        } => match op {
            BinOp::And => bits(lhs).min(bits(rhs)),
            BinOp::Or | BinOp::Xor => bits(lhs).max(bits(rhs)),
            BinOp::Add => (bits(lhs).max(bits(rhs)) + 1).min(64),
            BinOp::Mul => (bits(lhs) + bits(rhs)).min(64),
            BinOp::Shl => match rhs.as_ref() {
                Expr::Const(amount, _) => (bits(lhs) + (amount & 63) as u32).min(64),
                _ => 64,
            },
            BinOp::Shr => match rhs.as_ref() {
                Expr::Const(amount, _) => bits(lhs).saturating_sub((amount & 63) as u32),
                _ => bits(lhs),
            },
            BinOp::DivU => bits(lhs),
            BinOp::ModU => bits(lhs).min(bits(rhs)),
            // Without a sign to read, a signed operation is the unsigned one.
            BinOp::Sar | BinOp::DivS | BinOp::ModS
                if bits(lhs) < u32::from(*width)
                    && (*op == BinOp::Sar || bits(rhs) < u32::from(*width)) =>
            {
                bits(lhs)
            }
            BinOp::Sar | BinOp::DivS | BinOp::ModS => 64,
            BinOp::Sub | BinOp::MulHigh | BinOp::MulHighS => 64,
        }
        .min(u32::from(*width)),
        Expr::Select(select) => bits(&select.then).max(bits(&select.els)),
        // A comparison of strings is a signed `int`.
        Expr::Apply {
            op: Operation::String(_),
            ..
        } => 64,
        Expr::Apply { .. } => width(expr),
    }
}

/// How many words `args` take where each value of two starts at an even one. A constant
/// counts as one word, as it does not tell its width.
pub fn aligned_words(args: &[Expr]) -> usize {
    let widths = FxHashMap::default();
    args.iter().fold(0, |words, arg| {
        if value_width_in(arg, &widths) > 32 {
            words.next_multiple_of(2) + 2
        } else {
            words + 1
        }
    })
}

/// The low 32 bits of `value`.
pub fn word(value: Expr) -> Expr {
    Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff))
}

/// The value of 64 bits whose words are the low 32 bits of `low` and of `high`.
pub fn join(low: Expr, high: Expr) -> Expr {
    Expr::bin(
        BinOp::Or,
        word(low),
        Expr::bin(BinOp::Shl, word(high), Expr::number(32)),
    )
}

pub fn operand_width(lhs: &Expr, rhs: &Expr) -> u32 {
    match width(lhs).max(width(rhs)) {
        0 => 64,
        bits => bits,
    }
}

/// What an index equals, in the `width` bits a switch reads of it, to take the case `number`.
pub fn case(number: i64, width: u8) -> u64 {
    number as u64 & mask(u32::from(width))
}

/// Where a switch on the low `width` bits of `index` goes.
pub fn case_taken(
    index: u64,
    width: u8,
    cases: &[(i64, u64)],
    default: Option<u64>,
) -> Option<u64> {
    let index = index & mask(u32::from(width));
    cases
        .iter()
        .find(|(number, _)| case(*number, width) == index)
        .map(|(_, target)| *target)
        .or(default)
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

/// A value and where it comes from.
pub type Constant = (u64, Origin);

/// `a op b` of `bits` bits, and where it comes from. None for part of an address.
pub fn combined(op: BinOp, a: Constant, b: Constant, bits: u32) -> Option<Constant> {
    let result = scalar(op, a.0, b.0, bits)?;
    (!takes_apart(op, a, b, result)).then(|| a.1.computing(op, a.0, b, result))
}

/// The low `bits` of `value`. None for part of an address.
pub(super) fn low(value: Constant, bits: u32) -> Option<Constant> {
    combined(BinOp::And, value, (mask(bits), Origin::Number), 64)
}

/// Whether the mask `by` rounds the address `value` down to a page, or keeps the word an
/// address fits in. A smaller boundary is not one of the place it is rounded from.
pub(super) fn keeps_place(value: u64, by: u64) -> bool {
    let word = u64::from(u32::MAX);
    let page = |cleared: u64| cleared >= 0xfff && cleared.wrapping_add(1).is_power_of_two();
    by == word || by == u64::MAX || page(!by) || value <= word && by <= word && page(!by & word)
}

/// Whether `op`, which gives `result`, makes of an address what is no place itself: some of
/// its bits, or a multiple. Only the operation then tells what the value is, as the address
/// in the image may not be the one the code runs at.
fn takes_apart(op: BinOp, (a, first): Constant, (b, second): Constant, result: u64) -> bool {
    let (place, value, by) = match (first, second) {
        (Origin::Address | Origin::Part, _) => (first, a, b),
        (_, Origin::Address | Origin::Part) => (second, b, a),
        _ => return false,
    };
    match op {
        BinOp::Add => false,
        BinOp::Or => result != a.wrapping_add(b),
        BinOp::Sub => !matches!(first, Origin::Address | Origin::Part),
        // The first part of an address makes room for the next, which has 16 bits or 32.
        BinOp::Shl if first == Origin::Part => !matches!(by, 16 | 32),
        // ARM code sets the low half of an address, and keeps it as it sets the high one.
        BinOp::And if by == 0xffff && result == value && place == Origin::Part => false,
        BinOp::And => by != 0 && !keeps_place(value, by),
        _ => result != value,
    }
}

/// `a + b` of 64 bits.
#[must_use]
pub fn sum(a: Constant, b: Constant) -> Constant {
    a.1.computing(BinOp::Add, a.0, b, a.0.wrapping_add(b.0))
}

/// `a - b` of 64 bits.
#[must_use]
pub fn difference(a: Constant, b: Constant) -> Constant {
    a.1.computing(BinOp::Sub, a.0, b, a.0.wrapping_sub(b.0))
}

/// The value of an expression whose registers `register` gives, or None
/// when it reads memory, an unknown register, or divides by zero.
pub fn evaluate(expr: &Expr, register: &dyn Fn(RegisterIndex) -> Option<u64>) -> Option<u64> {
    let number = |index| Some((register(index)?, Origin::Number));
    Some(computed(expr, &number, &|_| None, &|_| Origin::Number)?.0)
}

/// As [`evaluate`], with the origin of what is read and computed, where `load` gives the
/// value of each load it knows. None also for part of an address.
pub fn constant(
    expr: &Expr,
    register: &dyn Fn(RegisterIndex) -> Option<Constant>,
    load: &dyn Fn(&Expr) -> Option<Constant>,
) -> Option<Constant> {
    computed(expr, register, load, &|origin| origin)
}

fn computed(
    expr: &Expr,
    register: &dyn Fn(RegisterIndex) -> Option<Constant>,
    load: &dyn Fn(&Expr) -> Option<Constant>,
    taken_as: &dyn Fn(Origin) -> Origin,
) -> Option<Constant> {
    let value = |expr: &Expr| computed(expr, register, load, taken_as);
    match expr {
        Expr::Reg { index, width } => low(register(*index)?, u32::from(*width)),
        Expr::Const(value, origin) => Some((*value, taken_as(*origin))),
        Expr::Load { .. } => load(expr),
        Expr::SignExtend {
            value: narrow,
            width,
        } => {
            let (narrow, origin) = value(narrow)?;
            let extended = sign_extend(narrow, u32::from(*width) * 8) as u64;
            let same = extended == narrow;
            Some((extended, if same { origin } else { Origin::Number }))
        }
        Expr::Select(select) => {
            let Select {
                cond,
                width,
                lhs,
                rhs,
                then,
                els,
            } = &**select;
            let taken = holds(*cond, value(lhs)?.0, value(rhs)?.0, u32::from(*width));
            value(if taken { then } else { els })
        }
        Expr::Apply { op, args } => {
            let values: Option<Vec<u64>> = args.iter().map(|arg| Some(value(arg)?.0)).collect();
            Some((fold(*op, &values?)?, Origin::Number))
        }
        Expr::Bin {
            op,
            width,
            lhs,
            rhs,
        } => combined(*op, value(lhs)?, value(rhs)?, u32::from(*width)),
    }
}

/// `op` on the low `bits` of `a` and `b`, zeros above them in the result. A shift
/// counts by the low six bits of `b`.
#[inline]
pub fn scalar(op: BinOp, a: u64, b: u64, bits: u32) -> Option<u64> {
    let (a, b) = (a & mask(bits), b & mask(bits));
    let (sa, sb) = (sign_extend(a, bits), sign_extend(b, bits));
    let value = match op {
        BinOp::Add => a.wrapping_add(b),
        BinOp::Sub => a.wrapping_sub(b),
        BinOp::Mul => a.wrapping_mul(b),
        BinOp::MulHigh => ((u128::from(a) * u128::from(b)) >> bits) as u64,
        BinOp::MulHighS => ((i128::from(sa) * i128::from(sb)) >> bits) as u64,
        BinOp::And => a & b,
        BinOp::Or => a | b,
        BinOp::Xor => a ^ b,
        BinOp::Shl => a.wrapping_shl(b as u32),
        BinOp::Shr => a.wrapping_shr(b as u32),
        BinOp::Sar => sa.wrapping_shr(b as u32) as u64,
        BinOp::DivU | BinOp::ModU | BinOp::DivS | BinOp::ModS if b == 0 => return None,
        BinOp::DivU => a / b,
        BinOp::ModU => a % b,
        BinOp::DivS => sa.wrapping_div(sb) as u64,
        BinOp::ModS => sa.wrapping_rem(sb) as u64,
    };
    Some(value & mask(bits))
}

/// `op` on constant arguments, unless the result is a NaN, whose bit pattern
/// the processor running vlk would choose. The undefined value stays
/// what it is.
pub fn fold(op: Operation, args: &[u64]) -> Option<u64> {
    if faults(op, args)
        || op.is_approximate()
        || matches!(
            op,
            Operation::Undefined
                | Operation::Results
                | Operation::LongDouble
                | Operation::VaList
                | Operation::VaListAddress
                | Operation::String(_)
        )
    {
        return None;
    }
    let value = apply(op, args);
    let nearest = match op {
        Operation::Rounded { operation, .. } => operation.nearest(),
        op => op,
    };
    let nan = match nearest {
        Operation::FloatAdd(p)
        | Operation::FloatSub(p)
        | Operation::FloatMul(p)
        | Operation::FloatDiv(p)
        | Operation::FloatSqrt(p)
        | Operation::FloatRound(p, _)
        | Operation::FloatMulAdd(p)
        | Operation::FloatScale(p)
        | Operation::FloatExtreme { precision: p, .. }
        | Operation::FloatChoice { precision: p, .. }
        | Operation::FloatExponent(p)
        | Operation::FloatSignificand { precision: p, .. }
        | Operation::ReciprocalStep { precision: p, .. }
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
            LaneOp::ShiftVariableSigned => {
                let shift = y as i8;
                let count = u32::from(shift.unsigned_abs());
                if shift < 0 {
                    (sx >> count.min(bits - 1)) as u64
                } else if count < bits {
                    x << count
                } else {
                    0
                }
            }
            LaneOp::RotateLeft => {
                let count = (y % u64::from(bits)) as u32;
                x << count | x >> 1 >> (bits - 1 - count)
            }
            LaneOp::AddSaturatingSigned => clamp_signed(sx.saturating_add(sy), bits),
            LaneOp::SubSaturatingSigned => clamp_signed(sx.saturating_sub(sy), bits),
            LaneOp::AddSaturatingUnsigned => x.saturating_add(y).min(ones),
            LaneOp::SubSaturatingUnsigned => x.saturating_sub(y),
            LaneOp::Average => ((u128::from(x) + u128::from(y) + 1) >> 1) as u64,
            LaneOp::MulHighSigned => ((i128::from(sx) * i128::from(sy)) >> bits) as u64,
            LaneOp::MulHighUnsigned => ((u128::from(x) * u128::from(y)) >> bits) as u64,
            LaneOp::MulCarryless => carryless(x, y) as u64,
            LaneOp::MulHighCarryless => (carryless(x, y) >> bits) as u64,
            LaneOp::PopCount => u64::from(x.count_ones()),
            LaneOp::CountLeadingZeros => u64::from(x.leading_zeros() - (64 - bits)),
        };
        out | (lane & ones) << shift
    })
}

fn carryless(x: u64, y: u64) -> u128 {
    (0..64)
        .filter(|bit| y >> bit & 1 == 1)
        .fold(0, |product, bit| product ^ u128::from(x) << bit)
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

/// The bits `op` reads of each of its arguments.
pub fn argument_mask(op: Operation) -> u64 {
    mask(u32::from(match op {
        Operation::Rounded { operation, .. } => return argument_mask(operation.nearest()),
        Operation::InterleaveHigh(_) | Operation::Widen { high: true, .. } => {
            return mask(32) << 32;
        }
        Operation::InterleaveLow(_) | Operation::Widen { high: false, .. } => 32,
        Operation::FloatAdd(p)
        | Operation::FloatSub(p)
        | Operation::FloatMul(p)
        | Operation::FloatDiv(p)
        | Operation::FloatSqrt(p)
        | Operation::FloatNegate(p)
        | Operation::FloatNegateNumber(p)
        | Operation::FloatAbs(p)
        | Operation::FloatRound(p, _)
        | Operation::FloatMulAdd(p)
        | Operation::FloatScale(p)
        | Operation::FloatExtreme { precision: p, .. }
        | Operation::FloatChoice { precision: p, .. }
        | Operation::FloatExponent(p)
        | Operation::FloatSignificand { precision: p, .. }
        | Operation::ReciprocalStep { precision: p, .. }
        | Operation::FloatEqual(p)
        | Operation::FloatLess(p)
        | Operation::FloatLessEqual(p)
        | Operation::FloatUnordered(p)
        | Operation::FloatToInt { from: p, .. }
        | Operation::FloatConvert { from: p, .. }
        | Operation::FloatToHalf(p)
        | Operation::FloatFixup(p)
        | Operation::ExtendSignificand { from: p, .. }
        | Operation::ExtendTop(p)
        | Operation::FloatQuiet(p) => p.bits(),
        Operation::HalfToFloat { .. } => 16,
        Operation::ReciprocalEstimate {
            of: Estimated::Double,
            ..
        } => 64,
        Operation::ReciprocalEstimate { .. } => 32,
        Operation::Lanes(..)
        | Operation::Narrow(_)
        | Operation::SignBits(_)
        | Operation::SumLanes(_)
        | Operation::Aes { .. }
        | Operation::Sha1 { .. }
        | Operation::Sha256 { .. }
        | Operation::CompareStrings(_)
        | Operation::QuadAdd { .. }
        | Operation::Pack { .. }
        | Operation::MultiplyAddPairs
        | Operation::SumAbsoluteDifferences
        | Operation::SumLanesLong { .. }
        | Operation::Crc32 { .. }
        | Operation::Permute { .. }
        | Operation::Lookup { .. }
        | Operation::Gf2Affine(_)
        | Operation::Compress { .. }
        | Operation::Expand { .. }
        | Operation::LaneMask(_)
        | Operation::GatherBits
        | Operation::ScatterBits
        | Operation::FromDecimal
        | Operation::ToDecimal
        | Operation::Results
        | Operation::LongDouble
        | Operation::VaList
        | Operation::VaListAddress
        | Operation::String(_)
        | Operation::RoundExtended(_)
        | Operation::Extended(_)
        | Operation::Undefined => 64,
        Operation::WideDivide { bits, .. } => bits,
        Operation::IntToFloat { bits, .. }
        | Operation::CountLeadingZeros(bits)
        | Operation::CountTrailingZeros(bits)
        | Operation::PopCount(bits)
        | Operation::ReverseBits(bits) => bits,
    }))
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
        let quotient = dividend.checked_div(divisor)?;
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
        Operation::FloatNegateNumber(p) if float(p, args[0]).is_nan() => {
            args[0] & mask(p.bits().into())
        }
        Operation::FloatNegateNumber(p) => apply(Operation::FloatNegate(p), args),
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
        Operation::FloatExtreme {
            precision,
            larger,
            numbers,
        } => {
            let quiet = match precision {
                Precision::Double => 1 << 51,
                Precision::Single => 1 << 22,
            };
            let [first, second] =
                [args[0], args[1]].map(|bits| bits & mask(u32::from(precision.bits())));
            let (a, b) = (float(precision, first), float(precision, second));
            let lost = |value: f64, bits: u64| numbers && value.is_nan() && bits & quiet != 0;
            match a.partial_cmp(&b) {
                None if lost(a, first) && !b.is_nan() => second,
                None if lost(b, second) && !a.is_nan() => first,
                None => arithmetic(precision, |a, b| a + b, |a, b| a + b),
                Some(std::cmp::Ordering::Equal) if larger => first & second,
                Some(std::cmp::Ordering::Equal) => first | second,
                Some(order) if (order == std::cmp::Ordering::Greater) == larger => first,
                Some(_) => second,
            }
        }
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
        Operation::Rounded {
            operation,
            rounding,
        } => rounded::apply(operation, rounding, args)
            .unwrap_or_else(|| apply(operation.nearest(), args)),
        Operation::FloatScale(precision) => rounded::apply(
            RoundedOperation::Scale(precision),
            Rounding::NearestEven,
            args,
        )
        .unwrap_or_else(|| rounded::invalid_scale(precision, args)),
        Operation::FloatChoice {
            precision,
            larger,
            absolute,
            sign,
        } => parts::chosen(precision, (larger, absolute, sign), args),
        Operation::FloatExponent(precision) => parts::exponent(precision, args[0]),
        Operation::FloatSignificand {
            precision,
            interval,
            positive,
            refused,
        } => parts::significand(precision, interval, (positive, refused), args[0]),
        Operation::FloatFixup(precision) => parts::fixed(precision, args),
        Operation::ReciprocalStep {
            precision,
            square_root,
        } => rounded::reciprocal_step(precision, square_root, args)
            .unwrap_or_else(|| apply(Operation::FloatAdd(precision), args)),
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
        Operation::Results
        | Operation::LongDouble
        | Operation::VaList
        | Operation::VaListAddress => args.first().copied().unwrap_or(0),
        Operation::String(_) => unreachable!("only the printer calls a string function"),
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
        Operation::Lookup { tables } => (0..8).fold(0, |out, lane| {
            let index = (args[0] >> (8 * lane)) & 0xff;
            let (value, position) = if index < 8 * u64::from(tables) {
                (args[2 + (index / 8) as usize], 8 * (index % 8))
            } else {
                (args[1], 8 * lane)
            };
            out | ((value >> position) & 0xff) << (8 * lane)
        }),
        Operation::Gf2Affine(constant) => (0..8).fold(0, |out, byte| {
            let x = (args[0] >> (8 * byte)) & 0xff;
            let transformed = (0..8).fold(0, |value, bit| {
                let row = (args[1] >> (8 * (7 - bit))) & 0xff;
                value | (u64::from((row & x).count_ones() & 1) << bit)
            });
            out | ((transformed ^ u64::from(constant)) << (8 * byte))
        }),
        Operation::FromDecimal => (0..64)
            .step_by(4)
            .rev()
            .fold(0, |value, place| 10 * value + (args[0] >> place & 0xf)),
        Operation::ToDecimal => {
            let digits = (0..16).map(|place| (args[0] / 10u64.pow(place) % 10) << (4 * place));
            digits.sum()
        }
        Operation::GatherBits | Operation::ScatterBits => (0..64)
            .filter(|at| (args[1] >> at) & 1 == 1)
            .enumerate()
            .fold(0, |out, (low, at)| {
                let (from, to) = if op == Operation::GatherBits {
                    (at, low)
                } else {
                    (low, at)
                };
                out | ((args[0] >> from) & 1) << to
            }),
        Operation::Compress {
            bits,
            parts,
            position,
        }
        | Operation::Expand {
            bits,
            parts,
            position,
        } => {
            let bits = u32::from(bits);
            let per_part = 64 / bits;
            (0..u32::from(parts) * per_part)
                .filter(|lane| (args[0] >> lane) & 1 == 1)
                .zip(0..)
                .map(|(lane, count)| match op {
                    Operation::Compress { .. } => (lane, count),
                    _ => (count, lane),
                })
                .filter(|(_, to)| to / per_part == u32::from(position))
                .fold(args[1 + usize::from(parts)], |out, (from, to)| {
                    let value = args[1 + (from / per_part) as usize] >> (from % per_part * bits);
                    let place = to % per_part * bits;
                    out & !(mask(bits) << place) | (value & mask(bits)) << place
                })
        }
        Operation::LaneMask(bits) => {
            let bits = u32::from(bits);
            (0..64 / bits)
                .filter(|lane| (args[0] >> lane) & 1 == 1)
                .fold(0, |out, lane| out | mask(bits) << (lane * bits))
        }
        Operation::HalfToFloat { to, quiet } => {
            let wide = extended::convert(args[0], Format::HALF, to, Rounding::NearestEven);
            let signaling = args[0] & 0x7e00 == 0x7c00 && args[0] & 0x1ff != 0;
            if signaling && !quiet {
                wide & !parts::quiet_bit(to)
            } else {
                wide
            }
        }
        Operation::FloatToHalf(precision) => {
            extended::convert(args[0], precision, Format::HALF, Rounding::NearestEven)
        }
        Operation::ExtendSignificand { from, quiet } => extended::widen(args[0], from, quiet).0,
        Operation::ExtendTop(precision) => extended::widen(args[0], precision, true).1,
        Operation::RoundExtended(precision) => {
            extended::narrow(args[0], args[1], precision, Rounding::NearestEven)
        }
        Operation::FloatQuiet(precision) => extended::quiet(args[0], precision),
        Operation::Extended(op) => {
            let pair = |at: usize| (args[at], args[at + 1]);
            match op {
                ExtendedOp::Significand(op) => extended::arithmetic::arithmetic(op, args).0,
                ExtendedOp::Top(op) => extended::arithmetic::arithmetic(op, args).1,
                ExtendedOp::IntegerSignificand => extended::arithmetic::from_integer(args[0]).0,
                ExtendedOp::IntegerTop => extended::arithmetic::from_integer(args[0]).1,
                ExtendedOp::ToInteger { bits, rounding } => {
                    extended::arithmetic::to_integer(args[0], args[1], bits, rounding)
                }
                ExtendedOp::Equal => {
                    u64::from(extended::arithmetic::compare(pair(0), pair(2), true))
                }
                ExtendedOp::Less => {
                    u64::from(extended::arithmetic::compare(pair(0), pair(2), false))
                }
                ExtendedOp::LessEqual => u64::from(
                    extended::arithmetic::compare(pair(0), pair(2), false)
                        || extended::arithmetic::compare(pair(0), pair(2), true),
                ),
                ExtendedOp::Unordered => {
                    u64::from(extended::arithmetic::unordered(pair(0), pair(2)))
                }
                ExtendedOp::RemainderStatus { nearest } => {
                    extended::arithmetic::remainder_status(pair(0), pair(2), nearest)
                }
                ExtendedOp::Class => extended::arithmetic::class(pair(0)),
                ExtendedOp::Relation => {
                    let [greater, less, equal, unordered] = super::RELATIONS;
                    if extended::arithmetic::unordered(pair(0), pair(2)) {
                        unordered
                    } else if extended::arithmetic::compare(pair(0), pair(2), true) {
                        equal
                    } else if extended::arithmetic::compare(pair(0), pair(2), false) {
                        less
                    } else {
                        greater
                    }
                }
            }
        }
        Operation::ReciprocalEstimate {
            square_root,
            of: Estimated::Fraction,
        } => u64::from(integer_estimate(args[0] as u32, square_root)),
        Operation::ReciprocalEstimate {
            square_root,
            of: Estimated::Single { flushed },
        } => {
            let value = args[0] & mask(32);
            parts::reciprocal_estimate(Precision::Single, (square_root, flushed), value)
        }
        Operation::ReciprocalEstimate {
            square_root,
            of: Estimated::Double,
        } => parts::reciprocal_estimate(Precision::Double, (square_root, false), args[0]),
        Operation::QuadAdd { high } => {
            let whole = |low: u64, high: u64| u128::from(high) << 64 | u128::from(low);
            let sum = quad::add(whole(args[0], args[1]), whole(args[2], args[3]));
            (sum >> if high { 64 } else { 0 }) as u64
        }
        Operation::CompareStrings(compared) => compared.apply(args),
        Operation::Sha1 { function, high } => {
            let state = sha1_rounds(function, &words(args));
            joined(state[usize::from(high)])
        }
        Operation::Sha256 { part, .. } => {
            let state = sha256_rounds(&words(args));
            joined(state[usize::from(part)])
        }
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

/// The two words of 32 bits in each of `halves`.
fn words(halves: &[u64]) -> Vec<[u32; 2]> {
    let split = |half: &u64| [*half as u32, (half >> 32) as u32];
    halves.iter().map(split).collect()
}

fn joined([low, high]: [u32; 2]) -> u64 {
    u64::from(high) << 32 | u64::from(low)
}

fn sha1_rounds(function: crate::ir::Sha1Function, args: &[[u32; 2]]) -> [[u32; 2]; 2] {
    use crate::ir::Sha1Function;
    let (&[[mut a, mut b], [mut c, mut d], [mut e, _]], sums) = args
        .split_first_chunk()
        .expect("the state precedes the words");
    for sum in sums.as_flattened() {
        let mixed = match function {
            Sha1Function::Choose => b & c | !b & d,
            Sha1Function::Parity => b ^ c ^ d,
            Sha1Function::Majority => b & c | b & d | c & d,
        };
        let next = [a.rotate_left(5), mixed, e, *sum]
            .into_iter()
            .fold(0, u32::wrapping_add);
        (a, b, c, d, e) = (next, a, b.rotate_left(30), c, d);
    }
    [[a, b], [c, d]]
}

fn sha256_rounds(args: &[[u32; 2]]) -> [[u32; 2]; 4] {
    let (
        &[
            [mut a, mut b],
            [mut c, mut d],
            [mut e, mut f],
            [mut g, mut h],
        ],
        sums,
    ) = args
        .split_first_chunk()
        .expect("the state precedes the words");
    for sum in sums.as_flattened() {
        let turned = |x: u32, counts: [u32; 3]| {
            counts
                .into_iter()
                .fold(0, |out, count| out ^ x.rotate_right(count))
        };
        let first = [h, turned(e, [6, 11, 25]), e & f ^ !e & g, *sum]
            .into_iter()
            .fold(0, u32::wrapping_add);
        let second = turned(a, [2, 13, 22]).wrapping_add(a & b ^ a & c ^ b & c);
        (h, g, f, e) = (g, f, e, d.wrapping_add(first));
        (d, c, b, a) = (c, b, a, first.wrapping_add(second));
    }
    [[a, b], [c, d], [e, f], [g, h]]
}

/// One AES round before its key: the state's bytes in column order, the
/// rows shifted, the bytes substituted and, but in the last round, each
/// column mixed.
fn aes_round(round: crate::ir::AesRound, state: u128) -> u128 {
    use crate::ir::AesRound;
    let bytes = state.to_le_bytes();
    let decrypt = matches!(
        round,
        AesRound::Decrypt | AesRound::DecryptLast | AesRound::InverseMixColumns
    );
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
    if matches!(round, AesRound::MixColumns | AesRound::InverseMixColumns) {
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
mod tests;
