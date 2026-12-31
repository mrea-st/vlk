//! Values of vector registers held as 64-bit halves and computed lane by lane.

use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Cond, Expr, LaneOp, Operation, Rounding};
use vlk_types::types::Precision;

use super::registers::low;

/// The lanes of an instruction on floats of `bits` as the floats it is computed with: for
/// halves the doubles that hold them, a signaling NaN as one.
pub(super) fn computed_as(bits: u32, lanes: Vec<Expr>) -> Vec<Expr> {
    if bits != 16 {
        return lanes;
    }
    let op = Operation::HalfToFloat {
        to: Precision::Double,
        quiet: false,
    };
    lanes
        .into_iter()
        .map(|value| Expr::apply(op, vec![value]))
        .collect()
}

/// A result computed so, as a float of `bits`. A double has more than twice the bits of a
/// half, so rounding both alike gives what rounding once does.
pub(super) fn computed_from(bits: u32, value: Expr, rounding: Rounding) -> Expr {
    if bits != 16 {
        return value;
    }
    let op = Operation::FloatToHalf(Precision::Double).rounded(rounding);
    Expr::apply(op, vec![value])
}

/// A single that is subnormal as zero of its sign.
pub(super) fn flushed(value: Expr) -> Expr {
    let and = |bits| Expr::bin(BinOp::And, value.clone(), Expr::number(bits));
    Expr::select(
        Cond::Eq,
        32,
        and(0x7f80_0000),
        Expr::number(0),
        and(0x8000_0000),
        value.clone(),
    )
}

pub(super) fn replicated(lane: u64, bits: u8) -> u64 {
    (0..64 / u32::from(bits)).fold(0, |out, index| out | lane << (index * u32::from(bits)))
}

pub(super) fn replicate(value: Expr, bits: u8) -> Expr {
    if bits == 64 {
        return value;
    }
    let lane = mask(u32::from(bits));
    let ones = replicated(1, bits);
    Expr::bin(
        BinOp::Mul,
        Expr::bin(BinOp::And, value, Expr::number(lane)),
        Expr::number(ones),
    )
}

/// 64 bits of `parts` (halves, lowest first) starting at bit `start`, with zeros past
/// the last.
pub(super) fn window(parts: &[Expr], start: u64) -> Expr {
    let (index, offset) = ((start / 64) as usize, start % 64);
    parts.get(index).map_or(Expr::number(0), |first| {
        super::windows::window(first, parts.get(index + 1), offset)
    })
}

pub(super) fn lanewise(op: LaneOp, bits: u8, a: Expr, b: Expr) -> Expr {
    Expr::apply(Operation::Lanes(op, bits), vec![a, b])
}

/// Each lane of `bits` of `value` shifted by `count`; a plain shift where
/// the lane is the whole half and the count below 64.
pub(super) fn lane_shift(op: LaneOp, bits: u8, value: Expr, count: u64) -> Expr {
    match op {
        LaneOp::ShiftLeft if bits == 64 && count < 64 => {
            Expr::bin(BinOp::Shl, value, Expr::number(count))
        }
        LaneOp::ShiftRight if bits == 64 && count < 64 => {
            Expr::bin(BinOp::Shr, value, Expr::number(count))
        }
        _ => lanewise(op, bits, value, Expr::number(count)),
    }
}

/// Each lane of `bits` of `value` rotated left by `count`.
pub(super) fn rotated(bits: u8, value: Expr, count: u64) -> Expr {
    if bits == 64 {
        return super::rotate(value, Expr::number(count), bits, false);
    }
    if count.is_multiple_of(u64::from(bits)) {
        return value;
    }
    let counts = replicated(count % u64::from(bits), bits);
    lanewise(LaneOp::RotateLeft, bits, value, Expr::number(counts))
}

pub(super) fn narrowed((low, high): (Expr, Expr), from: u8) -> Expr {
    Expr::apply(Operation::Narrow(from), vec![low, high])
}

/// Each lane shifted right by `count`, with its sign coming in where it is signed, and
/// with the last bit shifted out added where it is rounded.
pub(super) fn shifted_right(
    bits: u8,
    value: Expr,
    count: u64,
    (signed, rounded): (bool, bool),
) -> Expr {
    let op = if signed {
        LaneOp::ShiftRightSigned
    } else {
        LaneOp::ShiftRight
    };
    let shifted = lane_shift(op, bits, value.clone(), count);
    if !rounded {
        return shifted;
    }
    let last = Expr::bin(
        BinOp::And,
        lane_shift(LaneOp::ShiftRight, bits, value, count - 1),
        Expr::number(replicated(1, bits)),
    );
    lanewise(LaneOp::Add, bits, shifted, last)
}

/// Each lane shifted left or, with `LaneOp::ShiftRight`, right, the bits the shift
/// leaves empty taken from `old`.
pub(super) fn inserted(op: LaneOp, bits: u8, value: Expr, count: u64, old: Expr) -> Expr {
    let lane = mask(bits.into());
    let filled = if op == LaneOp::ShiftLeft {
        lane << count & lane
    } else {
        lane.checked_shr(count as u32).unwrap_or(0)
    };
    Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::And, old, Expr::number(!replicated(filled, bits))),
        lane_shift(op, bits, value, count),
    )
}

/// The bits of `set` where `mask` has ones and of `clear` where it has zeros.
pub(super) fn selected(mask: Expr, set: Expr, clear: Expr) -> Expr {
    Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::And, set, mask.clone()),
        Expr::bin(BinOp::And, clear, complement(mask)),
    )
}

/// Each lane below zero; with `LaneOp::SubSaturatingSigned`, the largest number for the
/// smallest one.
pub(super) fn negated(op: LaneOp, bits: u8, value: Expr) -> Expr {
    lanewise(op, bits, Expr::number(0), value)
}

pub(super) fn absolute(op: LaneOp, bits: u8, value: Expr) -> Expr {
    let negated = negated(op, bits, value.clone());
    lanewise(LaneOp::MaxSigned, bits, value, negated)
}

/// How many bits below each lane's sign match it: the leading zeros, less one, of the
/// lane with each bit compared to the one above it.
pub(super) fn leading_signs(bits: u8, value: Expr) -> Expr {
    let above = lane_shift(LaneOp::ShiftRightSigned, bits, value.clone(), 1);
    let neighbours = Expr::bin(BinOp::Xor, value, above);
    lanewise(
        LaneOp::Sub,
        bits,
        lanewise(LaneOp::CountLeadingZeros, bits, neighbours, Expr::number(0)),
        Expr::number(replicated(1, bits)),
    )
}

/// The sums of the neighbouring halves of each lane of `wide`, each half extended.
pub(super) fn neighbours_added(wide: u8, value: Expr, signed: bool) -> Expr {
    let bits = u64::from(wide / 2);
    let low = if signed {
        let up = lane_shift(LaneOp::ShiftLeft, wide, value.clone(), bits);
        shifted_right(wide, up, bits, (true, false))
    } else {
        let low = Expr::number(replicated(mask(bits as u32), wide));
        Expr::bin(BinOp::And, value.clone(), low)
    };
    let high = shifted_right(wide, value, bits, (signed, false));
    lanewise(LaneOp::Add, wide, low, high)
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Halving {
    Sum,
    RoundedSum,
    Difference,
}

/// Half the sum or difference of each pair of lanes. As `a + b` is `2 (a & b) + (a ^ b)`
/// and `2 (a | b) - (a ^ b)`, and `a - b` is `(a ^ b) - 2 (!a & b)`, no wider lane is
/// needed.
pub(super) fn halved(of: Halving, bits: u8, signed: bool, a: Expr, b: Expr) -> Expr {
    let differing = Expr::bin(BinOp::Xor, a.clone(), b.clone());
    let half = shifted_right(bits, differing, 1, (signed, false));
    match of {
        Halving::Sum => lanewise(LaneOp::Add, bits, Expr::bin(BinOp::And, a, b), half),
        Halving::RoundedSum => lanewise(LaneOp::Sub, bits, Expr::bin(BinOp::Or, a, b), half),
        Halving::Difference => {
            let borrowed = Expr::bin(BinOp::And, complement(a), b);
            lanewise(LaneOp::Sub, bits, half, borrowed)
        }
    }
}

/// The high half of twice the signed product of each pair of lanes, rounded where asked.
/// The smallest number squared overflows to itself.
pub(super) fn doubled_high(bits: u8, a: Expr, b: Expr, rounded: bool) -> Expr {
    let lane = u64::from(bits);
    let low = lanewise(LaneOp::Mul, bits, a.clone(), b.clone());
    let high = lanewise(LaneOp::MulHighSigned, bits, a, b);
    let doubled = Expr::bin(
        BinOp::Or,
        lane_shift(LaneOp::ShiftLeft, bits, high, 1),
        lane_shift(LaneOp::ShiftRight, bits, low.clone(), lane - 1),
    );
    if !rounded {
        return doubled;
    }
    let last = Expr::bin(
        BinOp::And,
        lane_shift(LaneOp::ShiftRight, bits, low, lane - 2),
        Expr::number(replicated(1, bits)),
    );
    lanewise(LaneOp::Add, bits, doubled, last)
}

/// The same, and all ones in the lanes where it overflows, which give the largest number.
pub(super) fn doubling_multiply_high(bits: u8, a: Expr, b: Expr, rounded: bool) -> (Expr, Expr) {
    let doubled = doubled_high(bits, a.clone(), b.clone(), rounded);
    let smallest = |value| {
        let smallest = Expr::number(replicated(1 << (bits - 1), bits));
        lanewise(LaneOp::Equal, bits, value, smallest)
    };
    let overflow = Expr::bin(BinOp::And, smallest(a), smallest(b));
    (Expr::bin(BinOp::Xor, doubled, overflow.clone()), overflow)
}

/// The lanes of `bits` of a half, each extended to twice the width.
pub(super) fn widened(half: Expr, bits: u8, signed: bool) -> (Expr, Expr) {
    let widen = |high| Operation::Widen { bits, signed, high };
    (
        Expr::apply(widen(false), vec![half.clone()]),
        Expr::apply(widen(true), vec![half]),
    )
}

/// The high half of each sum, or with `LaneOp::Sub` difference, of lanes of `wide`.
pub(super) fn high_half(op: LaneOp, wide: u8, a: Expr, b: Expr, rounded: bool) -> Expr {
    let bits = wide / 2;
    let mut value = lanewise(op, wide, a, b);
    if rounded {
        let half = Expr::number(replicated(1 << (bits - 1), wide));
        value = lanewise(LaneOp::Add, wide, value, half);
    }
    lane_shift(LaneOp::ShiftRight, wide, value, bits.into())
}

/// The lanes of `from` bits at half their width, held at the limits of the narrow type;
/// an unsigned lane has no signed limits.
pub(super) fn held_narrow(
    (low, high): (Expr, Expr),
    from: u8,
    (signed, unsigned): (bool, bool),
) -> Expr {
    if signed {
        return Expr::apply(Operation::Pack { from, unsigned }, vec![low, high]);
    }
    let limit = Expr::number(replicated(mask(u32::from(from / 2)), from));
    let held = |value| lanewise(LaneOp::MinUnsigned, from, value, limit.clone());
    narrowed((held(low), held(high)), from)
}

/// The even, or the odd, lanes of `bits` of a pair of halves.
pub(super) fn every_other((low, high): (Expr, Expr), bits: u8, odd: bool) -> Expr {
    let wide = 2 * bits;
    let pick = |half| {
        if odd {
            lane_shift(LaneOp::ShiftRight, wide, half, bits.into())
        } else {
            half
        }
    };
    narrowed((pick(low), pick(high)), wide)
}

/// The lanes of two halves taken in turn, the first's first.
pub(super) fn interleaved(a: Expr, b: Expr, bits: u8) -> (Expr, Expr) {
    let both = vec![a, b];
    (
        Expr::apply(Operation::InterleaveLow(bits), both.clone()),
        Expr::apply(Operation::InterleaveHigh(bits), both),
    )
}

/// The even lanes of two halves in one and the odd lanes in another, the first's in the
/// even places.
pub(super) fn transposed(a: Expr, b: Expr, bits: u8) -> (Expr, Expr) {
    let even = replicated(mask(bits.into()), 2 * bits);
    let count = || Expr::number(bits.into());
    let kept = |value, lanes| Expr::bin(BinOp::And, value, Expr::number(lanes));
    let up = Expr::bin(BinOp::Shl, kept(b.clone(), even), count());
    let down = Expr::bin(BinOp::Shr, a.clone(), count());
    (
        Expr::bin(BinOp::Or, kept(a, even), up),
        Expr::bin(BinOp::Or, kept(down, even), kept(b, !even)),
    )
}

pub(super) fn absolute_difference(bits: u8, signed: bool, a: Expr, b: Expr) -> Expr {
    let (max, min) = if signed {
        (LaneOp::MaxSigned, LaneOp::MinSigned)
    } else {
        (LaneOp::MaxUnsigned, LaneOp::MinUnsigned)
    };
    lanewise(
        LaneOp::Sub,
        bits,
        lanewise(max, bits, a.clone(), b.clone()),
        lanewise(min, bits, a, b),
    )
}

pub(super) fn complement(value: Expr) -> Expr {
    Expr::bin(BinOp::Xor, value, Expr::number(u64::MAX))
}

pub(super) fn reverse_lanes(half: Expr, bits: u8, part: u8) -> Expr {
    let (bits, per_part) = (u64::from(bits), u64::from(part / bits));
    (0..64 / bits)
        .map(|index| {
            let target = index - index % per_part + (per_part - 1 - index % per_part);
            let lane = Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Shr, half.clone(), Expr::number(bits * index)),
                Expr::number(mask(bits as u32)),
            );
            Expr::bin(BinOp::Shl, lane, Expr::number(bits * target))
        })
        .reduce(|all, lane| Expr::bin(BinOp::Or, all, lane))
        .unwrap_or(half)
}

/// The doubleword that memory holds for `value`, whose lanes of `bits` lie one after the
/// other from the lowest up: in a big-endian image, where the load or store of a doubleword
/// has its last lane lowest, they come in reverse order.
pub(super) fn lanes_in_memory(value: Expr, bits: u8, image: &vlk_loader::loader::Image) -> Expr {
    if bits < 64 && image.byte_order() == Some(object::Endianness::Big) {
        reverse_lanes(value, bits, 64)
    } else {
        value
    }
}

/// For each byte of `indices` the byte of `table` it numbers, or where it lies past the
/// table the byte at its place in `outside`.
pub(super) fn looked_up(
    indices: Expr,
    outside: Expr,
    table: impl IntoIterator<Item = Expr>,
) -> Expr {
    let mut args = vec![indices, outside];
    args.extend(table);
    let tables = (args.len() - 2) as u8;
    Expr::apply(Operation::Lookup { tables }, args)
}

/// Each lane shifted left by the signed low byte of the count's lane, or right where that
/// is negative, with the last bit shifted out added where it is rounded.
pub(super) fn variable_shift(
    bits: u8,
    value: Expr,
    count: Expr,
    (signed, round): (bool, bool),
) -> Expr {
    let shifted = shift_lanes(bits, value.clone(), count.clone(), signed);
    if round {
        rounded(bits, value, count, signed, shifted)
    } else {
        shifted
    }
}

/// The same held at the lane's limits, and all ones in the lanes that were.
pub(super) fn held_shift(
    bits: u8,
    value: Expr,
    count: Expr,
    (signed, round): (bool, bool),
) -> (Expr, Expr) {
    let shifted = shift_lanes(bits, value.clone(), count.clone(), signed);
    let overflow = shift_overflow(bits, value.clone(), count.clone(), signed, shifted);
    let limit = limit(bits, value.clone(), (signed, !signed));
    let result = variable_shift(bits, value, count, (signed, round));
    (selected(overflow.clone(), limit, result), overflow)
}

/// Each lane, signed or not, shifted left by `amount` and held at the limits of signed or
/// `unsigned` lanes, and what is not zero in the lanes that were, if any can be.
pub(super) fn held_left(
    bits: u8,
    amount: u8,
    value: Expr,
    (signed, unsigned): (bool, bool),
) -> (Expr, Option<Expr>) {
    let shifted = lane_shift(LaneOp::ShiftLeft, bits, value.clone(), amount.into());
    let Some(within) = left_within(bits, amount, value.clone(), (signed, unsigned)) else {
        return (shifted, None);
    };
    let limit = limit(bits, value, (signed, unsigned));
    let held = selected(within.clone(), shifted, limit);
    (held, Some(complement(within)))
}

/// What a lane that overflows to the left is held at: the limit on the side of its
/// value's sign, where the value is signed, of the signed or `unsigned` result.
fn limit(bits: u8, value: Expr, (signed, unsigned): (bool, bool)) -> Expr {
    match (signed, unsigned) {
        (true, false) => Expr::bin(
            BinOp::Xor,
            Expr::number(replicated(mask(u32::from(bits) - 1), bits)),
            signs(bits, value),
        ),
        (true, true) => complement(signs(bits, value)),
        (false, _) => Expr::number(u64::MAX),
    }
}

/// All ones in the lanes that a shift left by `amount` leaves within the
/// limits: a signed lane to signed ones whose top `amount + 1` bits are all
/// equal, an unsigned lane whose top `amount` bits are clear, and a signed
/// lane to unsigned ones whose sign bit is clear too. None where every lane
/// is.
fn left_within(bits: u8, amount: u8, value: Expr, limits: (bool, bool)) -> Option<Expr> {
    let (value, below) = match limits {
        (true, false) => (
            Expr::bin(BinOp::Xor, value.clone(), signs(bits, value)),
            bits - 1 - amount,
        ),
        (true, true) => (value, bits - amount.max(1)),
        (false, _) if amount == 0 => return None,
        (false, _) => (value, bits - amount),
    };
    Some(lanewise(
        LaneOp::Equal,
        bits,
        lane_shift(LaneOp::ShiftRight, bits, value, u64::from(below)),
        Expr::number(0),
    ))
}

/// All ones in the lanes that are negative.
fn signs(bits: u8, value: Expr) -> Expr {
    lane_shift(LaneOp::ShiftRightSigned, bits, value, u64::from(bits) - 1)
}

/// All ones in the lanes whose low byte is negative.
fn negative_counts(bits: u8, count: Expr) -> Expr {
    signs(
        bits,
        lane_shift(LaneOp::ShiftLeft, bits, count, u64::from(bits) - 8),
    )
}

/// Each lane shifted by the signed low byte of the count's lane.
fn shift_lanes(bits: u8, value: Expr, count: Expr, signed: bool) -> Expr {
    let op = if signed {
        LaneOp::ShiftVariableSigned
    } else {
        LaneOp::ShiftVariableUnsigned
    };
    lanewise(op, bits, value, count)
}

/// The shifted lanes plus the last bit a right shift drops.
fn rounded(bits: u8, value: Expr, count: Expr, signed: bool, shifted: Expr) -> Expr {
    let one = Expr::number(replicated(1, bits));
    let last = shift_lanes(
        bits,
        value,
        lanewise(LaneOp::Add, bits, count.clone(), one.clone()),
        signed,
    );
    lanewise(
        LaneOp::Add,
        bits,
        shifted,
        Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::And, last, one),
            negative_counts(bits, count),
        ),
    )
}

/// All ones in the lanes where the left shift `shifted` loses bits.
fn shift_overflow(bits: u8, value: Expr, count: Expr, signed: bool, shifted: Expr) -> Expr {
    let back = shift_lanes(
        bits,
        shifted,
        lanewise(LaneOp::Sub, bits, Expr::number(0), count.clone()),
        signed,
    );
    Expr::bin(
        BinOp::And,
        complement(lanewise(LaneOp::Equal, bits, back, value)),
        complement(negative_counts(bits, count)),
    )
}

/// Twice the wide product, and all ones in the lanes where it overflows: only the
/// square of the narrow lane's smallest number does.
pub(super) fn doubled(wide: u8, product: Expr) -> (Expr, Expr) {
    let doubled = lanewise(LaneOp::Add, wide, product.clone(), product);
    let smallest = Expr::number(replicated(1 << (u64::from(wide) - 1), wide));
    let overflow = lanewise(LaneOp::Equal, wide, doubled.clone(), smallest);
    (Expr::bin(BinOp::Xor, doubled, overflow.clone()), overflow)
}

/// Each lane of `accumulator` plus the high half of twice the rounded product, or minus it,
/// held at the lane's limits only at the end.
pub(super) fn accumulated_high(
    bits: u8,
    accumulator: Expr,
    a: Expr,
    b: Expr,
    subtract: bool,
) -> Expr {
    let (mut high, overflow) = doubling_multiply_high(bits, a.clone(), b.clone(), true);
    let op = if subtract {
        // A half of the accumulated difference rounds up, so of the product down.
        let low = lane_shift(
            LaneOp::ShiftLeft,
            bits,
            lanewise(LaneOp::Mul, bits, a, b),
            1,
        );
        let half = Expr::number(replicated(1 << (bits - 1), bits));
        high = lanewise(
            LaneOp::Add,
            bits,
            high,
            lanewise(LaneOp::Equal, bits, low, half),
        );
        LaneOp::SubSaturatingSigned
    } else {
        LaneOp::AddSaturatingSigned
    };
    // Where the product overflows it is one more than the largest number it is held at.
    let more = Expr::bin(BinOp::And, overflow, Expr::number(replicated(1, bits)));
    lanewise(op, bits, lanewise(op, bits, accumulator, high), more)
}

/// The sum of lanes that are signed and lanes that are not, held at the limits of the
/// first, `signed` or not. Flipping the sign makes one kind the other, moved by half the range.
pub(super) fn mixed_sum(bits: u8, first: Expr, second: Expr, signed: bool) -> Expr {
    let flipped = |value| {
        let sign = Expr::number(replicated(1 << (bits - 1), bits));
        Expr::bin(BinOp::Xor, value, sign)
    };
    let op = if signed {
        LaneOp::AddSaturatingUnsigned
    } else {
        LaneOp::AddSaturatingSigned
    };
    flipped(lanewise(op, bits, flipped(first), second))
}

pub(super) fn high_word(value: Expr) -> Expr {
    Expr::bin(BinOp::Shr, value, Expr::number(32))
}

pub(super) fn words(high: Expr, low: Expr) -> Expr {
    let high = Expr::bin(BinOp::Shl, high, Expr::number(32));
    Expr::bin(BinOp::Or, high, low)
}

/// `f` of the double in a half, or of the single in each of its words.
pub(super) fn floats(single: bool, args: &[Expr], f: impl Fn(Vec<Expr>) -> Expr) -> Expr {
    if !single {
        return f(args.to_vec());
    }
    let of = |word: fn(Expr) -> Expr| f(args.iter().cloned().map(word).collect());
    words(of(high_word), of(low))
}

/// The lower or `upper` half of each element of `wide` bits, extended to all of it, with its
/// sign where that is `signed`.
pub(super) fn extended_half(wide: u8, value: Expr, (upper, signed): (bool, bool)) -> Expr {
    let count = u64::from(wide / 2);
    let up = if upper {
        value
    } else {
        lane_shift(LaneOp::ShiftLeft, wide, value, count)
    };
    shifted_right(wide, up, count, (signed, false))
}

/// The operation on each lane, a plain one where a lane is the whole half.
pub(super) fn on_lanes(op: LaneOp, bits: u8, a: Expr, b: Expr) -> Expr {
    let plain = match op {
        LaneOp::Add => BinOp::Add,
        LaneOp::Sub => BinOp::Sub,
        LaneOp::Mul => BinOp::Mul,
        _ => return lanewise(op, bits, a, b),
    };
    if bits == 64 {
        Expr::bin(plain, a, b)
    } else {
        lanewise(op, bits, a, b)
    }
}

/// Each lane shifted by `count`, which is below the width of a lane.
pub(super) fn shifted_lanes(op: LaneOp, bits: u8, value: Expr, count: Expr) -> Expr {
    let plain = match op {
        LaneOp::ShiftLeft => BinOp::Shl,
        LaneOp::ShiftRight => BinOp::Shr,
        LaneOp::ShiftRightSigned => BinOp::Sar,
        _ => return lanewise(op, bits, value, count),
    };
    if bits == 64 {
        Expr::op(plain, 64, value, count)
    } else {
        lanewise(op, bits, value, count)
    }
}

/// All ones in each float's place where `test` holds of the two.
pub(super) fn compared_floats(p: Precision, test: Operation, a: Expr, b: Expr) -> Expr {
    let single = p == Precision::Single;
    floats(single, &[a, b], |args| {
        let mask = Expr::bin(BinOp::Sub, Expr::number(0), Expr::apply(test, args));
        if single { low(mask) } else { mask }
    })
}

/// The bytes of `tables`, the halves of a table with its lowest first, that `control` numbers.
pub(super) fn permuted(tables: &[Expr], control: Expr) -> Expr {
    let op = Operation::Permute {
        bits: 8,
        tables: tables.len() as u8,
    };
    let mut args = vec![control];
    args.extend(tables.iter().cloned());
    Expr::apply(op, args)
}
