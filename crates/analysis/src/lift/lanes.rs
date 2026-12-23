//! Values of vector registers held as 64-bit halves and computed lane by lane.

use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Cond, Expr, LaneOp, Operation, Rounding};
use vlk_types::types::Precision;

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
