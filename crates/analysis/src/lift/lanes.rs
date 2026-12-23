//! Values of vector registers held as 64-bit halves and computed lane by lane.

use vlk_ir::ir::{BinOp, Expr, LaneOp, Operation};

/// The low `bits` bits set.
pub(super) fn ones(bits: u64) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else {
        (1 << bits) - 1
    }
}

pub(super) fn replicated(lane: u64, bits: u8) -> u64 {
    (0..64 / u32::from(bits)).fold(0, |out, index| out | lane << (index * u32::from(bits)))
}

pub(super) fn replicate(value: Expr, bits: u8) -> Expr {
    if bits == 64 {
        return value;
    }
    let lane = (1u64 << bits) - 1;
    let ones = replicated(1, bits);
    Expr::bin(
        BinOp::Mul,
        Expr::bin(BinOp::And, value, Expr::constant(lane)),
        Expr::constant(ones),
    )
}

/// 64 bits of `parts` (halves, lowest first) starting at bit `start`, with zeros past
/// the last.
pub(super) fn window(parts: &[Expr], start: u64) -> Expr {
    let (index, offset) = ((start / 64) as usize, start % 64);
    parts.get(index).map_or(Expr::constant(0), |first| {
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
            Expr::bin(BinOp::Shl, value, Expr::constant(count))
        }
        LaneOp::ShiftRight if bits == 64 && count < 64 => {
            Expr::bin(BinOp::Shr, value, Expr::constant(count))
        }
        _ => lanewise(op, bits, value, Expr::constant(count)),
    }
}

pub(super) fn narrowed((low, high): (Expr, Expr), from: u8) -> Expr {
    Expr::apply(Operation::Narrow(from), vec![low, high])
}

/// Each lane rounded to nearest after a right shift by `count`: the shifted
/// lane plus the last bit shifted out.
pub(super) fn rounding_shift(bits: u8, value: Expr, count: u64, signed: bool) -> Expr {
    let op = if signed {
        LaneOp::ShiftRightSigned
    } else {
        LaneOp::ShiftRight
    };
    let shifted = lane_shift(op, bits, value.clone(), count);
    let last = Expr::bin(
        BinOp::And,
        lane_shift(LaneOp::ShiftRight, bits, value, count - 1),
        Expr::constant(replicated(1, bits)),
    );
    lanewise(LaneOp::Add, bits, shifted, last)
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
    Expr::bin(BinOp::Xor, value, Expr::constant(u64::MAX))
}

pub(super) fn reverse_lanes(half: Expr, bits: u8, part: u8) -> Expr {
    let (bits, per_part) = (u64::from(bits), u64::from(part / bits));
    (0..64 / bits)
        .map(|index| {
            let target = index - index % per_part + (per_part - 1 - index % per_part);
            let lane = Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Shr, half.clone(), Expr::constant(bits * index)),
                Expr::constant(ones(bits)),
            );
            Expr::bin(BinOp::Shl, lane, Expr::constant(bits * target))
        })
        .reduce(|all, lane| Expr::bin(BinOp::Or, all, lane))
        .unwrap_or(half)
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
