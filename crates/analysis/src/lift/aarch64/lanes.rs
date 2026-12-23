use super::{
    BinOp, Expr, LaneOp, LaneParity, Lifter, Operand, Operation, RegRef, VectorHalf, a64,
    lane_shift, lanewise, narrowed, replicated,
};
use vlk_ir::ir::semantics::mask;

/// A vector register used whole or as a scalar: its low slot and its width
/// in bits.
pub(super) fn simd(operand: Operand) -> Option<(u16, u16)> {
    let Operand::SIMDRegister(size, number) = operand else {
        return None;
    };
    let bits = match size {
        a64::SIMDSizeCode::B => 8,
        a64::SIMDSizeCode::H => 16,
        a64::SIMDSizeCode::S => 32,
        a64::SIMDSizeCode::D => 64,
        a64::SIMDSizeCode::Q => 128,
    };
    Some((vlk_arch::arch::aarch64::V0 + 2 * number, bits))
}

/// The width of a lane; a whole register is none.
pub(super) fn element_bits(size: a64::SIMDSizeCode) -> Option<u8> {
    match size {
        a64::SIMDSizeCode::B => Some(8),
        a64::SIMDSizeCode::H => Some(16),
        a64::SIMDSizeCode::S => Some(32),
        a64::SIMDSizeCode::D => Some(64),
        a64::SIMDSizeCode::Q => None,
    }
}

/// A lane of a vector register: its slot, the bit it starts at there, and
/// its width.
pub(super) fn lane(operand: Operand) -> Option<(u16, u64, u64)> {
    let Operand::SIMDRegisterElementsLane(_, number, size, index) = operand else {
        return None;
    };
    let bits = u64::from(element_bits(size)?);
    let start = u64::from(index) * bits;
    let slot = vlk_arch::arch::aarch64::V0 + 2 * number + (start / 64) as u16;
    Some((slot, start % 64, bits))
}

pub(super) fn lane_value((slot, shift, bits): (u16, u64, u64)) -> Expr {
    let value = Expr::bin(BinOp::Shr, Expr::reg(slot, 64), Expr::constant(shift));
    if bits == 64 {
        value
    } else {
        Expr::bin(BinOp::And, value, Expr::constant(mask(bits as u32)))
    }
}

/// A vector register with an arrangement.
#[derive(Clone, Copy)]
pub(super) struct Vector {
    /// The slot of the low half.
    pub(super) slot: u16,
    /// Whether it fills all 128 bits.
    pub(super) full: bool,
    /// The width of a lane.
    pub(super) bits: u8,
}

impl Vector {
    pub(super) fn halves(self) -> (Expr, Expr) {
        let high = if self.full {
            Expr::reg(self.slot + 1, 64)
        } else {
            Expr::constant(0)
        };
        (Expr::reg(self.slot, 64), high)
    }
}

/// A 64-bit scalar is one 64-bit lane.
pub(super) fn vector(operand: Operand) -> Option<Vector> {
    let (size, number, element) = match operand {
        Operand::SIMDRegisterElements(size, number, element) => (size, number, element),
        Operand::SIMDRegister(a64::SIMDSizeCode::D, number) => {
            (a64::SIMDSizeCode::D, number, a64::SIMDSizeCode::D)
        }
        _ => return None,
    };
    Some(Vector {
        slot: vlk_arch::arch::aarch64::V0 + 2 * number,
        full: size == a64::SIMDSizeCode::Q,
        bits: element_bits(element)?,
    })
}

/// The lane a vector immediate gives: shifted left, filling with zeros or,
/// for `msl`, ones, and complemented for `mvni`.
pub(super) fn immediate_lane(operand: Operand, complement: bool, bits: u8) -> Option<u64> {
    let lane = match operand {
        Operand::ImmShift(value, shift) => u64::from(value) << shift,
        Operand::ImmShiftMSL(value, shift) => (u64::from(value) << shift) | ((1 << shift) - 1),
        _ => return None,
    };
    let lane = if complement { !lane } else { lane };
    Some(lane & mask(bits.into()))
}

/// A vector source's halves: a register, zero for a compare with zero, or
/// one lane of a register, as `mul v0.2s, v1.2s, v2.s[1]` takes, copied
/// into every lane.
pub(super) fn source_halves(operand: Operand) -> Option<(Expr, Expr)> {
    match operand {
        Operand::Immediate(0) | Operand::Imm64(0) | Operand::ImmediateDouble(0.0) => {
            Some((Expr::constant(0), Expr::constant(0)))
        }
        Operand::SIMDRegisterElementsLane(..) => {
            let source = lane(operand)?;
            let copied = Expr::bin(
                BinOp::Mul,
                lane_value(source),
                Expr::constant(replicated(1, source.2 as u8)),
            );
            Some((copied.clone(), copied))
        }
        operand => Some(vector(operand)?.halves()),
    }
}

pub(super) fn by_halves(
    (a0, a1): (Expr, Expr),
    (b0, b1): (Expr, Expr),
    f: impl Fn(Expr, Expr) -> Expr,
) -> (Expr, Expr) {
    (f(a0, b0), f(a1, b1))
}

/// The lanes of `bits` in one half of a vector, the high one for the
/// second-half forms, each extended to twice `bits`, as two halves.
pub(super) fn widened(
    (low, high): (Expr, Expr),
    upper: VectorHalf,
    bits: u8,
    signed: bool,
) -> (Expr, Expr) {
    let upper = matches!(upper, VectorHalf::Upper);
    let half = if upper { high } else { low };
    let widen = |high| Expr::apply(Operation::Widen { bits, signed, high }, vec![half.clone()]);
    (widen(false), widen(true))
}

pub(super) fn doubling_mul_high(a: Expr, b: Expr, bits: u8, rounded: bool) -> Expr {
    let wide = bits * 2;
    let a = widened(
        (a, Expr::constant(0)),
        VectorHalf::Lower,
        bits,
        /* signed */ true,
    );
    let b = widened(
        (b, Expr::constant(0)),
        VectorHalf::Lower,
        bits,
        /* signed */ true,
    );
    let limit = Expr::constant(replicated((1u64 << (bits - 1)) - 1, wide));
    let product = |a, b| {
        let mut multiplied = lanewise(LaneOp::Mul, wide, a, b);
        if rounded {
            let half = Expr::constant(replicated(1 << (bits - 2), wide));
            multiplied = lanewise(LaneOp::Add, wide, multiplied, half);
        }
        // Shifting the undoubled product avoids a 64-bit overflow at MIN * MIN.
        let high = lane_shift(
            LaneOp::ShiftRightSigned,
            wide,
            multiplied,
            u64::from(bits - 1),
        );
        lanewise(LaneOp::MinSigned, wide, high, limit.clone())
    };
    narrowed((product(a.0, b.0), product(a.1, b.1)), wide)
}

/// The even (or odd) lanes of `bits` of two vectors taken as one, the
/// first's first.
pub(super) fn unzip(
    a: (Expr, Expr),
    b: (Expr, Expr),
    bits: u8,
    full: bool,
    odd: LaneParity,
) -> (Expr, Expr) {
    let odd = matches!(odd, LaneParity::Odd);
    if bits == 64 {
        return if odd { (a.1, b.1) } else { (a.0, b.0) };
    }
    let wide = 2 * bits;
    let pick = |half: Expr| {
        if odd {
            lane_shift(LaneOp::ShiftRight, wide, half, u64::from(bits))
        } else {
            half
        }
    };
    let narrow = |x: Expr, y: Expr| narrowed((pick(x), pick(y)), wide);
    if full {
        (narrow(a.0, a.1), narrow(b.0, b.1))
    } else {
        (narrow(a.0, b.0), Expr::constant(0))
    }
}

/// A narrowed half written to the low half of a vector, clearing the high
/// one, or for the second-half forms to the high half, keeping the low one.
pub(super) fn write_narrow(
    lifter: &mut Lifter,
    Vector { slot, .. }: Vector,
    upper: bool,
    value: Expr,
) {
    if upper {
        lifter.assign(
            RegRef {
                index: slot + 1,
                width: 64,
            },
            value,
        );
    } else {
        lifter.write_simd(slot, 128, (value, Expr::constant(0)));
    }
}
