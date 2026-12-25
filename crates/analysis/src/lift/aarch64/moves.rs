//! Moves between general registers, vector registers and their lanes.

use super::float::{pattern, precision};
use super::{
    BinOp, Expr, Instruction, Lifter, Operand, RegRef, a64, immediate_lane, lane, lane_value,
    replicate, replicated, simd, vector,
};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::semantics::mask;

fn half_immediate(value: f64) -> Option<u64> {
    let bits = value.to_bits();
    let exponent = ((bits >> 52) & 0x7ff).checked_sub(1008)?;
    if !(12..=19).contains(&exponent) || bits & ((1 << 48) - 1) != 0 {
        return None;
    }
    Some(((bits >> 48) & 0x8000) | (exponent << 10) | ((bits >> 42) & 0x3ff))
}

/// Writes a lane given as its slot, the bit it starts at there and its width; the rest
/// of the register stays.
fn write_lane(lifter: &mut Lifter, (slot, shift, bits): (RegisterIndex, u64, u64), value: Expr) {
    let ones = mask(bits as u32);
    let value = if bits == 64 {
        value
    } else {
        let kept = Expr::number(!(ones << shift));
        let lane = Expr::bin(BinOp::And, value, Expr::number(ones));
        Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::And, Expr::reg(slot, 64), kept),
            Expr::bin(BinOp::Shl, lane, Expr::number(shift)),
        )
    };
    let dest = RegRef {
        index: slot,
        width: 64,
    };
    lifter.assign(dest, value);
}

pub(super) fn lift_move(lifter: &mut Lifter, ins: &Instruction) -> Option<()> {
    use a64::Opcode as O;
    let zero = || Expr::number(0);
    let [to, from, ..] = ins.operands;
    match ins.opcode {
        O::FMOV | O::DUP | O::UMOV | O::SMOV | O::INS | O::MOVI | O::MVNI => {}
        _ => return None,
    }
    // One value in every lane.
    if let Some(dest) = vector(to)
        && matches!(to, Operand::SIMDRegisterElements(..))
    {
        let half = match from {
            Operand::ImmediateDouble(value) => {
                let pattern = if dest.bits == 16 {
                    half_immediate(value)?
                } else {
                    pattern(value, precision(dest.bits.into())?)
                };
                Expr::number(replicated(pattern, dest.bits))
            }
            Operand::ImmShift(..) | Operand::ImmShiftMSL(..) => {
                let lane = immediate_lane(from, ins.opcode == O::MVNI, dest.bits)?;
                Expr::number(replicated(lane, dest.bits))
            }
            // The pattern of a whole half.
            Operand::Imm64(value) if value == 0 || dest.bits == 64 => Expr::number(value),
            _ if ins.opcode == O::DUP => {
                let value = match lane(from) {
                    Some(source) => lane_value(source),
                    None => lifter.operand(from, dest.bits.max(32))?,
                };
                replicate(value, dest.bits)
            }
            _ => return None,
        };
        lifter.write_vector(dest, half.clone(), half);
        return Some(());
    }
    if let Some(dest) = lane(to) {
        let value = match lane(from) {
            Some(source) => lane_value(source),
            None => lifter.operand(from, dest.2 as u8)?,
        };
        write_lane(lifter, dest, value);
        return Some(());
    }
    if let Some((slot, bits)) = simd(to) {
        let value = match from {
            Operand::SIMDRegister(..) => lifter.read_simd(simd(from)?.0, bits),
            Operand::ImmediateDouble(value) if bits == 16 => Expr::number(half_immediate(value)?),
            Operand::ImmediateDouble(value) => Expr::number(pattern(value, precision(bits)?)),
            Operand::Imm64(value) => Expr::number(value),
            Operand::SIMDRegisterElementsLane(..) => {
                lane_value(lane(from).filter(|source| source.2 == u64::from(bits))?)
            }
            _ => lifter.operand(from, u8::try_from(bits).ok()?)?,
        };
        lifter.write_simd(slot, bits, (value, zero()));
        return Some(());
    }
    let value = match (lane(from), simd(from)) {
        (Some(source), _) if ins.opcode == O::SMOV => Expr::SignExtend {
            value: Box::new(lane_value(source)),
            width: (source.2 / 8) as u8,
        },
        (Some(source), _) => lane_value(source),
        (None, Some((slot, bits))) => lifter.read_simd(slot, bits),
        (None, None) => return None,
    };
    lifter.put(to, value)
}
