//! Integer and bitwise operations whose every slot comes from the same slots of the
//! sources.

use super::super::{BinOp, Expr, LaneOp, Lifter, Mnemonic, OpKind, Operation};
use super::form::{Form, low_bits};
use crate::lift::lanes::{complement, doubled_high, lane_shift, lanewise, replicated, rotated};

#[derive(Clone, Copy)]
enum Slot {
    /// An operation on the lanes of the two sources.
    Lanes(LaneOp),
    /// An operation on the whole slot.
    Whole(BinOp),
    AndNot,
    /// The low 32 bits of the slots, extended and multiplied.
    LongMultiply {
        signed: bool,
    },
    /// Neighbouring products summed, or absolute differences.
    Sums(Operation),
    /// The products of unsigned and signed bytes, neighbouring ones added and held at
    /// the limits of 16 bits.
    MixedProducts,
    /// The high half of a doubled product of 16-bit lanes, rounded.
    RoundedHigh,
    /// Each lane shifted by the count in the same lane of the second source, which may be
    /// past its width.
    Variable {
        op: LaneOp,
        left: bool,
    },
    /// Each lane rotated right by the count in the same lane of the second source.
    RotateRight,
    /// The magnitude of the second source's lanes.
    Magnitude,
    PopCount,
}

/// The operation, and the width of the lanes an opmask selects.
fn operation(mnemonic: Mnemonic) -> Option<(Slot, u32)> {
    use Mnemonic::*;
    use Slot::{AndNot, Lanes, LongMultiply, Magnitude, MixedProducts, PopCount, Whole};
    Some(match mnemonic {
        Pand | Vpand | Vpandd | Andps | Vandps => (Whole(BinOp::And), 32),
        Vpandq | Andpd | Vandpd => (Whole(BinOp::And), 64),
        Por | Vpor | Vpord | Orps | Vorps => (Whole(BinOp::Or), 32),
        Vporq | Orpd | Vorpd => (Whole(BinOp::Or), 64),
        Pxor | Vpxor | Vpxord | Xorps | Vxorps => (Whole(BinOp::Xor), 32),
        Vpxorq | Xorpd | Vxorpd => (Whole(BinOp::Xor), 64),
        Pandn | Vpandn | Vpandnd | Andnps | Vandnps => (AndNot, 32),
        Vpandnq | Andnpd | Vandnpd => (AndNot, 64),
        Paddb | Vpaddb => (Lanes(LaneOp::Add), 8),
        Paddw | Vpaddw => (Lanes(LaneOp::Add), 16),
        Paddd | Vpaddd => (Lanes(LaneOp::Add), 32),
        Paddq | Vpaddq => (Whole(BinOp::Add), 64),
        Psubb | Vpsubb => (Lanes(LaneOp::Sub), 8),
        Psubw | Vpsubw => (Lanes(LaneOp::Sub), 16),
        Psubd | Vpsubd => (Lanes(LaneOp::Sub), 32),
        Psubq | Vpsubq => (Whole(BinOp::Sub), 64),
        Pmullw | Vpmullw => (Lanes(LaneOp::Mul), 16),
        Pmulld | Vpmulld => (Lanes(LaneOp::Mul), 32),
        Vpmullq => (Lanes(LaneOp::Mul), 64),
        Pmuludq | Vpmuludq => (LongMultiply { signed: false }, 64),
        Pmuldq | Vpmuldq => (LongMultiply { signed: true }, 64),
        Pcmpeqb | Vpcmpeqb => (Lanes(LaneOp::Equal), 8),
        Pcmpeqw | Vpcmpeqw => (Lanes(LaneOp::Equal), 16),
        Pcmpeqd | Vpcmpeqd => (Lanes(LaneOp::Equal), 32),
        Pcmpeqq | Vpcmpeqq => (Lanes(LaneOp::Equal), 64),
        Pcmpgtb | Vpcmpgtb => (Lanes(LaneOp::GreaterSigned), 8),
        Pcmpgtw | Vpcmpgtw => (Lanes(LaneOp::GreaterSigned), 16),
        Pcmpgtd | Vpcmpgtd => (Lanes(LaneOp::GreaterSigned), 32),
        Pcmpgtq | Vpcmpgtq => (Lanes(LaneOp::GreaterSigned), 64),
        Pminub | Vpminub => (Lanes(LaneOp::MinUnsigned), 8),
        Pminuw | Vpminuw => (Lanes(LaneOp::MinUnsigned), 16),
        Pminud | Vpminud => (Lanes(LaneOp::MinUnsigned), 32),
        Vpminuq => (Lanes(LaneOp::MinUnsigned), 64),
        Pmaxub | Vpmaxub => (Lanes(LaneOp::MaxUnsigned), 8),
        Pmaxuw | Vpmaxuw => (Lanes(LaneOp::MaxUnsigned), 16),
        Pmaxud | Vpmaxud => (Lanes(LaneOp::MaxUnsigned), 32),
        Vpmaxuq => (Lanes(LaneOp::MaxUnsigned), 64),
        Pminsb | Vpminsb => (Lanes(LaneOp::MinSigned), 8),
        Pminsw | Vpminsw => (Lanes(LaneOp::MinSigned), 16),
        Pminsd | Vpminsd => (Lanes(LaneOp::MinSigned), 32),
        Vpminsq => (Lanes(LaneOp::MinSigned), 64),
        Pmaxsb | Vpmaxsb => (Lanes(LaneOp::MaxSigned), 8),
        Pmaxsw | Vpmaxsw => (Lanes(LaneOp::MaxSigned), 16),
        Pmaxsd | Vpmaxsd => (Lanes(LaneOp::MaxSigned), 32),
        Vpmaxsq => (Lanes(LaneOp::MaxSigned), 64),
        Paddsb | Vpaddsb => (Lanes(LaneOp::AddSaturatingSigned), 8),
        Paddsw | Vpaddsw => (Lanes(LaneOp::AddSaturatingSigned), 16),
        Paddusb | Vpaddusb => (Lanes(LaneOp::AddSaturatingUnsigned), 8),
        Paddusw | Vpaddusw => (Lanes(LaneOp::AddSaturatingUnsigned), 16),
        Psubsb | Vpsubsb => (Lanes(LaneOp::SubSaturatingSigned), 8),
        Psubsw | Vpsubsw => (Lanes(LaneOp::SubSaturatingSigned), 16),
        Psubusb | Vpsubusb => (Lanes(LaneOp::SubSaturatingUnsigned), 8),
        Psubusw | Vpsubusw => (Lanes(LaneOp::SubSaturatingUnsigned), 16),
        Pavgb | Vpavgb => (Lanes(LaneOp::Average), 8),
        Pavgw | Vpavgw => (Lanes(LaneOp::Average), 16),
        Pmulhw | Vpmulhw => (Lanes(LaneOp::MulHighSigned), 16),
        Pmulhuw | Vpmulhuw => (Lanes(LaneOp::MulHighUnsigned), 16),
        Pmulhrsw | Vpmulhrsw => (Slot::RoundedHigh, 16),
        Pmaddwd | Vpmaddwd => (Slot::Sums(Operation::MultiplyAddPairs), 32),
        Psadbw | Vpsadbw => (Slot::Sums(Operation::SumAbsoluteDifferences), 64),
        Pmaddubsw | Vpmaddubsw => (MixedProducts, 16),
        Pabsb | Vpabsb => (Magnitude, 8),
        Pabsw | Vpabsw => (Magnitude, 16),
        Pabsd | Vpabsd => (Magnitude, 32),
        Vpabsq => (Magnitude, 64),
        Vpsllvw => (Slot::left(), 16),
        Vpsllvd => (Slot::left(), 32),
        Vpsllvq => (Slot::left(), 64),
        Vpsrlvw => (Slot::right(false), 16),
        Vpsrlvd => (Slot::right(false), 32),
        Vpsrlvq => (Slot::right(false), 64),
        Vpsravw => (Slot::right(true), 16),
        Vpsravd => (Slot::right(true), 32),
        Vpsravq => (Slot::right(true), 64),
        Vprolvd => (Lanes(LaneOp::RotateLeft), 32),
        Vprolvq => (Lanes(LaneOp::RotateLeft), 64),
        Vprorvd => (Slot::RotateRight, 32),
        Vprorvq => (Slot::RotateRight, 64),
        Vpopcntb => (PopCount, 8),
        Vpopcntw => (PopCount, 16),
        Vpopcntd => (PopCount, 32),
        Vpopcntq => (PopCount, 64),
        _ => return None,
    })
}

impl Slot {
    fn left() -> Self {
        Slot::Variable {
            op: LaneOp::ShiftVariableUnsigned,
            left: true,
        }
    }

    fn right(signed: bool) -> Self {
        Slot::Variable {
            op: if signed {
                LaneOp::ShiftVariableSigned
            } else {
                LaneOp::ShiftVariableUnsigned
            },
            left: false,
        }
    }

    fn value(self, x: Expr, y: Expr, bits: u8) -> Expr {
        let sixteen = |op, x, y| lanewise(op, 16, x, y);
        match self {
            Slot::Lanes(op) => lanewise(op, bits, x, y),
            Slot::Whole(op) => Expr::bin(op, x, y),
            Slot::AndNot => Expr::bin(BinOp::And, complement(x), y),
            Slot::LongMultiply { signed } => {
                let extended = |value| {
                    if signed {
                        Expr::SignExtend {
                            value: Box::new(value),
                            width: 4,
                        }
                    } else {
                        low_bits(value, 32)
                    }
                };
                Expr::bin(BinOp::Mul, extended(x), extended(y))
            }
            Slot::Sums(op) => Expr::apply(op, vec![x, y]),
            Slot::MixedProducts => {
                let low = Expr::bin(BinOp::And, x.clone(), Expr::number(replicated(0xff, 16)));
                let high = lane_shift(LaneOp::ShiftRight, 16, x, 8);
                let signed = |value| lane_shift(LaneOp::ShiftRightSigned, 16, value, 8);
                let even = signed(lane_shift(LaneOp::ShiftLeft, 16, y.clone(), 8));
                sixteen(
                    LaneOp::AddSaturatingSigned,
                    sixteen(LaneOp::Mul, low, even),
                    sixteen(LaneOp::Mul, high, signed(y)),
                )
            }
            Slot::RoundedHigh => doubled_high(16, x, y, true),
            // The operation shifts right by a negative count.
            Slot::Variable { op, left } => {
                let width = Expr::number(replicated(bits.into(), bits));
                let count = lanewise(LaneOp::MinUnsigned, bits, y, width);
                let count = if left {
                    count
                } else {
                    lanewise(LaneOp::Sub, bits, Expr::number(0), count)
                };
                lanewise(op, bits, x, count)
            }
            Slot::RotateRight => {
                let left = lanewise(LaneOp::Sub, bits, Expr::number(0), y);
                lanewise(LaneOp::RotateLeft, bits, x, left)
            }
            Slot::Magnitude => {
                let negated = lanewise(LaneOp::Sub, bits, Expr::number(0), y.clone());
                lanewise(LaneOp::MaxSigned, bits, y, negated)
            }
            Slot::PopCount => lanewise(LaneOp::PopCount, bits, y, Expr::number(0)),
        }
    }
}

fn shift(mnemonic: Mnemonic) -> Option<(LaneOp, u32)> {
    use Mnemonic::*;
    Some(match mnemonic {
        Psllw | Vpsllw => (LaneOp::ShiftLeft, 16),
        Pslld | Vpslld => (LaneOp::ShiftLeft, 32),
        Psllq | Vpsllq => (LaneOp::ShiftLeft, 64),
        Psrlw | Vpsrlw => (LaneOp::ShiftRight, 16),
        Psrld | Vpsrld => (LaneOp::ShiftRight, 32),
        Psrlq | Vpsrlq => (LaneOp::ShiftRight, 64),
        Psraw | Vpsraw => (LaneOp::ShiftRightSigned, 16),
        Psrad | Vpsrad => (LaneOp::ShiftRightSigned, 32),
        Vpsraq => (LaneOp::ShiftRightSigned, 64),
        _ => return None,
    })
}

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    let mnemonic = form.ins.mnemonic();
    if let Some((op, bits)) = shift(mnemonic) {
        // A shift of words by an immediate reads all of its operand whatever the opmask.
        let values = if bits == 16 {
            form.read(form.first)?
        } else {
            form.read_each(lifter, form.first, bits)?
        };
        // An immediate, or the low 64 bits of a register, shifts every lane.
        let index = form.first + 1;
        let count = match form.ins.op_kind(index) {
            OpKind::Immediate8 => Expr::number(form.ins.immediate8().into()),
            _ => form.element(index, 8)?,
        };
        let shifted = values
            .into_iter()
            .map(|value| lanewise(op, bits as u8, value, count.clone()))
            .collect();
        return form.write(lifter, shifted, bits);
    }
    let rotation = match mnemonic {
        Mnemonic::Vprold => Some((32, true)),
        Mnemonic::Vprolq => Some((64, true)),
        Mnemonic::Vprord => Some((32, false)),
        Mnemonic::Vprorq => Some((64, false)),
        _ => None,
    };
    if let Some((bits, left)) = rotation {
        let count = u64::from(form.ins.immediate8()) % u64::from(bits);
        let count = if left { count } else { u64::from(bits) - count };
        let values = form.read_each(lifter, form.first, bits)?;
        let turned = values
            .into_iter()
            .map(|value| rotated(bits as u8, value, count))
            .collect();
        return form.write(lifter, turned, bits);
    }
    let (op, bits) = operation(mnemonic)?;
    let (a, b) = match op {
        Slot::Magnitude | Slot::PopCount => {
            let source = form.read_each(lifter, 1, bits)?;
            (source.clone(), source)
        }
        // These read all of an operand in memory whatever the opmask.
        Slot::Sums(_) | Slot::MixedProducts => form.sources()?,
        _ => form.lane_sources(lifter, bits)?,
    };
    let values = a
        .into_iter()
        .zip(b)
        .map(|(x, y)| op.value(x, y, bits as u8))
        .collect();
    form.write(lifter, values, bits)
}
