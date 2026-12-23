use super::{
    BinOp, Expr, Instruction, LaneOp, LaneParity, Lifter, Operand, Operation, Vector, VectorHalf,
    a64, absolute_difference, by_halves, complement, doubling_mul_high, immediate, immediate_lane,
    lane_shift, lanewise, looked_up, narrowed, replicated, reverse_lanes, rounding_shift, simd,
    source_halves, unzip, vector, widened, window, write_narrow,
};
use vlk_ir::ir::AesRound;
use vlk_ir::ir::semantics::mask;

type Halves = (Expr, Expr);

/// The operation on each pair of lanes of the two sources. The encodings of 64-bit
/// lanes that the architecture reserves have none.
fn lane_operation(opcode: a64::Opcode, bits: u8) -> Option<LaneOp> {
    use a64::Opcode as O;
    let below_64 = |op| (bits < 64).then_some(op);
    match opcode {
        O::ADD => Some(LaneOp::Add),
        O::SUB => Some(LaneOp::Sub),
        O::MUL => below_64(LaneOp::Mul),
        O::CMEQ => Some(LaneOp::Equal),
        O::CMGT => Some(LaneOp::GreaterSigned),
        O::CMHI => Some(LaneOp::GreaterUnsigned),
        O::CMGE => Some(LaneOp::GreaterEqualSigned),
        O::CMHS => Some(LaneOp::GreaterEqualUnsigned),
        O::SMIN => below_64(LaneOp::MinSigned),
        O::SMAX => below_64(LaneOp::MaxSigned),
        O::UMIN => below_64(LaneOp::MinUnsigned),
        O::UMAX => below_64(LaneOp::MaxUnsigned),
        O::SQADD => Some(LaneOp::AddSaturatingSigned),
        O::UQADD => Some(LaneOp::AddSaturatingUnsigned),
        O::SQSUB => Some(LaneOp::SubSaturatingSigned),
        O::UQSUB => Some(LaneOp::SubSaturatingUnsigned),
        O::URHADD => below_64(LaneOp::Average),
        O::USHL => Some(LaneOp::ShiftVariableUnsigned),
        O::SSHL => Some(LaneOp::ShiftVariableSigned),
        _ => None,
    }
}

/// The operation on neighbouring lanes, or on the lanes of one vector for the forms
/// across all of them.
fn pair_operation(opcode: a64::Opcode) -> Option<LaneOp> {
    use a64::Opcode as O;
    Some(match opcode {
        O::ADDP => LaneOp::Add,
        O::SMAXP | O::SMAXV => LaneOp::MaxSigned,
        O::UMAXP | O::UMAXV => LaneOp::MaxUnsigned,
        O::SMINP | O::SMINV => LaneOp::MinSigned,
        O::UMINP | O::UMINV => LaneOp::MinUnsigned,
        _ => return None,
    })
}

struct Shift {
    signed: bool,
    rounded: bool,
    /// Whether the shifted lanes are added to the destination's.
    accumulated: bool,
}

/// The shifts right by a constant.
fn shift_right(opcode: a64::Opcode) -> Option<Shift> {
    use a64::Opcode as O;
    let (signed, rounded, accumulated) = match opcode {
        O::USHR => (false, false, false),
        O::SSHR => (true, false, false),
        O::USRA => (false, false, true),
        O::SSRA => (true, false, true),
        O::URSHR => (false, true, false),
        O::SRSHR => (true, true, false),
        O::URSRA => (false, true, true),
        O::SRSRA => (true, true, true),
        _ => return None,
    };
    Some(Shift {
        signed,
        rounded,
        accumulated,
    })
}

#[derive(Clone, Copy)]
enum Widening {
    Add,
    Sub,
    /// The first source already wide.
    AddWide,
    SubWide,
    Mul,
    /// The product added to the destination, or taken from it.
    MulAdd,
    MulSub,
    AbsoluteDifference,
    AbsoluteDifferenceAdd,
}

fn widening(opcode: a64::Opcode) -> Option<(Widening, bool, bool)> {
    use Widening as W;
    use a64::Opcode as O;
    Some(match opcode {
        O::SADDL => (W::Add, true, false),
        O::SADDL2 => (W::Add, true, true),
        O::UADDL => (W::Add, false, false),
        O::UADDL2 => (W::Add, false, true),
        O::SSUBL => (W::Sub, true, false),
        O::SSUBL2 => (W::Sub, true, true),
        O::USUBL => (W::Sub, false, false),
        O::USUBL2 => (W::Sub, false, true),
        O::SADDW => (W::AddWide, true, false),
        O::SADDW2 => (W::AddWide, true, true),
        O::UADDW => (W::AddWide, false, false),
        O::UADDW2 => (W::AddWide, false, true),
        O::SSUBW => (W::SubWide, true, false),
        O::SSUBW2 => (W::SubWide, true, true),
        O::USUBW => (W::SubWide, false, false),
        O::USUBW2 => (W::SubWide, false, true),
        O::SMULL => (W::Mul, true, false),
        O::SMULL2 => (W::Mul, true, true),
        O::UMULL => (W::Mul, false, false),
        O::UMULL2 => (W::Mul, false, true),
        O::SMLAL => (W::MulAdd, true, false),
        O::SMLAL2 => (W::MulAdd, true, true),
        O::UMLAL => (W::MulAdd, false, false),
        O::UMLAL2 => (W::MulAdd, false, true),
        O::SMLSL => (W::MulSub, true, false),
        O::SMLSL2 => (W::MulSub, true, true),
        O::UMLSL => (W::MulSub, false, false),
        O::UMLSL2 => (W::MulSub, false, true),
        O::SABDL => (W::AbsoluteDifference, true, false),
        O::SABDL2 => (W::AbsoluteDifference, true, true),
        O::UABDL => (W::AbsoluteDifference, false, false),
        O::UABDL2 => (W::AbsoluteDifference, false, true),
        O::SABAL => (W::AbsoluteDifferenceAdd, true, false),
        O::SABAL2 => (W::AbsoluteDifferenceAdd, true, true),
        O::UABAL => (W::AbsoluteDifferenceAdd, false, false),
        O::UABAL2 => (W::AbsoluteDifferenceAdd, false, true),
        _ => return None,
    })
}

/// What a narrowed lane keeps of the wide one.
#[derive(Clone, Copy)]
enum Narrowing {
    /// Its low half.
    Truncate,
    /// A signed value held at the narrow lane's limits, signed or unsigned.
    SaturateSigned { unsigned: bool },
    /// An unsigned value held at the narrow lane's limit.
    SaturateUnsigned,
}

/// What a narrowing instruction does before it narrows.
#[derive(Clone, Copy)]
enum Before {
    Nothing,
    /// A shift right by a constant.
    Shift {
        signed: bool,
        rounded: bool,
    },
    /// A sum or difference with a second source, whose high half is kept.
    High {
        op: LaneOp,
        rounded: bool,
    },
}

/// The narrowing form, and whether it writes the upper half of the destination.
fn narrowing(opcode: a64::Opcode) -> Option<(Before, Narrowing, bool)> {
    use Before as B;
    use Narrowing as N;
    use a64::Opcode as O;
    let high = |op, rounded| B::High { op, rounded };
    let shift = |signed, rounded| B::Shift { signed, rounded };
    let (signed, unsigned) = (
        N::SaturateSigned { unsigned: false },
        N::SaturateSigned { unsigned: true },
    );
    Some(match opcode {
        O::XTN => (B::Nothing, N::Truncate, false),
        O::XTN2 => (B::Nothing, N::Truncate, true),
        O::SQXTN => (B::Nothing, signed, false),
        O::SQXTN2 => (B::Nothing, signed, true),
        O::SQXTUN => (B::Nothing, unsigned, false),
        O::SQXTUN2 => (B::Nothing, unsigned, true),
        O::UQXTN => (B::Nothing, N::SaturateUnsigned, false),
        O::UQXTN2 => (B::Nothing, N::SaturateUnsigned, true),
        O::SHRN => (shift(false, false), N::Truncate, false),
        O::SHRN2 => (shift(false, false), N::Truncate, true),
        O::RSHRN => (shift(false, true), N::Truncate, false),
        O::RSHRN2 => (shift(false, true), N::Truncate, true),
        O::SQSHRN => (shift(true, false), signed, false),
        O::SQSHRN2 => (shift(true, false), signed, true),
        O::SQRSHRN => (shift(true, true), signed, false),
        O::SQRSHRN2 => (shift(true, true), signed, true),
        O::SQSHRUN => (shift(true, false), unsigned, false),
        O::SQSHRUN2 => (shift(true, false), unsigned, true),
        O::SQRSHRUN => (shift(true, true), unsigned, false),
        O::SQRSHRUN2 => (shift(true, true), unsigned, true),
        O::UQSHRN => (shift(false, false), N::SaturateUnsigned, false),
        O::UQSHRN2 => (shift(false, false), N::SaturateUnsigned, true),
        O::UQRSHRN => (shift(false, true), N::SaturateUnsigned, false),
        O::UQRSHRN2 => (shift(false, true), N::SaturateUnsigned, true),
        O::ADDHN => (high(LaneOp::Add, false), N::Truncate, false),
        O::ADDHN2 => (high(LaneOp::Add, false), N::Truncate, true),
        O::RADDHN => (high(LaneOp::Add, true), N::Truncate, false),
        O::RADDHN2 => (high(LaneOp::Add, true), N::Truncate, true),
        O::SUBHN => (high(LaneOp::Sub, false), N::Truncate, false),
        O::SUBHN2 => (high(LaneOp::Sub, false), N::Truncate, true),
        O::RSUBHN => (high(LaneOp::Sub, true), N::Truncate, false),
        O::RSUBHN2 => (high(LaneOp::Sub, true), N::Truncate, true),
        _ => return None,
    })
}

pub(super) fn lift_vector(lifter: &mut Lifter, ins: &Instruction) -> Option<()> {
    let ops = ins.operands;
    if let Some((slot, bits, value)) = across(ins) {
        lifter.write_simd(slot, bits, (value, Expr::constant(0)));
        return Some(());
    }
    let dest = vector(ops[0])?;
    if let Some((before, form, upper)) = narrowing(ins.opcode) {
        let value = narrow(ins, before, form)?;
        write_narrow(lifter, dest, upper, value);
        return Some(());
    }
    let (low, high) = lane_by_lane(ins, dest)
        .or_else(|| bitwise(ins, dest))
        .or_else(|| wide(ins, dest))
        .or_else(|| permuted(ins, dest))
        .or_else(|| cipher(ins, dest))?;
    lifter.write_vector(dest, low, high);
    Some(())
}

fn both(low_high: Halves, f: impl Fn(Expr) -> Expr) -> Halves {
    (f(low_high.0), f(low_high.1))
}

/// Each lane of the destination from the lanes at its place in the sources.
fn lane_by_lane(ins: &Instruction, dest: Vector) -> Option<Halves> {
    use a64::Opcode as O;
    let ops = ins.operands;
    let bits = dest.bits;
    let first = || Some(vector(ops[1])?.halves());
    let accumulate = |op, value| {
        by_halves(dest.halves(), value, |all, lane| {
            lanewise(op, bits, all, lane)
        })
    };
    if let Some(op) = lane_operation(ins.opcode, bits) {
        return Some(by_halves(first()?, source_halves(ops[2])?, |x, y| {
            lanewise(op, bits, x, y)
        }));
    }
    if let Some(form) = shift_right(ins.opcode) {
        let count = immediate(ops[2])?;
        let shifted = both(first()?, |x| {
            shifted_right(bits, x, count, (form.signed, form.rounded))
        });
        return Some(if form.accumulated {
            accumulate(LaneOp::Add, shifted)
        } else {
            shifted
        });
    }
    Some(match ins.opcode {
        O::SQDMULH | O::SQRDMULH if matches!(bits, 16 | 32) => {
            let rounded = ins.opcode == O::SQRDMULH;
            by_halves(first()?, source_halves(ops[2])?, |x, y| {
                doubling_mul_high(x, y, bits, rounded)
            })
        }
        O::CMLT | O::CMLE => {
            let op = if ins.opcode == O::CMLT {
                LaneOp::GreaterSigned
            } else {
                LaneOp::GreaterEqualSigned
            };
            both(first()?, |x| lanewise(op, bits, Expr::constant(0), x))
        }
        // All ones where the lanes share a set bit.
        O::CMTST => by_halves(first()?, vector(ops[2])?.halves(), |x, y| {
            let shared = Expr::bin(BinOp::And, x, y);
            complement(lanewise(LaneOp::Equal, bits, shared, Expr::constant(0)))
        }),
        O::MLA | O::MLS => {
            let product = by_halves(first()?, source_halves(ops[2])?, |x, y| {
                lanewise(LaneOp::Mul, bits, x, y)
            });
            let op = if ins.opcode == O::MLA {
                LaneOp::Add
            } else {
                LaneOp::Sub
            };
            accumulate(op, product)
        }
        O::SABD | O::UABD | O::SABA | O::UABA => {
            let signed = matches!(ins.opcode, O::SABD | O::SABA);
            let difference = by_halves(first()?, vector(ops[2])?.halves(), |x, y| {
                absolute_difference(bits, signed, x, y)
            });
            if matches!(ins.opcode, O::SABA | O::UABA) {
                accumulate(LaneOp::Add, difference)
            } else {
                difference
            }
        }
        O::SHADD | O::UHADD | O::SRHADD | O::SHSUB | O::UHSUB if bits < 64 => {
            by_halves(first()?, vector(ops[2])?.halves(), |x, y| {
                halving(ins.opcode, bits, x, y)
            })
        }
        O::SDOT | O::UDOT if bits == 32 => {
            let signed = ins.opcode == O::SDOT;
            let sums = by_halves(first()?, dot_source(ops[2])?, |x, y| {
                products_of_four(signed, x, y)
            });
            accumulate(LaneOp::Add, sums)
        }
        O::NEG | O::ABS | O::SQNEG | O::SQABS | O::CLZ | O::CLS | O::CNT => {
            both(first()?, |x| of_one_lane(ins.opcode, bits, x))
        }
        O::SHL => {
            let count = immediate(ops[2])?;
            both(first()?, |x| lane_shift(LaneOp::ShiftLeft, bits, x, count))
        }
        // Shifts that insert the source's bits and keep the destination's
        // the shift leaves empty.
        O::SLI | O::SRI => {
            let count = immediate(ops[2])?;
            let lane = mask(bits.into());
            let (op, inserted) = if ins.opcode == O::SLI {
                (LaneOp::ShiftLeft, (lane << count) & lane)
            } else {
                (
                    LaneOp::ShiftRight,
                    lane.checked_shr(count as u32).unwrap_or(0),
                )
            };
            let kept = Expr::constant(!replicated(inserted, bits));
            by_halves(dest.halves(), first()?, |old, x| {
                Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, old, kept.clone()),
                    lane_shift(op, bits, x, count),
                )
            })
        }
        _ => return None,
    })
}

fn shifted_right(bits: u8, value: Expr, count: u64, (signed, rounded): (bool, bool)) -> Expr {
    match (signed, rounded) {
        (_, true) => rounding_shift(bits, value, count, signed),
        (true, false) => lane_shift(LaneOp::ShiftRightSigned, bits, value, count),
        (false, false) => lane_shift(LaneOp::ShiftRight, bits, value, count),
    }
}

/// Halving forms never overflow the lane: a sum is the common bits plus half the
/// differing ones, a rounded one either's bits less half the differing ones, and a
/// difference the halves' difference less a borrow from the low bits.
fn halving(opcode: a64::Opcode, bits: u8, x: Expr, y: Expr) -> Expr {
    use a64::Opcode as O;
    let op = if matches!(opcode, O::SHADD | O::SRHADD | O::SHSUB) {
        LaneOp::ShiftRightSigned
    } else {
        LaneOp::ShiftRight
    };
    let half = |value: Expr| lane_shift(op, bits, value, 1);
    match opcode {
        O::SHADD | O::UHADD => lanewise(
            LaneOp::Add,
            bits,
            Expr::bin(BinOp::And, x.clone(), y.clone()),
            half(Expr::bin(BinOp::Xor, x, y)),
        ),
        O::SRHADD => lanewise(
            LaneOp::Sub,
            bits,
            Expr::bin(BinOp::Or, x.clone(), y.clone()),
            half(Expr::bin(BinOp::Xor, x, y)),
        ),
        _ => lanewise(
            LaneOp::Sub,
            bits,
            lanewise(LaneOp::Sub, bits, half(x.clone()), half(y.clone())),
            Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::And, complement(x), y),
                Expr::constant(replicated(1, bits)),
            ),
        ),
    }
}

fn of_one_lane(opcode: a64::Opcode, bits: u8, x: Expr) -> Expr {
    use a64::Opcode as O;
    let zero = || Expr::constant(0);
    let negated = |op, x| lanewise(op, bits, zero(), x);
    let larger = |x, y| lanewise(LaneOp::MaxSigned, bits, x, y);
    match opcode {
        O::NEG => negated(LaneOp::Sub, x),
        O::ABS => larger(x.clone(), negated(LaneOp::Sub, x)),
        O::SQNEG => negated(LaneOp::SubSaturatingSigned, x),
        O::SQABS => larger(x.clone(), negated(LaneOp::SubSaturatingSigned, x)),
        O::CNT => lanewise(LaneOp::PopCount, bits, x, zero()),
        O::CLZ => lanewise(LaneOp::CountLeadingZeros, bits, x, zero()),
        // The bits below the top one that match it are the leading zeros, less
        // one, of the lane with each bit compared to the one above it.
        _ => {
            let above = lane_shift(LaneOp::ShiftRightSigned, bits, x.clone(), 1);
            let neighbours = Expr::bin(BinOp::Xor, x, above);
            lanewise(
                LaneOp::Sub,
                bits,
                lanewise(LaneOp::CountLeadingZeros, bits, neighbours, zero()),
                Expr::constant(replicated(1, bits)),
            )
        }
    }
}

/// The second source of a dot product: a vector, or four bytes of one for every lane.
fn dot_source(operand: Operand) -> Option<Halves> {
    match operand {
        Operand::SIMDRegisterElementsMultipleLane(_, number, a64::SIMDSizeCode::B, index, 4) => {
            source_halves(Operand::SIMDRegisterElementsLane(
                a64::SIMDSizeCode::Q,
                number,
                a64::SIMDSizeCode::S,
                index,
            ))
        }
        operand => Some(vector(operand)?.halves()),
    }
}

/// The sum of the products of the four bytes of each 32-bit lane.
fn products_of_four(signed: bool, x: Expr, y: Expr) -> Expr {
    let sum = |high| {
        let wide = |x: &Expr| {
            let op = Operation::Widen {
                bits: 8,
                signed,
                high,
            };
            Expr::apply(op, vec![x.clone()])
        };
        let products = lanewise(LaneOp::Mul, 16, wide(&x), wide(&y));
        let op = Operation::SumLanesLong { bits: 16, signed };
        Expr::apply(op, vec![products, Expr::constant(0)])
    };
    Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::And, sum(false), Expr::constant(mask(32))),
        Expr::bin(BinOp::Shl, sum(true), Expr::constant(32)),
    )
}

/// Operations on whole halves, whatever the lanes.
fn bitwise(ins: &Instruction, dest: Vector) -> Option<Halves> {
    use a64::Opcode as O;
    let ops = ins.operands;
    let immediate = match ops[1] {
        Operand::ImmShift(..) | Operand::ImmShiftMSL(..) => {
            let lane = immediate_lane(ops[1], false, dest.bits)?;
            Some(Expr::constant(replicated(lane, dest.bits)))
        }
        _ => None,
    };
    // A shifted immediate is set or cleared in the destination.
    let (a, b) = match immediate {
        Some(bits) => (dest.halves(), (bits.clone(), bits)),
        None if ins.opcode == O::NOT => {
            return Some(both(vector(ops[1])?.halves(), complement));
        }
        None => (vector(ops[1])?.halves(), vector(ops[2])?.halves()),
    };
    let select = |mask: Expr, set: Expr, clear: Expr| {
        Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::And, set, mask.clone()),
            Expr::bin(BinOp::And, clear, complement(mask)),
        )
    };
    let old = dest.halves();
    Some(match ins.opcode {
        O::AND => by_halves(a, b, |x, y| Expr::bin(BinOp::And, x, y)),
        O::ORR => by_halves(a, b, |x, y| Expr::bin(BinOp::Or, x, y)),
        O::EOR => by_halves(a, b, |x, y| Expr::bin(BinOp::Xor, x, y)),
        O::BIC => by_halves(a, b, |x, y| Expr::bin(BinOp::And, x, complement(y))),
        O::ORN => by_halves(a, b, |x, y| Expr::bin(BinOp::Or, x, complement(y))),
        // bsl picks from the first source where the destination is set, bit
        // inserts the first source where the second is set, and bif where it
        // is clear.
        O::BSL => (select(old.0, a.0, b.0), select(old.1, a.1, b.1)),
        O::BIT => (select(b.0, a.0, old.0), select(b.1, a.1, old.1)),
        O::BIF => (select(b.0, old.0, a.0), select(b.1, old.1, a.1)),
        _ => return None,
    })
}

/// A scalar from all lanes of a vector: its slot, its width and its value.
fn across(ins: &Instruction) -> Option<(u16, u16, Expr)> {
    use a64::Opcode as O;
    let ops = ins.operands;
    let (slot, bits) = simd(ops[0])?;
    if !matches!(
        ins.opcode,
        O::UADDLV | O::SADDLV | O::ADDV | O::ADDP | O::UMAXV | O::SMAXV | O::UMINV | O::SMINV
    ) {
        return None;
    }
    let source = vector(ops[1])?;
    let (low, high) = source.halves();
    let value = match ins.opcode {
        // The sum of every lane, each extended, twice as wide.
        O::UADDLV | O::SADDLV => {
            let op = Operation::SumLanesLong {
                bits: source.bits,
                signed: ins.opcode == O::SADDLV,
            };
            Expr::apply(op, vec![low, high])
        }
        O::ADDV => Expr::apply(Operation::SumLanes(source.bits), vec![low, high]),
        // The two 64-bit lanes of its only source.
        O::ADDP => {
            if ops[2] != Operand::Nothing {
                return None;
            }
            Expr::bin(BinOp::Add, low, high)
        }
        // The lanes are halved onto each other until the lowest holds the
        // maximum or minimum of all.
        _ => {
            let op = pair_operation(ins.opcode)?;
            let mut extreme = if source.full {
                lanewise(op, source.bits, low, high)
            } else {
                low
            };
            let mut shift = 32;
            while shift >= source.bits {
                let upper = Expr::bin(BinOp::Shr, extreme.clone(), Expr::constant(shift.into()));
                extreme = lanewise(op, source.bits, extreme, upper);
                shift /= 2;
            }
            extreme
        }
    };
    Some((slot, bits, value))
}

/// Lanes of twice the width of the sources'.
fn wide(ins: &Instruction, dest: Vector) -> Option<Halves> {
    use a64::Opcode as O;
    let ops = ins.operands;
    let wide = dest.bits;
    let half = |upper| {
        if upper {
            VectorHalf::Upper
        } else {
            VectorHalf::Lower
        }
    };
    let accumulate = |op, value| {
        by_halves(dest.halves(), value, |all, lane| {
            lanewise(op, wide, all, lane)
        })
    };
    // Both sources extended, or for the wide forms only the second.
    if let Some((form, signed, upper)) = widening(ins.opcode) {
        use Widening as W;
        let extend = |source| widened(source, half(upper), wide / 2, signed);
        let first = vector(ops[1])?.halves();
        let first = match form {
            W::AddWide | W::SubWide => first,
            _ => extend(first),
        };
        let value = by_halves(first, extend(source_halves(ops[2])?), |x, y| match form {
            W::Add | W::AddWide => lanewise(LaneOp::Add, wide, x, y),
            W::Sub | W::SubWide => lanewise(LaneOp::Sub, wide, x, y),
            W::AbsoluteDifference | W::AbsoluteDifferenceAdd => {
                absolute_difference(wide, signed, x, y)
            }
            W::Mul | W::MulAdd | W::MulSub => lanewise(LaneOp::Mul, wide, x, y),
        });
        return Some(match form {
            W::MulAdd | W::AbsoluteDifferenceAdd => accumulate(LaneOp::Add, value),
            W::MulSub => accumulate(LaneOp::Sub, value),
            _ => value,
        });
    }
    Some(match ins.opcode {
        O::SSHLL | O::SSHLL2 | O::USHLL | O::USHLL2 | O::SHLL | O::SHLL2 => {
            let count = immediate(ops[2])?;
            let upper = matches!(ins.opcode, O::SSHLL2 | O::USHLL2 | O::SHLL2);
            let signed = matches!(ins.opcode, O::SSHLL | O::SSHLL2);
            let extended = widened(vector(ops[1])?.halves(), half(upper), wide / 2, signed);
            if count == 0 {
                extended
            } else {
                both(extended, |x| lane_shift(LaneOp::ShiftLeft, wide, x, count))
            }
        }
        // The sums of neighbouring lanes, each extended.
        O::SADDLP | O::UADDLP | O::SADALP | O::UADALP => {
            let signed = matches!(ins.opcode, O::SADDLP | O::SADALP);
            let sums = both(vector(ops[1])?.halves(), |x| {
                neighbours_added(x, wide, signed)
            });
            if matches!(ins.opcode, O::SADALP | O::UADALP) {
                accumulate(LaneOp::Add, sums)
            } else {
                sums
            }
        }
        _ => return None,
    })
}

fn neighbours_added(x: Expr, wide: u8, signed: bool) -> Expr {
    let bits = u64::from(wide / 2);
    let (even, odd) = if signed {
        let up = lane_shift(LaneOp::ShiftLeft, wide, x.clone(), bits);
        (
            lane_shift(LaneOp::ShiftRightSigned, wide, up, bits),
            lane_shift(LaneOp::ShiftRightSigned, wide, x, bits),
        )
    } else {
        let low = Expr::constant(replicated(mask(bits as u32), wide));
        (
            Expr::bin(BinOp::And, x.clone(), low),
            lane_shift(LaneOp::ShiftRight, wide, x, bits),
        )
    };
    lanewise(LaneOp::Add, wide, even, odd)
}

/// The lanes of the source, or of what is done with it first, at half their width.
fn narrow(ins: &Instruction, before: Before, form: Narrowing) -> Option<Expr> {
    let ops = ins.operands;
    let source = vector(ops[1])?;
    let wide = source.bits;
    let bits = wide / 2;
    let value = match before {
        Before::Nothing => source.halves(),
        Before::Shift { signed, rounded } => {
            let count = immediate(ops[2])?;
            both(source.halves(), |x| {
                shifted_right(wide, x, count, (signed, rounded))
            })
        }
        Before::High { op, rounded } => {
            let round = Expr::constant(replicated(1 << (bits - 1), wide));
            by_halves(source.halves(), vector(ops[2])?.halves(), |x, y| {
                let mut value = lanewise(op, wide, x, y);
                if rounded {
                    value = lanewise(LaneOp::Add, wide, value, round.clone());
                }
                lane_shift(LaneOp::ShiftRight, wide, value, bits.into())
            })
        }
    };
    Some(match form {
        Narrowing::Truncate => narrowed(value, wide),
        Narrowing::SaturateSigned { unsigned } => {
            let op = Operation::Pack {
                from: wide,
                unsigned,
            };
            Expr::apply(op, vec![value.0, value.1])
        }
        Narrowing::SaturateUnsigned => {
            let limit = Expr::constant(replicated(mask(bits.into()), wide));
            let held = both(value, |x| {
                lanewise(LaneOp::MinUnsigned, wide, x, limit.clone())
            });
            narrowed(held, wide)
        }
    })
}

/// Lanes of the sources moved to other places, or combined with those they meet there.
fn permuted(ins: &Instruction, dest: Vector) -> Option<Halves> {
    use a64::Opcode as O;
    let ops = ins.operands;
    let Vector { full, bits, .. } = dest;
    let zero = || Expr::constant(0);
    match ins.opcode {
        O::REV16 | O::REV32 | O::REV64 | O::RBIT => {
            return Some(both(vector(ops[1])?.halves(), |half| match ins.opcode {
                O::REV16 => reverse_lanes(half, bits, 16),
                O::REV32 => reverse_lanes(half, bits, 32),
                O::REV64 => reverse_lanes(half, bits, 64),
                _ => Expr::apply(Operation::ReverseBits(64), vec![reverse_lanes(half, 8, 64)]),
            }));
        }
        O::TBL | O::TBX => {
            let Operand::SIMDRegisterGroup(_, first, _, count @ 1..=4) = ops[1] else {
                return None;
            };
            let table = (0..2 * u16::from(count))
                .map(|part| {
                    let number = (first + part / 2) % 32;
                    Expr::reg(vlk_arch::arch::aarch64::V0 + 2 * number + part % 2, 64)
                })
                .collect::<Vec<_>>();
            let indices = vector(ops[2])?;
            let lookup = |half| {
                let outside = match ins.opcode {
                    O::TBX => Expr::reg(dest.slot + half, 64),
                    _ => zero(),
                };
                looked_up(
                    Expr::reg(indices.slot + half, 64),
                    outside,
                    table.iter().cloned(),
                )
            };
            return Some((lookup(0), if full { lookup(1) } else { zero() }));
        }
        _ => {}
    }
    let (a, b) = (vector(ops[1])?.halves(), vector(ops[2])?.halves());
    Some(match ins.opcode {
        // Bytes from the pair of sources taken as one, the first lowest.
        O::EXT => {
            let parts = if full {
                vec![a.0, a.1, b.0, b.1]
            } else {
                vec![a.0, b.0]
            };
            let start = 8 * immediate(ops[3])?;
            let high = if full {
                window(&parts, start + 64)
            } else {
                zero()
            };
            (window(&parts, start), high)
        }
        O::ZIP1 | O::ZIP2 => {
            let second = ins.opcode == O::ZIP2;
            let (x, y) = if second && full {
                (a.1, b.1)
            } else {
                (a.0, b.0)
            };
            if bits == 64 {
                return Some((x, y));
            }
            let low = Expr::apply(Operation::InterleaveLow(bits), vec![x.clone(), y.clone()]);
            let high = Expr::apply(Operation::InterleaveHigh(bits), vec![x, y]);
            match (full, second) {
                (true, _) => (low, high),
                (false, false) => (low, zero()),
                (false, true) => (high, zero()),
            }
        }
        O::UZP1 => unzip(a, b, bits, full, LaneParity::Even),
        O::UZP2 => unzip(a, b, bits, full, LaneParity::Odd),
        // The even (or odd) lanes of each pair, the first source's in the
        // even lanes and the second's in the odd ones.
        O::TRN1 | O::TRN2 if bits == 64 => {
            if ins.opcode == O::TRN1 {
                (a.0, b.0)
            } else {
                (a.1, b.1)
            }
        }
        O::TRN1 | O::TRN2 => {
            let even = replicated(mask(bits.into()), 2 * bits);
            let count = Expr::constant(bits.into());
            by_halves(a, b, |x, y| {
                let kept = |value, lanes| Expr::bin(BinOp::And, value, Expr::constant(lanes));
                if ins.opcode == O::TRN1 {
                    let up = Expr::bin(BinOp::Shl, kept(y, even), count.clone());
                    Expr::bin(BinOp::Or, kept(x, even), up)
                } else {
                    let down = Expr::bin(BinOp::Shr, x, count.clone());
                    Expr::bin(BinOp::Or, kept(down, even), kept(y, !even))
                }
            })
        }
        _ => {
            let op = pair_operation(ins.opcode)?;
            let even = unzip(a.clone(), b.clone(), bits, full, LaneParity::Even);
            let odd = unzip(a, b, bits, full, LaneParity::Odd);
            if bits < 64 {
                by_halves(even, odd, |x, y| lanewise(op, bits, x, y))
            } else if op == LaneOp::Add {
                by_halves(even, odd, |x, y| Expr::bin(BinOp::Add, x, y))
            } else {
                return None;
            }
        }
    })
}

fn cipher(ins: &Instruction, dest: Vector) -> Option<Halves> {
    use a64::Opcode as O;
    let source = vector(ins.operands[1])?.halves();
    // The key is added before the round, where other processors add it after.
    let keyed = |source| by_halves(dest.halves(), source, |a, b| Expr::bin(BinOp::Xor, a, b));
    let (round, state) = match ins.opcode {
        O::AESE => (AesRound::EncryptLast, keyed(source)),
        O::AESD => (AesRound::DecryptLast, keyed(source)),
        O::AESMC => (AesRound::MixColumns, source),
        O::AESIMC => (AesRound::InverseMixColumns, source),
        _ => return None,
    };
    let half = |high| {
        Expr::apply(
            Operation::Aes { round, high },
            vec![
                state.0.clone(),
                state.1.clone(),
                Expr::constant(0),
                Expr::constant(0),
            ],
        )
    };
    Some((half(false), half(true)))
}
