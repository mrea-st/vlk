use super::{
    BinOp, Cond, Expr, Halving, Instruction, LaneOp, LaneParity, Lifter, Operand, Operation,
    Vector, a64, absolute, absolute_difference, accumulated_high, by_halves, complement, doubled,
    doubling_multiply_high, halved, held_left, held_narrow, held_shift, high_half, immediate,
    immediate_lane, inserted, interleaved, lane_shift, lanewise, leading_signs, looked_up,
    mixed_sum, narrowed, negated, neighbours_added, replicated, reverse_lanes, selected,
    shifted_right, simd, source_halves, transposed, unzip, variable_shift, vector, widened, window,
    write_narrow,
};
use crate::lift::hashes::{
    Pair, sha1_rounds, sha256_first, sha256_rounds, sha256_second, sha512_chosen, sha512_majority,
    sha512_scheduled, sum, xor,
};
use crate::lift::lanes::rotated;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{AesRound, Sha1Function};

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
        O::PMUL => (bits == 8).then_some(LaneOp::MulCarryless),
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
    MulCarryless,
    /// The product added to the destination, or taken from it.
    MulAdd,
    MulSub,
    /// Twice the product, all of it held at the lane's limits.
    MulDouble,
    MulDoubleAdd,
    MulDoubleSub,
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
        O::PMULL => (W::MulCarryless, false, false),
        O::PMULL2 => (W::MulCarryless, false, true),
        O::SMLAL => (W::MulAdd, true, false),
        O::SMLAL2 => (W::MulAdd, true, true),
        O::UMLAL => (W::MulAdd, false, false),
        O::UMLAL2 => (W::MulAdd, false, true),
        O::SMLSL => (W::MulSub, true, false),
        O::SMLSL2 => (W::MulSub, true, true),
        O::UMLSL => (W::MulSub, false, false),
        O::UMLSL2 => (W::MulSub, false, true),
        O::SQDMULL => (W::MulDouble, true, false),
        O::SQDMULL2 => (W::MulDouble, true, true),
        O::SQDMLAL => (W::MulDoubleAdd, true, false),
        O::SQDMLAL2 => (W::MulDoubleAdd, true, true),
        O::SQDMLSL => (W::MulDoubleSub, true, false),
        O::SQDMLSL2 => (W::MulDoubleSub, true, true),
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
    if let Some((slot, bits, value)) = across(ins).or_else(|| scalar_multiply_high(ins)) {
        lifter.write_simd(slot, bits, (value, Expr::number(0)));
        return Some(());
    }
    if let Some((slot, low, high)) = whole_product(ins) {
        let bits = 64;
        lifter.write_vector(
            Vector {
                slot,
                full: true,
                bits,
            },
            low,
            high,
        );
        return Some(());
    }
    if let Some((lanes, bits)) = one_lane(ins) {
        let dest = vector(lanes.operands[0])?;
        let value = match narrowing(ins.opcode) {
            Some((before, form, _)) => narrow(&lanes, before, form)?,
            None => lane_by_lane(&lanes, dest).or_else(|| wide(&lanes, dest))?.0,
        };
        lifter.write_simd(dest.slot, bits, (value, Expr::number(0)));
        return Some(());
    }
    if let Some((slot, [low, high])) = hashed(lifter, ins) {
        let whole = Vector {
            slot,
            full: true,
            bits: 64,
        };
        lifter.write_vector(whole, low, high);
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

/// An instruction on scalars, of which one is narrower than 64 bits, as the one on the lowest
/// lanes of vectors that gives the same, and the width of its result.
fn one_lane(ins: &Instruction) -> Option<(Instruction, u16)> {
    use a64::Opcode as O;
    use a64::SIMDSizeCode as Size;
    if !matches!(
        ins.opcode,
        O::SQADD
            | O::UQADD
            | O::SQSUB
            | O::UQSUB
            | O::SUQADD
            | O::USQADD
            | O::SQNEG
            | O::SQABS
            | O::SQSHL
            | O::UQSHL
            | O::SQSHLU
            | O::SQRSHL
            | O::UQRSHL
            | O::SQDMULL
            | O::SQDMLAL
            | O::SQDMLSL
            | O::SQRDMLAH
            | O::SQRDMLSH
            | O::SQXTN
            | O::SQXTUN
            | O::UQXTN
            | O::SQSHRN
            | O::SQRSHRN
            | O::SQSHRUN
            | O::SQRSHRUN
            | O::UQSHRN
            | O::UQRSHRN
    ) {
        return None;
    }
    let (_, bits) = simd(ins.operands[0])?;
    let operands = ins.operands.map(|operand| match operand {
        Operand::SIMDRegister(size, number) => Operand::SIMDRegisterElements(Size::D, number, size),
        operand => operand,
    });
    let opcode = ins.opcode;
    Some((Instruction { opcode, operands }, bits))
}

/// The product without carries of two 64-bit lanes, which fills a register, and the slot
/// it goes to.
fn whole_product(ins: &Instruction) -> Option<(RegisterIndex, Expr, Expr)> {
    use a64::Opcode as O;
    let ops = ins.operands;
    let upper = match ins.opcode {
        O::PMULL => false,
        O::PMULL2 => true,
        _ => return None,
    };
    let Operand::SIMDRegisterElements(_, number, a64::SIMDSizeCode::Q) = ops[0] else {
        return None;
    };
    let source = |operand| {
        let (low, high) = vector(operand)?.halves();
        Some(if upper { high } else { low })
    };
    let (x, y) = (source(ops[1])?, source(ops[2])?);
    Some((
        vlk_arch::arch::aarch64::V0 + 2 * RegisterIndex::from(number),
        lanewise(LaneOp::MulCarryless, 64, x.clone(), y.clone()),
        lanewise(LaneOp::MulHighCarryless, 64, x, y),
    ))
}

/// The high half of twice the product of two signed scalars, rounded where asked and held
/// at the largest number: its slot, its width and its value.
fn scalar_multiply_high(ins: &Instruction) -> Option<(RegisterIndex, u16, Expr)> {
    use a64::Opcode as O;
    let ops = ins.operands;
    let rounded = match ins.opcode {
        O::SQDMULH => false,
        O::SQRDMULH => true,
        _ => return None,
    };
    let (slot, bits) = simd(ops[0]).filter(|(_, bits)| matches!(bits, 16 | 32))?;
    let source = |operand| {
        let value = match operand {
            Operand::SIMDRegister(..) => Expr::reg(simd(operand)?.0, 64),
            lane => source_halves(lane)?.0,
        };
        Some(Expr::SignExtend {
            value: Box::new(value),
            width: (bits / 8) as u8,
        })
    };
    let lost = u32::from(bits) - 1;
    let mut product = Expr::op(BinOp::Mul, 64, source(ops[1])?, source(ops[2])?);
    if rounded {
        product = Expr::op(BinOp::Add, 64, product, Expr::number(1 << (lost - 1)));
    }
    let high = Expr::op(BinOp::Sar, 64, product, Expr::number(lost.into()));
    let largest = Expr::number(mask(lost));
    let held = Expr::select(Cond::Gt, 64, high.clone(), largest.clone(), largest, high);
    Some((slot, bits, held))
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
                doubling_multiply_high(bits, x, y, rounded).0
            })
        }
        O::SQRDMLAH | O::SQRDMLSH if matches!(bits, 16 | 32) => {
            let subtract = ins.opcode == O::SQRDMLSH;
            let old = dest.halves();
            let (x, y) = (first()?, source_halves(ops[2])?);
            (
                accumulated_high(bits, old.0, x.0, y.0, subtract),
                accumulated_high(bits, old.1, x.1, y.1, subtract),
            )
        }
        O::SUQADD | O::USQADD => {
            let signed = ins.opcode == O::SUQADD;
            by_halves(dest.halves(), first()?, |old, x| {
                mixed_sum(bits, old, x, signed)
            })
        }
        O::SQSHL | O::UQSHL | O::SQSHLU if let Some(count) = immediate(ops[2]) => {
            let limits = (ins.opcode != O::UQSHL, ins.opcode != O::SQSHL);
            both(first()?, |x| held_left(bits, count as u8, x, limits).0)
        }
        O::SQSHL | O::UQSHL | O::SQRSHL | O::UQRSHL => {
            let signed = matches!(ins.opcode, O::SQSHL | O::SQRSHL);
            let round = matches!(ins.opcode, O::SQRSHL | O::UQRSHL);
            by_halves(first()?, vector(ops[2])?.halves(), |x, count| {
                held_shift(bits, x, count, (signed, round)).0
            })
        }
        O::SRSHL | O::URSHL => by_halves(first()?, vector(ops[2])?.halves(), |x, count| {
            variable_shift(bits, x, count, (ins.opcode == O::SRSHL, true))
        }),
        O::CMLT | O::CMLE => {
            let op = if ins.opcode == O::CMLT {
                LaneOp::GreaterSigned
            } else {
                LaneOp::GreaterEqualSigned
            };
            both(first()?, |x| lanewise(op, bits, Expr::number(0), x))
        }
        // All ones where the lanes share a set bit.
        O::CMTST => by_halves(first()?, vector(ops[2])?.halves(), |x, y| {
            let shared = Expr::bin(BinOp::And, x, y);
            complement(lanewise(LaneOp::Equal, bits, shared, Expr::number(0)))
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
        opcode
            if bits < 64
                && let Some((of, signed)) = halving(opcode) =>
        {
            by_halves(first()?, vector(ops[2])?.halves(), |x, y| {
                halved(of, bits, signed, x, y)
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
        O::SLI | O::SRI => {
            let count = immediate(ops[2])?;
            let op = if ins.opcode == O::SLI {
                LaneOp::ShiftLeft
            } else {
                LaneOp::ShiftRight
            };
            by_halves(dest.halves(), first()?, |old, x| {
                inserted(op, bits, x, count, old)
            })
        }
        _ => return None,
    })
}

/// What an instruction halves, and whether its lanes are signed.
fn halving(opcode: a64::Opcode) -> Option<(Halving, bool)> {
    use a64::Opcode as O;
    Some(match opcode {
        O::SHADD => (Halving::Sum, true),
        O::UHADD => (Halving::Sum, false),
        O::SRHADD => (Halving::RoundedSum, true),
        O::SHSUB => (Halving::Difference, true),
        O::UHSUB => (Halving::Difference, false),
        _ => return None,
    })
}

fn of_one_lane(opcode: a64::Opcode, bits: u8, x: Expr) -> Expr {
    use a64::Opcode as O;
    let counted = |op, x| lanewise(op, bits, x, Expr::number(0));
    match opcode {
        O::NEG => negated(LaneOp::Sub, bits, x),
        O::ABS => absolute(LaneOp::Sub, bits, x),
        O::SQNEG => negated(LaneOp::SubSaturatingSigned, bits, x),
        O::SQABS => absolute(LaneOp::SubSaturatingSigned, bits, x),
        O::CNT => counted(LaneOp::PopCount, x),
        O::CLZ => counted(LaneOp::CountLeadingZeros, x),
        _ => leading_signs(bits, x),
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
        let half = |x: &Expr| {
            let (low, upper) = widened(x.clone(), 8, signed);
            if high { upper } else { low }
        };
        let products = lanewise(LaneOp::Mul, 16, half(&x), half(&y));
        let op = Operation::SumLanesLong { bits: 16, signed };
        Expr::apply(op, vec![products, Expr::number(0)])
    };
    Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::And, sum(false), Expr::number(mask(32))),
        Expr::bin(BinOp::Shl, sum(true), Expr::number(32)),
    )
}

/// Operations on whole halves, whatever the lanes.
fn bitwise(ins: &Instruction, dest: Vector) -> Option<Halves> {
    use a64::Opcode as O;
    let ops = ins.operands;
    let immediate = match ops[1] {
        Operand::ImmShift(..) | Operand::ImmShiftMSL(..) => {
            let lane = immediate_lane(ops[1], false, dest.bits)?;
            Some(Expr::number(replicated(lane, dest.bits)))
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
        O::BSL => (selected(old.0, a.0, b.0), selected(old.1, a.1, b.1)),
        O::BIT => (selected(b.0, a.0, old.0), selected(b.1, a.1, old.1)),
        O::BIF => (selected(b.0, old.0, a.0), selected(b.1, old.1, a.1)),
        _ => return None,
    })
}

/// A scalar from all lanes of a vector: its slot, its width and its value.
fn across(ins: &Instruction) -> Option<(RegisterIndex, u16, Expr)> {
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
                let upper = Expr::bin(BinOp::Shr, extreme.clone(), Expr::number(shift.into()));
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
    let extended = |(low, high): Halves, upper, signed| {
        widened(if upper { high } else { low }, wide / 2, signed)
    };
    let accumulate = |op, value| {
        by_halves(dest.halves(), value, |all, lane| {
            lanewise(op, wide, all, lane)
        })
    };
    // Both sources extended, or for the wide forms only the second.
    if let Some((form, signed, upper)) = widening(ins.opcode) {
        use Widening as W;
        let extend = |source| extended(source, upper, signed);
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
            W::MulDouble | W::MulDoubleAdd | W::MulDoubleSub => {
                doubled(wide, lanewise(LaneOp::Mul, wide, x, y)).0
            }
            // The low half of the wide product is all of the narrow one.
            W::MulCarryless => lanewise(LaneOp::MulCarryless, wide, x, y),
        });
        return Some(match form {
            W::MulAdd | W::AbsoluteDifferenceAdd => accumulate(LaneOp::Add, value),
            W::MulSub => accumulate(LaneOp::Sub, value),
            W::MulDoubleAdd => accumulate(LaneOp::AddSaturatingSigned, value),
            W::MulDoubleSub => accumulate(LaneOp::SubSaturatingSigned, value),
            _ => value,
        });
    }
    Some(match ins.opcode {
        O::SSHLL | O::SSHLL2 | O::USHLL | O::USHLL2 | O::SHLL | O::SHLL2 => {
            let count = immediate(ops[2])?;
            let upper = matches!(ins.opcode, O::SSHLL2 | O::USHLL2 | O::SHLL2);
            let signed = matches!(ins.opcode, O::SSHLL | O::SSHLL2);
            let value = extended(vector(ops[1])?.halves(), upper, signed);
            if count == 0 {
                value
            } else {
                both(value, |x| lane_shift(LaneOp::ShiftLeft, wide, x, count))
            }
        }
        // The sums of neighbouring lanes, each extended.
        O::SADDLP | O::UADDLP | O::SADALP | O::UADALP => {
            let signed = matches!(ins.opcode, O::SADDLP | O::SADALP);
            let sums = both(vector(ops[1])?.halves(), |x| {
                neighbours_added(wide, x, signed)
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

/// The lanes of the source, or of what is done with it first, at half their width.
fn narrow(ins: &Instruction, before: Before, form: Narrowing) -> Option<Expr> {
    let ops = ins.operands;
    let source = vector(ops[1])?;
    let wide = source.bits;
    let value = match before {
        Before::Nothing => source.halves(),
        Before::Shift { signed, rounded } => {
            let count = immediate(ops[2])?;
            both(source.halves(), |x| {
                shifted_right(wide, x, count, (signed, rounded))
            })
        }
        Before::High { op, rounded } => {
            by_halves(source.halves(), vector(ops[2])?.halves(), |x, y| {
                high_half(op, wide, x, y, rounded)
            })
        }
    };
    Some(match form {
        Narrowing::Truncate => narrowed(value, wide),
        Narrowing::SaturateSigned { unsigned } => held_narrow(value, wide, (true, unsigned)),
        Narrowing::SaturateUnsigned => held_narrow(value, wide, (false, true)),
    })
}

/// Lanes of the sources moved to other places, or combined with those they meet there.
fn permuted(ins: &Instruction, dest: Vector) -> Option<Halves> {
    use a64::Opcode as O;
    let ops = ins.operands;
    let Vector { full, bits, .. } = dest;
    let zero = || Expr::number(0);
    let reversed = |within| {
        Some(both(vector(ops[1])?.halves(), |half| {
            reverse_lanes(half, bits, within)
        }))
    };
    match ins.opcode {
        O::REV16 => return reversed(16),
        O::REV32 => return reversed(32),
        O::REV64 => return reversed(64),
        O::RBIT => {
            return Some(both(vector(ops[1])?.halves(), |half| {
                Expr::apply(Operation::ReverseBits(64), vec![reverse_lanes(half, 8, 64)])
            }));
        }
        O::TBL | O::TBX => {
            let Operand::SIMDRegisterGroup(_, first, _, count @ 1..=4) = ops[1] else {
                return None;
            };
            let table = (0..2 * RegisterIndex::from(count))
                .map(|part| {
                    let number = (RegisterIndex::from(first) + part / 2) % 32;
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
            let (low, high) = interleaved(x, y, bits);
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
        O::TRN1 | O::TRN2 => by_halves(a, b, |x, y| {
            let (even, odd) = transposed(x, y, bits);
            if ins.opcode == O::TRN1 { even } else { odd }
        }),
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
                Expr::number(0),
                Expr::number(0),
            ],
        )
    };
    Some((half(false), half(true)))
}

/// A step of a hash or a mix of whole registers: the slot it writes and its halves.
fn hashed(lifter: &mut Lifter, ins: &Instruction) -> Option<(RegisterIndex, Pair)> {
    use a64::Opcode as O;
    let slot = |index: usize| match ins.operands[index] {
        Operand::SIMDRegisterElements(_, number, _) | Operand::SIMDRegister(_, number) => {
            Some(vlk_arch::arch::aarch64::V0 + 2 * RegisterIndex::from(number))
        }
        _ => None,
    };
    let source = |index| slot(index).map(|slot| [slot, slot + 1].map(|half| Expr::reg(half, 64)));
    let rounds = |function| {
        let [e, _] = source(1)?;
        Some(sha1_rounds(function, source(0)?, e, source(2)?))
    };
    let result = match ins.opcode {
        O::SHA1C => rounds(Sha1Function::Choose)?,
        O::SHA1P => rounds(Sha1Function::Parity)?,
        O::SHA1M => rounds(Sha1Function::Majority)?,
        O::SHA1H => {
            let [e, _] = source(1)?;
            let e = rotated(32, e, 30);
            [
                Expr::bin(BinOp::And, e, Expr::number(mask(32))),
                Expr::number(0),
            ]
        }
        O::SHA1SU0 => {
            let ([a, b], [c, _], [x, y]) = (source(0)?, source(1)?, source(2)?);
            [xor(xor(b.clone(), a), x), xor(xor(c, b), y)]
        }
        // The last word also takes the first one of the result, rotated once more.
        O::SHA1SU1 => {
            let ([a, b], words) = (source(0)?, source(1)?);
            let first = xor(a, window(&words, 32));
            let carried = Expr::bin(BinOp::Shl, rotated(32, first.clone(), 2), Expr::number(32));
            let last = rotated(32, xor(b, window(&words, 96)), 1);
            [rotated(32, first, 1), xor(last, carried)]
        }
        O::SHA256H => sha256_rounds([source(0)?, source(1)?], &source(2)?, [0, 1]),
        O::SHA256H2 => sha256_rounds([source(1)?, source(0)?], &source(2)?, [2, 3]),
        O::SHA256SU0 => {
            let [next, _] = source(1)?;
            sha256_first(source(0)?, next)
        }
        O::SHA256SU1 => {
            let ([a, b], [x, y], [low, high]) = (source(0)?, source(1)?, source(2)?);
            let parts = [x, y, low];
            let sums = [sum(a, window(&parts, 32)), sum(b, window(&parts, 96))];
            sha256_second(sums, &high, |value| value)
        }
        O::SHA512H => {
            let ([a, b], [f, g], [d, e]) = (source(0)?, source(1)?, source(2)?);
            let high = lifter.hold(sha512_chosen(&e, f.clone(), g, b));
            let next = Expr::bin(BinOp::Add, high.clone(), d);
            [sha512_chosen(&next, e, f, a), high]
        }
        O::SHA512H2 => {
            let ([x, y], [c, _], [a, b]) = (source(0)?, source(1)?, source(2)?);
            let high = lifter.hold(sha512_majority(&a, b.clone(), c, y));
            [sha512_majority(&high, a, b, x), high]
        }
        O::SHA512SU0 => {
            let ([a, b], [next, _]) = (source(0)?, source(1)?);
            [
                sha512_scheduled(a, &b, false),
                sha512_scheduled(b, &next, false),
            ]
        }
        O::SHA512SU1 => {
            let ([a, b], [x, y], [c, d]) = (source(0)?, source(1)?, source(2)?);
            [(a, x, c), (b, y, d)].map(|(old, before, word)| {
                Expr::bin(BinOp::Add, sha512_scheduled(old, &before, true), word)
            })
        }
        O::EOR3 | O::BCAX | O::RAX1 | O::XAR => {
            let ([a, b], [c, d]) = (source(1)?, source(2)?);
            let third = source(3);
            let third = |half: usize| third.as_ref().map(|halves| halves[half].clone());
            let combined = |half, x, y| {
                Some(match (ins.opcode, ins.operands[3]) {
                    (O::EOR3, _) => xor(xor(x, y), third(half)?),
                    (O::BCAX, _) => xor(x, Expr::bin(BinOp::And, y, complement(third(half)?))),
                    (O::RAX1, _) => xor(x, rotated(64, y, 1)),
                    (_, Operand::Imm16(count)) => {
                        rotated(64, xor(x, y), 64 - u64::from(count % 64))
                    }
                    _ => return None,
                })
            };
            [combined(0, a, c)?, combined(1, b, d)?]
        }
        _ => return None,
    };
    Some((slot(0)?, result))
}
