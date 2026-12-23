//! Packed floating-point operations and conversions.

use iced_x86::OpCodeTableKind;

use super::super::{
    BinOp, Cond, Expr, Instruction, Lifter, Mnemonic, OpKind, Operation, Precision,
};
use super::form::{Form, lane, packed};
use crate::lift::lanes::{complement, lanewise};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{Limit, Rounding, Unrepresentable};

fn bits_of(precision: Precision) -> u32 {
    precision.bits().into()
}

fn arithmetic(mnemonic: Mnemonic) -> Option<Operation> {
    use Mnemonic::*;
    use Precision::{Double, Single};
    Some(match mnemonic {
        Addpd | Vaddpd => Operation::FloatAdd(Double),
        Addps | Vaddps => Operation::FloatAdd(Single),
        Subpd | Vsubpd => Operation::FloatSub(Double),
        Subps | Vsubps => Operation::FloatSub(Single),
        Mulpd | Vmulpd => Operation::FloatMul(Double),
        Mulps | Vmulps => Operation::FloatMul(Single),
        Divpd | Vdivpd => Operation::FloatDiv(Double),
        Divps | Vdivps => Operation::FloatDiv(Single),
        _ => return None,
    })
}

/// The first of two floats where it is strictly smaller, or larger, and else the
/// second, as where one is a NaN or both are zeros.
pub(in super::super) fn extreme(precision: Precision, larger: bool, a: Expr, b: Expr) -> Expr {
    let order = if larger {
        vec![b.clone(), a.clone()]
    } else {
        vec![a.clone(), b.clone()]
    };
    Expr::Select {
        cond: Cond::Ne,
        lhs: Box::new(Expr::apply(Operation::FloatLess(precision), order)),
        rhs: Box::new(Expr::constant(0)),
        then: Box::new(a),
        els: Box::new(b),
    }
}

/// One where the relation `predicate` names holds between two floats, zero elsewhere;
/// none for a predicate the encoding does not have. The predicates past 15 differ from
/// those before only in the exceptions they raise.
pub(in super::super) fn compared(
    precision: Precision,
    predicate: u8,
    a: Expr,
    b: Expr,
) -> Option<Expr> {
    let apply = |op: fn(Precision) -> Operation, args| Expr::apply(op(precision), args);
    let equal = |a, b| apply(Operation::FloatEqual, vec![a, b]);
    let less = |a, b| apply(Operation::FloatLess, vec![a, b]);
    let less_equal = |a, b| apply(Operation::FloatLessEqual, vec![a, b]);
    let unordered = |a, b| apply(Operation::FloatUnordered, vec![a, b]);
    let inverted = |value| Expr::bin(BinOp::Xor, value, Expr::constant(1));
    let either = |x, y| Expr::bin(BinOp::Or, x, y);
    Some(match predicate & 15 {
        _ if predicate > 31 => return None,
        0 => equal(a, b),
        1 => less(a, b),
        2 => less_equal(a, b),
        3 => unordered(a, b),
        4 => inverted(equal(a, b)),
        5 => inverted(less(a, b)),
        6 => inverted(less_equal(a, b)),
        7 => inverted(unordered(a, b)),
        8 => either(equal(a.clone(), b.clone()), unordered(a, b)),
        9 => inverted(less_equal(b, a)),
        10 => inverted(less(b, a)),
        11 => Expr::constant(0),
        12 => inverted(either(equal(a.clone(), b.clone()), unordered(a, b))),
        13 => less_equal(b, a),
        14 => less(b, a),
        _ => Expr::constant(1),
    })
}

/// A product added to an addend, rounded once, with either negated.
pub(in super::super) struct FusedMultiply {
    pub(in super::super) precision: Precision,
    pub(in super::super) scalar: bool,
    negated_product: bool,
    /// Whether the addend is subtracted in the even lanes, and in the odd ones.
    subtracted: [bool; 2],
    /// The operands multiplied, and the one added.
    operands: [u32; 3],
}

impl FusedMultiply {
    /// The instructions fill two rows of the opcode table for each order of the
    /// operands, which the low four bits tell apart.
    pub(in super::super) fn of(ins: &Instruction) -> Option<Self> {
        let code = ins.code().op_code();
        let (opcode, kind) = (code.op_code(), code.op_code() & 15);
        if code.table() != OpCodeTableKind::T0F38
            || ins.op_count() != 3
            || !matches!(opcode, 0x96..=0xbf)
            || kind < 6
            || !format!("{:?}", ins.mnemonic()).starts_with("Vf")
        {
            return None;
        }
        Some(Self {
            precision: if code.w() == 1 {
                Precision::Double
            } else {
                Precision::Single
            },
            scalar: kind >= 8 && kind & 1 == 1,
            negated_product: kind >= 12,
            subtracted: match kind {
                6 => [true, false],
                7 => [false, true],
                _ => [kind & 2 != 0; 2],
            },
            operands: match opcode >> 4 {
                9 => [0, 2, 1],
                10 => [1, 0, 2],
                _ => [1, 2, 0],
            },
        })
    }

    pub(in super::super) fn read(
        &self,
        read: impl Fn(u32) -> Option<Vec<Expr>>,
    ) -> Option<[Vec<Expr>; 3]> {
        let [a, b, c] = self.operands;
        Some([read(a)?, read(b)?, read(c)?])
    }

    pub(in super::super) fn value(&self, index: usize, [a, b, c]: [Expr; 3]) -> Expr {
        let negated = |value, negate| {
            if negate {
                Expr::apply(Operation::FloatNegate(self.precision), vec![value])
            } else {
                value
            }
        };
        Expr::apply(
            Operation::FloatMulAdd(self.precision),
            vec![
                negated(a, self.negated_product),
                b,
                negated(c, self.subtracted[index & 1]),
            ],
        )
    }
}

/// `f` of the lanes at each place of the sources.
fn each<const N: usize>(
    sources: [Vec<Expr>; N],
    bits: u32,
    f: impl Fn(usize, [Expr; N]) -> Expr,
) -> Vec<Expr> {
    let count = sources.first().map_or(0, Vec::len) * (64 / bits) as usize;
    let lanes = (0..count)
        .map(|index| {
            f(
                index,
                std::array::from_fn(|n| lane(&sources[n], index, bits)),
            )
        })
        .collect();
    packed(lanes, bits)
}

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    use Mnemonic::*;
    use Precision::{Double, Single};
    let ins = form.ins;
    let mnemonic = ins.mnemonic();
    if let Some(op) = arithmetic(mnemonic) {
        let bits = bits_of(op.result_precision()?);
        let (a, b) = form.sources()?;
        let values = each([a, b], bits, |_, args| Expr::apply(op, args.to_vec()));
        return form.write(lifter, values, bits);
    }
    if let Some(fused) = FusedMultiply::of(ins).filter(|fused| !fused.scalar) {
        let bits = bits_of(fused.precision);
        let sources = fused.read(|index| form.read(index))?;
        let values = each(sources, bits, |index, args| fused.value(index, args));
        return form.write(lifter, values, bits);
    }
    let (values, bits) = match mnemonic {
        Sqrtpd | Vsqrtpd | Sqrtps | Vsqrtps => {
            let precision = if matches!(mnemonic, Sqrtps | Vsqrtps) {
                Single
            } else {
                Double
            };
            let bits = bits_of(precision);
            let op = Operation::FloatSqrt(precision);
            let values = each([form.read(1)?], bits, |_, args| {
                Expr::apply(op, args.to_vec())
            });
            (values, bits)
        }
        Maxpd | Vmaxpd | Minpd | Vminpd | Maxps | Vmaxps | Minps | Vminps => {
            let precision = if matches!(mnemonic, Maxps | Vmaxps | Minps | Vminps) {
                Single
            } else {
                Double
            };
            let larger = matches!(mnemonic, Maxpd | Vmaxpd | Maxps | Vmaxps);
            let bits = bits_of(precision);
            let (a, b) = form.sources()?;
            let values = each([a, b], bits, |_, [a, b]| extreme(precision, larger, a, b));
            (values, bits)
        }
        Cmppd | Vcmppd | Cmpps | Vcmpps => {
            let precision = if matches!(mnemonic, Cmpps | Vcmpps) {
                Single
            } else {
                Double
            };
            let bits = bits_of(precision);
            let (a, b) = form.sources()?;
            let predicate = ins.immediate8();
            compared(precision, predicate, Expr::constant(0), Expr::constant(0))?;
            let values = each([a, b], bits, |_, [a, b]| {
                let holds = compared(precision, predicate, a, b).unwrap_or(Expr::constant(0));
                Expr::bin(BinOp::Mul, holds, Expr::constant(mask(bits)))
            });
            (values, bits)
        }
        Roundpd | Vroundpd | Roundps | Vroundps => {
            let precision = if matches!(mnemonic, Roundps | Vroundps) {
                Single
            } else {
                Double
            };
            let bits = bits_of(precision);
            let op = Operation::FloatRound(precision, rounding(ins.immediate8()));
            let values = each([form.read(1)?], bits, |_, args| {
                Expr::apply(op, args.to_vec())
            });
            (values, bits)
        }
        Addsubpd | Vaddsubpd | Addsubps | Vaddsubps => {
            let precision = if matches!(mnemonic, Addsubps | Vaddsubps) {
                Single
            } else {
                Double
            };
            let bits = bits_of(precision);
            let (a, b) = form.sources()?;
            let values = each([a, b], bits, |index, args| {
                let op = if index & 1 == 0 {
                    Operation::FloatSub(precision)
                } else {
                    Operation::FloatAdd(precision)
                };
                Expr::apply(op, args.to_vec())
            });
            (values, bits)
        }
        // Neighbours of each 128-bit lane combined, the first source's results low.
        Haddpd | Vhaddpd | Hsubpd | Vhsubpd | Haddps | Vhaddps | Hsubps | Vhsubps => {
            let precision = if matches!(mnemonic, Haddps | Vhaddps | Hsubps | Vhsubps) {
                Single
            } else {
                Double
            };
            let bits = bits_of(precision);
            let op = if matches!(mnemonic, Haddpd | Vhaddpd | Haddps | Vhaddps) {
                Operation::FloatAdd(precision)
            } else {
                Operation::FloatSub(precision)
            };
            let (a, b) = form.sources()?;
            let mut lanes = Vec::new();
            for (a, b) in a.chunks(2).zip(b.chunks(2)) {
                for source in [a, b] {
                    for index in (0..(128 / bits) as usize).step_by(2) {
                        let pair = vec![lane(source, index, bits), lane(source, index + 1, bits)];
                        lanes.push(Expr::apply(op, pair));
                    }
                }
            }
            (packed(lanes, bits), bits)
        }
        Blendvps | Vblendvps | Blendvpd | Vblendvpd | Pblendvb | Vpblendvb => {
            let bits: u8 = match mnemonic {
                Blendvps | Vblendvps => 32,
                Blendvpd | Vblendvpd => 64,
                _ => 8,
            };
            // The legacy forms are chosen for by xmm0.
            let chosen = if form.legacy() {
                [0, 1]
                    .map(|part| Expr::reg(vlk_arch::arch::x86::XMM0 + part, 64))
                    .to_vec()
            } else {
                form.read(3)?
            };
            let (a, b) = form.sources()?;
            (blended(a, b, chosen, bits), bits.into())
        }
        Blendps | Vblendps | Blendpd | Vblendpd | Pblendw | Vpblendw | Vpblendd => {
            let bits = match mnemonic {
                Blendpd | Vblendpd => 64,
                Pblendw | Vpblendw => 16,
                _ => 32,
            };
            let (a, b) = form.sources()?;
            // The eight bits of `pblendw` choose in every 128-bit lane.
            let place = |index| if bits == 16 { index % 8 } else { index };
            let values = each([a, b], bits, |index, [a, b]| {
                if ins.immediate8() >> place(index) & 1 == 0 {
                    a
                } else {
                    b
                }
            });
            (values, bits)
        }
        _ => return convert(form, lifter),
    };
    form.write(lifter, values, bits)
}

/// The lanes of `b` where the top bit of the same lane of `chosen` is set, of `a` elsewhere.
fn blended(a: Vec<Expr>, b: Vec<Expr>, chosen: Vec<Expr>, bits: u8) -> Vec<Expr> {
    a.into_iter()
        .zip(b)
        .zip(chosen)
        .map(|((a, b), chosen)| {
            let every = lanewise(
                vlk_ir::ir::LaneOp::ShiftRightSigned,
                bits,
                chosen,
                Expr::constant(u64::from(bits) - 1),
            );
            Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::And, b, every.clone()),
                Expr::bin(BinOp::And, a, complement(every)),
            )
        })
        .collect()
}

/// The rounding an immediate names, or with bit 2 the current mode's.
pub(in super::super) fn rounding(immediate: u8) -> Rounding {
    match immediate & 7 {
        1 => Rounding::Down,
        2 => Rounding::Up,
        3 => Rounding::TowardZero,
        _ => Rounding::NearestEven,
    }
}

pub(in super::super) fn to_integer(from: Precision, bits: u8, truncate: bool) -> Operation {
    Operation::FloatToInt {
        signed: true,
        bits,
        from,
        invalid: Unrepresentable::constant(Limit::Least),
        rounding: if truncate {
            Rounding::TowardZero
        } else {
            Rounding::NearestEven
        },
    }
}

fn convert(form: &Form, lifter: &mut Lifter) -> Option<()> {
    use Mnemonic::*;
    use Precision::{Double, Single};
    let to_float = |to| Operation::IntToFloat {
        signed: true,
        bits: 32,
        to,
    };
    // The width of the lanes read and of those written.
    let (op, from, to) = match form.ins.mnemonic() {
        Cvtdq2ps | Vcvtdq2ps => (to_float(Single), 32, 32),
        Cvtps2dq | Vcvtps2dq => (to_integer(Single, 32, false), 32, 32),
        Cvttps2dq | Vcvttps2dq => (to_integer(Single, 32, true), 32, 32),
        Cvtdq2pd | Vcvtdq2pd => (to_float(Double), 32, 64),
        Cvtps2pd | Vcvtps2pd => {
            let (from, to) = (Single, Double);
            (Operation::FloatConvert { from, to }, 32, 64)
        }
        Cvtpd2ps | Vcvtpd2ps => {
            let (from, to) = (Double, Single);
            (Operation::FloatConvert { from, to }, 64, 32)
        }
        Cvtpd2dq | Vcvtpd2dq => (to_integer(Double, 32, false), 64, 32),
        Cvttpd2dq | Vcvttpd2dq => (to_integer(Double, 32, true), 64, 32),
        _ => return None,
    };
    if from <= to {
        let source = form.read_parts(1, form.parts * from as usize / to as usize)?;
        let values = each_lane(source, op, from, to);
        return form.write(lifter, values, to);
    }
    // Half as many bits; what is left of an xmm register is cleared, whatever its lanes'
    // bits of an opmask.
    let parts = match form.ins.op1_kind() {
        OpKind::Memory if form.ins.is_broadcast() => return None,
        _ => form.length(1)?,
    };
    let mut values = each_lane(form.read_parts(1, parts)?, op, from, to);
    if values.len() == 1 {
        if form.mask.is_some() {
            return None;
        }
        values.push(Expr::constant(0));
    }
    form.write(lifter, values, to)
}

fn each_lane(source: Vec<Expr>, op: Operation, from: u32, to: u32) -> Vec<Expr> {
    let lanes = (0..source.len() * (64 / from) as usize)
        .map(|index| Expr::apply(op, vec![lane(&source, index, from)]))
        .collect();
    packed(lanes, to)
}
