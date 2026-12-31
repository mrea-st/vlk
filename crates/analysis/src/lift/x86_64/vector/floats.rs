//! Packed floating-point operations and conversions.

use iced_x86::{Instruction, MandatoryPrefix, MemorySize, OpCodeTableKind, OpKind};

use super::super::{BinOp, Cond, Expr, Lifter, Mnemonic, Operation, Precision};
use super::form::{Form, lane, length, packed};
use crate::lift::lanes::{complement, computed_as, computed_from, lanewise, replicate};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{Limit, Rounding, Unrepresentable};

/// The floats an instruction works on: those its last source holds where it is in memory.
#[derive(Clone, Copy)]
pub(in super::super) struct Floats {
    /// The width of each.
    pub(in super::super) bits: u32,
    /// Whether it works on the lowest one alone.
    pub(super) scalar: bool,
}

impl Floats {
    pub(in super::super) fn of(ins: &Instruction) -> Option<Self> {
        let size = ins.code().op_code().memory_size();
        let bits = match size.element_type() {
            MemorySize::Float16 => 16,
            MemorySize::Float32 => 32,
            MemorySize::Float64 => 64,
            _ => return None,
        };
        Some(Self {
            bits,
            scalar: !size.is_packed(),
        })
    }

    /// The one float a scalar instruction works on.
    pub(in super::super) fn scalar(ins: &Instruction) -> Option<Self> {
        Self::of(ins).filter(|floats| floats.scalar)
    }

    /// What they are computed in: halves as doubles.
    pub(in super::super) fn precision(self) -> Precision {
        match self.bits {
            32 => Precision::Single,
            _ => Precision::Double,
        }
    }

    /// `f` of the lanes, in the format they are computed in.
    pub(in super::super) fn through(
        self,
        rounding: Rounding,
        lanes: Vec<Expr>,
        f: impl FnOnce(Vec<Expr>) -> Expr,
    ) -> Expr {
        computed_from(self.bits, f(computed_as(self.bits, lanes)), rounding)
    }

    pub(in super::super) fn apply(
        self,
        op: Operation,
        rounding: Rounding,
        lanes: Vec<Expr>,
    ) -> Expr {
        self.through(rounding, lanes, |args| {
            Expr::apply(op.rounded(rounding), args)
        })
    }
}

fn arithmetic(mnemonic: Mnemonic, precision: Precision) -> Option<Operation> {
    use Mnemonic::*;
    Some(match mnemonic {
        Addpd | Vaddpd | Addps | Vaddps | Vaddph => Operation::FloatAdd(precision),
        Subpd | Vsubpd | Subps | Vsubps | Vsubph => Operation::FloatSub(precision),
        Mulpd | Vmulpd | Mulps | Vmulps | Vmulph => Operation::FloatMul(precision),
        Divpd | Vdivpd | Divps | Vdivps | Vdivph => Operation::FloatDiv(precision),
        Vscalefpd | Vscalefps | Vscalefph => Operation::FloatScale(precision),
        _ => return None,
    })
}

/// The first of two floats where it is strictly smaller, or larger, and else the
/// second, as where one is a NaN or both are zeros.
pub(in super::super) fn extreme(floats: Floats, larger: bool, a: Expr, b: Expr) -> Expr {
    let mut order = computed_as(floats.bits, vec![a.clone(), b.clone()]);
    if larger {
        order.reverse();
    }
    Expr::select(
        Cond::Ne,
        64,
        Expr::apply(Operation::FloatLess(floats.precision()), order),
        Expr::number(0),
        a,
        b,
    )
}

/// One where the relation `predicate` names holds between two floats, zero elsewhere;
/// none for a predicate the encoding does not have. The predicates past 15 differ from
/// those before only in the exceptions they raise.
pub(in super::super) fn compared(floats: Floats, predicate: u8, a: Expr, b: Expr) -> Option<Expr> {
    let apply = |op: fn(Precision) -> Operation, lanes| {
        Expr::apply(op(floats.precision()), computed_as(floats.bits, lanes))
    };
    let equal = |a, b| apply(Operation::FloatEqual, vec![a, b]);
    let less = |a, b| apply(Operation::FloatLess, vec![a, b]);
    let less_equal = |a, b| apply(Operation::FloatLessEqual, vec![a, b]);
    let unordered = |a, b| apply(Operation::FloatUnordered, vec![a, b]);
    let inverted = |value| Expr::bin(BinOp::Xor, value, Expr::number(1));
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
        11 => Expr::number(0),
        12 => inverted(either(equal(a.clone(), b.clone()), unordered(a, b))),
        13 => less_equal(b, a),
        14 => less(b, a),
        _ => Expr::number(1),
    })
}

/// A product added to an addend, rounded once, with either negated.
pub(in super::super) struct FusedMultiply {
    pub(in super::super) floats: Floats,
    rounding: Rounding,
    negated_product: bool,
    /// Whether the addend is subtracted in the even lanes, and in the odd ones.
    subtracted: [bool; 2],
    /// The operands multiplied, and the one added.
    operands: [u32; 3],
}

impl FusedMultiply {
    /// The instructions fill two rows of the opcode table for each order of the
    /// operands, which the low four bits tell apart.
    pub(in super::super) fn of(form: &Form, lifter: &Lifter) -> Option<Self> {
        let ins = form.ins;
        let code = ins.code().op_code();
        let (opcode, kind) = (code.op_code(), code.op_code() & 15);
        // Those on halves are in a table of their own at the same places.
        if !matches!(code.table(), OpCodeTableKind::T0F38 | OpCodeTableKind::MAP6)
            || code.mandatory_prefix() != MandatoryPrefix::P66
            || ins.op_count() != 3
            || !matches!(opcode, 0x96..=0xbf)
            || kind < 6
        {
            return None;
        }
        Some(Self {
            floats: Floats::of(ins)?,
            rounding: form.rounding(lifter),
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
        mut read: impl FnMut(u32) -> Option<Vec<Expr>>,
    ) -> Option<[Vec<Expr>; 3]> {
        let [a, b, c] = self.operands;
        Some([read(a)?, read(b)?, read(c)?])
    }

    pub(in super::super) fn scalar(&self) -> bool {
        self.floats.scalar
    }

    pub(in super::super) fn value(&self, index: usize, lanes: [Expr; 3]) -> Expr {
        let negated = (self.negated_product, self.subtracted[index & 1]);
        fused(self.floats, self.rounding, lanes, negated)
    }
}

/// The product of the first two added to the third, rounded once, the product or the addend
/// negated. A NaN among them keeps its sign.
pub(super) fn fused(
    floats: Floats,
    rounding: Rounding,
    lanes: [Expr; 3],
    (product, addend): (bool, bool),
) -> Expr {
    let precision = floats.precision();
    let negate = |value: &mut Expr| {
        let args = vec![std::mem::replace(value, Expr::number(0))];
        *value = Expr::apply(Operation::FloatNegateNumber(precision), args);
    };
    floats.through(rounding, lanes.to_vec(), |mut args| {
        if product {
            negate(&mut args[0]);
        }
        if addend {
            negate(&mut args[2]);
        }
        let op = Operation::FloatMulAdd(precision);
        Expr::apply(op.rounded(rounding), args)
    })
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
    let ins = form.ins;
    let mnemonic = ins.mnemonic();
    let floats = Floats::of(ins);
    if let Some(floats) = floats
        && let Some(op) = arithmetic(mnemonic, floats.precision())
    {
        let (a, b) = form.lane_sources(lifter, floats.bits)?;
        let rounding = form.rounding(lifter);
        let values = each([a, b], floats.bits, |_, args| {
            floats.apply(op, rounding, args.to_vec())
        });
        return form.write(lifter, values, floats.bits);
    }
    if let Some(fused) = FusedMultiply::of(form, lifter).filter(|fused| !fused.scalar()) {
        let bits = fused.floats.bits;
        let sources = fused.read(|index| form.read_each(lifter, index, bits))?;
        let values = each(sources, bits, |index, args| fused.value(index, args));
        return form.write(lifter, values, bits);
    }
    let (values, bits) = match mnemonic {
        Sqrtpd | Vsqrtpd | Sqrtps | Vsqrtps | Vsqrtph => {
            let floats = floats?;
            let bits = floats.bits;
            let op = Operation::FloatSqrt(floats.precision());
            let rounding = form.rounding(lifter);
            let values = each([form.read_each(lifter, 1, bits)?], bits, |_, args| {
                floats.apply(op, rounding, args.to_vec())
            });
            (values, bits)
        }
        Maxpd | Vmaxpd | Minpd | Vminpd | Maxps | Vmaxps | Minps | Vminps | Vmaxph | Vminph => {
            let floats = floats?;
            let larger = matches!(mnemonic, Maxpd | Vmaxpd | Maxps | Vmaxps | Vmaxph);
            let bits = floats.bits;
            let (a, b) = form.lane_sources(lifter, bits)?;
            let values = each([a, b], bits, |_, [a, b]| extreme(floats, larger, a, b));
            (values, bits)
        }
        Cmppd | Vcmppd | Cmpps | Vcmpps | Vcmpph => {
            let floats = floats?;
            let bits = floats.bits;
            let (a, b) = form.lane_sources(lifter, bits)?;
            let lanes = form.parts * (64 / bits) as usize;
            let holds: Option<Vec<Expr>> = (0..lanes)
                .map(|index| {
                    let [a, b] = [&a, &b].map(|source| lane(source, index, bits));
                    compared(floats, ins.immediate8(), a, b)
                })
                .collect();
            if ins.op0_register().is_k() {
                return form.write_bits(lifter, packed(holds?, 1).pop()?, lanes as u32);
            }
            let ones = |holds| Expr::bin(BinOp::Mul, holds, Expr::number(mask(bits)));
            (packed(holds?.into_iter().map(ones).collect(), bits), bits)
        }
        Vfpclasspd | Vfpclassps | Vfpclassph | Vfpclasssd | Vfpclassss | Vfpclasssh => {
            let floats = floats?;
            let bits = floats.bits;
            let lanes = if floats.scalar {
                1
            } else {
                form.parts * (64 / bits) as usize
            };
            let source = form.read_lanes(lifter, 1, lanes, bits)?;
            let holds = (0..lanes)
                .map(|index| classified(bits, ins.immediate8(), &lane(&source, index, bits)))
                .collect();
            return form.write_bits(lifter, packed(holds, 1).pop()?, lanes as u32);
        }
        Roundpd | Vroundpd | Roundps | Vroundps => {
            let floats = floats?;
            let bits = floats.bits;
            let op = Operation::FloatRound(floats.precision(), rounding(lifter, ins.immediate8()));
            let values = each([form.read_each(lifter, 1, bits)?], bits, |_, args| {
                Expr::apply(op, args.to_vec())
            });
            (values, bits)
        }
        Vrndscalepd | Vrndscaleps | Vrndscaleph => {
            let floats = floats?;
            let bits = floats.bits;
            let rounding = rounding(lifter, ins.immediate8());
            let values = each([form.read_each(lifter, 1, bits)?], bits, |_, args| {
                round_scaled(floats, rounding, ins.immediate8(), args.to_vec())
            });
            (values, bits)
        }
        Addsubpd | Vaddsubpd | Addsubps | Vaddsubps => {
            let floats = floats?;
            let bits = floats.bits;
            let (a, b) = form.sources()?;
            let rounding = form.rounding(lifter);
            let values = each([a, b], bits, |index, args| {
                let op = if index & 1 == 0 {
                    Operation::FloatSub(floats.precision())
                } else {
                    Operation::FloatAdd(floats.precision())
                };
                Expr::apply(op.rounded(rounding), args.to_vec())
            });
            (values, bits)
        }
        // Neighbours of each 128-bit lane combined, the first source's results low.
        Haddpd | Vhaddpd | Hsubpd | Vhsubpd | Haddps | Vhaddps | Hsubps | Vhsubps => {
            let floats = floats?;
            let bits = floats.bits;
            let op = if matches!(mnemonic, Haddpd | Vhaddpd | Haddps | Vhaddps) {
                Operation::FloatAdd(floats.precision())
            } else {
                Operation::FloatSub(floats.precision())
            };
            let op = form.rounded(lifter, op);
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

/// One where a float of `bits` is of a class that `chosen` has the bit of, zero elsewhere.
fn classified(bits: u32, chosen: u8, value: &Expr) -> Expr {
    let fraction = mask(match bits {
        16 => 10,
        32 => 23,
        _ => 52,
    });
    let magnitude = mask(bits - 1);
    let infinity = magnitude & !fraction;
    let quiet = infinity | (fraction + 1) >> 1;
    // Each class is a range of the bits below the sign, and has one bit in the immediate
    // for its positive and one for its negative floats.
    let classes = [
        (0x02, 0x04, 0, 0),
        (0x00, 0x40, 1, infinity - 1),
        (0x20, 0x20, 1, fraction),
        (0x08, 0x10, infinity, infinity),
        (0x80, 0x80, infinity + 1, quiet - 1),
        (0x01, 0x01, quiet, magnitude),
    ];
    let ranges = |negative: bool| {
        let mut ranges: Vec<(u64, u64)> = Vec::new();
        for (positive_bit, negative_bit, least, greatest) in classes {
            if chosen & if negative { negative_bit } else { positive_bit } == 0 {
                continue;
            }
            match ranges.last_mut() {
                Some((_, last)) if least <= *last + 1 => *last = greatest.max(*last),
                _ => ranges.push((least, greatest)),
            }
        }
        ranges
    };
    let within = |value: Expr, (least, greatest): (u64, u64), top: u64| {
        if least == greatest {
            Expr::holds(Cond::Eq, 64, value, Expr::number(least))
        } else if greatest == top {
            Expr::holds(Cond::Cs, 64, value, Expr::number(least))
        } else {
            let above = Expr::bin(BinOp::Sub, value, Expr::number(least));
            Expr::holds(Cond::Ls, 64, above, Expr::number(greatest - least))
        }
    };
    let (positive, negative) = (ranges(false), ranges(true));
    let sign = magnitude + 1;
    let either = positive.iter().filter(|range| negative.contains(range));
    let only_positive = positive.iter().filter(|range| !negative.contains(range));
    let only_negative = negative.iter().filter(|range| !positive.contains(range));
    either
        .map(|range| {
            let value = Expr::bin(BinOp::And, value.clone(), Expr::number(magnitude));
            within(value, *range, magnitude)
        })
        .chain(only_positive.map(|range| within(value.clone(), *range, mask(bits))))
        .chain(only_negative.map(|(least, greatest)| {
            within(value.clone(), (sign | least, sign | greatest), mask(bits))
        }))
        .reduce(|all, holds| Expr::bin(BinOp::Or, all, holds))
        .unwrap_or(Expr::number(0))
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
                Expr::number(u64::from(bits) - 1),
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
pub(in super::super) fn rounding(lifter: &Lifter, immediate: u8) -> Rounding {
    match immediate & 7 {
        0 => Rounding::NearestEven,
        1 => Rounding::Down,
        2 => Rounding::Up,
        3 => Rounding::TowardZero,
        _ => lifter.out.current_rounding(),
    }
}

/// A float rounded to as many bits after the point as the top half of the immediate says.
pub(in super::super) fn round_scaled(
    floats: Floats,
    rounding: Rounding,
    immediate: u8,
    lane: Vec<Expr>,
) -> Expr {
    floats.through(Rounding::NearestEven, lane, |mut args| {
        fraction_rounded(floats.precision(), rounding, immediate, args.remove(0))
    })
}

pub(super) fn fraction_rounded(
    precision: Precision,
    rounding: Rounding,
    immediate: u8,
    value: Expr,
) -> Expr {
    let round = Operation::FloatRound(precision, rounding);
    let digits = i32::from(immediate >> 4);
    if digits == 0 {
        return Expr::apply(round, vec![value]);
    }
    let times = |value, power| {
        let factor = match precision {
            Precision::Double => 2f64.powi(power).to_bits(),
            Precision::Single => 2f32.powi(power).to_bits().into(),
        };
        Expr::apply(
            Operation::FloatMul(precision),
            vec![value, Expr::number(factor)],
        )
    };
    let rounded = times(
        Expr::apply(round, vec![times(value.clone(), digits)]),
        -digits,
    );
    let infinity = match precision {
        Precision::Double => f64::INFINITY.to_bits(),
        Precision::Single => f32::INFINITY.to_bits().into(),
    };
    // A number whose multiple passes the range has no bits after the point.
    Expr::select(
        Cond::Eq,
        precision.bits(),
        Expr::apply(Operation::FloatAbs(precision), vec![rounded.clone()]),
        Expr::number(infinity),
        value,
        rounded,
    )
}

pub(in super::super) fn to_integer(
    from: Precision,
    signed: bool,
    bits: u8,
    rounding: Rounding,
) -> Operation {
    Operation::FloatToInt {
        signed,
        bits,
        from,
        invalid: Unrepresentable::constant(if signed {
            Limit::Least
        } else {
            Limit::Greatest
        }),
        rounding,
    }
}

/// The conversions between halves and integers, by way of doubles, which hold every half:
/// an integer that one does not hold is past the range of the halves whichever way it is
/// rounded. The operations and the widths of the lanes read and of those written.
fn half_by_double(form: &Form, lifter: &Lifter) -> Option<([Operation; 2], u32, u32)> {
    use Mnemonic::*;
    use Precision::Double;
    let to_half = |signed, bits: u8| {
        let to = Double;
        let half = form.rounded(lifter, Operation::FloatToHalf(Double));
        ([Operation::IntToFloat { signed, bits, to }, half], bits, 16)
    };
    let from_half = |signed, bits: u8, rounding| {
        let integer = to_integer(Double, signed, bits, rounding);
        (
            [
                Operation::HalfToFloat {
                    to: Double,
                    quiet: true,
                },
                integer,
            ],
            16,
            bits,
        )
    };
    let rounded = |signed, bits| from_half(signed, bits, form.rounding(lifter));
    let truncated = |signed, bits| from_half(signed, bits, Rounding::TowardZero);
    let (operations, from, to) = match form.ins.mnemonic() {
        Vcvtw2ph => to_half(true, 16),
        Vcvtuw2ph => to_half(false, 16),
        Vcvtdq2ph => to_half(true, 32),
        Vcvtudq2ph => to_half(false, 32),
        Vcvtqq2ph => to_half(true, 64),
        Vcvtuqq2ph => to_half(false, 64),
        Vcvtph2w => rounded(true, 16),
        Vcvttph2w => truncated(true, 16),
        Vcvtph2uw => rounded(false, 16),
        Vcvttph2uw => truncated(false, 16),
        Vcvtph2dq => rounded(true, 32),
        Vcvttph2dq => truncated(true, 32),
        Vcvtph2udq => rounded(false, 32),
        Vcvttph2udq => truncated(false, 32),
        Vcvtph2qq => rounded(true, 64),
        Vcvttph2qq => truncated(true, 64),
        Vcvtph2uqq => rounded(false, 64),
        Vcvttph2uqq => truncated(false, 64),
        _ => return None,
    };
    Some((operations, from.into(), to.into()))
}

/// Singles as halves, rounded as the immediate names, in a register or in memory.
fn to_halves(form: &Form, lifter: &mut Lifter) -> Option<()> {
    let op =
        Operation::FloatToHalf(Precision::Single).rounded(rounding(lifter, form.ins.immediate8()));
    let lanes = 2 * form.parts;
    let narrow = |value| Expr::apply(op, vec![value]);
    let values = each_lane(&form.read(1)?, lanes, narrow, 32, 16);
    if form.ins.op0_kind() == OpKind::Memory {
        form.store_lanes(lifter, values, (lanes, 16))
    } else {
        form.write(lifter, values, 16)
    }
}

fn convert(form: &Form, lifter: &mut Lifter) -> Option<()> {
    use Mnemonic::*;
    use Precision::{Double, Single};
    let to_float = |signed, bits, to| Operation::IntToFloat { signed, bits, to };
    let rounded = |from, signed, bits| to_integer(from, signed, bits, form.rounding(lifter));
    let truncated = |from, signed, bits| to_integer(from, signed, bits, Rounding::TowardZero);
    if form.ins.mnemonic() == Vcvtps2ph {
        return to_halves(form, lifter);
    }
    if let Some((operations, from, to)) = half_by_double(form, lifter) {
        return converted(form, lifter, |value| applied(&operations, value), from, to);
    }
    // The width of the lanes read and of those written.
    let (op, from, to) = match form.ins.mnemonic() {
        Cvtdq2ps | Vcvtdq2ps | Cvtpi2ps => (to_float(true, 32, Single), 32, 32),
        Vcvtudq2ps => (to_float(false, 32, Single), 32, 32),
        Vcvtqq2ps => (to_float(true, 64, Single), 64, 32),
        Vcvtuqq2ps => (to_float(false, 64, Single), 64, 32),
        Cvtdq2pd | Vcvtdq2pd | Cvtpi2pd => (to_float(true, 32, Double), 32, 64),
        Vcvtudq2pd => (to_float(false, 32, Double), 32, 64),
        Vcvtqq2pd => (to_float(true, 64, Double), 64, 64),
        Vcvtuqq2pd => (to_float(false, 64, Double), 64, 64),
        Cvtps2dq | Vcvtps2dq | Cvtps2pi => (rounded(Single, true, 32), 32, 32),
        Cvttps2dq | Vcvttps2dq | Cvttps2pi => (truncated(Single, true, 32), 32, 32),
        Vcvtps2udq => (rounded(Single, false, 32), 32, 32),
        Vcvttps2udq => (truncated(Single, false, 32), 32, 32),
        Vcvtps2qq => (rounded(Single, true, 64), 32, 64),
        Vcvttps2qq => (truncated(Single, true, 64), 32, 64),
        Vcvtps2uqq => (rounded(Single, false, 64), 32, 64),
        Vcvttps2uqq => (truncated(Single, false, 64), 32, 64),
        Cvtpd2dq | Vcvtpd2dq | Cvtpd2pi => (rounded(Double, true, 32), 64, 32),
        Cvttpd2dq | Vcvttpd2dq | Cvttpd2pi => (truncated(Double, true, 32), 64, 32),
        Vcvtpd2udq => (rounded(Double, false, 32), 64, 32),
        Vcvttpd2udq => (truncated(Double, false, 32), 64, 32),
        Vcvtpd2qq => (rounded(Double, true, 64), 64, 64),
        Vcvttpd2qq => (truncated(Double, true, 64), 64, 64),
        Vcvtpd2uqq => (rounded(Double, false, 64), 64, 64),
        Vcvttpd2uqq => (truncated(Double, false, 64), 64, 64),
        Cvtps2pd | Vcvtps2pd => {
            let (from, to) = (Single, Double);
            (Operation::FloatConvert { from, to }, 32, 64)
        }
        Cvtpd2ps | Vcvtpd2ps => {
            let (from, to) = (Double, Single);
            (Operation::FloatConvert { from, to }, 64, 32)
        }
        Vcvtph2ps | Vcvtph2psx => (
            Operation::HalfToFloat {
                to: Single,
                quiet: true,
            },
            16,
            32,
        ),
        Vcvtph2pd => (
            Operation::HalfToFloat {
                to: Double,
                quiet: true,
            },
            16,
            64,
        ),
        Vcvtps2phx => (Operation::FloatToHalf(Single), 32, 16),
        Vcvtpd2ph => (Operation::FloatToHalf(Double), 64, 16),
        _ => return narrow_format(form, lifter),
    };
    let op = form.rounded(lifter, op);
    converted(form, lifter, |value| Expr::apply(op, vec![value]), from, to)
}

/// A single as the bfloat nearest to it, a subnormal as a zero.
fn to_bfloat(value: Expr) -> Expr {
    const INFINITY: u64 = 0x7f80_0000;
    let and = |value: &Expr, bits| Expr::bin(BinOp::And, value.clone(), Expr::number(bits));
    let last = Expr::bin(BinOp::Shr, value.clone(), Expr::number(16));
    let half = Expr::bin(BinOp::Add, and(&last, 1), Expr::number(0x7fff));
    let number = Expr::select(
        Cond::Eq,
        64,
        and(&value, INFINITY),
        Expr::number(0),
        and(&value, 0x8000_0000),
        Expr::bin(BinOp::Add, value.clone(), half),
    );
    let kept = Expr::select(
        Cond::Hi,
        64,
        and(&value, 0x7fff_ffff),
        Expr::number(INFINITY),
        Expr::bin(BinOp::Or, value, Expr::number(0x40_0000)),
        number,
    );
    Expr::bin(BinOp::Shr, kept, Expr::number(16))
}

/// The conversions between singles and the formats of 16 bits that round to nearest
/// whatever the mode. The even and the odd ones of a vector are the halves of its lanes of
/// 32 bits.
fn narrow_format(form: &Form, lifter: &mut Lifter) -> Option<()> {
    use Mnemonic::*;
    let half = |value| {
        let (to, quiet) = (Precision::Single, true);
        Expr::apply(Operation::HalfToFloat { to, quiet }, vec![value])
    };
    let low = |value| Expr::bin(BinOp::And, value, Expr::number(0xffff));
    // A bfloat is the upper half of a single.
    let up = |value| Expr::bin(BinOp::Shl, value, Expr::number(16));
    let down = |value| Expr::bin(BinOp::Shr, value, Expr::number(16));
    let mut each = |f: &dyn Fn(Expr) -> Expr, to| converted(form, lifter, f, 32, to);
    match form.ins.mnemonic() {
        Vcvtneeph2ps => each(&|value| half(low(value)), 32),
        Vcvtneoph2ps => each(&|value| half(down(value)), 32),
        Vcvtneebf162ps => each(&|value| up(low(value)), 32),
        Vcvtneobf162ps => each(&|value| up(down(value)), 32),
        Vcvtneps2bf16 => each(&to_bfloat, 16),
        Vcvtne2ps2bf16 => two_to_bfloats(form, lifter),
        mnemonic @ (Vbcstnesh2ps | Vbcstnebf162ps) => {
            let single = |element| {
                if mnemonic == Vbcstnesh2ps {
                    half(element)
                } else {
                    up(element)
                }
            };
            let slot = replicate(single(form.element(1, 2)?), 32);
            form.write(lifter, vec![slot; form.parts], 32)
        }
        _ => None,
    }
}

/// The second source gives the lower lanes. It is read as a whole, whatever the opmask.
fn two_to_bfloats(form: &Form, lifter: &mut Lifter) -> Option<()> {
    let (high, low) = form.sources()?;
    let singles = [low, high].concat();
    let lanes = 2 * singles.len();
    form.write(lifter, each_lane(&singles, lanes, to_bfloat, 32, 16), 16)
}

/// Writes the lanes of `from` bits of the only source, as `f` makes them, in as many of `to`
/// bits.
fn converted(
    form: &Form,
    lifter: &mut Lifter,
    f: impl Fn(Expr) -> Expr,
    from: u32,
    to: u32,
) -> Option<()> {
    // Between a multimedia register and singles, two lanes, and the others stay.
    if form.ins.op0_register().is_mm() || form.ins.mnemonic() == Mnemonic::Cvtpi2ps {
        let source = form.read_lanes(lifter, 1, 2, from)?;
        return form.write(lifter, each_lane(&source, 2, f, from, to), to);
    }
    // The longer of the two vectors is full.
    let lanes = if from <= to {
        form.parts * (64 / to) as usize
    } else {
        length(form.ins, 1)? * (64 / from) as usize
    };
    let source = form.read_lanes(lifter, 1, lanes, from)?;
    let mut values = each_lane(&source, lanes, f, from, to);
    // The legacy encodings too clear what is left of the register.
    if from > to && form.legacy() {
        values.push(Expr::number(0));
    }
    form.write_lanes(lifter, values, (lanes, to))
}

fn applied(operations: &[Operation], value: Expr) -> Expr {
    operations
        .iter()
        .fold(value, |value, op| Expr::apply(*op, vec![value]))
}

/// The first `lanes` lanes of `from` bits, each as `f` makes it.
fn each_lane(
    source: &[Expr],
    lanes: usize,
    f: impl Fn(Expr) -> Expr,
    from: u32,
    to: u32,
) -> Vec<Expr> {
    let lanes = (0..lanes)
        .map(|index| f(lane(source, index, from)))
        .collect();
    packed(lanes, to)
}
