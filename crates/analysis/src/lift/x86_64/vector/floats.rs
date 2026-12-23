//! Packed floating-point operations and conversions.

use iced_x86::{Instruction, MandatoryPrefix, MemorySize, OpCodeTableKind, OpKind};

use super::super::{BinOp, Cond, Expr, Lifter, Mnemonic, Operation, Precision};
use super::form::{Form, lane, length, packed};
use crate::lift::lanes::{complement, lanewise};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{Limit, Rounding, Unrepresentable};

fn bits_of(precision: Precision) -> u32 {
    precision.bits().into()
}

/// The floats an instruction works on: those its last source holds where it is in memory.
#[derive(Clone, Copy)]
pub(in super::super) struct Floats {
    /// The width of each.
    bits: u32,
    /// Whether it works on the lowest one alone.
    scalar: bool,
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

    /// None for halves, which are computed in a wider format.
    fn precision(self) -> Option<Precision> {
        match self.bits {
            32 => Some(Precision::Single),
            64 => Some(Precision::Double),
            _ => None,
        }
    }

    /// The precision of the one float a scalar instruction works on.
    pub(in super::super) fn scalar(ins: &Instruction) -> Option<Precision> {
        Self::of(ins).filter(|floats| floats.scalar)?.precision()
    }
}

fn arithmetic(mnemonic: Mnemonic, precision: Precision) -> Option<Operation> {
    use Mnemonic::*;
    Some(match mnemonic {
        Addpd | Vaddpd | Addps | Vaddps => Operation::FloatAdd(precision),
        Subpd | Vsubpd | Subps | Vsubps => Operation::FloatSub(precision),
        Mulpd | Vmulpd | Mulps | Vmulps => Operation::FloatMul(precision),
        Divpd | Vdivpd | Divps | Vdivps => Operation::FloatDiv(precision),
        Vscalefpd | Vscalefps => Operation::FloatScale(precision),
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
    Expr::choice(
        Cond::Ne,
        Expr::apply(Operation::FloatLess(precision), order),
        Expr::number(0),
        a,
        b,
    )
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
    pub(in super::super) precision: Precision,
    pub(in super::super) scalar: bool,
    operation: Operation,
    negated_product: bool,
    /// Whether the addend is subtracted in the even lanes, and in the odd ones.
    subtracted: [bool; 2],
    /// The operands multiplied, and the one added.
    operands: [u32; 3],
}

impl FusedMultiply {
    /// The instructions fill two rows of the opcode table for each order of the
    /// operands, which the low four bits tell apart.
    pub(in super::super) fn of(form: &Form) -> Option<Self> {
        let ins = form.ins;
        let code = ins.code().op_code();
        let (opcode, kind) = (code.op_code(), code.op_code() & 15);
        if code.table() != OpCodeTableKind::T0F38
            || code.mandatory_prefix() != MandatoryPrefix::P66
            || ins.op_count() != 3
            || !matches!(opcode, 0x96..=0xbf)
            || kind < 6
        {
            return None;
        }
        let floats = Floats::of(ins)?;
        let precision = floats.precision()?;
        Some(Self {
            precision,
            operation: Operation::FloatMulAdd(precision).rounded(form.rounding),
            scalar: floats.scalar,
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

    pub(in super::super) fn value(&self, index: usize, [a, b, c]: [Expr; 3]) -> Expr {
        let negated = |value, negate| {
            if negate {
                Expr::apply(Operation::FloatNegate(self.precision), vec![value])
            } else {
                value
            }
        };
        Expr::apply(
            self.operation,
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
    let ins = form.ins;
    let mnemonic = ins.mnemonic();
    let precision = Floats::of(ins).and_then(Floats::precision);
    if let Some(precision) = precision
        && let Some(op) = arithmetic(mnemonic, precision)
    {
        let bits = bits_of(precision);
        let op = op.rounded(form.rounding);
        let (a, b) = form.lane_sources(lifter, bits)?;
        let values = each([a, b], bits, |_, args| Expr::apply(op, args.to_vec()));
        return form.write(lifter, values, bits);
    }
    if let Some(fused) = FusedMultiply::of(form).filter(|fused| !fused.scalar) {
        let bits = bits_of(fused.precision);
        let sources = fused.read(|index| form.read_each(lifter, index, bits))?;
        let values = each(sources, bits, |index, args| fused.value(index, args));
        return form.write(lifter, values, bits);
    }
    let (values, bits) = match mnemonic {
        Sqrtpd | Vsqrtpd | Sqrtps | Vsqrtps => {
            let precision = precision?;
            let bits = bits_of(precision);
            let op = Operation::FloatSqrt(precision).rounded(form.rounding);
            let values = each([form.read_each(lifter, 1, bits)?], bits, |_, args| {
                Expr::apply(op, args.to_vec())
            });
            (values, bits)
        }
        Maxpd | Vmaxpd | Minpd | Vminpd | Maxps | Vmaxps | Minps | Vminps => {
            let precision = precision?;
            let larger = matches!(mnemonic, Maxpd | Vmaxpd | Maxps | Vmaxps);
            let bits = bits_of(precision);
            let (a, b) = form.lane_sources(lifter, bits)?;
            let values = each([a, b], bits, |_, [a, b]| extreme(precision, larger, a, b));
            (values, bits)
        }
        Cmppd | Vcmppd | Cmpps | Vcmpps => {
            let precision = precision?;
            let bits = bits_of(precision);
            let (a, b) = form.lane_sources(lifter, bits)?;
            let lanes = form.parts * (64 / bits) as usize;
            let holds: Option<Vec<Expr>> = (0..lanes)
                .map(|index| {
                    let [a, b] = [&a, &b].map(|source| lane(source, index, bits));
                    compared(precision, ins.immediate8(), a, b)
                })
                .collect();
            if ins.op0_register().is_k() {
                return form.write_bits(lifter, packed(holds?, 1).pop()?, lanes as u32);
            }
            let ones = |holds| Expr::bin(BinOp::Mul, holds, Expr::number(mask(bits)));
            (packed(holds?.into_iter().map(ones).collect(), bits), bits)
        }
        Vfpclasspd | Vfpclassps | Vfpclasssd | Vfpclassss => {
            let precision = precision?;
            let bits = bits_of(precision);
            let lanes = if matches!(mnemonic, Vfpclasssd | Vfpclassss) {
                1
            } else {
                form.parts * (64 / bits) as usize
            };
            let source = form.read_lanes(lifter, 1, lanes, bits)?;
            let holds = (0..lanes)
                .map(|index| classified(precision, ins.immediate8(), &lane(&source, index, bits)))
                .collect();
            return form.write_bits(lifter, packed(holds, 1).pop()?, lanes as u32);
        }
        Roundpd | Vroundpd | Roundps | Vroundps => {
            let precision = precision?;
            let bits = bits_of(precision);
            let op = Operation::FloatRound(precision, rounding(ins.immediate8()));
            let values = each([form.read_each(lifter, 1, bits)?], bits, |_, args| {
                Expr::apply(op, args.to_vec())
            });
            (values, bits)
        }
        Vrndscalepd | Vrndscaleps => {
            let precision = precision?;
            let bits = bits_of(precision);
            let values = each([form.read_each(lifter, 1, bits)?], bits, |_, [value]| {
                round_scaled(precision, ins.immediate8(), value)
            });
            (values, bits)
        }
        Addsubpd | Vaddsubpd | Addsubps | Vaddsubps => {
            let precision = precision?;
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
            let precision = precision?;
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

/// One where a float is of a class that `chosen` has the bit of, zero elsewhere.
fn classified(precision: Precision, chosen: u8, value: &Expr) -> Expr {
    let bits = bits_of(precision);
    let fraction = match precision {
        Precision::Single => mask(23),
        Precision::Double => mask(52),
    };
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
pub(in super::super) fn rounding(immediate: u8) -> Rounding {
    match immediate & 7 {
        1 => Rounding::Down,
        2 => Rounding::Up,
        3 => Rounding::TowardZero,
        _ => Rounding::NearestEven,
    }
}

/// A float rounded to as many bits after the point as the top half of the immediate says.
pub(in super::super) fn round_scaled(precision: Precision, immediate: u8, value: Expr) -> Expr {
    let round = Operation::FloatRound(precision, rounding(immediate));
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
    Expr::choice(
        Cond::Eq,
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
fn half_by_double(form: &Form) -> Option<([Operation; 2], u32, u32)> {
    use Mnemonic::*;
    use Precision::Double;
    let to_half = |signed, bits: u8| {
        let to = Double;
        let half = Operation::FloatToHalf(Double).rounded(form.rounding);
        ([Operation::IntToFloat { signed, bits, to }, half], bits, 16)
    };
    let from_half = |signed, bits: u8, rounding| {
        let integer = to_integer(Double, signed, bits, rounding);
        ([Operation::HalfToFloat(Double), integer], 16, bits)
    };
    let rounded = |signed, bits| from_half(signed, bits, form.rounding);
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
    let op = Operation::FloatToHalf(Precision::Single).rounded(rounding(form.ins.immediate8()));
    let lanes = 2 * form.parts;
    let values = each_lane(&form.read(1)?, lanes, &[op], 32, 16);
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
    let rounded = |from, signed, bits| to_integer(from, signed, bits, form.rounding);
    let truncated = |from, signed, bits| to_integer(from, signed, bits, Rounding::TowardZero);
    if form.ins.mnemonic() == Vcvtps2ph {
        return to_halves(form, lifter);
    }
    if let Some((operations, from, to)) = half_by_double(form) {
        return converted(form, lifter, &operations, from, to);
    }
    // The width of the lanes read and of those written.
    let (op, from, to) = match form.ins.mnemonic() {
        Cvtdq2ps | Vcvtdq2ps => (to_float(true, 32, Single), 32, 32),
        Vcvtudq2ps => (to_float(false, 32, Single), 32, 32),
        Vcvtqq2ps => (to_float(true, 64, Single), 64, 32),
        Vcvtuqq2ps => (to_float(false, 64, Single), 64, 32),
        Cvtdq2pd | Vcvtdq2pd => (to_float(true, 32, Double), 32, 64),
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
        Vcvtph2ps | Vcvtph2psx => (Operation::HalfToFloat(Single), 16, 32),
        Vcvtph2pd => (Operation::HalfToFloat(Double), 16, 64),
        Vcvtps2phx => (Operation::FloatToHalf(Single), 32, 16),
        Vcvtpd2ph => (Operation::FloatToHalf(Double), 64, 16),
        _ => return None,
    };
    converted(form, lifter, &[op.rounded(form.rounding)], from, to)
}

/// Writes the lanes of `from` bits of the only source, as `operations` make them, in as many
/// of `to` bits.
fn converted(
    form: &Form,
    lifter: &mut Lifter,
    operations: &[Operation],
    from: u32,
    to: u32,
) -> Option<()> {
    if form.ins.op0_register().is_mm() {
        let source = form.read_lanes(lifter, 1, 2, from)?;
        let value = each_lane(&source, 2, operations, from, to).pop()?;
        return lifter.write_multimedia(form.ins, value);
    }
    // The longer of the two vectors is full.
    let lanes = if from <= to {
        form.parts * (64 / to) as usize
    } else {
        length(form.ins, 1)? * (64 / from) as usize
    };
    let source = form.read_lanes(lifter, 1, lanes, from)?;
    let mut values = each_lane(&source, lanes, operations, from, to);
    // The legacy encodings too clear what is left of the register.
    if from > to && form.legacy() {
        values.push(Expr::number(0));
    }
    form.write_lanes(lifter, values, (lanes, to))
}

/// The first `lanes` lanes of `from` bits, each as `operations` one after the other make it.
fn each_lane(
    source: &[Expr],
    lanes: usize,
    operations: &[Operation],
    from: u32,
    to: u32,
) -> Vec<Expr> {
    let lanes = (0..lanes)
        .map(|index| {
            operations
                .iter()
                .fold(lane(source, index, from), |value, op| {
                    Expr::apply(*op, vec![value])
                })
        })
        .collect();
    packed(lanes, to)
}
