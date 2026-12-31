//! Scalar floating-point instructions: arithmetic on the low double or single of an
//! xmm register, which keeps the other bits of the first source, conversions, and the
//! compares that set the flags.

use super::vector::{
    Floats, Form, FusedMultiply, compared, extreme, round_scaled, rounding, to_integer,
};
use super::{
    BinOp, Expr, Flags, Lifter, Mnemonic, Operation, Precision, gpr, operand, operand_width,
};
use crate::lift::lanes::computed_as;
use vlk_ir::ir::Rounding;
use vlk_ir::ir::semantics::mask;

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    use Mnemonic::*;
    use Precision::{Double, Single};
    let ins = form.instruction();
    let mnemonic = ins.mnemonic();
    if let Some(fused) = FusedMultiply::of(form, lifter).filter(FusedMultiply::scalar) {
        let bits = fused.floats.bits;
        let [a, b, c] = fused.read(|index| Some(vec![form.lowest(lifter, index, bits)?]))?;
        let (a, b, c) = (a.into_iter(), b.into_iter(), c.into_iter());
        let lane = a.zip(b).zip(c).map(|((a, b), c)| [a, b, c]).next()?;
        // The bits above are those of the destination, whichever operand is added.
        return form.write_low_of(0, lifter, fused.value(0, lane), bits);
    }
    if matches!(
        mnemonic,
        Cvtsi2sd | Vcvtsi2sd | Vcvtusi2sd | Cvtsi2ss | Vcvtsi2ss | Vcvtusi2ss
    ) {
        let index = form.first + 1;
        let to = if matches!(mnemonic, Cvtsi2sd | Vcvtsi2sd | Vcvtusi2sd) {
            Double
        } else {
            Single
        };
        let op = Operation::IntToFloat {
            signed: !matches!(mnemonic, Vcvtusi2sd | Vcvtusi2ss),
            bits: operand_width(ins, index)?,
            to,
        };
        let value = Expr::apply(form.rounded(lifter, op), vec![operand(ins, index)?]);
        return form.write_low(lifter, value, to.bits().into());
    }
    let Some(floats) = Floats::scalar(ins) else {
        return half(form, lifter);
    };
    let (precision, bits) = (floats.precision(), floats.bits);
    let read = |lifter: &mut Lifter, index: u32| form.lowest(lifter, index, bits);
    // The operand after the first source is the one of the instructions with one.
    let first = |lifter: &mut Lifter| read(lifter, form.first);
    let second = |lifter: &mut Lifter| read(lifter, form.first + 1);
    let (value, written) = match mnemonic {
        Ucomisd | Vucomisd | Comisd | Vcomisd | Ucomiss | Vucomiss | Comiss | Vcomiss
        | Vucomish | Vcomish => {
            let lanes = vec![read(lifter, 0)?, read(lifter, 1)?];
            let mut sides = computed_as(bits, lanes).into_iter();
            let flags = Flags::float_compare(sides.next()?, sides.next()?, precision);
            lifter.set_flags(flags);
            return Some(());
        }
        Cvttsd2si | Vcvttsd2si | Cvttss2si | Vcvttss2si | Cvtsd2si | Vcvtsd2si | Cvtss2si
        | Vcvtss2si | Vcvttsd2usi | Vcvttss2usi | Vcvtsd2usi | Vcvtss2usi => {
            let (index, bits) = gpr(ins.op0_register())?;
            let rounding = match mnemonic {
                Cvttsd2si | Vcvttsd2si | Cvttss2si | Vcvttss2si | Vcvttsd2usi | Vcvttss2usi => {
                    Rounding::TowardZero
                }
                _ => form.rounding(lifter),
            };
            let signed = !matches!(
                mnemonic,
                Vcvttsd2usi | Vcvttss2usi | Vcvtsd2usi | Vcvtss2usi
            );
            let op = to_integer(precision, signed, bits, rounding);
            let value = Expr::apply(op, vec![read(lifter, 1)?]);
            lifter.assign(index, bits, value);
            return Some(());
        }
        Cvtsd2ss | Vcvtsd2ss | Cvtss2sd | Vcvtss2sd => {
            let to = match precision {
                Double => Single,
                Single => Double,
            };
            let op = Operation::FloatConvert {
                from: precision,
                to,
            };
            let op = form.rounded(lifter, op);
            (Expr::apply(op, vec![second(lifter)?]), to.bits().into())
        }
        Sqrtsd | Vsqrtsd | Sqrtss | Vsqrtss | Vsqrtsh => {
            let op = Operation::FloatSqrt(precision);
            let value = second(lifter)?;
            (floats.apply(op, form.rounding(lifter), vec![value]), bits)
        }
        Roundsd | Vroundsd | Roundss | Vroundss => {
            let op = Operation::FloatRound(precision, rounding(lifter, ins.immediate8()));
            (Expr::apply(op, vec![second(lifter)?]), bits)
        }
        Vrndscalesd | Vrndscaless | Vrndscalesh => {
            let value = second(lifter)?;
            let rounding = rounding(lifter, ins.immediate8());
            (
                round_scaled(floats, rounding, ins.immediate8(), vec![value]),
                bits,
            )
        }
        Minsd | Vminsd | Minss | Vminss | Vminsh => {
            let (a, b) = (first(lifter)?, second(lifter)?);
            (extreme(floats, false, a, b), bits)
        }
        Maxsd | Vmaxsd | Maxss | Vmaxss | Vmaxsh => {
            let (a, b) = (first(lifter)?, second(lifter)?);
            (extreme(floats, true, a, b), bits)
        }
        Cmpsd | Vcmpsd | Cmpss | Vcmpss | Vcmpsh => {
            let (a, b) = (first(lifter)?, second(lifter)?);
            let holds = compared(floats, ins.immediate8(), a, b)?;
            if ins.op0_register().is_k() {
                return form.write_bits(lifter, holds, 1);
            }
            let ones = Expr::number(mask(bits));
            (Expr::bin(BinOp::Mul, holds, ones), bits)
        }
        _ => {
            let op = match mnemonic {
                Addsd | Vaddsd | Addss | Vaddss | Vaddsh => Operation::FloatAdd(precision),
                Subsd | Vsubsd | Subss | Vsubss | Vsubsh => Operation::FloatSub(precision),
                Mulsd | Vmulsd | Mulss | Vmulss | Vmulsh => Operation::FloatMul(precision),
                Divsd | Vdivsd | Divss | Vdivss | Vdivsh => Operation::FloatDiv(precision),
                Vscalefsd | Vscalefss | Vscalefsh => Operation::FloatScale(precision),
                _ => return half(form, lifter),
            };
            let args = vec![first(lifter)?, second(lifter)?];
            (floats.apply(op, form.rounding(lifter), args), bits)
        }
    };
    form.write_low(lifter, value, written)
}

/// The conversions of a scalar half; those to and from integers go by way of the double that
/// holds it.
fn half(form: &Form, lifter: &mut Lifter) -> Option<()> {
    use Mnemonic::*;
    use Precision::{Double, Single};
    let ins = form.instruction();
    let mnemonic = ins.mnemonic();
    let apply = |lifter: &Lifter, op, value| Expr::apply(form.rounded(lifter, op), vec![value]);
    let (value, bits) = match mnemonic {
        Vcvtsh2ss | Vcvtsh2sd => {
            let to = if mnemonic == Vcvtsh2ss {
                Single
            } else {
                Double
            };
            let value = form.lowest(lifter, 2, 16)?;
            (
                apply(lifter, Operation::HalfToFloat { to, quiet: true }, value),
                to.bits().into(),
            )
        }
        Vcvtss2sh | Vcvtsd2sh => {
            let from = if mnemonic == Vcvtss2sh {
                Single
            } else {
                Double
            };
            let value = form.lowest(lifter, 2, from.bits().into())?;
            (apply(lifter, Operation::FloatToHalf(from), value), 16)
        }
        Vcvtsi2sh | Vcvtusi2sh => {
            let op = Operation::IntToFloat {
                signed: mnemonic == Vcvtsi2sh,
                bits: operand_width(ins, 2)?,
                to: Double,
            };
            let double = Expr::apply(op, vec![operand(ins, 2)?]);
            (apply(lifter, Operation::FloatToHalf(Double), double), 16)
        }
        Vcvtsh2si | Vcvttsh2si | Vcvtsh2usi | Vcvttsh2usi => {
            let (index, bits) = gpr(ins.op0_register())?;
            let rounding = if matches!(mnemonic, Vcvttsh2si | Vcvttsh2usi) {
                Rounding::TowardZero
            } else {
                form.rounding(lifter)
            };
            let signed = matches!(mnemonic, Vcvtsh2si | Vcvttsh2si);
            let half = form.lowest(lifter, 1, 16)?;
            let widen = Operation::HalfToFloat {
                to: Double,
                quiet: true,
            };
            let double = Expr::apply(widen, vec![half]);
            let op = to_integer(Double, signed, bits, rounding);
            lifter.assign(index, bits, Expr::apply(op, vec![double]));
            return Some(());
        }
        _ => return None,
    };
    form.write_low(lifter, value, bits)
}
