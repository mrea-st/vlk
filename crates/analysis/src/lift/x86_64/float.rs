//! Scalar floating-point instructions: arithmetic on the low double or single of an
//! xmm register, which keeps the other bits of the first source, conversions, and the
//! compares that set the flags.

use super::vector::{
    Floats, Form, FusedMultiply, compared, extreme, round_scaled, rounding, to_integer,
};
use super::{
    BinOp, Expr, Flags, Lifter, Mnemonic, Operation, Precision, gpr, operand, operand_width,
};
use vlk_ir::ir::Rounding;
use vlk_ir::ir::semantics::mask;

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    use Mnemonic::*;
    use Precision::{Double, Single};
    let ins = form.instruction();
    let mnemonic = ins.mnemonic();
    let read = |lifter: &mut Lifter, index: u32, precision: Precision| {
        form.lowest(lifter, index, precision.bits().into())
    };
    if let Some(fused) = FusedMultiply::of(form).filter(|fused| fused.scalar) {
        let [a, b, c] = fused.read(|index| Some(vec![read(lifter, index, fused.precision)?]))?;
        let (a, b, c) = (a.into_iter(), b.into_iter(), c.into_iter());
        let lane = a.zip(b).zip(c).map(|((a, b), c)| [a, b, c]).next()?;
        let bits = fused.precision.bits();
        // The bits above are those of the destination, whichever operand is added.
        return form.write_low_of(0, lifter, fused.value(0, lane), bits.into());
    }
    let precision = match mnemonic {
        Cvtsi2sd | Vcvtsi2sd | Vcvtusi2sd => Some(Double),
        Cvtsi2ss | Vcvtsi2ss | Vcvtusi2ss => Some(Single),
        _ => Floats::scalar(ins),
    };
    let Some(precision) = precision else {
        return half(form, lifter);
    };
    // The operand after the first source is the one of the instructions with one.
    let first = |lifter: &mut Lifter| read(lifter, form.first, precision);
    let second = |lifter: &mut Lifter| read(lifter, form.first + 1, precision);
    let (value, written) = match mnemonic {
        Ucomisd | Vucomisd | Comisd | Vcomisd | Ucomiss | Vucomiss | Comiss | Vcomiss => {
            let flags = {
                let (a, b) = (read(lifter, 0, precision)?, read(lifter, 1, precision)?);
                Flags::float_compare(a, b, precision)
            };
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
                _ => form.rounding,
            };
            let signed = !matches!(
                mnemonic,
                Vcvttsd2usi | Vcvttss2usi | Vcvtsd2usi | Vcvtss2usi
            );
            let op = to_integer(precision, signed, bits, rounding);
            let value = Expr::apply(op, vec![read(lifter, 1, precision)?]);
            lifter.assign(index, bits, value);
            return Some(());
        }
        Cvtsi2sd | Vcvtsi2sd | Vcvtusi2sd | Cvtsi2ss | Vcvtsi2ss | Vcvtusi2ss => {
            let index = form.first + 1;
            let op = Operation::IntToFloat {
                signed: !matches!(mnemonic, Vcvtusi2sd | Vcvtusi2ss),
                bits: operand_width(ins, index)?,
                to: precision,
            }
            .rounded(form.rounding);
            let value = operand(ins, index)?;
            (Expr::apply(op, vec![value]), precision)
        }
        Cvtsd2ss | Vcvtsd2ss | Cvtss2sd | Vcvtss2sd => {
            let to = match precision {
                Double => Single,
                Single => Double,
            };
            let op = Operation::FloatConvert {
                from: precision,
                to,
            }
            .rounded(form.rounding);
            (Expr::apply(op, vec![second(lifter)?]), to)
        }
        Sqrtsd | Vsqrtsd | Sqrtss | Vsqrtss => {
            let op = Operation::FloatSqrt(precision).rounded(form.rounding);
            (Expr::apply(op, vec![second(lifter)?]), precision)
        }
        Roundsd | Vroundsd | Roundss | Vroundss => {
            let op = Operation::FloatRound(precision, rounding(ins.immediate8()));
            (Expr::apply(op, vec![second(lifter)?]), precision)
        }
        Vrndscalesd | Vrndscaless => {
            let value = second(lifter)?;
            (round_scaled(precision, ins.immediate8(), value), precision)
        }
        Minsd | Vminsd | Minss | Vminss => {
            let (a, b) = (first(lifter)?, second(lifter)?);
            (extreme(precision, false, a, b), precision)
        }
        Maxsd | Vmaxsd | Maxss | Vmaxss => {
            let (a, b) = (first(lifter)?, second(lifter)?);
            (extreme(precision, true, a, b), precision)
        }
        Cmpsd | Vcmpsd | Cmpss | Vcmpss => {
            let (a, b) = (first(lifter)?, second(lifter)?);
            let holds = compared(precision, ins.immediate8(), a, b)?;
            if ins.op0_register().is_k() {
                return form.write_bits(lifter, holds, 1);
            }
            let ones = Expr::number(mask(precision.bits().into()));
            (Expr::bin(BinOp::Mul, holds, ones), precision)
        }
        _ => {
            let op = match mnemonic {
                Addsd | Vaddsd | Addss | Vaddss => Operation::FloatAdd(precision),
                Subsd | Vsubsd | Subss | Vsubss => Operation::FloatSub(precision),
                Mulsd | Vmulsd | Mulss | Vmulss => Operation::FloatMul(precision),
                Divsd | Vdivsd | Divss | Vdivss => Operation::FloatDiv(precision),
                Vscalefsd | Vscalefss => Operation::FloatScale(precision),
                _ => return half(form, lifter),
            };
            let args = vec![first(lifter)?, second(lifter)?];
            (Expr::apply(op.rounded(form.rounding), args), precision)
        }
    };
    form.write_low(lifter, value, written.bits().into())
}

/// The conversions of a scalar half; those to and from integers go by way of the double that
/// holds it.
fn half(form: &Form, lifter: &mut Lifter) -> Option<()> {
    use Mnemonic::*;
    use Precision::{Double, Single};
    let ins = form.instruction();
    let mnemonic = ins.mnemonic();
    let apply = |op: Operation, value| Expr::apply(op.rounded(form.rounding), vec![value]);
    let (value, bits) = match mnemonic {
        Vcvtsh2ss | Vcvtsh2sd => {
            let to = if mnemonic == Vcvtsh2ss {
                Single
            } else {
                Double
            };
            let value = form.lowest(lifter, 2, 16)?;
            (apply(Operation::HalfToFloat(to), value), to.bits().into())
        }
        Vcvtss2sh | Vcvtsd2sh => {
            let from = if mnemonic == Vcvtss2sh {
                Single
            } else {
                Double
            };
            let value = form.lowest(lifter, 2, from.bits().into())?;
            (apply(Operation::FloatToHalf(from), value), 16)
        }
        Vcvtsi2sh | Vcvtusi2sh => {
            let op = Operation::IntToFloat {
                signed: mnemonic == Vcvtsi2sh,
                bits: operand_width(ins, 2)?,
                to: Double,
            };
            let double = Expr::apply(op, vec![operand(ins, 2)?]);
            (apply(Operation::FloatToHalf(Double), double), 16)
        }
        Vcvtsh2si | Vcvttsh2si | Vcvtsh2usi | Vcvttsh2usi => {
            let (index, bits) = gpr(ins.op0_register())?;
            let rounding = if matches!(mnemonic, Vcvttsh2si | Vcvttsh2usi) {
                Rounding::TowardZero
            } else {
                form.rounding
            };
            let signed = matches!(mnemonic, Vcvtsh2si | Vcvttsh2si);
            let double = apply(Operation::HalfToFloat(Double), form.lowest(lifter, 1, 16)?);
            let op = to_integer(Double, signed, bits, rounding);
            lifter.assign(index, bits, Expr::apply(op, vec![double]));
            return Some(());
        }
        _ => return None,
    };
    form.write_low(lifter, value, bits)
}
