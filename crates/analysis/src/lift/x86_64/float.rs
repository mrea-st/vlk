//! Scalar floating-point instructions: arithmetic on the low double or single of an
//! xmm register, which keeps the other bits of the first source, conversions, and the
//! compares that set the flags.

use super::vector::{Form, FusedMultiply, compared, extreme, rounding, to_integer};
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
    let precision =
        match mnemonic {
            Addsd | Vaddsd | Subsd | Vsubsd | Mulsd | Vmulsd | Divsd | Vdivsd | Sqrtsd
            | Vsqrtsd | Minsd | Vminsd | Maxsd | Vmaxsd | Cmpsd | Vcmpsd | Ucomisd | Vucomisd
            | Comisd | Vcomisd | Cvtsi2sd | Vcvtsi2sd | Vcvtusi2sd | Cvttsd2si | Vcvttsd2si
            | Cvtsd2si | Vcvtsd2si | Vcvttsd2usi | Vcvtsd2usi | Cvtsd2ss | Vcvtsd2ss | Roundsd
            | Vroundsd => Double,
            Addss | Vaddss | Subss | Vsubss | Mulss | Vmulss | Divss | Vdivss | Sqrtss
            | Vsqrtss | Minss | Vminss | Maxss | Vmaxss | Cmpss | Vcmpss | Ucomiss | Vucomiss
            | Comiss | Vcomiss | Cvtsi2ss | Vcvtsi2ss | Vcvtusi2ss | Cvttss2si | Vcvttss2si
            | Cvtss2si | Vcvtss2si | Vcvttss2usi | Vcvtss2usi | Cvtss2sd | Vcvtss2sd | Roundss
            | Vroundss => Single,
            _ => return None,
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
                _ => return None,
            };
            let args = vec![first(lifter)?, second(lifter)?];
            (Expr::apply(op.rounded(form.rounding), args), precision)
        }
    };
    form.write_low(lifter, value, written.bits().into())
}
