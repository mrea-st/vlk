//! Scalar floating-point instructions: arithmetic on the low double or single of an
//! xmm register, which keeps the other bits of the first source, conversions, and the
//! compares that set the flags.

use super::vector::{Form, FusedMultiply, compared, extreme, rounding, to_integer};
use super::{
    BinOp, Expr, Flags, Lifter, Mnemonic, OpKind, Operation, Precision, gpr, operand, operand_width,
};
use vlk_ir::ir::semantics::mask;

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    use Mnemonic::*;
    use Precision::{Double, Single};
    let ins = form.instruction();
    if form.has_opmask() {
        return None;
    }
    let mnemonic = ins.mnemonic();
    let read = |index: u32, precision: Precision| {
        let bits = precision.bits();
        let value = form.element(index, bits / 8)?;
        Some(if ins.op_kind(index) == OpKind::Register && bits < 64 {
            Expr::bin(BinOp::And, value, Expr::constant(mask(bits.into())))
        } else {
            value
        })
    };
    if let Some(fused) = FusedMultiply::of(ins).filter(|fused| fused.scalar) {
        let [a, b, c] = fused.read(|index| Some(vec![read(index, fused.precision)?]))?;
        let (a, b, c) = (a.into_iter(), b.into_iter(), c.into_iter());
        let lane = a.zip(b).zip(c).map(|((a, b), c)| [a, b, c]).next()?;
        let bits = fused.precision.bits();
        // The bits above are those of the destination, whichever operand is added.
        return form.write_low_of(0, lifter, fused.value(0, lane), bits.into());
    }
    let precision = match mnemonic {
        Addsd | Vaddsd | Subsd | Vsubsd | Mulsd | Vmulsd | Divsd | Vdivsd | Sqrtsd | Vsqrtsd
        | Minsd | Vminsd | Maxsd | Vmaxsd | Cmpsd | Vcmpsd | Ucomisd | Vucomisd | Comisd
        | Vcomisd | Cvtsi2sd | Vcvtsi2sd | Cvttsd2si | Vcvttsd2si | Cvtsd2si | Vcvtsd2si
        | Cvtsd2ss | Vcvtsd2ss | Roundsd | Vroundsd => Double,
        Addss | Vaddss | Subss | Vsubss | Mulss | Vmulss | Divss | Vdivss | Sqrtss | Vsqrtss
        | Minss | Vminss | Maxss | Vmaxss | Cmpss | Vcmpss | Ucomiss | Vucomiss | Comiss
        | Vcomiss | Cvtsi2ss | Vcvtsi2ss | Cvttss2si | Vcvttss2si | Cvtss2si | Vcvtss2si
        | Cvtss2sd | Vcvtss2sd | Roundss | Vroundss => Single,
        _ => return None,
    };
    // The operand after the first source is the one of the instructions with one.
    let first = || read(form.first, precision);
    let second = || read(form.first + 1, precision);
    let (value, written) = match mnemonic {
        Ucomisd | Vucomisd | Comisd | Vcomisd | Ucomiss | Vucomiss | Comiss | Vcomiss => {
            let flags = Flags::float_compare(read(0, precision)?, read(1, precision)?, precision);
            lifter.set_flags(flags);
            return Some(());
        }
        Cvttsd2si | Vcvttsd2si | Cvttss2si | Vcvttss2si | Cvtsd2si | Vcvtsd2si | Cvtss2si
        | Vcvtss2si => {
            let (index, bits) = gpr(ins.op0_register())?;
            let truncate = matches!(mnemonic, Cvttsd2si | Vcvttsd2si | Cvttss2si | Vcvttss2si);
            let op = to_integer(precision, bits, truncate);
            let value = Expr::apply(op, vec![read(1, precision)?]);
            lifter.assign(index, bits, value);
            return Some(());
        }
        Cvtsi2sd | Vcvtsi2sd | Cvtsi2ss | Vcvtsi2ss => {
            let index = form.first + 1;
            let op = Operation::IntToFloat {
                signed: true,
                bits: operand_width(ins, index)?,
                to: precision,
            };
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
            };
            (Expr::apply(op, vec![second()?]), to)
        }
        Sqrtsd | Vsqrtsd | Sqrtss | Vsqrtss => {
            let op = Operation::FloatSqrt(precision);
            (Expr::apply(op, vec![second()?]), precision)
        }
        Roundsd | Vroundsd | Roundss | Vroundss => {
            let op = Operation::FloatRound(precision, rounding(ins.immediate8()));
            (Expr::apply(op, vec![second()?]), precision)
        }
        Minsd | Vminsd | Minss | Vminss => {
            (extreme(precision, false, first()?, second()?), precision)
        }
        Maxsd | Vmaxsd | Maxss | Vmaxss => {
            (extreme(precision, true, first()?, second()?), precision)
        }
        Cmpsd | Vcmpsd | Cmpss | Vcmpss => {
            let holds = compared(precision, ins.immediate8(), first()?, second()?)?;
            let ones = Expr::constant(mask(precision.bits().into()));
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
            (Expr::apply(op, vec![first()?, second()?]), precision)
        }
    };
    form.write_low(lifter, value, written.bits().into())
}
