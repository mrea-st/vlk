//! Estimates of reciprocals and of reciprocal square roots, which each processor makes in its
//! own way.

use super::super::{Lifter, Mnemonic};
use super::form::{Form, low_bits};
use vlk_ir::ir::MachineInstruction;
use vlk_ir::ir::x86::{Estimate, System};

fn estimate(mnemonic: Mnemonic) -> Option<Estimate> {
    use Mnemonic::*;
    let of = |square_root, finer, bits, scalar| Estimate {
        square_root,
        finer,
        bits,
        scalar,
    };
    Some(match mnemonic {
        Rcpps | Vrcpps => of(false, false, 32, false),
        Rcpss | Vrcpss => of(false, false, 32, true),
        Rsqrtps | Vrsqrtps => of(true, false, 32, false),
        Rsqrtss | Vrsqrtss => of(true, false, 32, true),
        Vrcpph => of(false, false, 16, false),
        Vrcpsh => of(false, false, 16, true),
        Vrsqrtph => of(true, false, 16, false),
        Vrsqrtsh => of(true, false, 16, true),
        Vrcp14ps => of(false, true, 32, false),
        Vrcp14pd => of(false, true, 64, false),
        Vrcp14ss => of(false, true, 32, true),
        Vrcp14sd => of(false, true, 64, true),
        Vrsqrt14ps => of(true, true, 32, false),
        Vrsqrt14pd => of(true, true, 64, false),
        Vrsqrt14ss => of(true, true, 32, true),
        Vrsqrt14sd => of(true, true, 64, true),
        _ => return None,
    })
}

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    let estimate = estimate(form.ins.mnemonic())?;
    let instruction = MachineInstruction::X86System(System::Estimate(estimate));
    let bits = estimate.bits.into();
    if estimate.scalar {
        let value = form.lowest(lifter, form.first + 1, bits)?;
        let value = form.compute(lifter, instruction, vec![value]);
        return form.write_low(lifter, low_bits(value, bits), bits);
    }
    let values = form
        .read_each(lifter, 1, bits)?
        .into_iter()
        .map(|value| form.compute(lifter, instruction, vec![value]))
        .collect();
    form.write(lifter, values, bits)
}
