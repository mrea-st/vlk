//! Vector instructions in the legacy, VEX and EVEX encodings. A VEX or EVEX write
//! clears the bits of the register above it, a legacy one keeps them. The multimedia
//! registers are vectors of one slot.

mod complex;
mod differences;
mod dot;
mod estimates;
mod float_parts;
mod floats;
mod form;
mod hashes;
mod moves;
mod multimedia;
mod opmask;
mod pairs;
mod scattered;
mod select;
mod slots;
mod strings;

use super::x87::is_multimedia;
use super::{Instruction, Lifter, Mnemonic};
pub(super) use floats::{
    Floats, FusedMultiply, compared, extreme, round_scaled, rounding, to_integer,
};
pub(super) use form::Form;

pub(super) fn lift(lifter: &mut Lifter, ins: &Instruction) -> Option<()> {
    if is_multimedia(ins) && !lifter.multimedia_in_place(ins) {
        return None;
    }
    match ins.mnemonic() {
        Mnemonic::Vzeroupper | Mnemonic::Vzeroall => {
            let from = if ins.mnemonic() == Mnemonic::Vzeroall {
                0
            } else {
                2
            };
            for register in 0..16 {
                form::clear_from(lifter, register, from);
            }
            return Some(());
        }
        Mnemonic::Maskmovq | Mnemonic::Maskmovdqu | Mnemonic::Vmaskmovdqu => {
            return moves::masked_bytes(lifter, ins);
        }
        _ => {}
    }
    let Some(form) = Form::new(ins) else {
        return opmask::lift(lifter, ins);
    };
    // A comparison into a mask register shares its mnemonic with one into a vector.
    multimedia::lift(&form, lifter)
        .or_else(|| select::lift(&form, lifter))
        .or_else(|| slots::lift(&form, lifter))
        .or_else(|| pairs::lift(&form, lifter))
        .or_else(|| moves::lift(&form, lifter))
        .or_else(|| super::float::lift(&form, lifter))
        .or_else(|| floats::lift(&form, lifter))
        .or_else(|| float_parts::lift(&form, lifter))
        .or_else(|| complex::lift(&form, lifter))
        .or_else(|| dot::lift(&form, lifter))
        .or_else(|| hashes::lift(&form, lifter))
        .or_else(|| estimates::lift(&form, lifter))
        .or_else(|| differences::lift(&form, lifter))
        .or_else(|| scattered::lift(&form, lifter))
        .or_else(|| strings::lift(&form, lifter))
}
