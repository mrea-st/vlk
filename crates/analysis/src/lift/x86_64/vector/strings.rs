//! Comparisons of two strings of bytes or words, each in one vector.

use super::super::{BinOp, Cond, Expr, Flags, LaneOp, Lifter, Mnemonic, Operation};
use super::form::{Form, clear_from};
use crate::lift::lanes::lanewise;
use vlk_arch::arch::x86::{RAX, RCX, RDX, XMM0};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{Inverted, StringRelation, StringsCompared};

/// The comparison the immediate names.
fn compared(immediate: u8) -> StringsCompared {
    StringsCompared {
        relation: match immediate >> 2 & 3 {
            0 => StringRelation::Any,
            1 => StringRelation::Ranges,
            2 => StringRelation::Each,
            _ => StringRelation::Within,
        },
        bits: if immediate & 1 == 0 { 8 } else { 16 },
        signed: immediate & 2 != 0,
        inverted: match immediate >> 4 & 3 {
            1 => Inverted::Always,
            3 => Inverted::InString,
            _ => Inverted::Never,
        },
    }
}

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    use Mnemonic::*;
    let mnemonic = form.ins.mnemonic();
    // The width of the registers that hold the lengths; else the strings end before a zero.
    let counted = match mnemonic {
        Pcmpistri | Vpcmpistri | Pcmpistrm | Vpcmpistrm => None,
        Pcmpestri | Vpcmpestri | Pcmpestrm | Vpcmpestrm => Some(32),
        Pcmpestri64 | Vpcmpestri64 | Pcmpestrm64 | Vpcmpestrm64 => Some(64),
        _ => return None,
    };
    let immediate = form.ins.immediate8();
    let operation = compared(immediate);
    let elements = operation.elements();
    let strings = [form.read(0)?, form.read(1)?];
    let mut args = Vec::new();
    for (string, register) in strings.into_iter().zip([RAX, RDX]) {
        let string: Vec<Expr> = string
            .into_iter()
            .map(|slot| form.hold(lifter, slot))
            .collect();
        let length = match counted {
            Some(width) => {
                let value = Lifter::read_reg(register, width);
                counted_length(form, lifter, value, width, elements)
            }
            None => length_before_zero(&string, operation.bits, elements),
        };
        args.extend(string);
        args.push(form.hold(lifter, length));
    }
    let shorter = |length: &Expr| {
        let elements = Expr::number(elements.into());
        Expr::holds(Cond::Cc, 64, length.clone(), elements)
    };
    let (first, second) = (shorter(&args[2]), shorter(&args[5]));
    let found = Expr::apply(Operation::CompareStrings(operation), args);
    let found = form.hold(lifter, found);
    let any = Expr::holds(Cond::Ne, 64, found.clone(), Expr::number(0));
    let flags = [(second, 6), (first, 7)]
        .into_iter()
        .fold(any, |flags, (bit, place)| {
            let bit = Expr::bin(BinOp::Shl, bit, Expr::number(place));
            Expr::bin(BinOp::Or, flags, bit)
        });
    let lowest = Expr::bin(BinOp::And, found.clone(), Expr::number(1));
    lifter.set_flags(Flags::stored(flags, Some(lowest)));
    let last = immediate & 0x40 != 0;
    if matches!(
        mnemonic,
        Pcmpistri | Vpcmpistri | Pcmpestri | Vpcmpestri | Pcmpestri64 | Vpcmpestri64
    ) {
        let index = if last {
            let zeros = Expr::apply(Operation::CountLeadingZeros(32), vec![found.clone()]);
            Expr::select(
                Cond::Eq,
                64,
                found,
                Expr::number(0),
                Expr::number(elements.into()),
                Expr::bin(BinOp::Sub, Expr::number(31), zeros),
            )
        } else {
            first_set(found, elements)
        };
        lifter.assign(RCX, 32, index);
        return Some(());
    }
    let values = if last {
        let bits = operation.bits;
        let per_slot = u64::from(64 / bits);
        [0, per_slot].map(|place| {
            let places = Expr::bin(BinOp::Shr, found.clone(), Expr::number(place));
            Expr::apply(Operation::LaneMask(bits), vec![places])
        })
    } else {
        [found, Expr::number(0)]
    };
    for (slot, value) in (XMM0..).zip(values) {
        lifter.assign(slot, 64, value);
    }
    if !form.legacy() {
        clear_from(lifter, 0, 2);
    }
    Some(())
}

/// The place of the lowest bit set in `bits`, or `none` where there is not one.
fn first_set(bits: Expr, none: u32) -> Expr {
    let end = Expr::number(1 << none);
    let bits = Expr::bin(BinOp::Or, bits, end);
    Expr::apply(Operation::CountTrailingZeros(32), vec![bits])
}

fn length_before_zero(string: &[Expr], bits: u8, elements: u32) -> Expr {
    let zeros = string
        .iter()
        .zip([0, 64 / bits])
        .map(|(slot, place)| {
            let zeros = lanewise(LaneOp::Equal, bits, slot.clone(), Expr::number(0));
            let zeros = Expr::apply(Operation::SignBits(bits), vec![zeros]);
            Expr::bin(BinOp::Shl, zeros, Expr::number(place.into()))
        })
        .reduce(|low, high| Expr::bin(BinOp::Or, low, high))
        .unwrap_or(Expr::number(0));
    first_set(zeros, elements)
}

/// The magnitude of a register, but no more than a string has elements.
fn counted_length(form: &Form, lifter: &mut Lifter, value: Expr, width: u8, elements: u32) -> Expr {
    let negated = Expr::bin(BinOp::Sub, Expr::number(0), value.clone());
    let negated = Expr::bin(BinOp::And, negated, Expr::number(mask(width.into())));
    let zero = Expr::number(0);
    let magnitude = Expr::select(Cond::Lt, width, value.clone(), zero, negated, value);
    let magnitude = form.hold(lifter, magnitude);
    let elements = Expr::number(elements.into());
    Expr::select(
        Cond::Hi,
        64,
        magnitude.clone(),
        elements.clone(),
        elements,
        magnitude,
    )
}
