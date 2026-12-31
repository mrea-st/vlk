//! Loads and stores of elements each at an address of its own.

use super::super::operands::element_address;
use super::super::{BinOp, Expr, LaneOp, Lifter, Mnemonic};
use super::form::{Form, clear_from, lane, low_bits, packed, store_selected, vector};
use crate::lift::lanes::{complement, lanewise};
use vlk_arch::arch::x86::vector_slot;
use vlk_ir::ir::MachineInstruction;

/// The widths of the numbers in the index and of the elements, and whether these are stored.
fn widths(mnemonic: Mnemonic) -> Option<(u32, u32, bool)> {
    use Mnemonic::*;
    Some(match mnemonic {
        Vpgatherdd | Vgatherdps => (32, 32, false),
        Vpgatherdq | Vgatherdpd => (32, 64, false),
        Vpgatherqd | Vgatherqps => (64, 32, false),
        Vpgatherqq | Vgatherqpd => (64, 64, false),
        Vpscatterdd | Vscatterdps => (32, 32, true),
        Vpscatterdq | Vscatterdpd => (32, 64, true),
        Vpscatterqd | Vscatterqps => (64, 32, true),
        Vpscatterqq | Vscatterqpd => (64, 64, true),
        _ => return None,
    })
}

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    let (from, bits, stores) = widths(form.ins.mnemonic())?;
    let (number, parts) = vector(form.ins.memory_index())?;
    let indices: Vec<Expr> = (0..parts)
        .map(|part| {
            let slot = vector_slot(number, part as _).expect("a vector register below 32");
            Expr::reg(slot, 64)
        })
        .collect();
    let lanes = (parts * (64 / from) as usize).min(form.parts * (64 / bits) as usize);
    let address = |index| {
        let number = lane(&indices, index, from);
        let number = if from == 64 {
            number
        } else {
            Expr::SignExtend {
                value: Box::new(number),
                width: 4,
            }
        };
        element_address(form.ins, number)
    };
    // The opmask, or the signs of a third vector, choose the elements. Either is clear once
    // all of them are done.
    let signs = match form.mask {
        Some(_) => None,
        None => Some(form.read(2)?),
    };
    let selected = |index: usize| {
        let (bits_of, place) = match &signs {
            Some(signs) => (lane(signs, index, bits), u64::from(bits) - 1),
            None => (form.selected(), index as u64),
        };
        low_bits(Expr::bin(BinOp::Shr, bits_of, Expr::number(place)), 1)
    };
    if stores {
        let source = form.read(1)?;
        for index in 0..lanes {
            let value = lane(&source, index, bits);
            store_selected(
                lifter,
                address(index),
                selected(index),
                vec![value],
                (1, bits),
            );
        }
    } else {
        let load = MachineInstruction::LoadLanes {
            lanes: 1,
            bits: bits as u8,
        };
        let loaded = (0..lanes)
            .map(|index| form.compute(lifter, load, vec![address(index), selected(index)]))
            .collect();
        let mut values = packed(loaded, bits);
        if let Some(signs) = &signs {
            values = values
                .into_iter()
                .zip(form.old()?)
                .zip(signs)
                .map(|((value, old), signs)| {
                    let count = Expr::number(u64::from(bits) - 1);
                    let loaded =
                        lanewise(LaneOp::ShiftRightSigned, bits as u8, signs.clone(), count);
                    let kept = Expr::bin(BinOp::And, old, complement(loaded));
                    Expr::bin(BinOp::Or, value, kept)
                })
                .collect();
        }
        form.write_lanes(lifter, values, (lanes, bits))?;
    }
    match form.mask {
        Some(mask) => lifter.assign(mask, 64, Expr::number(0)),
        None => clear_from(lifter, vector(form.ins.op_register(2))?.0, 0),
    }
    Some(())
}
