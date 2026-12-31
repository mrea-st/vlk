//! Operations on multimedia registers that move lanes, where the vectors of 128 bits do it in
//! a way of their own. The others are the same as on one slot of those.

use iced_x86::OpKind;

use super::super::{BinOp, Expr, LaneOp, Lifter, Mnemonic, Operation};
use super::form::{Form, lane, packed};
use crate::lift::lanes::{lane_shift, lanewise, looked_up, narrowed, window};

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    use Mnemonic::*;
    let mnemonic = form.ins.mnemonic();
    let immediate = form.ins.immediate8();
    match mnemonic {
        Movdq2q => {
            let value = form.element(1, 8)?;
            return form.write(lifter, vec![value], 64);
        }
        Movq2dq => {
            let value = form.element(1, 8)?;
            return form.write(lifter, vec![value, Expr::number(0)], 64);
        }
        _ if form.parts != 1 => return None,
        Pshufw => {
            let source = form.read(1)?;
            let words = (0..4)
                .map(|to| lane(&source, usize::from(immediate >> (2 * to) & 3), 16))
                .collect();
            return form.write(lifter, packed(words, 16), 16);
        }
        _ => {}
    }
    // An interleaving of the low halves reads only that of an operand in memory.
    let low = match mnemonic {
        Punpcklbw => Some(8),
        Punpcklwd => Some(16),
        Punpckldq => Some(32),
        _ => None,
    };
    let [first] = form.read(0)?.try_into().ok()?;
    if let Some(bits) = low {
        let bytes = if form.ins.op1_kind() == OpKind::Memory {
            4
        } else {
            8
        };
        let second = form.element(1, bytes)?;
        let value = Expr::apply(Operation::InterleaveLow(bits), vec![first, second]);
        return form.write(lifter, vec![value], 64);
    }
    let second = form.element(1, 8)?;
    let pack = |from, unsigned| Operation::Pack { from, unsigned };
    let whole = |op, a, b| Expr::apply(op, vec![a, b]);
    let neighbours = |op, bits: u8| {
        let odd = |slot: &Expr| lane_shift(LaneOp::ShiftRight, 2 * bits, slot.clone(), bits.into());
        let odd = narrowed((odd(&first), odd(&second)), 2 * bits);
        let even = narrowed((first.clone(), second.clone()), 2 * bits);
        lanewise(op, bits, even, odd)
    };
    let value = match mnemonic {
        Packsswb => whole(pack(16, false), first, second),
        Packuswb => whole(pack(16, true), first, second),
        Packssdw => whole(pack(32, false), first, second),
        Punpckhbw => whole(Operation::InterleaveHigh(8), first, second),
        Punpckhwd => whole(Operation::InterleaveHigh(16), first, second),
        Punpckhdq => whole(Operation::InterleaveHigh(32), first, second),
        Phaddw => neighbours(LaneOp::Add, 16),
        Phaddd => neighbours(LaneOp::Add, 32),
        Phaddsw => neighbours(LaneOp::AddSaturatingSigned, 16),
        Phsubw => neighbours(LaneOp::Sub, 16),
        Phsubd => neighbours(LaneOp::Sub, 32),
        Phsubsw => neighbours(LaneOp::SubSaturatingSigned, 16),
        // The top bit of a byte of the control asks for zero, the low three number one.
        Pshufb => {
            let control = Expr::bin(BinOp::And, second, Expr::number(0x8787_8787_8787_8787));
            looked_up(control, Expr::number(0), [first])
        }
        Palignr => window(&[second, first], 8 * u64::from(immediate)),
        _ => return None,
    };
    form.write(lifter, vec![value], 64)
}
