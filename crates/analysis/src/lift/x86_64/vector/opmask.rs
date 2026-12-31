//! The instructions on opmask registers.

use super::super::{
    BinOp, Cond, Expr, Flags, Instruction, Lifter, Mnemonic, OpKind, gpr, load_at, memory_address,
};
use super::form::mask_slot;
use vlk_ir::ir::semantics::mask;

/// The instructions on mask registers: moves, logic, shifts and the tests
/// that set the flags.
pub(super) fn lift(lifter: &mut Lifter, ins: &Instruction) -> Option<()> {
    use Mnemonic::*;
    if let Some(half) = match ins.mnemonic() {
        Kunpckbw => Some(8),
        Kunpckwd => Some(16),
        Kunpckdq => Some(32),
        _ => None,
    } {
        let low = |index| {
            let slot = mask_slot(ins.op_register(index))?;
            Some(Expr::bin(
                BinOp::And,
                Expr::reg(slot, 64),
                Expr::number(mask(half)),
            ))
        };
        let above = Expr::bin(BinOp::Shl, low(1)?, Expr::number(half.into()));
        let value = Expr::bin(BinOp::Or, above, low(2)?);
        lifter.assign(mask_slot(ins.op0_register())?, 64, value);
        return Some(());
    }
    let bits = match ins.mnemonic() {
        Kmovb | Kandb | Kandnb | Korb | Kxorb | Kxnorb | Knotb | Kortestb | Ktestb | Kshiftlb
        | Kshiftrb | Kaddb => 8,
        Kmovw | Kandw | Kandnw | Korw | Kxorw | Kxnorw | Knotw | Kortestw | Ktestw | Kshiftlw
        | Kshiftrw | Kaddw => 16,
        Kmovd | Kandd | Kandnd | Kord | Kxord | Kxnord | Knotd | Kortestd | Ktestd | Kshiftld
        | Kshiftrd | Kaddd => 32,
        Kmovq | Kandq | Kandnq | Korq | Kxorq | Kxnorq | Knotq | Kortestq | Ktestq | Kshiftlq
        | Kshiftrq | Kaddq => 64,
        _ => return None,
    };
    let width = mask(bits);
    let read = |index: u32| -> Option<Expr> {
        let value = match ins.op_kind(index) {
            OpKind::Register => {
                let register = ins.op_register(index);
                match (mask_slot(register), gpr(register)) {
                    (Some(slot), _) => Expr::reg(slot, 64),
                    (None, Some((slot, register_bits))) => Lifter::read_reg(slot, register_bits),
                    _ => return None,
                }
            }
            OpKind::Memory => load_at(memory_address(ins)?, (bits / 8) as u8),
            _ => return None,
        };
        Some(Expr::bin(BinOp::And, value, Expr::number(width)))
    };
    let write_mask = |lifter: &mut Lifter, value: Expr| -> Option<()> {
        let slot = mask_slot(ins.op0_register())?;
        lifter.assign(slot, 64, Expr::bin(BinOp::And, value, Expr::number(width)));
        Some(())
    };
    let not = |value: Expr| Expr::bin(BinOp::Xor, value, Expr::number(width));
    match ins.mnemonic() {
        Kmovb | Kmovw | Kmovd | Kmovq => {
            let value = read(1)?;
            match ins.op0_kind() {
                OpKind::Register if ins.op0_register().is_k() => write_mask(lifter, value),
                OpKind::Register => {
                    let (slot, register_bits) = gpr(ins.op0_register())?;
                    lifter.assign(slot, register_bits, value);
                    Some(())
                }
                OpKind::Memory => {
                    let addr = memory_address(ins)?;
                    lifter.out.store(addr, value, (bits / 8) as u8);
                    Some(())
                }
                _ => None,
            }
        }
        Knotb | Knotw | Knotd | Knotq => {
            let value = read(1)?;
            write_mask(lifter, not(value))
        }
        Kshiftlb | Kshiftlw | Kshiftld | Kshiftlq | Kshiftrb | Kshiftrw | Kshiftrd | Kshiftrq => {
            let value = read(1)?;
            let count = u32::from(ins.immediate8());
            let shifted = if count >= bits {
                Expr::number(0)
            } else {
                let op = if matches!(ins.mnemonic(), Kshiftlb | Kshiftlw | Kshiftld | Kshiftlq) {
                    BinOp::Shl
                } else {
                    BinOp::Shr
                };
                Expr::bin(op, value, Expr::number(u64::from(count)))
            };
            write_mask(lifter, shifted)
        }
        Kortestb | Kortestw | Kortestd | Kortestq | Ktestb | Ktestw | Ktestd | Ktestq => {
            let a = read(0)?;
            let b = read(1)?;
            let (zero, carry) =
                if matches!(ins.mnemonic(), Kortestb | Kortestw | Kortestd | Kortestq) {
                    let either = Expr::bin(BinOp::Or, a, b);
                    (
                        Expr::holds(Cond::Eq, bits as u8, either.clone(), Expr::number(0)),
                        Expr::holds(Cond::Eq, bits as u8, either, Expr::number(width)),
                    )
                } else {
                    (
                        Expr::holds(
                            Cond::Eq,
                            bits as u8,
                            Expr::bin(BinOp::And, a.clone(), b.clone()),
                            Expr::number(0),
                        ),
                        Expr::holds(
                            Cond::Eq,
                            bits as u8,
                            Expr::bin(BinOp::And, not(a), b),
                            Expr::number(0),
                        ),
                    )
                };
            // Zero in bit 6 and carry in bit 0, as `sahf` reads them;
            // the other flags clear.
            let byte = Expr::bin(
                BinOp::Or,
                carry,
                Expr::bin(BinOp::Shl, zero, Expr::number(6)),
            );
            lifter.set_flags(Flags::stored(byte, Some(Expr::number(0))));
            Some(())
        }
        _ => {
            let a = read(1)?;
            let b = read(2)?;
            let value = match ins.mnemonic() {
                Kandb | Kandw | Kandd | Kandq => Expr::bin(BinOp::And, a, b),
                Kandnb | Kandnw | Kandnd | Kandnq => Expr::bin(BinOp::And, not(a), b),
                Korb | Korw | Kord | Korq => Expr::bin(BinOp::Or, a, b),
                Kxorb | Kxorw | Kxord | Kxorq => Expr::bin(BinOp::Xor, a, b),
                Kxnorb | Kxnorw | Kxnord | Kxnorq => not(Expr::bin(BinOp::Xor, a, b)),
                Kaddb | Kaddw | Kaddd | Kaddq => Expr::bin(BinOp::Add, a, b),
                _ => return None,
            };
            write_mask(lifter, value)
        }
    }
}
