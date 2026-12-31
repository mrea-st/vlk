//! Instructions that compilers have long done without: decimal corrections, a table lookup,
//! frames made by one instruction and far pointers.

use iced_x86::Register;
use vlk_arch::arch::x86::{RAX, RBP, RSP};

use super::atomic::compare_exchange_unlocked;
use super::system::write_segment;
use super::{
    BinOp, Cond, Expr, Flags, Instruction, Lifter, Mnemonic, gpr, hold, hold_at, load_at,
    memory_address, stack_adjust, unknown_flags,
};
use crate::lift::flags::{ADJUST, CARRY, OVERFLOW, PARITY, SIGN, ZERO};

fn and(value: Expr, bits: u64) -> Expr {
    Expr::bin(BinOp::And, value, Expr::number(bits))
}

fn or(a: Expr, b: Expr) -> Expr {
    Expr::bin(BinOp::Or, a, b)
}

/// The second byte of the accumulator.
fn second_byte() -> Expr {
    let shifted = Expr::bin(BinOp::Shr, Expr::reg(RAX, 64), Expr::number(8));
    and(shifted, 0xff)
}

/// `high` and `low` as the 16 bits of ax.
fn joined(high: Expr, low: Expr) -> Expr {
    or(Expr::bin(BinOp::Shl, high, Expr::number(8)), low)
}

/// `value` where `bit`, one or zero, is set and zero elsewhere.
fn where_set(bit: &Expr, value: u64) -> Expr {
    Expr::select(
        Cond::Ne,
        64,
        bit.clone(),
        Expr::number(0),
        Expr::number(value),
        Expr::number(0),
    )
}

pub(super) fn lift(lifter: &mut Lifter, ins: &Instruction) -> Option<()> {
    use Mnemonic::*;
    let low = Lifter::read_reg(RAX, 8);
    match ins.mnemonic() {
        // A base of zero faults.
        Aam => {
            let base = Expr::number(match ins.immediate8() {
                0 => return None,
                base => base.into(),
            });
            let digits = joined(
                Expr::bin(BinOp::DivU, low.clone(), base.clone()),
                Expr::bin(BinOp::ModU, low, base),
            );
            lifter.assign(RAX, 16, digits);
            let flags = Flags::logic(8, Lifter::read_reg(RAX, 8));
            lifter.set_flags(flags.without(CARRY | OVERFLOW | ADJUST));
        }
        Aad => {
            let base = Expr::number(ins.immediate8().into());
            let tens = Expr::bin(BinOp::Mul, second_byte(), base);
            let value = and(Expr::bin(BinOp::Add, low, tens), 0xff);
            lifter.assign(RAX, 16, value);
            let flags = Flags::logic(8, Lifter::read_reg(RAX, 8));
            lifter.set_flags(flags.without(CARRY | OVERFLOW | ADJUST));
        }
        Daa | Das | Aaa | Aas => return corrected(lifter, ins),
        Salc => {
            let Some(carry) = lifter.carry() else {
                return unknown_flags(lifter, ins, CARRY);
            };
            lifter.assign(RAX, 8, where_set(&carry, 0xff));
        }
        Xlatb => lifter.assign(RAX, 8, load_at(memory_address(ins)?, 1)),
        // The nested procedures of higher levels copy the frame pointers of those around them.
        Enter if ins.immediate8_2nd() & 31 == 0 => {
            let bits = lifter.word_bits();
            let bytes = ins.stack_pointer_increment().unsigned_abs() - u32::from(ins.immediate16());
            if bytes != u32::from(bits / 8) {
                return None;
            }
            stack_adjust(lifter, -i64::from(bytes));
            let stack = Lifter::read_reg(RSP, bits);
            let base = Lifter::read_reg(RBP, bits);
            lifter.out.store(stack.clone(), base, bits / 8);
            lifter.assign(RBP, bits, stack);
            stack_adjust(lifter, -i64::from(ins.immediate16()));
        }
        Pusha | Pushad => {
            let bytes = if ins.mnemonic() == Pusha { 2 } else { 4 };
            let stack = Lifter::read_reg(RSP, 32);
            for index in 0..8 {
                let below = Expr::number(u64::from(index + 1) * u64::from(bytes));
                let place = and(Expr::bin(BinOp::Sub, stack.clone(), below), 0xffff_ffff);
                let value = Lifter::read_reg(index, 8 * bytes);
                lifter.out.store(place, value, bytes);
            }
            stack_adjust(lifter, -8 * i64::from(bytes));
        }
        // The stack pointer saved among them is passed over.
        Popa | Popad => {
            let bytes = if ins.mnemonic() == Popa { 2 } else { 4 };
            let stack = Lifter::read_reg(RSP, 32);
            for index in (0..8).filter(|index| *index != RSP) {
                let above = Expr::number(u64::from(7 - index) * u64::from(bytes));
                let place = and(Expr::bin(BinOp::Add, stack.clone(), above), 0xffff_ffff);
                lifter.assign(index, 8 * bytes, load_at(place, bytes));
            }
            stack_adjust(lifter, 8 * i64::from(bytes));
        }
        // A pointer with the selector of its segment after it.
        Les | Lds | Lss | Lfs | Lgs => {
            let segment = match ins.mnemonic() {
                Les => Register::ES,
                Lds => Register::DS,
                Lss => Register::SS,
                Lfs => Register::FS,
                _ => Register::GS,
            };
            let (index, bits) = gpr(ins.op0_register())?;
            let address = memory_address(ins)?;
            let after = Expr::number(u64::from(bits / 8));
            let selector = load_at(Expr::bin(BinOp::Add, address.clone(), after), 2);
            let pointer = hold(lifter, load_at(address, bits / 8));
            write_segment(lifter, segment, selector)?;
            lifter.assign(index, bits, pointer);
        }
        Cmpxchg8b => compare_exchange_unlocked(lifter, memory_address(ins)?, 8),
        Cmpxchg16b => compare_exchange_unlocked(lifter, memory_address(ins)?, 16),
        _ => return None,
    }
    Some(())
}

/// The corrections of al after a sum or a difference of decimal digits, two of them or one
/// that carries into ah.
fn corrected(lifter: &mut Lifter, ins: &Instruction) -> Option<()> {
    use Mnemonic::*;
    let one = || Expr::number(1);
    let bit = |test: crate::lift::flags::Test| test.select(one(), Expr::number(0));
    let adjust = bit(lifter.out.ask(ADJUST, Flags::adjust));
    let (Some(carry), Some(adjust)) = (lifter.carry(), adjust) else {
        return unknown_flags(lifter, ins, CARRY | ADJUST);
    };
    let above = |value, limit| Expr::holds(Cond::Hi, 8, value, Expr::number(limit));
    let low = Lifter::read_reg(RAX, 8);
    let digit = or(above(and(low.clone(), 0xf), 9), adjust);
    // The carry may read registers that keep the earlier flags' operands, which keeping
    // those of the new flags overwrites.
    let carry = hold_at(lifter, 0, carry);
    let digit = hold_at(lifter, 1, digit);
    let subtract = matches!(ins.mnemonic(), Das | Aas);
    let op = if subtract { BinOp::Sub } else { BinOp::Add };
    let fifth = |bit: Expr| Expr::bin(BinOp::Shl, bit, Expr::number(4));
    if matches!(ins.mnemonic(), Aaa | Aas) {
        let ax = Lifter::read_reg(RAX, 16);
        let value = Expr::bin(op, ax, where_set(&digit, 0x106));
        lifter.assign(RAX, 16, and(value, 0xff0f));
        let flags = Flags::stored(or(digit.clone(), fifth(digit)), None);
        lifter.set_flags(flags.without(OVERFLOW | SIGN | ZERO | PARITY));
        return Some(());
    }
    let both = or(above(low.clone(), 0x99), carry);
    let by = or(where_set(&digit, 6), where_set(&both, 0x60));
    let borrowed = Expr::holds(Cond::Cc, 8, low.clone(), where_set(&digit, 6));
    let carry = if subtract { or(both, borrowed) } else { both };
    let value = and(Expr::bin(op, low, by), 0xff);
    let flags = Flags::logic(8, value.clone())
        .byte(lifter.image.isa, 0, |_| Some(fifth(digit.clone())))
        .expect("logical results define every other flag");
    let flags = Flags::stored(or(flags, carry), None).without(OVERFLOW);
    lifter.set_flags(flags);
    lifter.assign(RAX, 8, value);
    Some(())
}
