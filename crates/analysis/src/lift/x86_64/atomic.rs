use super::{
    BinOp, Cond, Expr, Flags, Instruction, Lifter, Mnemonic, OpKind, RAX, RDX, RegRef, Stmt, Write,
    hold_at, load_at, memory_address, memory_width, operand, write_operand,
};
use crate::lift::flags;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{AtomicOp, MachineInstruction, Ordering};

const OUTPUT: RegisterIndex = vlk_ir::ir::temporaries::X86_ATOMIC;

pub(super) fn is_atomic(instruction: &Instruction) -> bool {
    instruction.has_lock_prefix()
        || instruction.mnemonic() == Mnemonic::Xchg
            && (instruction.op0_kind() == OpKind::Memory
                || instruction.op1_kind() == OpKind::Memory)
}

pub(super) fn lift(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    let mut addr = memory_address(instruction)?;
    let width = if instruction.mnemonic() == Mnemonic::Cmpxchg16b {
        16
    } else {
        memory_width(instruction)?
    };
    let op = match instruction.mnemonic() {
        Mnemonic::Add | Mnemonic::Inc | Mnemonic::Xadd => AtomicOp::Add,
        Mnemonic::Sub | Mnemonic::Dec => AtomicOp::Sub,
        Mnemonic::And | Mnemonic::Btr => AtomicOp::And,
        Mnemonic::Or | Mnemonic::Bts => AtomicOp::Or,
        Mnemonic::Xor | Mnemonic::Btc => AtomicOp::Xor,
        Mnemonic::Xchg => AtomicOp::Exchange,
        Mnemonic::Cmpxchg | Mnemonic::Cmpxchg8b | Mnemonic::Cmpxchg16b => AtomicOp::CompareExchange,
        _ => return None,
    };
    let bits = width * 8;
    if matches!(
        instruction.mnemonic(),
        Mnemonic::Cmpxchg8b | Mnemonic::Cmpxchg16b
    ) {
        wide_compare_exchange(lifter, addr, width);
        return Some(());
    }
    let source_index = if instruction.op0_kind() == OpKind::Memory {
        1
    } else {
        0
    };
    let source = match instruction.mnemonic() {
        Mnemonic::Inc | Mnemonic::Dec => Expr::number(1),
        _ => operand(instruction, source_index)?,
    };
    let bit_op = matches!(
        instruction.mnemonic(),
        Mnemonic::Bts | Mnemonic::Btr | Mnemonic::Btc
    );
    let bit = Expr::bin(
        BinOp::And,
        source.clone(),
        Expr::number(u64::from(bits - 1)),
    );
    if bit_op && instruction.op1_kind() == OpKind::Register {
        addr = super::integer::bit_string_word(addr, source.clone(), width);
    }
    let argument = if bit_op {
        let mask = Expr::bin(BinOp::Shl, Expr::number(1), bit.clone());
        if op == AtomicOp::And {
            Expr::bin(BinOp::Xor, mask, Expr::number(u64::MAX))
        } else {
            mask
        }
    } else {
        source.clone()
    };
    let expected = Lifter::read_reg(RAX, bits);
    lifter.out.preserve(Write::Memory);
    lifter.out.preserve(Write::Register(OUTPUT, None));
    let mut inputs = vec![addr, argument];
    if op == AtomicOp::CompareExchange {
        inputs.push(expected.clone());
    }
    lifter.out.stmts.push(Stmt::machine(
        MachineInstruction::Atomic {
            op,
            width,
            ordering: Ordering::SeqCst,
        },
        inputs,
        vec![RegRef {
            index: OUTPUT,
            width: bits,
        }],
    ));
    let old = Expr::reg(OUTPUT, bits);
    if bit_op {
        let carry = Expr::bin(BinOp::And, Expr::bin(BinOp::Shr, old, bit), Expr::number(1));
        lifter.set_flags(Flags::bit_tested(carry, lifter.earlier()));
    } else if op == AtomicOp::CompareExchange {
        lifter.set_flags(Flags::difference(bits, expected.clone(), old.clone()));
        super::integer::write_accumulator(lifter, old, expected, bits);
    } else if op == AtomicOp::Exchange {
        write_operand(lifter, instruction, source_index, old)?;
    } else {
        let binary = match op {
            AtomicOp::Add => BinOp::Add,
            AtomicOp::Sub => BinOp::Sub,
            AtomicOp::And => BinOp::And,
            AtomicOp::Or => BinOp::Or,
            AtomicOp::Xor => BinOp::Xor,
            _ => return None,
        };
        let flags = match op {
            AtomicOp::Add => Flags::sum(bits, old.clone(), source),
            AtomicOp::Sub => Flags::difference(bits, old.clone(), source),
            _ => Flags::logic(bits, Expr::bin(binary, old.clone(), source)),
        };
        lifter.set_flags(
            if matches!(instruction.mnemonic(), Mnemonic::Inc | Mnemonic::Dec) {
                flags.keeping(flags::CARRY, lifter.earlier())
            } else {
                flags
            },
        );
        if instruction.mnemonic() == Mnemonic::Xadd {
            write_operand(lifter, instruction, 1, old)?;
        }
    }
    Some(())
}

/// The same without a lock: two loads, and two stores that write what is there where it
/// differs from what is expected.
pub(super) fn compare_exchange_unlocked(lifter: &mut Lifter, addr: Expr, width: u8) {
    let half = width / 2;
    let bits = half * 8;
    let above = Expr::bin(BinOp::Add, addr.clone(), Expr::number(half.into()));
    let low = hold_at(lifter, 0, load_at(addr.clone(), half));
    let high = hold_at(lifter, 1, load_at(above.clone(), half));
    let difference = difference([&low, &high], bits);
    let difference = hold_at(lifter, 2, difference);
    for (place, new, found) in [(addr, 3, &low), (above, 1, &high)] {
        let value = Expr::select(
            Cond::Eq,
            bits,
            difference.clone(),
            Expr::number(0),
            Lifter::read_reg(new, bits),
            found.clone(),
        );
        lifter.out.store(place, value, half);
    }
    finish_wide(lifter, [low, high], difference, bits);
}

/// Zero where the halves `found` are those expected.
fn difference(found: [&Expr; 2], half: u8) -> Expr {
    let [low, high] = found;
    let differ = |found: &Expr, register| {
        Expr::bin(BinOp::Xor, found.clone(), Lifter::read_reg(register, half))
    };
    Expr::bin(BinOp::Or, differ(low, RAX), differ(high, RDX))
}

fn wide_compare_exchange(lifter: &mut Lifter, addr: Expr, width: u8) {
    let half = width * 4;
    lifter.out.preserve(Write::Memory);
    for index in [OUTPUT, OUTPUT + 1] {
        lifter.out.preserve(Write::Register(index, None));
    }
    lifter.out.stmts.push(Stmt::machine(
        MachineInstruction::Atomic {
            op: AtomicOp::CompareExchange,
            width,
            ordering: Ordering::SeqCst,
        },
        vec![
            addr,
            Lifter::read_reg(3, half),
            Lifter::read_reg(RAX, half),
            Lifter::read_reg(1, half),
            Lifter::read_reg(RDX, half),
        ],
        vec![
            RegRef {
                index: OUTPUT,
                width: half,
            },
            RegRef {
                index: OUTPUT + 1,
                width: half,
            },
        ],
    ));
    let [low, high] = [OUTPUT, OUTPUT + 1].map(|index| Expr::reg(index, half));
    let difference = difference([&low, &high], half);
    finish_wide(lifter, [low, high], difference, half);
}

/// The flags, and the registers of what was expected.
fn finish_wide(lifter: &mut Lifter, [low, high]: [Expr; 2], difference: Expr, half: u8) {
    let equal = Flags::difference(half, difference.clone(), Expr::number(0));
    lifter.set_flags(equal.keeping(flags::ALL & !flags::ZERO, lifter.earlier()));
    // Both decisions are made before either expected register changes.
    let kept = |register: RegisterIndex, found: Expr| {
        Expr::select(
            Cond::Eq,
            half,
            difference.clone(),
            Expr::number(0),
            Expr::reg(register, 64),
            found,
        )
    };
    let accumulator = lifter.out.hold(kept(RAX, low));
    lifter.assign(RDX, 64, kept(RDX, high));
    lifter.assign(RAX, 64, accumulator);
}
