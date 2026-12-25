use super::{
    BinOp, Cond, Expr, Flags, Instruction, Lifter, Mnemonic, OpKind, RAX, RDX, RegRef, Stmt, Write,
    memory_address, memory_width, operand, write_operand,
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

fn wide_compare_exchange(lifter: &mut Lifter, addr: Expr, width: u8) {
    let half = width * 4;
    lifter.out.preserve(Write::Memory);
    for index in [OUTPUT, OUTPUT + 1] {
        lifter.out.preserve(Write::Register(index, None));
    }
    let low_expected = Lifter::read_reg(RAX, half);
    let high_expected = Lifter::read_reg(RDX, half);
    lifter.out.stmts.push(Stmt::machine(
        MachineInstruction::Atomic {
            op: AtomicOp::CompareExchange,
            width,
            ordering: Ordering::SeqCst,
        },
        vec![
            addr,
            Lifter::read_reg(3, half),
            low_expected.clone(),
            Lifter::read_reg(1, half),
            high_expected.clone(),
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
    let low = Expr::reg(OUTPUT, half);
    let high = Expr::reg(OUTPUT + 1, half);
    let difference = Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::Xor, low.clone(), low_expected),
        Expr::bin(BinOp::Xor, high.clone(), high_expected),
    );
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
