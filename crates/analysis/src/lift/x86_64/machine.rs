use super::{DIRECTION, Lifter, Write, load_at, stack_adjust};
use crate::lift::flags::Flags;
use crate::lift::flags::{ADJUST, PARITY};
use iced_x86::Mnemonic;
use vlk_arch::arch::RegisterIndex;
use vlk_arch::arch::x86::{RAX, RBX, RCX, RDX, RSP};
use vlk_ir::ir::{BinOp, Cond, Expr, MachineInstruction, RegRef, Stmt};

pub(super) const OUTPUT: RegisterIndex = vlk_ir::ir::temporaries::X86_OUTPUTS;

/// The processor's flags register, for flags no instruction here set.
pub(super) fn read_flags(lifter: &mut Lifter<'_>) -> Expr {
    let inputs = vec![Expr::number(0), Expr::number(0)];
    let [flags] = run(lifter, MachineInstruction::ReadFlags, inputs);
    flags
}

/// The instructions that ask the processor for something.
pub(super) fn lift(lifter: &mut Lifter<'_>, mnemonic: Mnemonic) -> Option<()> {
    let bytes = match mnemonic {
        Mnemonic::Pushf | Mnemonic::Popf => 2,
        Mnemonic::Pushfd | Mnemonic::Popfd => 4,
        _ => 8,
    };
    match mnemonic {
        Mnemonic::Cpuid => {
            let inputs = vec![Lifter::read_reg(RAX, 32), Lifter::read_reg(RCX, 32)];
            let outputs = run::<4>(lifter, MachineInstruction::Cpuid, inputs);
            for (register, output) in [RAX, RBX, RCX, RDX].into_iter().zip(outputs) {
                lifter.assign(register, 32, output);
            }
        }
        Mnemonic::Xgetbv => {
            let inputs = vec![Lifter::read_reg(RCX, 32)];
            let [value] = run(lifter, MachineInstruction::Xgetbv, inputs);
            split(lifter, value);
        }
        Mnemonic::Rdtsc => {
            let [value] = run(lifter, MachineInstruction::Rdtsc, Vec::new());
            split(lifter, value);
        }
        Mnemonic::Rdtscp => {
            let [value, processor] = run(lifter, MachineInstruction::Rdtscp, Vec::new());
            split(lifter, value);
            lifter.assign(RCX, 32, processor);
        }
        Mnemonic::Pushf | Mnemonic::Pushfd | Mnemonic::Pushfq => {
            let mut known = 1 << 10;
            let mut bits = Expr::bin(BinOp::Shl, Expr::reg(DIRECTION, 64), Expr::number(10));
            for (test, bit) in [
                (lifter.test(Cond::Cc), 0),
                (lifter.out.ask(PARITY, |flags| flags.parity(true)), 2),
                (lifter.out.ask(ADJUST, Flags::adjust), 4),
                (lifter.test(Cond::Eq), 6),
                (lifter.test(Cond::Mi), 7),
                (lifter.test(Cond::Vs), 11),
            ] {
                if let Some(value) = test.select(Expr::number(1 << bit), Expr::number(0)) {
                    known |= 1 << bit;
                    bits = Expr::bin(BinOp::Or, bits, value);
                }
            }
            let inputs = vec![Expr::number(known), bits];
            let [flags] = run(lifter, MachineInstruction::ReadFlags, inputs);
            stack_adjust(lifter, -i64::from(bytes));
            lifter.out.store(Lifter::read_reg(RSP, 64), flags, bytes);
        }
        Mnemonic::Popf | Mnemonic::Popfd | Mnemonic::Popfq => {
            let inputs = vec![load_at(Lifter::read_reg(RSP, 64), bytes)];
            let [flags] = run(lifter, MachineInstruction::WriteFlags, inputs);
            stack_adjust(lifter, i64::from(bytes));
            let bit = |bit| {
                let shifted = Expr::bin(BinOp::Shr, flags.clone(), Expr::number(bit));
                Expr::bin(BinOp::And, shifted, Expr::number(1))
            };
            lifter.set_flags(Flags::stored(flags.clone(), Some(bit(11))));
            lifter.assign(DIRECTION, 64, bit(10));
        }
        _ => return None,
    }
    Some(())
}

pub(super) fn run<const N: usize>(
    lifter: &mut Lifter<'_>,
    instruction: MachineInstruction,
    inputs: Vec<Expr>,
) -> [Expr; N] {
    let registers: [RegisterIndex; N] =
        std::array::from_fn(|offset| OUTPUT + offset as RegisterIndex);
    for register in registers {
        lifter.out.preserve(Write::Register(register, None));
    }
    lifter.out.stmts.push(Stmt::machine(
        instruction,
        inputs,
        registers.map(|index| RegRef { index, width: 64 }).to_vec(),
    ));
    registers.map(|register| Expr::reg(register, 64))
}

/// Puts the halves of `value` in edx and eax.
fn split(lifter: &mut Lifter<'_>, value: Expr) {
    let high = Expr::bin(BinOp::Shr, value.clone(), Expr::number(32));
    lifter.assign(RAX, 32, value);
    lifter.assign(RDX, 32, high);
}

#[cfg(test)]
mod tests;
