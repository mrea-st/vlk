use super::{BinOp, Expr, Flags, Instruction, Lifter, Operand, RegRef, Stmt, Write, a64};
use vlk_ir::ir::MachineInstruction;

const CHECK_FEATURE: u8 = 40;

pub(super) fn hint(lifter: &mut Lifter, operands: [Operand; 4]) -> Option<()> {
    let (Operand::ControlReg(high), Operand::Immediate(low)) = (operands[0], operands[1]) else {
        return None;
    };
    let number = (high << 3) as u8 | low as u8;
    if number != CHECK_FEATURE {
        if let Some(hint) = crate::lift::arm_hint(number) {
            lifter.out.preserve(Write::Memory);
            lifter.out.stmts.push(hint);
        }
        return Some(());
    }
    lifter.out.preserve(Write::Memory);
    let output = RegRef {
        index: vlk_ir::ir::temporaries::AARCH64_OUTPUTS,
        width: 64,
    };
    lifter.out.preserve(Write::Register(output.index, None));
    lifter.out.stmts.push(Stmt::machine(
        MachineInstruction::ArmHint { number },
        vec![Expr::reg(16, 64)],
        vec![output],
    ));
    lifter.put(
        Operand::Register(a64::SizeCode::X, 16),
        Expr::reg(output.index, 64),
    )
}

/// `hlt #0xf000`, which calls the host of the program and goes on. Any other `hlt` stops
/// for a debugger.
fn semihost(lifter: &mut Lifter, operand: Operand) -> Option<()> {
    if operand != Operand::Imm16(0xf000) {
        return None;
    }
    lifter.out.preserve(Write::Memory);
    let outputs = [0, 1].map(|offset| RegRef {
        index: vlk_ir::ir::temporaries::AARCH64_OUTPUTS + offset,
        width: 64,
    });
    for output in outputs {
        lifter.out.preserve(Write::Register(output.index, None));
    }
    lifter.out.stmts.push(Stmt::machine(
        MachineInstruction::ArmSemihost { wide: true },
        vec![Expr::reg(0, 64), Expr::reg(1, 64)],
        outputs.to_vec(),
    ));
    for (register, output) in (0..).zip(outputs) {
        lifter.put(
            Operand::Register(a64::SizeCode::X, register),
            Expr::reg(output.index, 64),
        )?;
    }
    Some(())
}

/// Whether `ins` reads a random number (RNDR or RNDRRS), which sets the zero flag where
/// there is none to give and clears the other flags.
pub(super) fn reads_random(ins: &Instruction) -> bool {
    ins.opcode == a64::Opcode::MRS && matches!(ins.operands[1], Operand::SystemReg(0x5920 | 0x5921))
}

pub(super) fn lift(lifter: &mut Lifter, ins: &Instruction) -> Option<()> {
    use a64::Opcode as O;
    let mut inputs = Vec::new();
    let mut result = false;
    let instruction = match ins.opcode {
        O::PRFM | O::PRFUM => return Some(()),
        O::HLT => return semihost(lifter, ins.operands[0]),
        O::DMB(option) => MachineInstruction::ArmBarrier { kind: 0, option },
        O::DSB(option) => MachineInstruction::ArmBarrier { kind: 1, option },
        O::ISB => {
            let Operand::Imm16(option) = ins.operands[0] else {
                return None;
            };
            MachineInstruction::ArmBarrier {
                kind: 2,
                option: option as u8,
            }
        }
        O::MRS | O::MSR => {
            let write = ins.opcode == O::MSR;
            let Operand::SystemReg(register) = ins.operands[usize::from(!write)] else {
                return None;
            };
            // Nothing in the IR holds the flags of NZCV and FPSR, which other
            // instructions write.
            if matches!(register, 0x5a10 | 0x5a21) {
                return None;
            }
            if write {
                inputs.push(lifter.operand(ins.operands[1], 64)?);
            }
            result = !write;
            MachineInstruction::ArmSystem { register, write }
        }
        O::SYS(ops)
            if ops.op1() == 3
                && ops.op2() == 1
                && ins.operands[1] == Operand::ControlReg(7)
                && ins.operands[2] == Operand::ControlReg(4) =>
        {
            inputs.push(lifter.operand(ins.operands[0], 64)?);
            MachineInstruction::ArmCacheZero
        }
        O::PACGA => {
            inputs.push(lifter.operand(ins.operands[1], 64)?);
            inputs.push(lifter.operand(ins.operands[2], 64)?);
            result = true;
            MachineInstruction::ArmPacGeneric
        }
        _ => return None,
    };
    let [output, failed] = [0, 1].map(|offset| RegRef {
        index: vlk_ir::ir::temporaries::AARCH64_OUTPUTS + offset,
        width: 64,
    });
    let mut outputs = Vec::new();
    if result {
        outputs.push(output);
    }
    if reads_random(ins) {
        outputs.push(failed);
        let zero = Expr::bin(BinOp::Shl, Expr::reg(failed.index, 64), Expr::number(6));
        let no_carry = Expr::number(1);
        lifter.out.set_flags(Some(Flags::stored(
            Expr::bin(BinOp::Or, zero, no_carry),
            Some(Expr::number(0)),
        )));
    } else {
        lifter.out.preserve(Write::Register(output.index, None));
    }
    if instruction != MachineInstruction::ArmPacGeneric {
        lifter.out.preserve(Write::Memory);
    }
    lifter
        .out
        .stmts
        .push(Stmt::machine(instruction, inputs, outputs));
    if result {
        lifter.put(ins.operands[0], Expr::reg(output.index, 64))?;
    }
    Some(())
}
