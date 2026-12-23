use super::{Expr, Instruction, Lifter, Operand, RegRef, Stmt, Write, a64};
use vlk_ir::ir::MachineInstruction;

pub(super) fn lift(lifter: &mut Lifter, ins: &Instruction) -> Option<()> {
    use a64::Opcode as O;
    let mut inputs = Vec::new();
    let mut result = false;
    let instruction = match ins.opcode {
        O::PRFM | O::PRFUM => return Some(()),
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
    let output = RegRef {
        index: vlk_ir::ir::temporaries::AARCH64_OUTPUTS,
        width: 64,
    };
    if instruction != MachineInstruction::ArmPacGeneric {
        lifter.out.preserve(Write::Memory);
    }
    lifter.out.preserve(Write::Register(output.index, None));
    lifter.out.stmts.push(Stmt::machine(
        instruction,
        inputs,
        if result { vec![output] } else { vec![] },
    ));
    if result {
        lifter.put(ins.operands[0], Expr::reg(output.index, 64))?;
    }
    Some(())
}
