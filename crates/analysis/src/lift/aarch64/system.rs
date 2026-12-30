use std::collections::BTreeSet;

use super::{BinOp, Expr, Flags, Instruction, Lifter, Operand, RegRef, Stmt, Write, a64};
use vlk_arch::arch::aarch64::V0;
use vlk_ir::ir::cfg::{self, Cfg};
use vlk_ir::ir::temporaries::AARCH64_OUTPUTS;
use vlk_ir::ir::visit::{assignment, children};
use vlk_ir::ir::{Block, MachineInstruction, StmtKind};

const CHECK_FEATURE: u8 = 40;
const NZCV: u16 = 0x5a10;
const FPSR: u16 = 0x5a21;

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
        index: AARCH64_OUTPUTS,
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
        index: AARCH64_OUTPUTS + offset,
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

/// Whether `ins` writes a constant to a field of the processor state other than the flags.
pub(super) fn writes_state_field(ins: &Instruction) -> bool {
    matches!(ins.operands[0], Operand::PstateField(field) if vlk_ir::ir::arm_state_field(field).is_some())
}

/// Whether `ins` reads the condition flags as a register.
pub(super) fn reads_flags(ins: &Instruction) -> bool {
    ins.opcode == a64::Opcode::MRS && ins.operands[1] == Operand::SystemReg(NZCV)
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
        O::MSR if let [Operand::PstateField(field), Operand::Imm16(value), ..] = ins.operands => {
            vlk_ir::ir::arm_state_field(field)?;
            MachineInstruction::ArmState {
                field,
                value: value as u8,
            }
        }
        O::MRS | O::MSR => {
            let write = ins.opcode == O::MSR;
            let Operand::SystemReg(register) = ins.operands[usize::from(!write)] else {
                return None;
            };
            if write {
                let value = lifter.operand(ins.operands[1], 64)?;
                if register == NZCV {
                    lifter.out.set_flags(Some(Flags::of_status(&value)));
                }
                inputs.push(value);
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
        index: AARCH64_OUTPUTS + offset,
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
        let mut value = Expr::reg(output.index, 64);
        if reads_flags(ins) {
            let (decided, flags) = lifter.out.status_flags(lifter.image.isa);
            let others = Expr::bin(BinOp::And, value, Expr::number(!decided));
            value = Expr::bin(BinOp::Or, others, flags);
        }
        lifter.put(ins.operands[0], value)?;
    }
    Some(())
}

/// Whether what `expr` computes may set a flag of the float status register: an exception
/// of floats, or the saturation of a lane or, in a `scalar` of a vector register, of a choice.
fn sets_status(expr: &Expr, scalar: bool) -> bool {
    match expr {
        Expr::Apply { op, .. } if op.on_floats() || op.on_lanes() => true,
        Expr::Select(_) if scalar => true,
        _ => children(expr)
            .into_iter()
            .any(|child| sets_status(child, scalar)),
    }
}

/// Leaves unsupported each read of the float status register after a computation that may
/// set its flags, which the printed C does not set alike.
pub(super) fn refuse_changed_status(blocks: &mut [Block]) {
    let access = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Machine {
            instruction:
                MachineInstruction::ArmSystem {
                    register: FPSR,
                    write,
                },
            ..
        } => Some(*write),
        _ => None,
    };
    if !blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| access(stmt) == Some(false))
    {
        return;
    }
    let mut refused = BTreeSet::new();
    let mut analysis = cfg::analysis(
        |changed: &mut bool, at, stmt: &Stmt| match access(stmt) {
            Some(true) => *changed = false,
            Some(false) if *changed => {
                refused.insert(at);
            }
            _ => {
                let vectors = V0..V0 + 64;
                let scalar =
                    assignment(stmt).is_some_and(|(dest, _)| vectors.contains(&dest.index));
                *changed |= stmt
                    .operands()
                    .into_iter()
                    .any(|operand| sets_status(operand, scalar));
            }
        },
        |known, other| !std::mem::replace(known, *known | other) && *known,
    );
    let cfg = Cfg::normal(blocks);
    cfg::forward(&mut analysis, blocks, &cfg, [(0, false)]);
    drop(analysis);
    for at in refused.into_iter().rev() {
        let stmts = &mut blocks[at.block].stmts;
        let output = Expr::reg(AARCH64_OUTPUTS, 64);
        // The register that receives what was read.
        let next = stmts.get(at.position + 1).and_then(assignment);
        let writes = match next.filter(|(_, value)| **value == output) {
            Some((dest, _)) => {
                stmts.remove(at.position + 1);
                vec![dest.index]
            }
            None => Vec::new(),
        };
        let stmt = &mut stmts[at.position];
        stmt.kind = StmtKind::Unsupported {
            text: format!("MRS of FPSR at {:#x}", stmt.at.unwrap_or_default()),
            writes: Some(writes),
            reads: Some(Vec::new()),
        };
    }
}
