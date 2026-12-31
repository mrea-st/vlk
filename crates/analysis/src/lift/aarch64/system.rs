use std::collections::BTreeSet;

use super::{
    BinOp, Cond, Expr, Flags, Instruction, Lifter, Operand, RegRef, Stmt, Write, a64, memory,
    register_width,
};
use crate::lift::flags::{CARRY, OVERFLOW, SIGN, ZERO};
use vlk_arch::arch::aarch64::V0;
use vlk_ir::ir::cfg::{self, Cfg};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::temporaries::AARCH64_OUTPUTS;
use vlk_ir::ir::visit::{assignment, children};
use vlk_ir::ir::{Block, MachineInstruction, StmtKind};

const CHECK_FEATURE: u8 = 40;
const NZCV: u16 = 0x5a10;
const FPSR: u16 = 0x5a21;
/// The flag instructions that decode as writes of a field of the processor state.
const CFINV: u8 = 0;
const XAFLAG: u8 = 1;
const AXFLAG: u8 = 2;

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
    match ins.opcode {
        a64::Opcode::MRS => ins.operands[1] == Operand::SystemReg(NZCV),
        a64::Opcode::MSR => matches!(
            ins.operands[0],
            Operand::PstateField(CFINV | XAFLAG | AXFLAG)
        ),
        _ => false,
    }
}

/// The flags after an instruction that changes some of them and keeps the others.
fn changed_flags(lifter: &Lifter, ins: &Instruction) -> Option<Flags> {
    use a64::Opcode as O;
    let earlier = lifter.out.flags.pending.as_ref();
    let bit = |value: &Expr, at: u8| {
        let moved = Expr::bin(BinOp::Shr, value.clone(), Expr::number(at.into()));
        Expr::bin(BinOp::And, moved, Expr::number(1))
    };
    let or = |a, b| Expr::bin(BinOp::Or, a, b);
    let at = |value, place| Expr::bin(BinOp::Shl, value, Expr::number(place));
    let truth = |cond| lifter.test(cond).select(Expr::number(1), Expr::number(0));
    let both = |a, b| Expr::bin(BinOp::And, a, b);
    Some(match (ins.opcode, ins.operands) {
        (O::SETF8 | O::SETF16, _) => {
            let width: u8 = if ins.opcode == O::SETF8 { 8 } else { 16 };
            let value = lifter.operand(ins.operands[0], 32)?;
            let low = Expr::bin(BinOp::And, value.clone(), Expr::number(mask(width.into())));
            let sign = bit(&value, width - 1);
            let zero = Expr::holds(Cond::Eq, 64, low, Expr::number(0));
            let overflow = Expr::bin(BinOp::Xor, bit(&value, width), sign.clone());
            Flags::stored(or(at(sign, 7), at(zero, 6)), Some(overflow)).keeping(CARRY, earlier)
        }
        (O::RMIF, [source, Operand::Imm16(count), Operand::Imm16(chosen), _]) => {
            let value = lifter.operand(source, 64)?;
            let turned = crate::lift::rotate(value, Expr::number(count.into()), 64, true);
            let kept = [(8, SIGN), (4, ZERO), (2, CARRY), (1, OVERFLOW)]
                .into_iter()
                .filter(|(place, _)| chosen & place == 0)
                .fold(0, |kept, (_, flag)| kept | flag);
            Flags::of_status(&at(turned, 28)).keeping(kept, earlier)
        }
        // A stored carry is the opposite of the one these name.
        (O::MSR, [Operand::PstateField(CFINV), ..]) => {
            Flags::stored(truth(Cond::Cs)?, Some(Expr::number(0)))
                .keeping(SIGN | ZERO | OVERFLOW, earlier)
        }
        (O::MSR, [Operand::PstateField(AXFLAG), ..]) => {
            let zero = or(truth(Cond::Eq)?, truth(Cond::Vs)?);
            let no_carry = or(truth(Cond::Cc)?, truth(Cond::Vs)?);
            Flags::stored(or(at(zero, 6), no_carry), Some(Expr::number(0)))
        }
        (O::MSR, [Operand::PstateField(XAFLAG), ..]) => {
            let sign = both(truth(Cond::Cc)?, truth(Cond::Ne)?);
            let zero = both(truth(Cond::Eq)?, truth(Cond::Cs)?);
            let no_carry = sign.clone();
            let overflow = both(truth(Cond::Cc)?, truth(Cond::Eq)?);
            let byte = or(or(at(sign, 7), at(zero, 6)), no_carry);
            Flags::stored(byte, Some(overflow))
        }
        _ => return None,
    })
}

pub(super) fn lift(lifter: &mut Lifter, ins: &Instruction) -> Option<()> {
    use a64::Opcode as O;
    if let Some(flags) = changed_flags(lifter, ins) {
        lifter.out.set_flags(Some(flags));
        return Some(());
    }
    let mut inputs = Vec::new();
    let mut result = false;
    let instruction = match ins.opcode {
        O::PRFM | O::PRFUM => return Some(()),
        O::HLT => return semihost(lifter, ins.operands[0]),
        O::DMB(option) => MachineInstruction::ArmBarrier { kind: 0, option },
        O::DSB(option) => MachineInstruction::ArmBarrier { kind: 1, option },
        O::SSBB => MachineInstruction::ArmBarrier { kind: 1, option: 0 },
        O::PSSBB => MachineInstruction::ArmBarrier { kind: 1, option: 4 },
        O::SB => MachineInstruction::ArmBarrier { kind: 3, option: 0 },
        O::LDTR
        | O::LDTRB
        | O::LDTRH
        | O::LDTRSB
        | O::LDTRSH
        | O::LDTRSW
        | O::STTR
        | O::STTRB
        | O::STTRH => return unprivileged(lifter, ins),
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
        // Of these, the ones that clear memory or work on another stack stay unsupported.
        O::SYS(ops)
            if let (Operand::ControlReg(crn @ (7 | 8)), Operand::ControlReg(crm)) =
                (ins.operands[1], ins.operands[2])
                && !(crn == 7 && matches!(crm, 4 | 7)) =>
        {
            if !matches!(ins.operands[0], Operand::Register(_, 31)) {
                inputs.push(lifter.operand(ins.operands[0], 64)?);
            }
            MachineInstruction::ArmMaintenance {
                op1: ops.op1(),
                crn: crn as u8,
                crm: crm as u8,
                op2: ops.op2(),
            }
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

/// A load or a store that is checked as one of the lowest privilege.
fn unprivileged(lifter: &mut Lifter, ins: &Instruction) -> Option<()> {
    use a64::Opcode as O;
    let [register, place, ..] = ins.operands;
    let bits = register_width(register)?;
    let (width, signed) = match ins.opcode {
        O::LDTRB | O::STTRB => (1, false),
        O::LDTRH | O::STTRH => (2, false),
        O::LDTRSB => (1, true),
        O::LDTRSH => (2, true),
        O::LDTRSW => (4, true),
        _ => (bits / 8, false),
    };
    let write = matches!(ins.opcode, O::STTR | O::STTRB | O::STTRH);
    let mut inputs = vec![memory::memory(place)?.address];
    let output = RegRef {
        index: AARCH64_OUTPUTS,
        width: 64,
    };
    let mut outputs = Vec::new();
    lifter.out.preserve(Write::Memory);
    if write {
        inputs.push(lifter.operand(register, bits)?);
    } else {
        lifter.out.preserve(Write::Register(output.index, None));
        outputs.push(output);
    }
    let access = MachineInstruction::ArmUnprivileged { width, write };
    lifter
        .out
        .stmts
        .push(Stmt::machine(access, inputs, outputs));
    if write {
        return Some(());
    }
    let value = Expr::reg(output.index, 64);
    let value = if signed {
        Expr::SignExtend {
            value: Box::new(value),
            width,
        }
    } else {
        value
    };
    lifter.put(register, value)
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
