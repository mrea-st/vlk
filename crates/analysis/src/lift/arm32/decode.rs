use super::instruction::{self, Instruction, Op};
use crate::lift::Decoded;
use vlk_ir::ir::Cond;
use vlk_loader::loader::{ArmMode, Image};

pub(in crate::lift) enum Step {
    /// A branch past conditional instructions that need one, taken when
    /// `condition`, the inverse of theirs, holds.
    Guard {
        condition: Cond,
        target: u64,
        /// Whether no instruction before this one has the same branch.
        first: bool,
    },
    Execute {
        /// The condition the instruction runs under, None when it always runs.
        condition: Option<Cond>,
        /// Whether a guard before it has decided the condition.
        guarded: bool,
        instruction: Instruction,
        pc: u64,
        next: u64,
        target: Option<u64>,
    },
    Undecodable,
}

/// The function's steps, and why they stop before its end if they do.
pub(in crate::lift) fn decode(
    image: &Image,
    bytes: &[u8],
    addr: u64,
) -> (Vec<Decoded<Step>>, Option<String>) {
    let (decoded, stop) = instructions(image, bytes, addr);
    (guard(decoded), stop)
}

/// Whether the instruction may need a branch past it to run under a
/// condition: it leaves the straight line of code, accesses memory or sets
/// the flags.
fn needs_branch(instruction: &Instruction) -> bool {
    instruction.leaves() || instruction.accesses_memory() || instruction.changes_flags()
}

/// The steps with a branch past each run of instructions under one condition
/// that needs one. The run ends with an instruction that changes the flags,
/// since the next is tested on the new ones. Every instruction of it has the
/// branch before it, for code that enters the run there. Other conditional
/// instructions keep their condition, and run when it holds.
fn guard(decoded: Vec<Decoded<Step>>) -> Vec<Decoded<Step>> {
    let condition = |step: &Decoded<Step>| match &step.instruction {
        Step::Execute { condition, .. } => *condition,
        _ => None,
    };
    let is = |step: &Decoded<Step>, test: fn(&Instruction) -> bool| {
        matches!(&step.instruction, Step::Execute { instruction, .. }
            if test(instruction))
    };
    let mut guarded = Vec::with_capacity(decoded.len());
    let mut rest = decoded.into_iter().peekable();
    while let Some(first) = rest.next() {
        let Some(cond) = condition(&first) else {
            guarded.push(first);
            continue;
        };
        let mut run = vec![first];
        while let Some(last) = run.last()
            && !is(last, Instruction::changes_flags)
            && let Some(next) =
                rest.next_if(|next| next.pc == last.next && condition(next) == Some(cond))
        {
            run.push(next);
        }
        if !run.iter().any(|step| is(step, needs_branch)) {
            guarded.extend(run);
            continue;
        }
        let end = run.last().map_or(0, |last| last.next);
        for (index, mut step) in run.into_iter().enumerate() {
            guarded.push(Decoded {
                pc: step.pc,
                next: step.pc + 1,
                instruction: Step::Guard {
                    condition: cond.invert(),
                    target: end,
                    first: index == 0,
                },
            });
            step.pc += 1;
            if let Step::Execute { guarded, .. } = &mut step.instruction {
                *guarded = true;
            }
            guarded.push(step);
        }
    }
    guarded
}

fn instructions(image: &Image, bytes: &[u8], addr: u64) -> (Vec<Decoded<Step>>, Option<String>) {
    let mut decoded = Vec::new();
    let mut offset = 0;
    // The IT block's state as `ITSTATE` holds it: the condition of the next
    // instruction on top, zero outside.
    let mut block = 0u8;
    while offset < bytes.len() {
        let Some(pc) = addr.checked_add(offset as u64) else {
            return (decoded, Some("ARM instruction address overflow".into()));
        };
        let mode = image.arm_mode(pc & !1);
        if mode == ArmMode::Data {
            offset += 1;
            continue;
        }
        let rest = &bytes[offset..];
        let len = instruction::length(rest, mode);
        let Some(next) = pc.checked_add(len as u64) else {
            return (
                decoded,
                Some(format!("ARM instruction address overflow at 0x{pc:x}")),
            );
        };
        let Some(instruction) = instruction::decode(rest, mode, block != 0) else {
            if block != 0 || rest.len() < len {
                return (
                    decoded,
                    Some(format!("undecodable instruction at 0x{pc:x}")),
                );
            }
            decoded.push(Decoded {
                pc,
                next,
                instruction: Step::Undecodable,
            });
            offset += len;
            continue;
        };
        let mut condition = instruction.condition;
        if let Op::IfThen {
            condition: first,
            mask,
        } = instruction.op
        {
            if block != 0 {
                return (decoded, Some(format!("nested IT at 0x{pc:x}")));
            }
            block = first << 4 | mask;
        } else if block != 0 {
            condition = Cond::from_code(block >> 4);
            block = if block & 7 == 0 {
                0
            } else {
                block & 0xe0 | block << 1 & 0x1f
            };
        }
        decoded.push(Decoded {
            pc,
            next,
            instruction: Step::Execute {
                condition,
                guarded: false,
                target: image
                    .relocations
                    .get(&pc)
                    .copied()
                    .or_else(|| instruction.target(pc)),
                instruction,
                pc,
                next,
            },
        });
        offset += len;
    }
    let stop = (block != 0).then(|| "truncated ARM IT block".into());
    (decoded, stop)
}
