use yaxpeax_arm::armv7::{self, Instruction, Opcode, Operand};

use super::instruction_fallback;
use super::literals::double_literal;
use crate::lift::Decoded;
use vlk_ir::ir::Cond;
use vlk_loader::loader::{ArmMode, Image};

pub(in crate::lift) enum Step {
    /// A branch past conditional instructions that need one, taken when
    /// `condition`, the inverse of theirs, holds.
    Guard {
        condition: Cond,
        target: u64,
    },
    Execute {
        /// The condition the instruction runs under, unless a guard before
        /// it decides or it runs always.
        condition: Option<Cond>,
        instruction: Instruction,
        additional: Option<instruction_fallback::Instruction>,
        pc: u64,
        next: u64,
        target: Option<u64>,
    },
    Undecodable {
        text: String,
    },
}

pub(super) fn signed(value: u32, bits: u32) -> i64 {
    i64::from((value << (32 - bits)) as i32 >> (32 - bits))
}

/// Whether the instruction may branch, call, raise an exception or write
/// the pc, so that the code after it need not run next.
fn leaves_line(instruction: &Instruction) -> bool {
    matches!(
        instruction.opcode,
        Opcode::B
            | Opcode::BL
            | Opcode::BLX
            | Opcode::BX
            | Opcode::BXJ
            | Opcode::CBZ
            | Opcode::CBNZ
            | Opcode::TBB
            | Opcode::TBH
            | Opcode::UDF
            | Opcode::BKPT
            | Opcode::SVC
            | Opcode::HVC
            | Opcode::SMC
            | Opcode::ERET
            | Opcode::RFE(..)
    ) || instruction.operands.iter().any(|operand| match operand {
        Operand::Reg(reg) | Operand::RegWBack(reg, _) => reg.number() == 15,
        Operand::RegList(list) => list & (1 << 15) != 0,
        _ => false,
    })
}

pub(super) fn target(instruction: &Instruction, bytes: &[u8], pc: u64) -> Option<u64> {
    if !matches!(
        instruction.opcode,
        Opcode::B | Opcode::BL | Opcode::BLX | Opcode::CBZ | Opcode::CBNZ
    ) {
        return None;
    }
    if matches!(instruction.operands[0], Operand::Reg(_))
        && !matches!(instruction.opcode, Opcode::CBZ | Opcode::CBNZ)
    {
        return None;
    }
    let [first, second, ..] = bytes else {
        return None;
    };
    let half = u32::from(u16::from_le_bytes([*first, *second]));
    let offset = if !instruction.thumb {
        let [a, b, c, d, ..] = bytes else {
            return None;
        };
        let word = u32::from_le_bytes([*a, *b, *c, *d]);
        signed((word & 0xffffff) << 2, 26)
            + 8
            + if instruction.opcode == Opcode::BLX {
                i64::from((word >> 23) & 2)
            } else {
                0
            }
    } else if !instruction.wide {
        if matches!(instruction.opcode, Opcode::CBZ | Opcode::CBNZ) {
            i64::from(((half >> 3) & 0x1f) * 2 + ((half >> 9) & 1) * 64) + 4
        } else if half & 0xf000 == 0xd000 {
            signed((half & 255) << 1, 9) + 4
        } else {
            signed((half & 2047) << 1, 12) + 4
        }
    } else {
        let [_, _, third, fourth, ..] = bytes else {
            return None;
        };
        let low = u32::from(u16::from_le_bytes([*third, *fourth]));
        let s = (half >> 10) & 1;
        let j1 = (low >> 13) & 1;
        let j2 = (low >> 11) & 1;
        if low & 0xd000 == 0x8000 {
            signed(
                s << 20 | j2 << 19 | j1 << 18 | (half & 63) << 12 | (low & 2047) << 1,
                21,
            ) + 4
        } else {
            signed(
                s << 24
                    | (1 ^ j1 ^ s) << 23
                    | (1 ^ j2 ^ s) << 22
                    | (half & 1023) << 12
                    | (low & 2047) << 1,
                25,
            ) + 4
        }
    };
    let base = if instruction.thumb && instruction.opcode == Opcode::BLX {
        pc & !3
    } else {
        pc
    };
    Some((base as u32).wrapping_add(offset as u32) as u64 & !1)
}

pub(super) fn decode(
    image: &Image,
    bytes: &[u8],
    addr: u64,
) -> (Vec<Decoded<Step>>, Option<String>) {
    let mut blocks = Vec::new();
    let (decoded, stop) = decode_conditional(image, bytes, addr, &mut blocks);
    (guard(decoded, &blocks), stop)
}

/// Whether the instruction may need a branch past it to run under a
/// condition: it leaves the straight line of code, accesses memory or sets
/// the flags.
fn needs_branch(instruction: &Instruction) -> bool {
    leaves_line(instruction)
        || instruction.s
        || matches!(
            instruction.opcode,
            Opcode::CMP | Opcode::CMN | Opcode::TST | Opcode::TEQ | Opcode::MSR
        )
        || instruction.operands.iter().any(|operand| {
            matches!(
                operand,
                Operand::RegList(_)
                    | Operand::RegDeref(_)
                    | Operand::RegDerefPreindexOffset(..)
                    | Operand::RegDerefPostindexOffset(..)
                    | Operand::RegDerefPreindexReg(..)
                    | Operand::RegDerefPostindexReg(..)
                    | Operand::RegDerefPreindexRegShift(..)
                    | Operand::RegDerefPostindexRegShift(..)
            )
        })
}

/// The steps with a branch past each run of instructions under one condition
/// that needs one: past the whole run within an IT block, which code cannot
/// enter in the middle, and past each instruction of the run elsewhere.
/// Other conditional instructions keep their condition, and run when it holds.
/// `blocks` numbers the IT block of each step, if any.
fn guard(decoded: Vec<Decoded<Step>>, blocks: &[Option<usize>]) -> Vec<Decoded<Step>> {
    let condition = |step: &Decoded<Step>| match &step.instruction {
        Step::Execute { condition, .. } => *condition,
        _ => None,
    };
    // Where the branch before each step goes: None for no branch, and
    // Some(None) inside a run one branch skips.
    let mut ends: Vec<Option<Option<u64>>> = vec![None; decoded.len()];
    let mut start = 0;
    while start < decoded.len() {
        let Some(cond) = condition(&decoded[start]) else {
            start += 1;
            continue;
        };
        let mut end = start + 1;
        while end < decoded.len()
            && condition(&decoded[end]) == Some(cond)
            && decoded[end].pc == decoded[end - 1].next
            && blocks[end] == blocks[start]
        {
            end += 1;
        }
        let branch = decoded[start..end].iter().any(|step| {
            matches!(&step.instruction, Step::Execute { instruction, .. } if needs_branch(instruction))
        });
        if branch {
            for index in start..end {
                ends[index] = Some(if blocks[start].is_none() {
                    Some(decoded[index].next)
                } else if index == start {
                    Some(decoded[end - 1].next)
                } else {
                    None
                });
            }
        }
        start = end;
    }
    let mut guarded = Vec::with_capacity(decoded.len());
    for (mut step, end) in decoded.into_iter().zip(ends) {
        let Step::Execute { condition, .. } = &mut step.instruction else {
            guarded.push(step);
            continue;
        };
        let (Some(cond), Some(end)) = (*condition, end) else {
            guarded.push(step);
            continue;
        };
        *condition = None;
        if let Some(end) = end {
            guarded.push(Decoded {
                pc: step.pc,
                next: step.pc + 1,
                instruction: Step::Guard {
                    condition: cond.invert(),
                    target: end,
                },
            });
            step.pc += 1;
        }
        guarded.push(step);
    }
    guarded
}

fn decode_conditional(
    image: &Image,
    bytes: &[u8],
    addr: u64,
    blocks: &mut Vec<Option<usize>>,
) -> (Vec<Decoded<Step>>, Option<String>) {
    use yaxpeax_arch::{Decoder, ReaderBuilder};

    let mut decoded = Vec::new();
    let mut offset = 0;
    let mut it = 0u8;
    let mut it_blocks = 0;
    while offset < bytes.len() {
        let Some(pc) = addr.checked_add(offset as u64) else {
            return (decoded, Some("ARM instruction address overflow".into()));
        };
        let mode = image.arm_mode(pc & !1);
        if mode == ArmMode::Data {
            offset += 1;
            continue;
        }
        let decoder = armv7::InstDecoder::default()
            .allow_nonconforming(false)
            .with_thumb_mode(mode == ArmMode::Thumb);
        let mut reader = ReaderBuilder::<u32, u8>::read_at(&bytes[offset..], 0);
        let fallback_instruction = instruction_fallback::decode(&bytes[offset..], mode);
        let mut instruction = match decoder.decode(&mut reader) {
            Ok(instruction) => instruction,
            Err(_) if mode == ArmMode::Arm && double_literal(&bytes[offset..]).is_some() => {
                double_literal(&bytes[offset..]).expect("validated double-word literal encoding")
            }
            Err(_) if fallback_instruction.is_some() => Instruction {
                condition: if mode == ArmMode::Thumb {
                    armv7::ConditionCode::AL
                } else {
                    instruction_fallback::condition(bytes[offset + 3] >> 4)
                },
                thumb: mode == ArmMode::Thumb,
                wide: mode == ArmMode::Thumb,
                ..Instruction::default()
            },
            Err(error) => {
                let text = format!("undecodable ARM instruction at 0x{pc:x}: {error}");
                let len = match mode {
                    ArmMode::Thumb if bytes.len() >= offset + 2 => {
                        let first = u16::from_le_bytes([bytes[offset], bytes[offset + 1]]);
                        if first >> 11 >= 0b11101 { 4 } else { 2 }
                    }
                    _ => 4,
                };
                if it != 0 || bytes.len() < offset + len {
                    return (decoded, Some(text));
                }
                decoded.push(Decoded {
                    pc,
                    next: pc + len as u64,
                    instruction: Step::Undecodable { text },
                });
                blocks.push(None);
                offset += len;
                continue;
            }
        };
        let len = if instruction.thumb && !instruction.wide {
            2
        } else {
            4
        };
        let Some(next) = pc.checked_add(len as u64) else {
            return (
                decoded,
                Some(format!("ARM instruction address overflow at 0x{pc:x}")),
            );
        };
        let mut condition = Cond::from_code(instruction.condition as u8);
        if instruction.opcode == Opcode::IT {
            if it != 0 {
                return (decoded, Some(format!("nested IT at 0x{pc:x}")));
            }
            let [Operand::Imm32(cond), Operand::Imm32(mask), ..] = instruction.operands else {
                return (decoded, Some(format!("invalid IT at 0x{pc:x}")));
            };
            it = ((cond << 4) | mask) as u8;
            it_blocks += 1;
        }
        let block = (it != 0 && instruction.opcode != Opcode::IT).then_some(it_blocks);
        if block.is_some() {
            condition = Cond::from_code(it >> 4);
            // Narrow Thumb arithmetic implicitly sets flags only outside IT.
            if !instruction.wide
                && !matches!(instruction.opcode, Opcode::CMP | Opcode::CMN | Opcode::TST)
            {
                instruction.s = false;
            }
            it = if it & 7 == 0 {
                0
            } else {
                (it & 0xe0) | ((it << 1) & 0x1f)
            };
        }
        let destination = image
            .relocations
            .get(&pc)
            .map(|value| value & !1)
            .or_else(|| target(&instruction, &bytes[offset..], pc));
        decoded.push(Decoded {
            pc,
            next,
            instruction: Step::Execute {
                condition,
                instruction,
                additional: fallback_instruction,
                pc,
                next,
                target: destination,
            },
        });
        blocks.push(block);
        offset += len;
    }
    let stop = (it != 0).then(|| "truncated ARM IT block".into());
    (decoded, stop)
}
