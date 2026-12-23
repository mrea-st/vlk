use yaxpeax_arm::armv7::{Instruction, Opcode, Operand, RegShiftStyle, ShiftStyle};

use super::decode::{Step, decode};
use super::instruction_fallback;
use crate::lift::{RawInstruction, Reference, ReferenceKind};
use vlk_loader::loader::Image;

pub fn position_independent_instruction(bytes: &[u8]) -> bool {
    matches!(
        instruction_fallback::decode(bytes, vlk_loader::loader::ArmMode::Arm),
        Some(
            instruction_fallback::Instruction::Extend { .. }
                | instruction_fallback::Instruction::Divide { .. }
                | instruction_fallback::Instruction::Bitfield { .. }
                | instruction_fallback::Instruction::Reverse { .. }
                | instruction_fallback::Instruction::Media(_)
                | instruction_fallback::Instruction::HighMultiply { .. }
        )
    )
}

pub(super) fn unsupported_declaration(image: &Image, address: u64) -> bool {
    let Some(types) = vlk_loader::loader::dwarf::function_types(image, address) else {
        return false;
    };
    !crate::analysis::abi::aapcs32_placed(
        &types,
        crate::lift::soft_float::declared_float_abi(image, address, types.variadic),
    )
}

/// Whether the code after `instruction`, which always runs, is not reached through it.
fn exits(instruction: &Instruction) -> bool {
    match instruction.opcode {
        Opcode::B
        | Opcode::BX
        | Opcode::BXJ
        | Opcode::TBB
        | Opcode::TBH
        | Opcode::UDF
        | Opcode::ERET
        | Opcode::RFE(..) => true,
        Opcode::BL | Opcode::BLX | Opcode::STR | Opcode::CMP => false,
        Opcode::POP | Opcode::LDM(..) => instruction
            .operands
            .iter()
            .any(|operand| matches!(operand, Operand::RegList(list) if list & (1 << 15) != 0)),
        _ => matches!(instruction.operands[0], Operand::Reg(register) if register.number() == 15),
    }
}

/// The instructions of `bytes`, with `first_exit` those up to the first that ends the code.
pub fn disassembly(
    image: &Image,
    bytes: &[u8],
    addr: u64,
    max: usize,
    first_exit: bool,
) -> Vec<RawInstruction> {
    let (mut decoded, mut stop) = decode(image, bytes, addr);
    if first_exit
        && let Some(exit) = decoded.iter().position(|decoded| {
            matches!(&decoded.instruction, Step::Execute { condition: None, instruction, .. }
                if exits(instruction))
        })
    {
        decoded.truncate(exit + 1);
        stop = None;
    }
    let mut literal_values = [None; 16];
    let mut lines: Vec<_> = decoded
        .iter()
        .filter_map(|d| match &d.instruction {
            Step::Execute {
                instruction,
                additional,
                pc,
                next,
                target,
                ..
            } => {
                let text = match additional {
                    Some(extra) => {
                        let text = extra.to_string();
                        let (mnemonic, operands) = text.split_once(' ').unwrap_or((&text, ""));
                        format!("{mnemonic}{} {operands}", instruction.condition)
                    }
                    None => instruction.to_string(),
                };
                let reference = target
                    .map(|address| Reference {
                        address,
                        kind: ReferenceKind::Branch,
                    })
                    .or_else(|| {
                        pc_relative_reference(instruction, *pc, bytes, addr, &literal_values)
                    });
                if instruction.opcode == Opcode::LDR
                    && let (Some(reference), Operand::Reg(destination)) =
                        (reference, instruction.operands[0])
                    && matches!(reference.kind, ReferenceKind::LiteralPool)
                {
                    let register = usize::from(destination.number());
                    literal_values.fill(None);
                    if let Some(value) = image
                        .read_vaddr(reference.address, 4)
                        .and_then(|value| value.try_into().ok())
                        .map(|value| {
                            if image.byte_order() == Some(object::Endianness::Big) {
                                u32::from_be_bytes(value)
                            } else {
                                u32::from_le_bytes(value)
                            }
                        })
                        && let Some(slot) = literal_values.get_mut(register)
                    {
                        *slot = Some(value);
                    }
                } else {
                    literal_values.fill(None);
                }
                Some(RawInstruction {
                    addr: *pc,
                    end: *next,
                    text,
                    reference,
                })
            }
            Step::Undecodable { text } => Some(RawInstruction {
                addr: d.pc,
                end: d.next,
                text: text.clone(),
                reference: None,
            }),
            Step::Guard { .. } => None,
        })
        .take(max)
        .collect();
    if lines.len() < max && stop.is_some() {
        let at = lines.last().map_or(addr, |line| line.end);
        lines.push(RawInstruction {
            addr: at,
            end: at,
            text: stop.unwrap_or_else(|| "undecodable ARM instruction".to_owned()),
            reference: None,
        });
    }
    lines
}

pub(super) fn pc_relative_reference(
    instruction: &Instruction,
    pc: u64,
    bytes: &[u8],
    base: u64,
    literal_values: &[Option<u32>; 16],
) -> Option<Reference> {
    let Some(relative) = pc.checked_sub(base) else {
        return None;
    };
    let Ok(offset) = usize::try_from(relative) else {
        return None;
    };
    let thumb = instruction.thumb;
    let word = if thumb && !instruction.wide {
        let Some(end) = offset.checked_add(2) else {
            return None;
        };
        let Some(encoded) = bytes.get(offset..end) else {
            return None;
        };
        let Ok(encoded) = <[u8; 2]>::try_from(encoded) else {
            return None;
        };
        u32::from(u16::from_le_bytes(encoded))
    } else {
        let Some(end) = offset.checked_add(4) else {
            return None;
        };
        let Some(encoded) = bytes.get(offset..end) else {
            return None;
        };
        let Ok(encoded) = <[u8; 4]>::try_from(encoded) else {
            return None;
        };
        u32::from_le_bytes(encoded)
    };
    let pc_base = if thumb {
        (pc as u32).wrapping_add(4) & !3
    } else {
        (pc as u32).wrapping_add(8)
    };
    if matches!(instruction.opcode, Opcode::ADR | Opcode::ADD | Opcode::SUB)
        && let [
            Operand::Reg(_),
            Operand::Reg(base),
            Operand::Imm32(immediate),
            ..,
        ] = instruction.operands
        && base.number() == 15
    {
        let adds = if thumb {
            instruction.opcode != Opcode::SUB
        } else {
            word & (1 << 23) != 0
        };
        let address = if adds {
            pc_base.wrapping_add(immediate)
        } else {
            pc_base.wrapping_sub(immediate)
        };
        return Some(Reference {
            address: u64::from(address),
            kind: ReferenceKind::Address,
        });
    }
    for operand in instruction.operands {
        let address = match operand {
            Operand::RegDeref(base) if base.number() == 15 => Some(pc_base),
            Operand::RegDerefPreindexOffset(base, immediate, add, _) if base.number() == 15 => {
                Some(if add {
                    pc_base.wrapping_add(u32::from(immediate))
                } else {
                    pc_base.wrapping_sub(u32::from(immediate))
                })
            }
            Operand::RegDerefPostindexOffset(base, _, _, _) if base.number() == 15 => Some(pc_base),
            Operand::RegDerefPreindexReg(base, index, add, _) if base.number() == 15 => {
                let Some(value) = literal_values
                    .get(usize::from(index.number()))
                    .copied()
                    .flatten()
                else {
                    continue;
                };
                Some(if add {
                    pc_base.wrapping_add(value)
                } else {
                    pc_base.wrapping_sub(value)
                })
            }
            Operand::RegDerefPreindexRegShift(base, shift, add, _) if base.number() == 15 => {
                let RegShiftStyle::RegImm(shift) = shift.into_shift() else {
                    continue;
                };
                if shift.stype() != ShiftStyle::LSL {
                    continue;
                }
                let Some(value) = literal_values
                    .get(usize::from(shift.shiftee().number()))
                    .copied()
                    .flatten()
                else {
                    continue;
                };
                let amount = u32::from(shift.imm());
                let value = if amount >= 32 { 0 } else { value << amount };
                Some(if add {
                    pc_base.wrapping_add(value)
                } else {
                    pc_base.wrapping_sub(value)
                })
            }
            Operand::RegDerefPostindexReg(base, _, _, _) if base.number() == 15 => Some(pc_base),
            Operand::RegDerefPostindexRegShift(base, _, _, _) if base.number() == 15 => {
                Some(pc_base)
            }
            _ => None,
        };
        if let Some(address) = address {
            return Some(Reference {
                address: u64::from(address),
                kind: ReferenceKind::LiteralPool,
            });
        }
    }
    None
}
