use rustc_hash::{FxHashMap, FxHashSet};

use super::decode::{Step, decode};
use super::instruction::{Alu, Amount, Index, Instruction, Offset, Op, Operand, Shift};
use crate::lift::{RawInstruction, Reference, ReferenceKind};
use vlk_ir::ir::{Block, Stmt, StmtKind};
use vlk_loader::loader::Image;

/// Marks the function and the calls whose debug information declares parameters or a
/// result that are not placed by the rules of the procedure call standard known here.
pub(super) fn refuse_unplaced_declarations(image: &Image, blocks: &mut [Block]) {
    let mut refused = FxHashMap::default();
    let mut refused = |address: u64| {
        *refused
            .entry(address)
            .or_insert_with(|| unsupported_declaration(image, address))
    };
    for block in &mut *blocks {
        let mut index = 0;
        while let Some(stmt) = block.stmts.get(index) {
            if let StmtKind::Call(call) = &stmt.kind
                && call.target.is_some_and(&mut refused)
            {
                let note = Stmt::unsupported("AAPCS32 callee declaration");
                block.stmts.insert(index, note);
                index += 1;
            }
            index += 1;
        }
    }
    if let Some(entry) = blocks.first_mut()
        && refused(entry.start)
    {
        let note = "AAPCS32 multiword, floating-point or aggregate declaration";
        entry.stmts.insert(0, Stmt::unsupported(note));
    }
}

fn unsupported_declaration(image: &Image, address: u64) -> bool {
    let Some(types) = vlk_loader::loader::dwarf::function_types(image, address) else {
        return false;
    };
    !crate::conventions::declared::aapcs32_placed(
        &types,
        crate::conventions::runtime::declared_float_abi(image, address, types.variadic),
    )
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
                if instruction.ends() || matches!(instruction.op, Op::Undefined(_)))
        })
    {
        decoded.truncate(exit + 1);
        stop = None;
    }
    let targets: FxHashSet<u64> = decoded
        .iter()
        .filter_map(|step| match &step.instruction {
            Step::Execute { target, .. } => *target,
            _ => None,
        })
        .collect();
    let mut constants = Constants::default();
    let mut lines: Vec<RawInstruction> = Vec::new();
    for step in &decoded {
        let (pc, end, text, reference) = match &step.instruction {
            Step::Guard { .. } => continue,
            Step::Undecodable => {
                constants = Constants::default();
                let text = "undecodable instruction".to_owned();
                (step.pc, step.next, text, None)
            }
            Step::Execute {
                condition,
                instruction,
                pc,
                next,
                target,
                ..
            } => {
                if targets.contains(pc) {
                    constants = Constants::default();
                }
                let reference = match target {
                    Some(address) => Some(Reference {
                        address: *address,
                        kind: ReferenceKind::Branch,
                    }),
                    None => constants.reference(instruction, *pc),
                };
                constants.follow(image, instruction, *pc, condition.is_some());
                let shown = Instruction {
                    condition: *condition,
                    ..*instruction
                };
                (*pc, *next, shown.text(*pc), reference)
            }
        };
        if lines.len() == max {
            return lines;
        }
        lines.push(RawInstruction {
            addr: pc,
            end,
            text,
            reference,
        });
    }
    if lines.len() < max
        && let Some(text) = stop
    {
        let at = lines.last().map_or(addr, |line| line.end);
        lines.push(RawInstruction {
            addr: at,
            end: at,
            text,
            reference: None,
        });
    }
    lines
}

/// The constants that loads from beside the code left in the registers, as
/// far as the listing's order of instructions tells.
#[derive(Default)]
struct Constants([Option<u32>; 16]);

impl Constants {
    fn follow(&mut self, image: &Image, instruction: &Instruction, pc: u64, conditional: bool) {
        let written = instruction.written();
        let loaded = match instruction.op {
            Op::Transfer {
                load: true,
                width: 4,
                t,
                ..
            } if !conditional => instruction
                .relative_address(pc)
                .and_then(|address| image.read_vaddr(address, 4))
                .map(|bytes| (t, image.value(bytes) as u32)),
            _ => None,
        };
        // A callee may change these; after a jump nothing is known.
        let lost = match instruction.op {
            Op::Call { .. } | Op::CallRegister { .. } => 0b0101_0000_0000_1111,
            _ if written >> 15 != 0 && !conditional => u16::MAX,
            _ => written,
        };
        for (index, slot) in self.0.iter_mut().enumerate() {
            if lost >> index & 1 != 0 {
                *slot = None;
            }
        }
        if let Some((register, value)) = loaded {
            self.0[usize::from(register)] = Some(value);
        }
    }

    fn reference(&self, instruction: &Instruction, pc: u64) -> Option<Reference> {
        let kind = match instruction.op {
            Op::ProgramAddress { .. } | Op::Alu { .. } => ReferenceKind::Address,
            _ => ReferenceKind::LiteralPool,
        };
        let address = instruction
            .relative_address(pc)
            .or_else(|| self.indexed(instruction, pc))?;
        Some(Reference { address, kind })
    }

    /// The program counter plus or minus a register whose constant is known.
    fn indexed(&self, instruction: &Instruction, pc: u64) -> Option<u64> {
        let counter = (pc as u32).wrapping_add(if instruction.thumb { 4 } else { 8 });
        let (base, register, shift, amount, add) = match instruction.op {
            Op::Alu {
                op: Alu::Add,
                n: 15,
                operand:
                    Operand::Register {
                        register,
                        shift,
                        amount: Amount::Constant(amount),
                    },
                ..
            } => (counter, register, shift, amount, true),
            // `add rd, pc` of 16 bits.
            Op::Alu {
                op: Alu::Add,
                n,
                operand:
                    Operand::Register {
                        register: 15,
                        shift: Shift::Left,
                        amount: Amount::Constant(0),
                    },
                ..
            } => (counter, n, Shift::Left, 0, true),
            Op::Transfer { address, .. } if address.base == 15 && address.index != Index::Post => {
                let Offset::Register {
                    register,
                    shift,
                    amount,
                } = address.offset
                else {
                    return None;
                };
                (counter & !3, register, shift, amount, address.add)
            }
            _ => return None,
        };
        let value = (*self.0.get(usize::from(register))?)?;
        if shift != Shift::Left {
            return None;
        }
        let value = value.checked_shl(u32::from(amount)).unwrap_or(0);
        Some(u64::from(if add {
            base.wrapping_add(value)
        } else {
            base.wrapping_sub(value)
        }))
    }
}
