use rustc_hash::FxHashSet;

use super::decode::{self, Alu, Instruction, Op, Variant};
use super::steps::{always_taken, written_register};
use super::text;
use crate::lift::scan::starts::{Flow, Unit};

/// The code that loads the address of a function from the global offset table, or calls
/// an import through its slot there: each with the function, or an import's slot.
pub(crate) fn function_loads(image: &vlk_loader::loader::Image) -> Vec<(u64, u64)> {
    let mut found: Vec<(u64, u64)> = image
        .outside_calls
        .iter()
        .map(|(site, slot)| (*site, *slot))
        .collect();
    let Some(global_pointer) = image.global_pointer else {
        return found;
    };
    let variant = Variant::of(image);
    for section in image.sections.iter().filter(|section| section.executable) {
        let Some(bytes) = image.read_vaddr(section.vaddr, section.size) else {
            continue;
        };
        let mut holders = PointerHolders::default();
        for (index, word) in bytes.as_chunks::<4>().0.iter().enumerate() {
            let Some(instruction) = decode::decode(word, variant) else {
                continue;
            };
            let relative = holders.holds(instruction.rs);
            holders.step(&instruction);
            if relative && matches!(instruction.op, Op::Load { .. }) {
                let slot = global_pointer.wrapping_add(instruction.imm as u64);
                if image.imports.contains_key(&slot) {
                    found.push((section.vaddr + index as u64 * 4, slot));
                } else if let Some(vlk_loader::loader::Pointer::Address(target)) =
                    image.read_pointer(slot)
                    && image.functions.contains_key(&target)
                {
                    found.push((section.vaddr + index as u64 * 4, target));
                }
            }
        }
    }
    found
}

/// The registers that hold the global pointer beside $gp, as straight code
/// leaves them: a copy, or a load from where the function saved it.
#[derive(Default)]
struct PointerHolders {
    copies: u32,
    /// The offset from the stack pointer the global pointer was last saved at.
    saved: Option<i64>,
    /// Whether the instruction before transfers control, after which the
    /// registers may hold anything.
    transferred: bool,
}

impl PointerHolders {
    const GP: u8 = 28;
    const SP: u8 = 29;

    fn holds(&self, register: u8) -> bool {
        register == Self::GP || self.copies >> register & 1 != 0
    }

    fn step(&mut self, instruction: &Instruction) {
        let Instruction {
            op, rs, rt, imm, ..
        } = *instruction;
        let copied = match op {
            Op::Register(Alu::Or | Alu::Add) | Op::DoubleRegister(Alu::Or | Alu::Add) => {
                (rt == 0 && self.holds(rs)) || (rs == 0 && self.holds(rt))
            }
            Op::Load { .. } => rs == Self::SP && self.saved == Some(imm),
            _ => false,
        };
        if matches!(op, Op::Store { .. }) && rs == Self::SP {
            if rt == Self::GP {
                self.saved = Some(imm);
            } else if self.saved == Some(imm) {
                self.saved = None;
            }
        }
        if let Some(written) = written_register(instruction) {
            self.copies &= !(1 << written);
            self.copies |= u32::from(copied) << written;
        }
        if std::mem::replace(&mut self.transferred, instruction.has_delay_slot()) {
            self.copies = 0;
        }
    }
}

/// Whether the instruction moves the stack pointer down, as a function
/// opening its frame does.
fn opens_frame(instruction: &Instruction) -> bool {
    matches!(
        instruction.op,
        Op::Immediate(Alu::Add) | Op::DoubleImmediate
    ) && instruction.rs == 29
        && instruction.rt == 29
        && instruction.imm < 0
}

/// Whether the instruction at `index` begins setting gp, as a function
/// does first: `lui $gp` and, next or after one more, `addiu $gp, $gp`;
/// or in MIPS64 code the `lui` of a register that, within the next three,
/// is added to t9, which holds the function's address.
fn begins_gp(instructions: &[Option<Instruction>], index: usize) -> bool {
    let Some(Some(first)) = instructions.get(index) else {
        return false;
    };
    if first.op != Op::Lui {
        return false;
    }
    let next = || instructions[index + 1..].iter().flatten();
    if first.wide {
        return first.rt != 0
            && next().take(3).any(|next| {
                next.op == Op::DoubleRegister(Alu::Add)
                    && ((next.rs == first.rt && next.rt == 25)
                        || (next.rt == first.rt && next.rs == 25))
            });
    }
    first.rt == 28
        && next()
            .take(2)
            .any(|next| next.op == Op::Immediate(Alu::Add) && next.rs == 28 && next.rt == 28)
}

/// The instructions of `bytes` as the search for function starts sees them.
/// The calls and jumps in `outside` go to another module's function, whatever
/// address they name.
pub(in crate::lift) fn units(
    bytes: &[u8],
    base: u64,
    variant: Variant,
    outside: &FxHashSet<u64>,
) -> Vec<Unit> {
    let instructions: Vec<Option<Instruction>> = bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|word| decode::decode(word, variant))
        .collect();
    let at = |index: usize| instructions.get(index).copied().flatten();
    let mut units = Vec::new();
    let mut index = 0;
    while index < instructions.len() {
        let here = index;
        index += 1;
        let Some(instruction) = at(here) else {
            continue;
        };
        if instruction.has_delay_slot() {
            index += 1;
        }
        let pc = base.wrapping_add(here as u64 * 4);
        let target = text::target(&instruction, pc).filter(|_| !outside.contains(&pc));
        // The sum before a jump through a register chose a jump table's case.
        let through = match instruction.op {
            Op::JumpIndexed { .. } => instruction.rt,
            _ => instruction.rs,
        };
        let chosen = here
            .checked_sub(1)
            .and_then(at)
            .is_some_and(|before| before.op == Op::Register(Alu::Add) && before.rd == through);
        let flow = match (instruction.op, target) {
            (
                Op::Jump { link: true }
                | Op::JumpRegister { link: true }
                | Op::Branch { link: true, .. }
                | Op::CompactJump { link: true }
                | Op::CompactBranch { link: true, .. }
                | Op::JumpIndexed { link: true },
                _,
            ) => Flow::Call(target),
            (Op::JumpRegister { .. } | Op::JumpIndexed { .. }, _) if chosen => Flow::Next,
            (
                Op::Jump { .. }
                | Op::JumpRegister { .. }
                | Op::CompactJump { .. }
                | Op::JumpIndexed { .. },
                _,
            ) => Flow::Jump(target),
            _ if always_taken(&instruction) => Flow::Jump(target),
            (
                Op::Branch { .. }
                | Op::FloatBranch { .. }
                | Op::FloatBitBranch { .. }
                | Op::CompactBranch { .. },
                Some(target),
            ) => Flow::Branch(target),
            (Op::Break, _) => Flow::End,
            _ if instruction.always_traps() => Flow::End,
            _ => Flow::Next,
        };
        let opens = |index: usize| {
            at(index).is_some_and(|instruction| {
                opens_frame(&instruction)
                    || (instruction.op == Op::Lui && instruction.rt == 28)
                    || begins_gp(&instructions, index)
            })
        };
        let sets_gp = |index: usize| {
            begins_gp(&instructions, index)
                || at(index)
                    .is_some_and(|instruction| instruction.op == Op::Lui && instruction.rt == 28)
        };
        units.push(Unit {
            at: pc,
            next: base.wrapping_add(index as u64 * 4),
            flow,
            padding: instruction.word == 0,
            opens: opens(here),
            enters: begins_gp(&instructions, here)
                || (opens_frame(&instruction) && sets_gp(here + 1)),
        });
    }
    units
}
