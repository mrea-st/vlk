use rustc_hash::FxHashSet;

use super::decode::{self, Alu, Instruction, Op, Variant};
use super::steps::{always_taken, never_taken, written_register};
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
        let Some(bytes) = image.bytes_from(section.vaddr, section.size) else {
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
                    // An entry for the page of some data holds a multiple of 64 KiB, where a
                    // function may start. A call goes through $t9.
                    && (target & 0xffff != 0 || instruction.rt == PointerHolders::T9)
                {
                    found.push((section.vaddr + index as u64 * 4, target));
                }
            }
        }
    }
    found
}

/// The registers that hold the global pointer beside $gp, as straight code
/// leaves them: a copy, a load from where the function saved it, or the sum of
/// $t9, which holds the address of a function on entry, and a constant.
struct PointerHolders {
    /// The parts of that sum each register has.
    parts: [u8; 32],
    /// The offset from the stack pointer the global pointer was last saved at.
    saved: Option<i64>,
    /// The registers that keep their values past the next instruction, where
    /// control leaves after it.
    kept: Option<u32>,
}

impl Default for PointerHolders {
    fn default() -> Self {
        let mut holders = Self {
            parts: [0; 32],
            saved: None,
            kept: None,
        };
        holders.left(0);
        holders
    }
}

impl PointerHolders {
    const T9: u8 = 25;
    const GP: u8 = 28;
    const SP: u8 = 29;
    /// $s0 to $s7, $gp and $fp.
    const PRESERVED: u32 = 0x50ff_0000;

    const ENTRY: u8 = 1;
    const UPPER: u8 = 2;
    const LOWER: u8 = 4;
    const POINTER: u8 = Self::ENTRY | Self::UPPER | Self::LOWER;

    fn parts(&self, register: u8) -> u8 {
        if register == Self::GP {
            Self::POINTER
        } else {
            self.parts[usize::from(register)]
        }
    }

    fn holds(&self, register: u8) -> bool {
        self.parts(register) == Self::POINTER
    }

    /// Control left, and the code after it finds only the registers in `kept` as
    /// they were. It may be the start of a function.
    fn left(&mut self, kept: u32) {
        for (register, parts) in self.parts.iter_mut().enumerate() {
            if kept >> register & 1 == 0 {
                *parts = 0;
            }
        }
        self.parts[usize::from(Self::T9)] = Self::ENTRY;
    }

    fn step(&mut self, instruction: &Instruction) {
        let Instruction {
            op, rs, rt, imm, ..
        } = *instruction;
        let parts = match op {
            Op::Register(Alu::Or) | Op::DoubleRegister(Alu::Or) if rs == 0 || rt == 0 => {
                self.parts(rs) | self.parts(rt)
            }
            Op::Register(Alu::Add) | Op::DoubleRegister(Alu::Add) => {
                let (first, second) = (self.parts(rs), self.parts(rt));
                if rs == 0 || rt == 0 || first != 0 && second != 0 && first & second == 0 {
                    first | second
                } else {
                    0
                }
            }
            Op::Lui => Self::UPPER,
            Op::Immediate(Alu::Add) | Op::DoubleImmediate
                if self.parts(rs) & (Self::UPPER | Self::LOWER) == Self::UPPER =>
            {
                self.parts(rs) | Self::LOWER
            }
            Op::Load { .. } if rs == Self::SP && self.saved == Some(imm) => Self::POINTER,
            _ => 0,
        };
        if matches!(op, Op::Store { .. }) && rs == Self::SP {
            if rt == Self::GP {
                self.saved = Some(imm);
            } else if self.saved == Some(imm) {
                self.saved = None;
            }
        }
        if let Some(written @ 1..) = written_register(instruction) {
            self.parts[usize::from(written)] = parts;
        }
        let kept = match op {
            _ if never_taken(instruction) => None,
            Op::Jump { link }
            | Op::JumpRegister { link }
            | Op::JumpIndexed { link }
            | Op::CompactJump { link } => Some(if link { Self::PRESERVED } else { 0 }),
            Op::Branch { link: true, .. } | Op::CompactBranch { link: true, .. } => {
                Some(Self::PRESERVED)
            }
            _ if always_taken(instruction) => Some(0),
            _ => None,
        };
        if let Some(kept) = self.kept.take() {
            self.left(kept);
        }
        if instruction.has_delay_slot() {
            self.kept = kept;
        } else if let Some(kept) = kept {
            self.left(kept);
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
            _ if never_taken(&instruction) => Flow::Next,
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
            (Op::Break, _) => Flow::Trap,
            _ if instruction.always_traps() => Flow::Trap,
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
