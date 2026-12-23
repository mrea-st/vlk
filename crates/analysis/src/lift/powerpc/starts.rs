use super::decode::{self, Instruction, Op};
use crate::lift::scan::starts::{Flow, Unit};

/// How code is laid out: whether it is 64-bit, and whether its words are
/// most significant byte first.
#[derive(Clone, Copy)]
pub struct Variant {
    pub wide: bool,
    pub big: bool,
}

impl Variant {
    #[must_use]
    pub fn of(image: &vlk_loader::loader::Image) -> Self {
        Self {
            wide: image.isa == vlk_base::target::Isa::PowerPc64,
            big: image.byte_order() == Some(object::Endianness::Big),
        }
    }
}

fn instructions(bytes: &[u8], variant: Variant) -> Vec<Option<Instruction>> {
    bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|word| decode::decode(crate::lift::word(*word, variant.big), variant.wide))
        .collect()
}

/// Whether the instructions from `index` on set the TOC pointer from the
/// address of the function they begin, or from a constant.
fn sets_toc(instructions: &[Option<Instruction>], index: usize) -> bool {
    let word = |index: usize| Some(instructions.get(index)?.as_ref()?.word);
    word(index)
        .zip(word(index + 1))
        .is_some_and(|(high, low)| super::toc_setup(high, low).is_some())
}

/// Where a call to `target` enters its function: at the setup of the TOC
/// pointer that a 64-bit function's local entry follows, when `bytes` hold
/// it.
fn entered(instructions: &[Option<Instruction>], base: u64, target: u64) -> u64 {
    target
        .checked_sub(8)
        .filter(|start| {
            start
                .checked_sub(base)
                .and_then(|offset| usize::try_from(offset / 4).ok())
                .is_some_and(|index| sets_toc(instructions, index))
        })
        .unwrap_or(target)
}

/// Whether the instruction is `stwu r1, -n(r1)`, or in 64-bit code `stdu`,
/// which opens a frame.
fn opens_frame(instruction: &Instruction, variant: Variant) -> bool {
    matches!(
        instruction.op,
        Op::Store {
            bytes,
            update: true,
            indexed: false
        } if bytes == if variant.wide { 8 } else { 4 }
    ) && instruction.rt() == 1
        && instruction.ra() == 1
        && instruction.displacement() < 0
}

/// The size in words of the traceback table `bytes` begin with, which 64-bit
/// code may keep after each function: a zero word, eight bytes that say which
/// fields follow, and those fields. None where the bytes are no such table.
fn traceback_table(bytes: &[u8], big: bool) -> Option<usize> {
    const HAS_OFFSET: u8 = 0x20;
    const HAS_CONTROLLED_STORAGE: u8 = 0x08;
    const HANDLES_INTERRUPTS: u8 = 0x80;
    const HAS_NAME: u8 = 0x40;
    const USES_ALLOCA: u8 = 0x20;
    const HAS_VECTORS: u8 = 0x80;
    let &[0, 0, 0, 0, 0, _, first, second, _, saved, fixed, floats] = bytes.first_chunk()? else {
        return None;
    };
    if saved & HAS_VECTORS != 0 {
        return None;
    }
    let mut size = 12;
    if fixed != 0 || floats >> 1 != 0 {
        size += 4;
    }
    if first & HAS_OFFSET != 0 {
        size += 4;
    }
    if second & HANDLES_INTERRUPTS != 0 {
        size += 4;
    }
    if first & HAS_CONTROLLED_STORAGE != 0 {
        let count = crate::lift::word(*bytes.get(size..)?.first_chunk()?, big);
        size += 4 + 4 * usize::try_from(count).ok()?;
    }
    if second & HAS_NAME != 0 {
        let length = *bytes.get(size..)?.first_chunk()?;
        size += 2 + usize::from(if big {
            u16::from_be_bytes(length)
        } else {
            u16::from_le_bytes(length)
        });
    }
    if second & USES_ALLOCA != 0 {
        size += 1;
    }
    (size <= bytes.len()).then(|| size.div_ceil(4))
}

/// The instructions of `bytes` as the search for function starts sees them.
pub(in crate::lift) fn units(bytes: &[u8], base: u64, variant: Variant) -> Vec<Unit> {
    let instructions = instructions(bytes, variant);
    let mut units: Vec<Unit> = Vec::new();
    // Past the table being stepped over.
    let mut resume = 0;
    for (index, instruction) in instructions.iter().enumerate() {
        if index < resume {
            continue;
        }
        let at = base.wrapping_add(index as u64 * 4);
        let Some(instruction) = instruction else {
            continue;
        };
        // The setup of the TOC pointer reads as a table's fields too.
        if variant.wide
            && instruction.op == Op::Illegal
            && !sets_toc(&instructions, index + 1)
            && units.last().is_some_and(|before| {
                !before.padding && matches!(before.flow, Flow::Jump(_) | Flow::End | Flow::Trap)
            })
            && let Some(words) = traceback_table(&bytes[index * 4..], variant.big)
        {
            resume = index + words;
        }
        let target = instruction
            .target(at, variant.wide)
            .map(|target| match instruction.op {
                Op::Branch => entered(&instructions, base, target),
                _ => target,
            });
        let transfers = matches!(
            instruction.op,
            Op::Branch | Op::BranchConditional | Op::BranchToLink | Op::BranchToCount
        );
        let flow = match (instruction.op, target) {
            _ if transfers && instruction.record() => Flow::Call(target),
            (Op::Branch, _) => Flow::Jump(target),
            (Op::BranchConditional, Some(target)) => Flow::Branch(target),
            (Op::BranchToLink, _) if instruction.rt() & 0x14 == 0x14 => Flow::End,
            // A jump through ctr may choose a switch case, which follows it.
            (Op::Trap { .. }, _) if instruction.always_traps() => Flow::Trap,
            (Op::Illegal, _) => Flow::Trap,
            _ => Flow::Next,
        };
        let enters = sets_toc(&instructions, index);
        units.push(Unit {
            at,
            next: at.wrapping_add(4),
            flow,
            // nop, and a zero word, which begins the table that may follow a
            // function.
            padding: instruction.word == 0x6000_0000 || instruction.op == Op::Illegal,
            opens: enters || opens_frame(instruction, variant) || instruction.word == 0x7c08_02a6,
            enters,
        });
    }
    units
}
