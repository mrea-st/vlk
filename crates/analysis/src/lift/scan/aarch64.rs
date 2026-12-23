use vlk_arch::arch::aarch64::{added, branch_target, page};
use vlk_loader::loader::Image;
use vlk_loader::loader::discover::{Reference, read_word};

/// Function starts in a stripped `AArch64` image: the first non-padding
/// instruction after a return, trap or tail call, unless a branch targets it
/// and it is not one that only begins functions.
pub(super) fn function_starts(
    bytes: &[u8],
    base: u64,
    relocated: &rustc_hash::FxHashSet<u64>,
) -> Vec<u64> {
    let targets = branch_targets(bytes, base);
    let mut starts = Vec::new();
    let mut offset = 0usize;
    let mut closed = false;
    while offset + 4 <= bytes.len() {
        let Some(word) = read_word(bytes, offset) else {
            offset += 4;
            continue;
        };
        let padding = is_padding(word);
        if closed && !padding {
            let target = targets.contains(&(base + offset as u64));
            if guards_entry(word) || opens(word) && !target {
                starts.push(base + offset as u64);
            }
            closed = false;
        }
        if padding {
            offset += 4;
            continue;
        }
        // `ret`, the authenticating returns and `brk #0` end a function. So
        // does `br`, an indirect tail call, unless it dispatches a jump
        // table, whose cases follow it.
        if matches!(word, 0xd65f_03c0 | 0xd420_0000)
            || word & 0xffff_fbe0 == 0xd65f_0be0
            || word & 0xffc0_001f == 0x5500_001f
        {
            closed = true;
        } else if word & 0xffff_fc1f == 0xd61f_0000 {
            let previous = offset.checked_sub(4).and_then(|at| read_word(bytes, at));
            closed = !previous.is_some_and(|previous| table_dispatch(previous, word))
                || read_word(bytes, offset + 4)
                    .is_none_or(|next| is_padding(next) || guards_entry(next));
        } else if let Some(target) = tail_jump(word, base + offset as u64) {
            let pc = base + offset as u64;
            // A branch to itself or one with a pending relocation is an
            // unresolved call; one leaving the section is a tail call.
            if target == pc
                || !(base..base + bytes.len() as u64).contains(&target)
                || relocated.contains(&pc)
            {
                closed = true;
            }
        }
        offset += 4;
    }
    starts.dedup();
    starts
}

/// A jump table's `br` takes the address the instruction before computes as
/// a base plus a scaled entry: `add xd, xbase, xentry, lsl #k` or with an
/// extended register.
fn table_dispatch(previous: u32, br: u32) -> bool {
    let added = previous & 0xff20_0000 == 0x8b00_0000 || previous & 0xffe0_0000 == 0x8b20_0000;
    added && previous & 0x1f == (br >> 5) & 0x1f
}

fn tail_jump(word: u32, pc: u64) -> Option<u64> {
    // `b`: bits 31..26 = 000101
    if word >> 26 != 0b000101 {
        return None;
    }
    let imm26 = (word & 0x03ff_ffff) as i64;
    let signed = (imm26 << 6) >> 6;
    Some(pc.wrapping_add((signed * 4) as u64))
}

fn branch_targets(bytes: &[u8], base: u64) -> rustc_hash::FxHashSet<u64> {
    use yaxpeax_arch::Decoder;
    use yaxpeax_arm::armv8::a64::{self, Opcode};
    let decoder = a64::InstDecoder::default();
    let mut targets = rustc_hash::FxHashSet::default();
    let mut offset = 0usize;
    while offset + 4 <= bytes.len() {
        let mut reader = yaxpeax_arch::U8Reader::new(&bytes[offset..]);
        let Ok(instruction) = decoder.decode(&mut reader) else {
            offset += 4;
            continue;
        };
        let pc = base + offset as u64;
        if instruction.opcode != Opcode::BL {
            targets.extend(crate::lift::aarch64::branch_target(&instruction, pc));
        }
        offset += 4;
    }
    targets
}

/// The targets of `b` and `bl`, and the addresses formed from the page of an `adrp`.
pub(super) fn references(code: &[u8], start: u64, found: &mut dyn FnMut(Reference)) {
    let mut pages = [None; 32];
    for (word, pc) in code.as_chunks::<4>().0.iter().zip((start..).step_by(4)) {
        let word = u32::from_le_bytes(*word);
        if let Some(address) = addressed(word, pc, &mut pages) {
            found(Reference::Data(address));
        }
        if let Some(target) = branch_target(word, pc) {
            // A call may change the registers; code after a jump may be
            // reached from elsewhere.
            pages = [None; 32];
            found(Reference::Branch(target));
        }
    }
}

/// The address the instruction `word` at `pc` forms from a page an
/// `adrp` put in its base register: `add` with an immediate, or a load or
/// store at an unsigned offset. `pages` holds the page each register holds
/// from an `adrp`, and forgets one another instruction may write.
pub(super) fn addressed(word: u32, pc: u64, pages: &mut [Option<u64>; 32]) -> Option<u64> {
    let rd = (word & 31) as usize;
    let rn = ((word >> 5) & 31) as usize;
    if let Some(page) = page(word, pc) {
        pages[rd] = Some(page);
        return None;
    }
    let address = if let Some(immediate) = added(word) {
        pages[rn].map(|page| page.wrapping_add(immediate))
    } else if word & 0x3b00_0000 == 0x3900_0000 {
        // ldr, str and their narrower and float forms, unsigned offset
        let scale = (word >> 30)
            | if word & 0x0480_0000 == 0x0480_0000 {
                4
            } else {
                0
            };
        pages[rn].map(|page| page.wrapping_add(u64::from((word >> 10) & 0xfff) << scale.min(4)))
    } else {
        None
    };
    pages[rd] = None;
    let pair = word & 0x3a00_0000 == 0x2800_0000;
    if pair {
        pages[((word >> 10) & 31) as usize] = None;
    }
    if pair && word & 0x0080_0000 != 0 || word & 0x3b20_0400 == 0x3800_0400 {
        // The base register is written back.
        pages[rn] = None;
    }
    address
}

/// `nop`, and the zero words between functions.
fn is_padding(word: u32) -> bool {
    matches!(word, 0xd503_201f | 0)
}

/// Whether `word` is `paciasp`, `pacibsp` or `bti c`, which code built with
/// branch protection has first in a function.
fn guards_entry(word: u32) -> bool {
    matches!(word, 0xd503_233f | 0xd503_237f | 0xd503_245f)
}

/// Whether a function may begin with `word`: not with `bti j`, which marks
/// where an indirect jump lands.
pub(super) fn opens(word: u32) -> bool {
    !is_padding(word) && word != 0xd503_249f
}

/// The address `AArch64` startup code passes to `__libc_start_main` as `main`.
pub(super) fn startup_main(image: &Image) -> Option<u64> {
    if image.byte_order() != Some(object::Endianness::Little) {
        return None;
    }
    let Some(mut pc) = image.entry else {
        return None;
    };
    let read = |image: &Image, address: u64| {
        if image
            .section_at(address)
            .filter(|section| section.executable)
            .is_none()
        {
            return None;
        }
        let Some(bytes) = image.read_vaddr(address, 4) else {
            return None;
        };
        let Some(value) = bytes.try_into().ok() else {
            return None;
        };
        Some(u32::from_le_bytes(value))
    };
    if read(image, pc) == Some(0xd503201f) {
        let Some(next) = pc.checked_add(4) else {
            return None;
        };
        pc = next;
    }
    for expected in [
        0xd280001d, 0xd280001e, 0xaa0003e5, 0xf94003e1, 0x910023e2, 0x910003e6,
    ] {
        if read(image, pc) != Some(expected) {
            return None;
        }
        let Some(next) = pc.checked_add(4) else {
            return None;
        };
        pc = next;
    }
    let Some(adrp) = read(image, pc) else {
        return None;
    };
    // Into x0.
    if adrp & 0x1f != 0 {
        return None;
    }
    let page = vlk_arch::arch::aarch64::page(adrp, pc)?;
    let Some(next) = pc.checked_add(4) else {
        return None;
    };
    pc = next;
    let Some(load) = read(image, pc) else {
        return None;
    };
    let argument = if load & 0xffc0_03ff == 0xf940_0000 {
        let Some(slot) = page.checked_add(u64::from((load >> 10) & 0xfff) * 8) else {
            return None;
        };
        if image.imports.contains_key(&slot) {
            return None;
        }
        let Some(bytes) = image.read_vaddr(slot, 8) else {
            return None;
        };
        let Ok(bytes) = bytes.try_into() else {
            return None;
        };
        u64::from_le_bytes(bytes)
    } else if load & 0xffc0_03ff == 0x9100_0000 {
        let Some(address) = page.checked_add(u64::from((load >> 10) & 0xfff)) else {
            return None;
        };
        address
    } else {
        return None;
    };
    for expected in [0xd2800003, 0xd2800004] {
        let Some(next) = pc.checked_add(4) else {
            return None;
        };
        pc = next;
        if read(image, pc) != Some(expected) {
            return None;
        }
    }
    let Some(next) = pc.checked_add(4) else {
        return None;
    };
    pc = next;
    let Some(call) = read(image, pc) else {
        return None;
    };
    if call & 0xfc00_0000 != 0x9400_0000 {
        return None;
    }
    Some(argument)
}
