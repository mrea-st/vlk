use rustc_hash::FxHashSet;

use super::decode::{self, Alu, Instruction, Op, Variant};
use super::steps::always_taken;
use super::text;

pub(crate) fn direct_transfers(bytes: &[u8], base: u64, variant: Variant) -> Vec<(u64, u64)> {
    let mut out = Vec::new();
    for (index, word) in bytes.as_chunks::<4>().0.iter().enumerate() {
        let pc = base.wrapping_add(index as u64 * 4);
        let Some(instruction) = decode::decode(word, variant) else {
            continue;
        };
        if (matches!(instruction.op, Op::Jump { .. }) || always_taken(&instruction))
            && let Some(target) = text::target(&instruction, pc)
        {
            out.push((pc, target));
        }
    }
    out
}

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
        for (index, word) in bytes.as_chunks::<4>().0.iter().enumerate() {
            let Some(instruction) = decode::decode(word, variant) else {
                continue;
            };
            if matches!(instruction.op, Op::Load { .. }) {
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

/// Function starts in code without symbols: call targets, and the instruction past the
/// delay slot of a return or unreferenced jump. One in `tabled` is a switch case unless
/// it opens a frame, sets gp, or follows padding.
pub(crate) fn function_starts(
    bytes: &[u8],
    base: u64,
    variant: Variant,
    tabled: &FxHashSet<u64>,
    outside: &FxHashSet<u64>,
) -> Vec<u64> {
    let words = bytes.as_chunks::<4>().0;
    let inside = |address: u64| address >= base && address - base < bytes.len() as u64;
    let instructions: Vec<Option<Instruction>> = words
        .iter()
        .map(|word| decode::decode(word, variant))
        .collect();
    let mut starts = std::collections::BTreeSet::new();
    let mut spans: Vec<(u64, u64)> = Vec::new();
    let mut jumps: rustc_hash::FxHashMap<u64, Vec<u64>> = rustc_hash::FxHashMap::default();
    for (index, instruction) in instructions.iter().enumerate() {
        let Some(instruction) = instruction else {
            continue;
        };
        let pc = base.wrapping_add(index as u64 * 4);
        // A call of another module's function names no address here.
        if outside.contains(&pc) {
            continue;
        }
        let Some(target) = text::target(instruction, pc) else {
            continue;
        };
        let always = always_taken(instruction);
        match instruction.op {
            Op::Jump { link: true } | Op::Branch { link: true, .. } => {
                if inside(target) && target != pc.wrapping_add(8) {
                    starts.insert(target);
                }
            }
            Op::CompactJump { link: true } | Op::CompactBranch { link: true, .. } => {
                if inside(target) && target != pc.wrapping_add(4) {
                    starts.insert(target);
                }
            }
            Op::Branch { .. } if !always => spans.push((pc.min(target), pc.max(target))),
            Op::FloatBranch { .. } | Op::FloatBitBranch { .. } | Op::CompactBranch { .. } => {
                spans.push((pc.min(target), pc.max(target)));
            }
            _ => jumps.entry(target).or_default().push(pc),
        }
    }
    spans.sort_unstable();
    let mut merged: Vec<(u64, u64)> = Vec::new();
    for (low, high) in spans {
        match merged.last_mut() {
            Some(last) if low <= last.1 => last.1 = last.1.max(high),
            _ => merged.push((low, high)),
        }
    }
    let spanned = |address: u64| {
        let after = merged.partition_point(|(low, _)| *low < address);
        after > 0 && address <= merged[after - 1].1
    };
    let mut candidates = Vec::new();
    // The candidates read-only data points at that do not begin as a
    // function does.
    let mut doubtful = FxHashSet::default();
    let mut entries = FxHashSet::default();
    // Counts down the delay slot of what closed the code.
    let mut closing = 0;
    let mut closed = false;
    let mut padded = false;
    for (index, instruction) in instructions.iter().enumerate() {
        let pc = base.wrapping_add(index as u64 * 4);
        let Some(instruction) = instruction else {
            closed = true;
            closing = 0;
            continue;
        };
        if closing == 1 {
            closing = 0;
            closed = true;
            continue;
        }
        if instruction.word == 0 {
            // Past the delay slot this is padding, which aligns a function.
            padded |= closed;
            continue;
        }
        let opens = |index: usize| {
            (index..index + 3).any(|at| {
                instructions
                    .get(at)
                    .copied()
                    .flatten()
                    .is_some_and(|opening| {
                        opens_frame(&opening)
                            || (opening.op == Op::Lui
                                && (opening.rt == 28 || begins_gp(&instructions, at)))
                    })
            })
        };
        let sets_gp = begins_gp(&instructions, index);
        // A call that does not return has the next function right after
        // its delay slot, or right after it when it has none.
        let after_call = (index >= 2
            && instructions[index - 2].is_some_and(|before| {
                matches!(
                    before.op,
                    Op::Jump { link: true }
                        | Op::JumpRegister { link: true }
                        | Op::Branch { link: true, .. }
                )
                // A call to the instruction past its slot only reads
                // the address it runs at.
                && text::target(&before, pc.wrapping_sub(8)) != Some(pc)
            }))
            || (index >= 1
                && instructions[index - 1].is_some_and(|before| {
                    matches!(
                        before.op,
                        Op::CompactJump { link: true } | Op::JumpIndexed { link: true }
                    ) && text::target(&before, pc.wrapping_sub(4)) != Some(pc)
                }));
        // Or second, after it opens its frame.
        let frame_then_gp = opens_frame(instruction)
            && instructions
                .get(index + 1)
                .copied()
                .flatten()
                .is_some_and(|next| {
                    next.op == Op::Lui && (next.rt == 28 || begins_gp(&instructions, index + 1))
                });
        if closed && !spanned(pc) {
            candidates.push(pc);
            if tabled.contains(&pc) && !opens(index) && !padded {
                doubtful.insert(pc);
            }
            if sets_gp || frame_then_gp {
                entries.insert(pc);
            }
        } else if sets_gp && after_call && !closed && !spanned(pc) {
            candidates.push(pc);
            entries.insert(pc);
        }
        closed = false;
        padded = false;
        let always =
            matches!(instruction.op, Op::Branch { link: false, .. }) && always_taken(instruction);
        let previous_add = index
            .checked_sub(1)
            .and_then(|previous| instructions[previous])
            .is_some_and(|previous| {
                previous.op == Op::Register(Alu::Add) && previous.rd == instruction.rs
            });
        if matches!(instruction.op, Op::Jump { link: false })
            || always
            || (matches!(instruction.op, Op::JumpRegister { link: false }) && !previous_add)
        {
            closing = 1;
        }
        // A break and the compact jumps have no delay slot: the code ends
        // with them.
        if instruction.op == Op::Break
            || matches!(instruction.op, Op::CompactJump { link: false })
            || (matches!(instruction.op, Op::JumpIndexed { link: false }) && !previous_add)
        {
            closed = true;
        }
    }
    let possible: FxHashSet<u64> = candidates.iter().copied().collect();
    let mut leaving: Vec<(u64, u64)> = jumps
        .iter()
        .flat_map(|(target, sources)| sources.iter().map(|source| (*source, *target)))
        .collect();
    leaving.sort_unstable();
    loop {
        let function = |address: u64| starts.range(..=address).next_back().copied();
        let found: Vec<u64> = candidates
            .iter()
            .copied()
            .filter(|candidate| !starts.contains(candidate))
            .filter(|candidate| {
                let own = function(candidate.saturating_sub(1));
                // One that sets gp is a function though the code before
                // it jumps there, as a function that ends by going on to
                // the next does.
                entries.contains(candidate)
                    // A jump back to it from further on is the candidate's
                    // own, when it is a function.
                    || !jumps.get(candidate).is_some_and(|sources| {
                        sources
                            .iter()
                            .any(|source| source < candidate && function(*source) == own)
                    })
            })
            // A doubtful one is a function only when a jump from another
            // function goes to it.
            .filter(|candidate| !doubtful.contains(candidate) || jumps.contains_key(candidate))
            // Code that jumps back into the middle of the function before
            // it is a part of that function.
            .filter(|candidate| {
                // The code before the first start found is a function too.
                let own = function(candidate.saturating_sub(1)).unwrap_or(base);
                let end = candidates
                    .iter()
                    .copied()
                    .chain(starts.range(candidate + 1..).next().copied())
                    .filter(|next| next > candidate)
                    .min()
                    .unwrap_or(u64::MAX);
                let first = leaving.partition_point(|(source, _)| source < candidate);
                !leaving[first..]
                    .iter()
                    .take_while(|(source, _)| *source < end)
                    // A jump to what may be a function's start is a call
                    // that does not return here.
                    .any(|(_, target)| {
                        own < *target && target < candidate && !possible.contains(target)
                    })
                    // So is code the function before it jumps into the
                    // middle of.
                    && {
                        let before = leaving.partition_point(|(source, _)| *source < own);
                        !leaving[before..first].iter().any(|(_, target)| {
                            candidate < target && *target < end && !possible.contains(target)
                        })
                    }
            })
            .collect();
        if found.is_empty() {
            break;
        }
        starts.extend(found);
    }
    starts.into_iter().collect()
}
