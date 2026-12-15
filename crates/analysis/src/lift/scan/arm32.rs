use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_loader::loader::Image;

/// Function starts in stripped 32-bit ARM code: the targets of its direct
/// calls, the first instruction after a return or trap that is neither
/// padding, nor data that a load relative to the pc reads, nor the target of
/// a branch, and in Thumb code the handlers an M-profile vector table names.
/// The code is read in one mode, the one the share of words with the always
/// condition gives. A Thumb start has its lowest bit set, as an interworking
/// address does.
pub(super) fn function_starts(image: &Image, bytes: &[u8], base: u64) -> Vec<u64> {
    let words = bytes.as_chunks::<4>().0;
    let always = |big: bool| {
        words
            .iter()
            .filter(|bytes| word(**bytes, big) >> 28 == 0xe)
            .count()
    };
    // A big-endian image may store its instructions in either byte order.
    let big = image.byte_order() == Some(object::Endianness::Big) && always(true) > always(false);
    let arm = always(big) * 8 >= words.len() * 3;
    let code = |target: u64| {
        image
            .section_at(target & !1)
            .is_some_and(|section| section.executable)
    };
    let mut sweep = Sweep {
        relocated: image.relocated_branches(),
        ..Sweep::default()
    };
    let mut starts: Vec<u64> = if arm {
        arm_starts(&mut sweep, words, base, big);
        sweep.starts(base, base + bytes.len() as u64, 4, false)
    } else {
        let data = image.byte_order().unwrap_or(object::Endianness::Little);
        thumb_starts(&mut sweep, bytes, base, big, data);
        let end = base + bytes.len() as u64;
        let mut starts = Vec::new();
        if let Some((table, size, handlers)) = vector_table(image, &code) {
            if (base..end).contains(&table) {
                sweep.literal(table, size);
            }
            starts.extend(
                handlers
                    .into_iter()
                    .filter(|handler| (base..end).contains(handler)),
            );
        }
        starts.extend(sweep.starts(base, end, 2, true));
        starts
    }
    .into_iter()
    .filter(|start| code(*start))
    .collect();
    starts.sort_unstable();
    starts.dedup_by_key(|start| *start & !1);
    starts
}

/// The vector table of an M-profile image, which opens its lowest section:
/// the initial stack pointer, then the reset handler and the other handlers
/// of the 15 system exceptions and the interrupts, each the Thumb address of
/// code or zero where none is used. Returns where the table is, its size,
/// and the handlers it gives, each with its Thumb bit.
fn vector_table(image: &Image, code: &dyn Fn(u64) -> bool) -> Option<(u64, u64, Vec<u64>)> {
    const SYSTEM: usize = 15;
    const MOST: usize = SYSTEM + 496;
    let section = image
        .sections
        .iter()
        .filter(|section| section.loaded && section.file_size > 0)
        .min_by_key(|section| section.vaddr)?;
    let bytes = image.read_vaddr(
        section.vaddr,
        section
            .file_size
            .min(section.size)
            .min(4 * (MOST as u64 + 1)),
    )?;
    let mut words = bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|word| image.value(word));
    let stack = words.next()?;
    if stack == 0 || stack & 3 != 0 || code(stack) {
        return None;
    }
    let entries: Vec<u64> = words
        .take_while(|&entry| entry == 0 || entry & 1 != 0 && code(entry))
        .collect();
    if entries.len() < SYSTEM || entries[0] == 0 {
        return None;
    }
    let size = (entries.len() as u64 + 1) * 4;
    let mut handlers: Vec<u64> = entries.into_iter().filter(|entry| *entry != 0).collect();
    handlers.sort_unstable();
    handlers.dedup();
    Some((section.vaddr, size, handlers))
}

fn word(bytes: [u8; 4], big: bool) -> u32 {
    if big {
        u32::from_be_bytes(bytes)
    } else {
        u32::from_le_bytes(bytes)
    }
}

/// What a sweep over the instructions of a section learns.
#[derive(Default)]
struct Sweep {
    /// Each call's site and target.
    calls: Vec<(u64, u64)>,
    /// The sites and targets of conditional and of unconditional branches.
    branches: Vec<(u64, u64)>,
    jumps: Vec<(u64, u64)>,
    /// The words no function starts with: data that loads relative to the
    /// pc read, and in ARM code, words that do not run unconditionally.
    data: FxHashSet<u64>,
    /// The words that loads relative to the pc read, and the tables of
    /// table branches.
    literals: FxHashSet<u64>,
    /// Where the code after a return, trap or unconditional branch resumes,
    /// and whether a branch ended it.
    ends: Vec<(u64, bool)>,
    padding: FxHashSet<u64>,
    relocated: FxHashSet<u64>,
}

impl Sweep {
    /// A call to the next instruction, or one a relocation will fix, has no
    /// target yet.
    fn call(&mut self, pc: u64, size: u64, target: u64) {
        if target & !1 != pc + size && !self.relocated.contains(&pc) {
            self.calls.push((pc, target));
        }
    }

    fn literal(&mut self, address: u64, size: u64) {
        let mut at = address & !3;
        while at < address + size {
            self.data.insert(at);
            self.literals.insert(at);
            at += 4;
        }
    }

    fn branch(&mut self, pc: u64, size: u64, target: u64, conditional: bool) {
        if conditional {
            self.branches.push((pc, target));
        } else {
            self.jumps.push((pc, target));
            self.ends.push((pc + size, true));
        }
    }

    /// Records the cases of the table branch at `pc` whose entries of
    /// `size` bytes start at `table`, and returns where the table ends.
    /// Without a known number of entries the table ends where its first
    /// case begins.
    fn table(
        &mut self,
        pc: u64,
        table: u64,
        size: u64,
        entries: Option<u64>,
        case: impl Fn(u64) -> Option<u64>,
    ) -> u64 {
        let mut limit = entries.map_or(u64::MAX, |entries| table + entries * size);
        let mut at = table;
        while at < limit {
            let Some(target) = case(at).filter(|target| entries.is_some() || *target >= at + size)
            else {
                break;
            };
            self.branch(pc, 4, target, true);
            if entries.is_none() {
                limit = limit.min(target);
            }
            at += size;
        }
        self.literal(table, at - table);
        at
    }

    fn end(&mut self, pc: u64, size: u64) {
        self.ends.push((pc + size, false));
    }

    /// The targets of calls from code, and the first instruction of the section and after
    /// each end that is neither padding nor data. A conditional branch to it
    /// keeps it in the function before. So does an unconditional one from
    /// that function when a branch ended its code, as when a loop's test
    /// follows its body; one from another function is a tail call. An
    /// unconditional branch to code after a return is a tail call, and
    /// padding that a branch reaches is code.
    fn starts(&mut self, base: u64, end: u64, unit: u64, thumb: bool) -> Vec<u64> {
        // A word a pc-relative load reads is data, whatever it decodes as.
        let data = &self.data;
        let mut found: BTreeSet<u64> = std::mem::take(&mut self.calls)
            .into_iter()
            .filter(|(site, _)| !data.contains(&(site & !3)) && !data.contains(&((site + 2) & !3)))
            .map(|(_, target)| target)
            .collect();
        // A branch read from data is none. Its first halfword tells, as no
        // instruction runs from code into data.
        let code = |site: u64| !self.literals.contains(&(site & !3));
        let branches: FxHashSet<u64> = self
            .branches
            .iter()
            .filter(|(site, _)| code(*site))
            .map(|(_, target)| *target)
            .collect();
        let mut jumps: FxHashMap<u64, Vec<u64>> = FxHashMap::default();
        for &(site, target) in &self.jumps {
            if code(site) {
                jumps.entry(target).or_default().push(site);
            }
        }
        let mut held = Vec::new();
        for &(next, jumped) in std::iter::once(&(base, false)).chain(&self.ends) {
            let mut next = next;
            while next < end
                && !branches.contains(&next)
                && !jumps.contains_key(&next)
                && (self.padding.contains(&next) || data.contains(&(next & !3)))
            {
                next += unit;
            }
            if next >= end || branches.contains(&next) {
                continue;
            }
            match jumps.get(&next) {
                Some(sites) if jumped => held.push((next, sites)),
                _ => {
                    found.insert(next | u64::from(thumb));
                }
            }
        }
        // A jump comes from another function when a start lies between it and
        // its target. Each start found that way can settle others.
        let mut settled: BTreeSet<u64> = found.iter().map(|start| start & !1).collect();
        loop {
            let before = held.len();
            held.retain(|(target, sites)| {
                let outside = sites.iter().all(|&site| {
                    site == *target
                        || if site < *target {
                            settled.range(site + 1..*target).next().is_some()
                        } else {
                            settled.range(*target + 1..=site).next().is_some()
                        }
                });
                if outside {
                    settled.insert(*target);
                    found.insert(target | u64::from(thumb));
                }
                !outside
            });
            if held.len() == before {
                break;
            }
        }
        found.into_iter().collect()
    }
}

/// How many entries a table branch indexed by `register` has, when a `cmp`
/// of it with the last index comes just before, with the branch to the
/// default case.
fn bound(compare: Option<(u64, u16, u64)>, register: u16, pc: u64) -> Option<u64> {
    compare
        .filter(|(at, compared, _)| pc - at <= 8 && *compared == register)
        .map(|(_, _, last)| last + 1)
}

fn arm_starts(sweep: &mut Sweep, words: &[[u8; 4]], base: u64, big: bool) {
    for (index, bytes) in words.iter().enumerate() {
        let pc = base + index as u64 * 4;
        let word = word(*bytes, big);
        let offset = i64::from(((word << 8) as i32) >> 6);
        let target = pc.wrapping_add_signed(8 + offset);
        let literal = |immediate: u32| {
            let pc = pc + 8;
            if word & 1 << 23 != 0 {
                pc + u64::from(immediate)
            } else {
                pc.wrapping_sub(u64::from(immediate))
            }
        };
        let unconditional = word >> 28 == 0xe;
        if word >> 25 == 0x7d {
            // `blx imm` switches to Thumb.
            sweep.call(pc, 4, target | u64::from(word >> 23 & 2) | 1);
        } else if word >> 28 != 0xf && word >> 24 & 0xf == 0xb {
            sweep.call(pc, 4, target);
        } else if word >> 28 != 0xf && word >> 24 & 0xf == 0xa {
            sweep.branch(pc, 4, target, !unconditional);
        } else if word & 0x0f7f_0000 == 0x051f_0000 {
            sweep.literal(literal(word & 0xfff), 4);
        } else if word & 0x0f7f_00f0 == 0x014f_00d0 {
            // `ldrd` reads two words.
            sweep.literal(literal((word >> 4 & 0xf0) | (word & 0xf)), 8);
        } else if word & 0x0f3f_0e00 == 0x0d1f_0a00 {
            // `vldr` of a single or a double
            sweep.literal(literal((word & 0xff) * 4), 4 << (word >> 8 & 1));
        } else if word & 0xffff_fff0 == 0xe12f_ff10
            || word & 0xffff_8000 == 0xe8bd_8000
            || word & 0xffff_f000 == 0xe49d_f000
            || word & 0xfff0_00f0 == 0xe7f0_00f0
        {
            // `bx`, `pop {..., pc}`, `ldr pc, [sp], #imm` or `udf`
            sweep.end(pc, 4);
        } else if matches!(word, 0 | 0xe320_f000 | 0xe1a0_0000) {
            sweep.padding.insert(pc);
        }
        // Unconditional instructions outside the always condition are SIMD,
        // barriers, hints and `blx`.
        if word >> 28 < 0xe || word >> 28 == 0xf && !matches!(word >> 24, 0xf2..=0xf5 | 0xfa | 0xfb)
        {
            sweep.data.insert(pc);
        }
    }
}

/// Sweeps Thumb code whose instructions are big-endian as `big` says, and
/// whose data is in `data_order`.
fn thumb_starts(
    sweep: &mut Sweep,
    bytes: &[u8],
    base: u64,
    big: bool,
    data_order: object::Endianness,
) {
    let halfwords: Vec<u16> = bytes
        .as_chunks::<2>()
        .0
        .iter()
        .map(|bytes| {
            if big {
                u16::from_be_bytes(*bytes)
            } else {
                u16::from_le_bytes(*bytes)
            }
        })
        .collect();
    let mut index = 0;
    // The instructions an `it` makes conditional, which end nothing.
    let mut conditional = 0u32;
    let data = |at: u64, size: usize| {
        let offset = usize::try_from(at.checked_sub(base)?).ok()?;
        let bytes = bytes.get(offset..offset + size)?;
        Some(if data_order == object::Endianness::Big {
            bytes
                .iter()
                .fold(0, |value, byte| value << 8 | u64::from(*byte))
        } else {
            bytes
                .iter()
                .rev()
                .fold(0, |value, byte| value << 8 | u64::from(*byte))
        })
    };
    // The last `cmp` of a register with an immediate: where, which register
    // and the immediate, which bounds the index of a table branch after it.
    let mut compare = None;
    // The last `adr`: where, which register and the address.
    let mut address = None;
    // Where code may resume after an end and the padding and data after it.
    let mut resume = u64::MAX;
    while index < halfwords.len() {
        let pc = base + index as u64 * 2;
        // Data that a load before it read, where code ends, is no code.
        if sweep.ends.last().is_some_and(|(next, _)| *next == pc) {
            resume = pc;
        }
        if resume == pc && sweep.literals.contains(&(pc & !3)) {
            resume += 2;
            index += 1;
            continue;
        }
        let aligned = (pc + 4) & !3;
        let first = halfwords[index];
        let inside = conditional > 0;
        conditional = conditional.saturating_sub(1);
        if first >> 11 < 0b11101 {
            if first & 0xff00 == 0xbf00 && first & 0xf != 0 {
                conditional = 4 - (first & 0xf).trailing_zeros();
            } else if first >> 11 == 0b00101 {
                compare = Some((pc, first >> 8 & 7, u64::from(first & 0xff)));
            } else if first >> 11 == 0b10100 {
                address = Some((pc, first >> 8 & 7, aligned + u64::from(first & 0xff) * 4));
            } else if first & 0xff87 == 0x4700
                || first & 0xff00 == 0xbd00
                || first & 0xff00 == 0xde00
            {
                // `bx`, `pop {..., pc}` or `udf`
                if !inside {
                    sweep.end(pc, 2);
                }
            } else if first >> 11 == 0b01001 {
                sweep.literal(aligned + u64::from(first & 0xff) * 4, 4);
            } else if first >> 12 == 0xd && first >> 8 & 0xf < 0xe {
                let offset = i64::from(((u32::from(first) << 24) as i32) >> 23);
                sweep.branch(pc, 2, pc.wrapping_add_signed(4 + offset), true);
            } else if first >> 11 == 0b11100 {
                let offset = i64::from(((u32::from(first) << 21) as i32) >> 20);
                sweep.branch(pc, 2, pc.wrapping_add_signed(4 + offset), inside);
            } else if first & 0xf500 == 0xb100 {
                // `cbz` and `cbnz`
                let offset = (u64::from(first >> 9 & 1) << 6) | (u64::from(first >> 3 & 0x1f) << 1);
                sweep.branch(pc, 2, pc + 4 + offset, true);
            } else if matches!(first, 0 | 0xbf00 | 0x46c0) {
                sweep.padding.insert(pc);
                if resume == pc {
                    resume += 2;
                }
            }
            index += 1;
            continue;
        }
        let Some(&second) = halfwords.get(index + 1) else {
            break;
        };
        let up = first & 0x80 != 0;
        let literal = |immediate: u32| {
            if up {
                aligned + u64::from(immediate)
            } else {
                aligned.wrapping_sub(u64::from(immediate))
            }
        };
        if first >> 11 == 0b11110 && second & 0x8000 != 0 {
            let sign = u32::from(first >> 10 & 1);
            let j1 = u32::from(second >> 13 & 1);
            let j2 = u32::from(second >> 11 & 1);
            let link = second & 0x4000 != 0;
            let wide = second & 0x1000 != 0;
            // bl, blx and b.w take S:I1:I2:imm10:imm11; only b<c>.w has the short form.
            let offset = if link || wide {
                let i1 = !(j1 ^ sign) & 1;
                let i2 = !(j2 ^ sign) & 1;
                let offset = sign << 24
                    | i1 << 23
                    | i2 << 22
                    | u32::from(first & 0x3ff) << 12
                    | u32::from(second & 0x7ff) << 1;
                i64::from(((offset << 7) as i32) >> 7)
            } else {
                let offset = sign << 20
                    | j2 << 19
                    | j1 << 18
                    | u32::from(first & 0x3f) << 12
                    | u32::from(second & 0x7ff) << 1;
                i64::from(((offset << 11) as i32) >> 11)
            };
            let target = pc.wrapping_add_signed(4 + offset);
            match (link, wide) {
                (true, true) => sweep.call(pc, 4, target | 1),
                // `blx imm` switches to ARM, from the word-aligned pc.
                (true, false) => sweep.call(pc, 4, aligned.wrapping_add_signed(offset) & !3),
                (false, true) => sweep.branch(pc, 4, target, inside),
                (false, false) if first >> 6 & 0xe != 0xe => {
                    sweep.branch(pc, 4, target, true);
                }
                // `nop.w` shares the encoding space of b<c>.w.
                (false, false) if first == 0xf3af && second == 0x8000 => {
                    sweep.padding.insert(pc);
                    sweep.padding.insert(pc + 2);
                    if resume == pc {
                        resume += 4;
                    }
                }
                (false, false) => {}
            }
        } else if first == 0xe8df && second & 0xffe0 == 0xf000 {
            // `tbb` or `tbh` indexes the table of offsets after it.
            let size = if second & 0x10 != 0 { 2 } else { 1 };
            let table = pc + 4;
            let entries = bound(compare, second & 0xf, pc);
            let end = sweep.table(pc, table, size, entries, |at| {
                data(at, size as usize).map(|entry| table + entry * 2)
            });
            index = (end - base).div_ceil(2) as usize;
            continue;
        } else if first & 0xfff8 == 0xf850 && second & 0xfff0 == 0xf020 {
            // `ldr.w pc, [rN, rM, lsl #2]` indexes a table of addresses that
            // an `adr` just before put in rN.
            if let Some((_, _, table)) =
                address.filter(|(at, register, _)| pc - at <= 8 && *register == first & 7)
            {
                let entries = bound(compare, second & 0xf, pc);
                sweep.table(pc, table, 4, entries, |at| {
                    data(at, 4)
                        .filter(|target| target & 1 != 0)
                        .map(|target| target & !1)
                });
            }
        } else if first & 0xfe1f == 0xf81f {
            sweep.literal(literal(u32::from(second & 0xfff)), 4);
        } else if first & 0xff7f == 0xe95f {
            sweep.literal(literal(u32::from(second & 0xff) * 4), 8);
        } else if first & 0xff3f == 0xed1f && second & 0x0e00 == 0x0a00 {
            sweep.literal(
                literal(u32::from(second & 0xff) * 4),
                4 << (second >> 8 & 1),
            );
        } else if !inside
            && (first == 0xe8bd && second & 0x8000 != 0
                || first == 0xf85d && second & 0xff00 == 0xfb00)
        {
            // `pop.w {..., pc}` or `ldr pc, [sp], #imm`
            sweep.end(pc, 4);
        }
        index += 2;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn thumb(halfwords: &[u16]) -> Sweep {
        let bytes: Vec<u8> = halfwords
            .iter()
            .flat_map(|half| half.to_le_bytes())
            .collect();
        let mut sweep = Sweep::default();
        thumb_starts(
            &mut sweep,
            &bytes,
            0x1000,
            false,
            object::Endianness::Little,
        );
        sweep
    }

    fn arm(words: &[u32]) -> Sweep {
        let words: Vec<[u8; 4]> = words.iter().map(|word| word.to_le_bytes()).collect();
        let mut sweep = Sweep::default();
        arm_starts(&mut sweep, &words, 0x1000, false);
        sweep
    }

    #[test]
    fn thumb_calls_and_branches_reach_their_encoded_targets() {
        // bl and blx take S:I1:I2:imm10:imm11, blx from the word-aligned pc into ARM code.
        assert_eq!(thumb(&[0xf000, 0xfffe]).calls, [(0x1000, 0x2001)]);
        assert_eq!(thumb(&[0xf000, 0xeffe]).calls, [(0x1000, 0x2000)]);
        assert_eq!(thumb(&[0xf7ff, 0xfffe]).calls, [(0x1000, 0x1001)]);
        assert!(thumb(&[0xf000, 0xbffe]).jumps.contains(&(0x1000, 0x2000)));
        // b<c>.w takes S:J2:J1:imm6:imm11.
        assert!(
            thumb(&[0xf000, 0x87fe])
                .branches
                .contains(&(0x1000, 0x2000))
        );
        // cbz r0 past four halfwords.
        assert!(thumb(&[0xb120]).branches.contains(&(0x1000, 0x100c)));
    }

    #[test]
    fn arm_calls_reach_their_encoded_targets_in_their_modes() {
        assert_eq!(arm(&[0xeb00_0002]).calls, [(0x1000, 0x1010)]);
        // blx imm adds its H bit as a halfword into Thumb code.
        assert_eq!(arm(&[0xfa00_0002]).calls, [(0x1000, 0x1011)]);
        assert_eq!(arm(&[0xfb00_0002]).calls, [(0x1000, 0x1013)]);
    }

    #[test]
    fn a_literal_that_decodes_as_a_call_starts_no_function() {
        // ldr r0, [pc, #0]; bx lr; then the loaded word, which reads as bl.
        let mut sweep = thumb(&[0x4800, 0x4770, 0xf000, 0xfffe]);
        assert_eq!(sweep.starts(0x1000, 0x1008, 2, true), [0x1001]);
    }

    fn thumb_starts_of(halfwords: &[u16]) -> Vec<u64> {
        let end = 0x1000 + halfwords.len() as u64 * 2;
        thumb(halfwords).starts(0x1000, end, 2, true)
    }

    #[test]
    fn a_function_that_only_later_functions_branch_to_starts_one() {
        // movs; b.n 0x100c | lsrs; bx lr | movs; b.n 0x1004 | bx lr: the
        // second function follows a branch, and only the third reaches it.
        let starts = thumb_starts_of(&[0x2001, 0xe003, 0x0943, 0x4770, 0x2002, 0xe7fb, 0x4770]);
        assert_eq!(starts, [0x1001, 0x1005, 0x1009, 0x100d]);
    }

    #[test]
    fn a_loop_test_after_a_branch_stays_in_its_function() {
        // b.n test; body: adds; b.n out; test: cmp; bne body; out: bx lr
        let starts = thumb_starts_of(&[0xe001, 0x3001, 0xe001, 0x2900, 0xd1fb, 0x4770]);
        assert_eq!(starts, [0x1001]);
    }

    #[test]
    fn the_cases_of_a_byte_table_branch_start_no_function() {
        // cmp r0, #3; bhi 0x1012; tbb [pc, r0]; the offsets 2, 4, 2, 5;
        // then movs; bx lr; movs; bx lr.
        let code = [
            0x2803, 0xd806, 0xe8df, 0xf000, 0x0402, 0x0502, 0x2001, 0x4770, 0x2002, 0x4770,
        ];
        assert_eq!(thumb_starts_of(&code), [0x1001]);
        // Without the bound the table ends where its first case begins.
        let mut unbounded = code;
        unbounded[0] = 0x2903;
        assert_eq!(thumb_starts_of(&unbounded), [0x1001]);
    }

    #[test]
    fn the_cases_of_an_address_table_branch_start_no_function() {
        // cmp r3, #1; bhi 0x1018; adr r2, 0x100c; ldr.w pc, [r2, r3, lsl #2];
        // nop; the cases 0x1015 and 0x1019; then movs; bx lr; movs; bx lr.
        let code = [
            0x2b01, 0xd809, 0xa201, 0xf852, 0xf023, 0xbf00, 0x1015, 0, 0x1019, 0, 0x2001, 0x4770,
            0x2002, 0x4770,
        ];
        assert_eq!(thumb_starts_of(&code), [0x1001]);
    }

    #[test]
    fn a_wide_nop_after_a_return_is_padding() {
        // movs; bx lr; nop.w; movs; bx lr
        let starts = thumb_starts_of(&[0x2001, 0x4770, 0xf3af, 0x8000, 0x2002, 0x4770]);
        assert_eq!(starts, [0x1001, 0x1009]);
    }

    #[test]
    fn a_post_indexed_load_of_the_pc_from_the_stack_returns() {
        // str lr, [sp, #-8]!; movs; ldr pc, [sp], #8 | movs; bx lr
        let starts = thumb_starts_of(&[0xf84d, 0xed08, 0x2001, 0xf85d, 0xfb08, 0x2002, 0x4770]);
        assert_eq!(starts, [0x1001, 0x100b]);
        // ldr pc, [sp], #8 | mov r0, #2; bx lr
        let mut sweep = arm(&[0xe49d_f008, 0xe3a0_0002, 0xe12f_ff1e]);
        assert_eq!(sweep.starts(0x1000, 0x100c, 4, false), [0x1000, 0x1004]);
    }

    #[test]
    fn data_after_a_return_is_not_read_as_a_branch() {
        // ldr r0, [pc, #0]; bx lr; the loaded word, which reads as beq 0x1008;
        // then movs; bx lr.
        let starts = thumb_starts_of(&[0x4800, 0x4770, 0xd000, 0, 0x2001, 0x4770]);
        assert_eq!(starts, [0x1001, 0x1009]);
    }

    #[test]
    fn the_vector_table_of_an_m_profile_image_names_its_handlers() {
        let mut words = vec![0x2000_4000u32, 0x0800_0041, 0x0800_0045, 0x0800_0045];
        words.resize(16, 0);
        words[15] = 0x0800_0045;
        let mut code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        // reset: bl halt | handler: movs; bl halt; nop | halt: b .
        for half in [0xf000u16, 0xf804, 0x2001, 0xf000, 0xf801, 0xbf00, 0xe7fe] {
            code.extend(half.to_le_bytes());
        }
        let image = Image::from_code(vlk_base::target::Isa::Arm32, 0x0800_0000, code.clone());
        let starts = function_starts(&image, &code, 0x0800_0000);
        assert_eq!(starts, [0x0800_0041, 0x0800_0045, 0x0800_004d]);
        // Without the table, its first word would start a function.
        code[..4].copy_from_slice(&0x0800_0041u32.to_le_bytes());
        let image = Image::from_code(vlk_base::target::Isa::Arm32, 0x0800_0000, code.clone());
        assert!(function_starts(&image, &code, 0x0800_0000).contains(&0x0800_0001));
    }
}
