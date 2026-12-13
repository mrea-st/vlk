use rustc_hash::FxHashSet;
use vlk_loader::loader::Image;

/// Function starts in stripped 32-bit ARM code: the targets of its direct
/// calls, and the first instruction after a return or trap that is neither
/// padding, nor data that a load relative to the pc reads, nor the target of
/// a branch. The code is read in one mode, the one the share of words with
/// the always condition gives. A Thumb start has its lowest bit set, as an
/// interworking address does.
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
        thumb_starts(&mut sweep, bytes, base, big);
        sweep.starts(base, base + bytes.len() as u64, 2, true)
    }
    .into_iter()
    .filter(|start| code(*start))
    .collect();
    starts.sort_unstable();
    starts.dedup_by_key(|start| *start & !1);
    starts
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
    /// The targets of conditional and of unconditional branches.
    branches: FxHashSet<u64>,
    jumps: FxHashSet<u64>,
    /// The words no function starts with: data that loads relative to the
    /// pc read, and in ARM code, words that do not run unconditionally.
    data: FxHashSet<u64>,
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
            at += 4;
        }
    }

    fn branch(&mut self, pc: u64, size: u64, target: u64, conditional: bool) {
        if conditional {
            self.branches.insert(target);
        } else {
            self.jumps.insert(target);
            self.ends.push((pc + size, true));
        }
    }

    fn end(&mut self, pc: u64, size: u64) {
        self.ends.push((pc + size, false));
    }

    /// The targets of calls from code, and the first instruction of the section and after
    /// each end that is neither padding nor data. A conditional branch to it
    /// keeps it in the function before; so does an unconditional one when a
    /// branch ended that function's code, as when a loop's test follows its
    /// body. An unconditional branch to code after a return is a tail call.
    fn starts(&mut self, base: u64, end: u64, unit: u64, thumb: bool) -> Vec<u64> {
        // A word a pc-relative load reads is data, whatever call it decodes as.
        let mut starts: Vec<u64> = std::mem::take(&mut self.calls)
            .into_iter()
            .filter(|(site, _)| {
                !self.data.contains(&(site & !3)) && !self.data.contains(&((site + 2) & !3))
            })
            .map(|(_, target)| target)
            .collect();
        for &(next, jumped) in std::iter::once(&(base, false)).chain(&self.ends) {
            let mut next = next;
            while next < end && (self.padding.contains(&next) || self.data.contains(&(next & !3))) {
                next += unit;
            }
            if next < end
                && !self.branches.contains(&next)
                && !(jumped && self.jumps.contains(&next))
            {
                starts.push(next | u64::from(thumb));
            }
        }
        starts
    }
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
            || word == 0xe49d_f004
            || word & 0xfff0_00f0 == 0xe7f0_00f0
        {
            // `bx`, `pop {..., pc}`, `ldr pc, [sp], #4` or `udf`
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

fn thumb_starts(sweep: &mut Sweep, bytes: &[u8], base: u64, big: bool) {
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
    while index < halfwords.len() {
        let pc = base + index as u64 * 2;
        let aligned = (pc + 4) & !3;
        let first = halfwords[index];
        let inside = conditional > 0;
        conditional = conditional.saturating_sub(1);
        if first >> 11 < 0b11101 {
            if first & 0xff00 == 0xbf00 && first & 0xf != 0 {
                conditional = 4 - (first & 0xf).trailing_zeros();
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
                sweep.branches.insert(pc.wrapping_add_signed(4 + offset));
            } else if first >> 11 == 0b11100 {
                let offset = i64::from(((u32::from(first) << 21) as i32) >> 20);
                sweep.branch(pc, 2, pc.wrapping_add_signed(4 + offset), inside);
            } else if first & 0xf500 == 0xb100 {
                // `cbz` and `cbnz`
                let offset = (u64::from(first >> 9 & 1) << 6) | (u64::from(first >> 3 & 0x1f) << 1);
                sweep.branches.insert(pc + 4 + offset);
            } else if matches!(first, 0 | 0xbf00 | 0x46c0) {
                sweep.padding.insert(pc);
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
                    sweep.branches.insert(target);
                }
                (false, false) => {}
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
            && (first == 0xe8bd && second & 0x8000 != 0 || first == 0xf85d && second == 0xfb04)
        {
            // `pop.w {..., pc}` or `ldr pc, [sp], #4`
            sweep.end(pc, 4);
        } else if first == 0xf3af && second == 0x8000 {
            sweep.padding.insert(pc);
            sweep.padding.insert(pc + 2);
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
        thumb_starts(&mut sweep, &bytes, 0x1000, false);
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
        assert!(thumb(&[0xf000, 0xbffe]).jumps.contains(&0x2000));
        // b<c>.w takes S:J2:J1:imm6:imm11.
        assert!(thumb(&[0xf000, 0x87fe]).branches.contains(&0x2000));
        // cbz r0 past four halfwords.
        assert!(thumb(&[0xb120]).branches.contains(&0x100c));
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
}
