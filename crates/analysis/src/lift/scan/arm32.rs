use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_loader::loader::{Image, NameSource};

/// Function starts in stripped 32-bit ARM code: the targets of its direct
/// calls, the first instruction after a return or trap that is neither
/// padding, nor data that a load relative to the pc reads, nor the target of
/// a branch, and in Thumb code the handlers an M-profile vector table names.
/// The code is read in one mode, the one the share of words with the always
/// condition gives. A Thumb start has its lowest bit set, as an interworking
/// address does.
pub(super) fn function_starts(image: &Image, bytes: &[u8], base: u64) -> Vec<u64> {
    let (mut sweep, thumb) = sweep(image, bytes, base);
    let end = base + bytes.len() as u64;
    let mut starts: Vec<u64> = sweep
        .starts(base, end, if thumb { 2 } else { 4 }, thumb)
        .into_iter()
        .filter(|start| executable(image, *start))
        .collect();
    starts.sort_unstable();
    starts.dedup_by_key(|start| *start & !1);
    starts
}

/// The sites and targets of the direct calls and unconditional branches in
/// 32-bit ARM code, without the data among it.
pub(crate) fn direct_transfers(image: &Image, bytes: &[u8], base: u64) -> Vec<(u64, u64)> {
    let (sweep, thumb) = sweep(image, bytes, base);
    let literal = |site: u64| sweep.literals.contains(&(site & !3));
    let regions = if thumb {
        sweep.data_regions(base, base + bytes.len() as u64, &|site| !literal(site))
    } else {
        Vec::new()
    };
    sweep
        .calls
        .iter()
        .chain(&sweep.jumps)
        .filter(|(site, _)| !literal(*site) && !within(&regions, *site))
        .map(|(site, target)| (*site, target & !1))
        .collect()
}

fn executable(image: &Image, target: u64) -> bool {
    image
        .section_at(target & !1)
        .is_some_and(|section| section.executable)
}

/// Sweeps a section in the mode its words suggest, and says whether it read
/// Thumb code.
fn sweep(image: &Image, bytes: &[u8], base: u64) -> (Sweep, bool) {
    let words = bytes.as_chunks::<4>().0;
    let always = |big: bool| {
        words
            .iter()
            .filter(|bytes| word(**bytes, big) >> 28 == 0xe)
            .count()
    };
    // A big-endian image may store its instructions in either byte order.
    let big = image.byte_order() == Some(object::Endianness::Big) && always(true) > always(false);
    let mut sweep = Sweep {
        relocated: image.relocated_branches(),
        symbols: image
            .functions
            .values()
            .filter(|function| function.sources.contains(&NameSource::Symtab))
            .filter_map(|function| Some((function.addr, function.addr + function.size?)))
            .collect(),
        ..Sweep::default()
    };
    if always(big) * 8 >= words.len() * 3 {
        arm_starts(&mut sweep, words, base, big);
        return (sweep, false);
    }
    let data = image.byte_order().unwrap_or(object::Endianness::Little);
    thumb_starts(&mut sweep, bytes, base, big, data);
    let end = base + bytes.len() as u64;
    if let Some((table, size, handlers)) = vector_table(image, &|at| executable(image, at)) {
        if (base..end).contains(&table) {
            sweep.literal(table, size);
        }
        sweep.handlers = handlers
            .into_iter()
            .filter(|handler| (base..end).contains(handler))
            .collect();
    }
    (sweep, true)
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
    /// Where the code after each call goes on if the call returns.
    returns: Vec<u64>,
    /// The sites and targets of conditional and of unconditional branches.
    branches: Vec<(u64, u64)>,
    jumps: Vec<(u64, u64)>,
    /// The words no function starts with: data that loads relative to the
    /// pc read, and in ARM code, words that do not run unconditionally.
    data: FxHashSet<u64>,
    /// The words that loads relative to the pc read, and the tables of
    /// table branches.
    literals: FxHashSet<u64>,
    /// Where the code after a return, trap or unconditional branch resumes.
    ends: Vec<u64>,
    padding: FxHashSet<u64>,
    relocated: FxHashSet<u64>,
    /// Each instruction that moves the stack pointer, and how.
    stack: Vec<(u64, Stack)>,
    /// The words that single loads relative to the pc read.
    constants: Vec<u64>,
    /// The handlers a vector table names, each with its Thumb bit.
    handlers: Vec<u64>,
    /// Where the code after each table branch would resume.
    tables: Vec<u64>,
    /// The start and end of each function a symbol bounds.
    symbols: BTreeMap<u64, u64>,
}

/// How an instruction moves the stack pointer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stack {
    /// Reserves this many bytes, or releases them when negative.
    By(i64),
    /// Releases an amount not known, as a copy of the frame pointer does.
    Restores,
    /// Moves it by an amount not known.
    Unknown,
}

impl Sweep {
    /// Whether `address` lies past the start of a function whose symbol
    /// bounds it: a `bl` there from the instruction before goes on with that
    /// function's own code, as a linker writes a call to an undefined weak
    /// function, and calls nothing.
    fn inside_symbol(&self, address: u64) -> bool {
        self.symbols
            .range(..address)
            .next_back()
            .is_some_and(|(start, end)| address < *end && *start < address)
    }

    /// A call that a relocation will fix has no target yet.
    fn call(&mut self, pc: u64, size: u64, target: u64) {
        self.returns.push(pc + size);
        if !self.relocated.contains(&pc) {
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
            self.ends.push(pc + size);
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
        self.ends.push(pc + size);
    }

    /// The parts of Thumb code that hold data: from each address of it that
    /// a literal loads, without the Thumb bit a code address has, up to the
    /// next function that a vector table or a call from outside such data
    /// names. An address that a jump from outside reaches, or that a call
    /// from outside returns to, is code; a conditional branch tells less, as
    /// data often reads as one. Linkers place read-only data in the section
    /// of the code.
    fn data_regions(&self, base: u64, end: u64, code: &dyn Fn(u64) -> bool) -> Vec<(u64, u64)> {
        let mut labels: Vec<u64> = self
            .constants
            .iter()
            .copied()
            .filter(|value| value & 1 == 0 && (base..end).contains(value))
            .collect();
        labels.sort_unstable();
        labels.dedup();
        if labels.is_empty() {
            return Vec::new();
        }
        let mut regions: Vec<(u64, u64)> = Vec::new();
        loop {
            let inside = |at: u64| within(&regions, at);
            let named: BTreeSet<u64> = self
                .handlers
                .iter()
                .copied()
                .chain(
                    self.calls
                        .iter()
                        .filter(|(site, _)| code(*site) && !inside(*site))
                        .map(|(_, target)| *target),
                )
                .map(|start| start & !1)
                .collect();
            let reached: FxHashSet<u64> = self
                .jumps
                .iter()
                .filter(|(site, _)| code(*site) && !inside(*site))
                .map(|(_, target)| *target)
                .chain(
                    self.calls
                        .iter()
                        .filter(|(site, _)| code(*site) && !inside(*site))
                        .map(|(site, _)| site + 4),
                )
                .collect();
            let mut found: Vec<(u64, u64)> = Vec::new();
            for &label in &labels {
                if named.contains(&label) || reached.contains(&label) {
                    continue;
                }
                let until = named.range(label + 1..).next().copied().unwrap_or(end);
                match found.last_mut() {
                    Some(last) if last.1 >= label => last.1 = last.1.max(until),
                    _ => found.push((label, until)),
                }
            }
            if found == regions {
                return regions;
            }
            regions = found;
        }
    }

    /// The depth of the stack at `site` from the start of the function at
    /// `start`, as the instructions between move it. Code after a return or
    /// jump goes on at the depth of the branch before that reaches it, or
    /// else at the depth before the stack released for it.
    fn depth(
        &self,
        start: u64,
        site: u64,
        resumes: &[u64],
        sources: &FxHashMap<u64, Vec<u64>>,
    ) -> Option<i64> {
        let moves = &self.stack[self.stack.partition_point(|(pc, _)| *pc < start)..];
        let moves = &moves[..moves.partition_point(|(pc, _)| *pc < site)];
        let resumes = &resumes[resumes.partition_point(|at| *at <= start)..];
        let resumes = &resumes[..resumes.partition_point(|at| *at <= site)];
        // The depth from each address on, as moves and resumes change it.
        let mut depths = vec![(start, Some(0))];
        let (mut depth, mut framed) = (Some(0), Some(0));
        let mut resumes = resumes.iter().peekable();
        let resume = |depths: &mut Vec<(u64, Option<i64>)>, at: u64, framed: Option<i64>| {
            let reached = sources
                .get(&at)
                .into_iter()
                .flatten()
                .find(|source| (start..at).contains(*source));
            let depth = match reached {
                Some(source) => depths[depths.partition_point(|(from, _)| from <= source) - 1].1,
                None => framed,
            };
            depths.push((at, depth));
            depth
        };
        for &(pc, stack) in moves {
            while let Some(at) = resumes.next_if(|at| **at <= pc) {
                depth = resume(&mut depths, *at, framed);
            }
            match stack {
                Stack::By(amount) => {
                    depth = depth.map(|depth| depth + amount);
                    if amount > 0 {
                        framed = depth;
                    }
                }
                Stack::Restores => depth = None,
                Stack::Unknown => (depth, framed) = (None, None),
            }
            depths.push((pc + 1, depth));
        }
        for at in resumes {
            depth = resume(&mut depths, *at, framed);
        }
        depth
    }

    /// The targets of calls from code, the handlers of a vector table, and
    /// the first instruction of the section and after each end that is
    /// neither padding nor data. A call ends code that data follows. A
    /// conditional branch to such an instruction keeps it in the function
    /// before, and padding that a branch reaches is code.
    ///
    /// An instruction after an end that unconditional branches reach starts
    /// a function, as the target of tail calls, only when no other branch
    /// crosses it, as the branches of a loop whose test follows its body do,
    /// and each of those branches leaves the stack as its function found it
    /// or comes from another function whose stack is not known. A branch
    /// that keeps a frame enters code its function shares.
    fn starts(&mut self, base: u64, end: u64, unit: u64, thumb: bool) -> Vec<u64> {
        let bit = u64::from(thumb);
        self.stack.sort_unstable_by_key(|(pc, _)| *pc);
        let regions = if thumb {
            self.data_regions(base, end, &|site| !self.literals.contains(&(site & !3)))
        } else {
            Vec::new()
        };
        // A word a pc-relative load reads is data, whatever it decodes as.
        let data = &self.data;
        let mut found: BTreeSet<u64> = self
            .calls
            .iter()
            .filter(|(site, _)| {
                !data.contains(&(site & !3))
                    && !data.contains(&((site + 2) & !3))
                    && !within(&regions, *site)
            })
            .map(|(_, target)| *target)
            .chain(self.handlers.iter().copied())
            .collect();
        // A branch read from data is none. Its first halfword tells, as no
        // instruction runs from code into data.
        let code = |site: u64| !self.literals.contains(&(site & !3)) && !within(&regions, site);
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
        let skip = |mut next: u64| {
            while next < end
                && !branches.contains(&next)
                && !jumps.contains_key(&next)
                && (self.padding.contains(&next) || data.contains(&(next & !3)))
            {
                next += unit;
            }
            next
        };
        // No instruction runs into data, so a call that data follows does not return.
        let mut resumes: Vec<u64> = self
            .returns
            .iter()
            .filter(|next| {
                let mut next = **next;
                while next < end && self.padding.contains(&next) {
                    next += unit;
                }
                self.literals.contains(&(next & !3))
            })
            .chain(&self.ends)
            .copied()
            .filter(|next| code(next - unit))
            .collect();
        resumes.sort_unstable();
        // Code runs to an end, a table branch or a call that does not return,
        // and never into data.
        let mut stops: Vec<u64> = resumes.iter().chain(&self.tables).copied().collect();
        stops.sort_unstable();
        let stop = |start: u64| {
            stops
                .get(stops.partition_point(|at| *at <= start))
                .copied()
                .unwrap_or(end)
        };
        let runs_into_data = |start: u64| {
            let stop = stop(start);
            ((start + 3) & !3..stop.saturating_sub(3))
                .step_by(4)
                .any(|at| self.literals.contains(&at))
                || regions
                    .get(regions.partition_point(|(from, _)| *from < start))
                    .is_some_and(|(from, _)| *from < stop)
        };
        // Whether the code from `start` releases stack it did not reserve
        // before it ends, which no function does.
        let underflows = |start: u64, stop: u64| {
            let moves = &self.stack[self.stack.partition_point(|(pc, _)| *pc < start)..];
            let mut depth = 0;
            for &(_, stack) in moves.iter().take_while(|(pc, _)| *pc < stop) {
                let Stack::By(amount) = stack else {
                    return false;
                };
                depth += amount;
                if depth < 0 {
                    return true;
                }
            }
            false
        };
        // Code that underflows the stack is data, and so is the code after
        // an end in it, up to an instruction that other code reaches.
        let mut data_until: Option<u64> = None;
        let mut held = BTreeSet::new();
        for &next in std::iter::once(&base).chain(&resumes) {
            let after_data = data_until.is_some_and(|until| next <= until);
            let next = skip(next);
            if next >= end
                || branches.contains(&next)
                || within(&regions, next)
                || runs_into_data(next)
            {
                continue;
            }
            let called = found
                .range(next | bit..)
                .next()
                .map_or(end, |start| start & !1);
            if !jumps.contains_key(&next)
                && called != next
                && (after_data || underflows(next, stop(next).min(called)))
            {
                data_until = Some(stop(next).min(called));
                continue;
            }
            if jumps.contains_key(&next) {
                held.insert(next);
            } else {
                found.insert(next | bit);
            }
        }
        let mut edges: Vec<(u64, u64)> = self
            .branches
            .iter()
            .chain(&self.jumps)
            .copied()
            .filter(|(site, _)| code(*site))
            .collect();
        edges.sort_unstable();
        let mut sources: FxHashMap<u64, Vec<u64>> = FxHashMap::default();
        for &(site, target) in &edges {
            sources.entry(target).or_default().push(site);
        }
        // Assume each held instruction starts a function, and drop those
        // the others contradict until none does. The depth at a branch
        // counted from another held instruction may be wrong only because
        // that one starts no function, so such contradictions wait until
        // no other remains.
        loop {
            let settled: BTreeSet<u64> = found
                .iter()
                .map(|start| start & !1)
                .chain(held.iter().copied())
                .collect();
            // Whether `target` starts a function, or `None` when only depths
            // counted from other held instructions say it does not.
            let starts_function = |target: u64| {
                let before = settled.range(..target).next_back().copied().unwrap_or(base);
                let after = settled.range(target + 1..).next().copied().unwrap_or(end);
                let from = edges.partition_point(|(site, _)| *site < before);
                let crossed = edges[from..]
                    .iter()
                    .take_while(|(site, _)| *site < after)
                    .any(|&(site, to)| {
                        to != target && !settled.contains(&to) && (site < target) != (to < target)
                    });
                if crossed {
                    return Some(false);
                }
                let mut verdict = Some(true);
                for &site in &jumps[&target] {
                    let outside = match site.cmp(&target) {
                        Ordering::Less => settled.range(site + 1..target).next().is_some(),
                        Ordering::Equal => true,
                        Ordering::Greater => settled.range(target + 1..=site).next().is_some(),
                    };
                    let start = settled.range(..=site).next_back().copied();
                    let depth = start.and_then(|start| self.depth(start, site, &resumes, &sources));
                    if !depth.map_or(outside, |depth| depth == 0) {
                        if start.is_none_or(|start| start == target || !held.contains(&start)) {
                            return Some(false);
                        }
                        verdict = None;
                    }
                }
                verdict
            };
            let verdicts: Vec<(u64, Option<bool>)> = held
                .iter()
                .map(|&target| (target, starts_function(target)))
                .collect();
            let mut dropped: Vec<u64> = verdicts
                .iter()
                .filter(|(_, verdict)| *verdict == Some(false))
                .map(|(target, _)| *target)
                .collect();
            if dropped.is_empty() {
                dropped = verdicts
                    .iter()
                    .filter(|(_, verdict)| verdict.is_none())
                    .map(|(target, _)| *target)
                    .collect();
            }
            if dropped.is_empty() {
                break;
            }
            for target in dropped {
                held.remove(&target);
            }
        }
        found.extend(held.into_iter().map(|start| start | bit));
        found.into_iter().collect()
    }
}

fn within(regions: &[(u64, u64)], at: u64) -> bool {
    let index = regions.partition_point(|(start, _)| *start <= at);
    index > 0 && at < regions[index - 1].1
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
        if unconditional && let Some(stack) = arm_stack(word) {
            sweep.stack.push((pc, stack));
        }
        if word >> 25 == 0x7d {
            // `blx imm` switches to Thumb.
            sweep.call(pc, 4, target | u64::from(word >> 23 & 2) | 1);
        } else if word >> 28 != 0xf && word >> 24 & 0xf == 0xb {
            if target != pc + 4 || !sweep.inside_symbol(pc + 4) {
                sweep.call(pc, 4, target);
            }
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

/// The address that a load from `register` plus `offset` at `pc` reads, when
/// an `adr` just before put the address of data in that register.
fn through(address: Option<(u64, u16, u64)>, pc: u64, register: u16, offset: u64) -> Option<u64> {
    address
        .filter(|(at, written, _)| pc - at <= 8 && *written == register)
        .map(|(_, _, data)| data + offset)
}

/// The base register, offset and size of a Thumb `ldr.w`, `ldrd` or `vldr`
/// that adds an immediate to its base.
fn load(first: u16, second: u16) -> Option<(u16, u64, u64)> {
    let base = first & 0xf;
    if first & 0xfff0 == 0xf8d0 {
        Some((base, u64::from(second & 0xfff), 4))
    } else if first & 0xffd0 == 0xe9d0 {
        Some((base, u64::from(second & 0xff) * 4, 8))
    } else if first & 0xffb0 == 0xed90 && second & 0x0e00 == 0x0a00 {
        Some((base, u64::from(second & 0xff) * 4, 4 << (second >> 8 & 1)))
    } else {
        None
    }
}

/// How a 16-bit Thumb instruction moves the stack pointer.
fn thumb16_stack(first: u16) -> Option<Stack> {
    let registers = i64::from((first & 0x1ff).count_ones()) * 4;
    Some(match first {
        // `push` and `pop`
        _ if first & 0xfe00 == 0xb400 => Stack::By(registers),
        _ if first & 0xfe00 == 0xbc00 => Stack::By(-registers),
        // `sub sp, #imm` and `add sp, #imm`
        _ if first & 0xff80 == 0xb080 => Stack::By(i64::from(first & 0x7f) * 4),
        _ if first & 0xff80 == 0xb000 => Stack::By(-i64::from(first & 0x7f) * 4),
        // `mov sp, rM` and `add sp, rM`
        _ if first & 0xff87 == 0x4685 || first & 0xff87 == 0x4485 => Stack::Restores,
        _ => return None,
    })
}

/// How a 32-bit Thumb instruction moves the stack pointer.
fn thumb32_stack(first: u16, second: u16) -> Option<Stack> {
    let destination = second >> 8 & 0xf;
    let immediate = u32::from(first >> 10 & 1) << 11
        | u32::from(second >> 12 & 7) << 8
        | u32::from(second & 0xff);
    Some(match first {
        // `push.w` and `pop.w`
        0xe92d => Stack::By(i64::from((second & 0x5fff).count_ones()) * 4),
        0xe8bd => Stack::By(-i64::from((second & 0xdfff).count_ones()) * 4),
        // A single load or store, and `ldrd` or `strd`, that writes its
        // address back to sp, as `str rT, [sp, #-imm]!` does
        _ if first & 0xff8f == 0xf80d && second & 0x0900 == 0x0900 => {
            let offset = i64::from(second & 0xff);
            Stack::By(if second & 0x0200 != 0 {
                -offset
            } else {
                offset
            })
        }
        _ if first & 0xfe6f == 0xe86d => {
            let offset = i64::from(second & 0xff) * 4;
            Stack::By(if first & 0x0080 != 0 { -offset } else { offset })
        }
        // `vpush` and `vpop`
        _ if first & 0xffbf == 0xed2d && second & 0x0e00 == 0x0a00 => {
            Stack::By(i64::from(second & 0xff) * 4)
        }
        _ if first & 0xffbf == 0xecbd && second & 0x0e00 == 0x0a00 => {
            Stack::By(-i64::from(second & 0xff) * 4)
        }
        // `sub.w`, `add.w`, `subw` and `addw` of an immediate to sp
        _ if first & 0xfbef == 0xf1ad && destination == 13 && second & 0x8000 == 0 => {
            Stack::By(i64::from(thumb_expand(immediate)))
        }
        _ if first & 0xfbef == 0xf10d && destination == 13 && second & 0x8000 == 0 => {
            Stack::By(-i64::from(thumb_expand(immediate)))
        }
        _ if first & 0xfbff == 0xf2ad && destination == 13 && second & 0x8000 == 0 => {
            Stack::By(i64::from(immediate))
        }
        _ if first & 0xfbff == 0xf20d && destination == 13 && second & 0x8000 == 0 => {
            Stack::By(-i64::from(immediate))
        }
        // Any other data processing that writes sp
        _ if (first & 0xf800 == 0xf000 && second & 0x8000 == 0 || first & 0xfe00 == 0xea00)
            && destination == 13 =>
        {
            Stack::Unknown
        }
        _ => return None,
    })
}

/// The constant a Thumb modified immediate `i:imm3:imm8` encodes.
fn thumb_expand(immediate: u32) -> u32 {
    let byte = immediate & 0xff;
    if immediate >> 10 == 0 {
        match immediate >> 8 & 3 {
            0 => byte,
            1 => byte << 16 | byte,
            2 => byte << 24 | byte << 8,
            _ => byte * 0x0101_0101,
        }
    } else {
        (0x80 | byte & 0x7f).rotate_right(immediate >> 7)
    }
}

/// How an ARM instruction that always runs moves the stack pointer.
fn arm_stack(word: u32) -> Option<Stack> {
    let registers = i64::from((word & 0xffff).count_ones()) * 4;
    let immediate = i64::from((word & 0xff).rotate_right((word >> 8 & 0xf) * 2));
    Some(match word & 0x0fff_f000 {
        // `push` and `pop` of several registers or of one
        _ if word & 0x0fff_0000 == 0x092d_0000 => Stack::By(registers),
        _ if word & 0x0fff_0000 == 0x08bd_0000 => Stack::By(-registers),
        _ if word & 0x0fff_0000 == 0x052d_0000 => Stack::By(i64::from(word & 0xfff)),
        _ if word & 0x0fff_0000 == 0x049d_0000 => Stack::By(-i64::from(word & 0xfff)),
        // `ldrd` and `strd` that write their address back to sp
        _ if word & 0x0e5f_00d0 == 0x004d_00d0
            && (word & 0x0100_0000 == 0 || word & 0x0020_0000 != 0) =>
        {
            let offset = i64::from(word >> 4 & 0xf0 | word & 0xf);
            Stack::By(if word & 0x0080_0000 != 0 {
                -offset
            } else {
                offset
            })
        }
        // `vpush` and `vpop`
        _ if word & 0x0fbf_0e00 == 0x0d2d_0a00 => Stack::By(i64::from(word & 0xff) * 4),
        _ if word & 0x0fbf_0e00 == 0x0cbd_0a00 => Stack::By(-i64::from(word & 0xff) * 4),
        0x024d_d000 => Stack::By(immediate),
        0x028d_d000 => Stack::By(-immediate),
        // `mov sp, rM` and any other data processing that writes sp
        0x01a0_d000 if word & 0xff0 == 0 => Stack::Restores,
        _ if word & 0x0c00_0000 == 0
            && word >> 12 & 0xf == 13
            && word & 0x0190_0000 != 0x0110_0000 =>
        {
            Stack::Unknown
        }
        _ => return None,
    })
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
        // Data that a load before it read, where code ends, is no code. A
        // call that it follows does not return.
        if sweep.ends.last() == Some(&pc) || sweep.returns.last() == Some(&pc) {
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
            if !inside && let Some(stack) = thumb16_stack(first) {
                sweep.stack.push((pc, stack));
            }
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
                let at = aligned + u64::from(first & 0xff) * 4;
                sweep.literal(at, 4);
                sweep.constants.extend(data(at, 4));
            } else if first >> 11 == 0b01101
                && let Some(at) = through(
                    address,
                    pc,
                    first >> 3 & 7,
                    u64::from(first >> 6 & 0x1f) * 4,
                )
            {
                sweep.literal(at, 4);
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
        if !inside && let Some(stack) = thumb32_stack(first, second) {
            sweep.stack.push((pc, stack));
        }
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
                (true, true) if target != pc + 4 || !sweep.inside_symbol(pc + 4) => {
                    sweep.call(pc, 4, target | 1);
                }
                (true, true) => {}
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
            sweep.tables.push(pc + 4);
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
                sweep.tables.push(pc + 4);
            }
        } else if first & 0xfe1f == 0xf81f {
            let at = literal(u32::from(second & 0xfff));
            sweep.literal(at, 4);
            if first & 0xff7f == 0xf85f {
                sweep.constants.extend(data(at, 4));
            }
        } else if first & 0xff7f == 0xe95f {
            sweep.literal(literal(u32::from(second & 0xff) * 4), 8);
        } else if first & 0xff3f == 0xed1f && second & 0x0e00 == 0x0a00 {
            sweep.literal(
                literal(u32::from(second & 0xff) * 4),
                4 << (second >> 8 & 1),
            );
        } else if let Some((at, size)) = load(first, second)
            .and_then(|(base, offset, size)| Some((through(address, pc, base, offset)?, size)))
        {
            sweep.literal(at, size);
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
    fn a_thumb_sweep_starts_functions_past_their_ends_and_not_in_their_data() {
        let byte_table = [
            0x2803, 0xd806, 0xe8df, 0xf000, 0x0402, 0x0502, 0x2001, 0x4770, 0x2002, 0x4770,
        ];
        let mut unbounded = byte_table;
        unbounded[0] = 0x2903;
        let rows: &[(&str, &[u16], &[u64])] = &[
            (
                // ldr r0, [pc, #0]; bx lr; then the loaded word, which reads as bl.
                "a literal that decodes as a call",
                &[0x4800, 0x4770, 0xf000, 0xfffe],
                &[0x1001],
            ),
            (
                // movs; b.n 0x100c | lsrs; bx lr | movs; b.n 0x1004 | bx lr: the
                // second function follows a branch, and only the third reaches it.
                "a function that only later functions branch to",
                &[0x2001, 0xe003, 0x0943, 0x4770, 0x2002, 0xe7fb, 0x4770],
                &[0x1001, 0x1005, 0x1009, 0x100d],
            ),
            (
                // b.n test; body: adds; b.n out; test: cmp; bne body; out: bx lr
                "a loop test after a branch",
                &[0xe001, 0x3001, 0xe001, 0x2900, 0xd1fb, 0x4770],
                &[0x1001],
            ),
            (
                // cmp r0, #3; bhi 0x1012; tbb [pc, r0]; the offsets 2, 4, 2, 5;
                // then movs; bx lr; movs; bx lr.
                "the cases of a byte table branch",
                &byte_table,
                &[0x1001],
            ),
            (
                // The same without the bound: the table ends where its first
                // case begins.
                "the cases of an unbounded byte table branch",
                &unbounded,
                &[0x1001],
            ),
            (
                // cmp r3, #1; bhi 0x1018; adr r2, 0x100c; ldr.w pc, [r2, r3, lsl #2];
                // nop; the cases 0x1015 and 0x1019; then movs; bx lr; movs; bx lr.
                "the cases of an address table branch",
                &[
                    0x2b01, 0xd809, 0xa201, 0xf852, 0xf023, 0xbf00, 0x1015, 0, 0x1019, 0, 0x2001,
                    0x4770, 0x2002, 0x4770,
                ],
                &[0x1001],
            ),
            (
                // movs; bx lr; nop.w; movs; bx lr
                "a wide nop after a return is padding",
                &[0x2001, 0x4770, 0xf3af, 0x8000, 0x2002, 0x4770],
                &[0x1001, 0x1009],
            ),
            (
                // str lr, [sp, #-8]!; movs; ldr pc, [sp], #8 | movs; bx lr
                "a post-indexed load of the pc from the stack returns",
                &[0xf84d, 0xed08, 0x2001, 0xf85d, 0xfb08, 0x2002, 0x4770],
                &[0x1001, 0x100b],
            ),
            (
                // ldr r0, [pc, #0]; bx lr; the loaded word, which reads as beq
                // 0x1008; then movs; bx lr.
                "data after a return is not read as a branch",
                &[0x4800, 0x4770, 0xd000, 0, 0x2001, 0x4770],
                &[0x1001, 0x1009],
            ),
            (
                // push {r4, lr}; cbz r0, 0x1008; movs; pop {r4, pc}; pop.w {r4, lr};
                // b.w 0x1012; nop | movs; bx lr
                "a tail call after an early return leaves the stack balanced",
                &[
                    0xb510, 0xb108, 0x2001, 0xbd10, 0xe8bd, 0x4010, 0xf000, 0xb801, 0xbf00, 0x2002,
                    0x4770,
                ],
                &[0x1001, 0x1013],
            ),
            (
                // cbz r0, 0x1008; push {r4, lr}; movs; pop {r4, pc}; b.w 0x100c |
                // movs; bx lr: the code after the return goes on at the depth
                // of the branch before the frame
                "a tail call that a branch from before the frame reaches",
                &[
                    0xb110, 0xb510, 0x2001, 0xbd10, 0xf000, 0xb800, 0x2002, 0x4770,
                ],
                &[0x1001, 0x100d],
            ),
            (
                // push {r4, lr}; cbz r0, 0x1008; b.n 0x1006; movs; movs;
                // pop.w {r4, lr}; b.w 0x1012 | movs; bx lr: the cbz keeps 0x1006
                // in the function, so the depth from there says nothing
                "a tail call after a label that starts no function",
                &[
                    0xb510, 0xb108, 0xe7ff, 0x2001, 0x2002, 0xe8bd, 0x4010, 0xf000, 0xb800, 0x2003,
                    0x4770,
                ],
                &[0x1001, 0x1013],
            ),
            (
                // push {r4, lr}; ldr r0, [pc, #4]; b.n 0x100c; nop; the loaded word;
                // movs; pop {r4, pc}
                "a jump over a literal pool inside a frame",
                &[
                    0xb510, 0x4801, 0xe002, 0xbf00, 0x5678, 0x1234, 0x2001, 0xbd10,
                ],
                &[0x1001],
            ),
            (
                // ldr r0, [pc, #4]; bl 0x1000; nop; the loaded word | movs; bx lr
                "a call that data follows does not return",
                &[
                    0x4801, 0xf7ff, 0xfffd, 0xbf00, 0x5678, 0x1234, 0x2002, 0x4770,
                ],
                &[0x1001, 0x100d],
            ),
            (
                // adr r1, 0x1008; ldrd r0, r1, [r1]; bx lr; a double whose words
                // read as bx lr, and movs; bx lr | movs; bx lr
                "the words an adr and a load through it read are data",
                &[
                    0xa101, 0xe9d1, 0x0100, 0x4770, 0x4770, 0x4770, 0x2001, 0x4770, 0x2002, 0x4770,
                ],
                &[0x1001, 0x1011],
            ),
            (
                // ldr r0, [pc, #0]; bx lr; the address 0x1008; a table that reads
                // as bx lr, bx lr, pop {r4, pc}, movs | movs; bx lr | bl 0x1010; bx lr
                "data that a literal points to",
                &[
                    0x4800, 0x4770, 0x1008, 0x0000, 0x4770, 0x4770, 0xbd10, 0x2001, 0x2001, 0x4770,
                    0xf7ff, 0xfffc, 0x4770,
                ],
                &[0x1001, 0x1011, 0x1015],
            ),
            (
                // ldr r0, [pc, #4]; bx lr; movs; adds; the loaded word
                "code runs into no data",
                &[0x4801, 0x4770, 0x2101, 0x3101, 0x5678, 0x1234],
                &[0x1001],
            ),
        ];
        for (name, halfwords, expected) in rows {
            let end = 0x1000 + halfwords.len() as u64 * 2;
            assert_eq!(
                thumb(halfwords).starts(0x1000, end, 2, true),
                *expected,
                "{name}"
            );
        }
    }

    #[test]
    fn an_arm_post_indexed_load_of_the_pc_from_the_stack_returns() {
        // push {r4, lr}; ldr pc, [sp], #8 | mov r0, #2; bx lr
        let mut sweep = arm(&[0xe92d_4010, 0xe49d_f008, 0xe3a0_0002, 0xe12f_ff1e]);
        assert_eq!(sweep.starts(0x1000, 0x1010, 4, false), [0x1000, 0x1008]);
    }

    #[test]
    fn instructions_move_the_stack_by_their_encoded_amounts() {
        assert_eq!(thumb16_stack(0xb510), Some(Stack::By(8)));
        assert_eq!(thumb16_stack(0xbd10), Some(Stack::By(-8)));
        assert_eq!(thumb16_stack(0xb083), Some(Stack::By(12)));
        assert_eq!(thumb16_stack(0x46bd), Some(Stack::Restores));
        assert_eq!(thumb32_stack(0xe92d, 0x4ff0), Some(Stack::By(36)));
        assert_eq!(thumb32_stack(0xe8bd, 0x8ff0), Some(Stack::By(-36)));
        assert_eq!(thumb32_stack(0xf84d, 0xed08), Some(Stack::By(8)));
        assert_eq!(thumb32_stack(0xf85d, 0x4b04), Some(Stack::By(-4)));
        // strb.w r3, [sp, #-1]!, ldrh.w r3, [sp], #2, and ldr.w r3, [sp, #4]
        // without writeback
        assert_eq!(thumb32_stack(0xf80d, 0x3d01), Some(Stack::By(1)));
        assert_eq!(thumb32_stack(0xf83d, 0x3b02), Some(Stack::By(-2)));
        assert_eq!(thumb32_stack(0xf85d, 0x3c04), None);
        // strd r4, r5, [sp, #-16]!, ldrd r4, r5, [sp], #16, and ldrd r4,
        // r5, [sp, #8] without writeback
        assert_eq!(thumb32_stack(0xe96d, 0x4504), Some(Stack::By(16)));
        assert_eq!(thumb32_stack(0xe8fd, 0x4504), Some(Stack::By(-16)));
        assert_eq!(thumb32_stack(0xe9dd, 0x4502), None);
        assert_eq!(thumb32_stack(0xed2d, 0x8b04), Some(Stack::By(16)));
        // sub.w sp, sp, #512 and subw sp, sp, #0x404
        assert_eq!(thumb32_stack(0xf5ad, 0x7d00), Some(Stack::By(512)));
        assert_eq!(thumb32_stack(0xf2ad, 0x4d04), Some(Stack::By(0x404)));
        assert_eq!(thumb32_stack(0xebad, 0x0d03), Some(Stack::Unknown));
        assert_eq!(thumb_expand(0x1ff), 0x00ff_00ff);
        assert_eq!(thumb_expand(0x2ff), 0xff00_ff00);
        assert_eq!(arm_stack(0xe92d_4010), Some(Stack::By(8)));
        assert_eq!(arm_stack(0xe8bd_8010), Some(Stack::By(-8)));
        assert_eq!(arm_stack(0xe24d_d008), Some(Stack::By(8)));
        assert_eq!(arm_stack(0xe28d_dc01), Some(Stack::By(-256)));
        assert_eq!(arm_stack(0xe1a0_d00b), Some(Stack::Restores));
        // strd r4, r5, [sp, #-8]!, ldrd r4, r5, [sp], #8, and ldrd r4, r5,
        // [sp, #8] without writeback
        assert_eq!(arm_stack(0xe16d_40f8), Some(Stack::By(8)));
        assert_eq!(arm_stack(0xe0cd_40d8), Some(Stack::By(-8)));
        assert_eq!(arm_stack(0xe1cd_40d8), None);
        assert_eq!(arm_stack(0xe35d_0000), None);
    }

    #[test]
    fn direct_transfers_leave_out_data() {
        // ldr r0, [pc, #4]; bl 0x1000; bx lr; the loaded word, which reads as bl.
        let code: Vec<u8> = [0x4801u16, 0xf7ff, 0xfffd, 0x4770, 0xf000, 0xf800]
            .iter()
            .flat_map(|half| half.to_le_bytes())
            .collect();
        let image = Image::from_code(vlk_base::target::Isa::Arm32, 0x1000, code.clone());
        assert_eq!(direct_transfers(&image, &code, 0x1000), [(0x1002, 0x1000)]);
    }

    #[test]
    fn a_link_to_the_next_instruction_calls_only_where_a_function_may_start() {
        // bl to the next instruction, bl 0x1000, bx lr; in ARM, then Thumb.
        let arm: Vec<u8> = [0xebff_ffffu32, 0xebff_fffd, 0xe12f_ff1e]
            .iter()
            .flat_map(|word| word.to_le_bytes())
            .collect();
        let thumb: Vec<u8> = [0xf000u16, 0xf800, 0xf7ff, 0xfffc, 0x4770]
            .iter()
            .flat_map(|half| half.to_le_bytes())
            .collect();
        for code in [arm, thumb] {
            let mut image = Image::from_code(vlk_base::target::Isa::Arm32, 0x1000, code.clone());
            // Without a symbol the next instruction may start the function
            // called; inside one it goes on with the caller's code.
            assert_eq!(
                direct_transfers(&image, &code, 0x1000),
                [(0x1000, 0x1004), (0x1004, 0x1000)]
            );
            vlk_loader::loader::upsert(
                &mut image.functions,
                0x1000,
                Some("caller".to_owned()),
                Some(code.len() as u64),
                NameSource::Symtab,
            );
            assert_eq!(direct_transfers(&image, &code, 0x1000), [(0x1004, 0x1000)]);
        }
    }
}
