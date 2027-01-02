use std::borrow::Cow;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::Cond;
use vlk_loader::loader::discover::{arm_instructions, mostly_arm};
use vlk_loader::loader::{ArmMode, Image, NameSource};

use crate::lift::arm32::{
    self, Alu, Amount, Instruction, InstructionKind as Op, Offset, Operand, Shift,
};

const SP: u8 = 13;
const LR: u8 = 14;
const PC: u8 = 15;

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

/// Where the data begins that Thumb code loads the addresses of and that ends the section.
pub(super) fn trailing_data(image: &Image, bytes: &[u8], base: u64) -> Option<u64> {
    let (sweep, thumb) = sweep(image, bytes, base);
    let end = base + bytes.len() as u64;
    let code = |site: u64| !sweep.literals.contains(&(site & !3));
    let regions = (thumb).then(|| sweep.data_regions(base, end, &code))?;
    regions
        .last()
        .filter(|(_, stop)| *stop == end)
        .map(|(start, _)| *start)
}

/// The sites and targets of the direct calls and branches in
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
        .chain(&sweep.branches)
        .filter(|(site, _)| !literal(*site) && !within(&regions, *site))
        .map(|(site, target)| (*site, target & !1))
        .collect()
}

fn executable(image: &Image, target: u64) -> bool {
    image.is_code(target & !1)
}

/// Sweeps a section in the mode its words suggest, and says whether it read
/// Thumb code.
fn sweep(image: &Image, bytes: &[u8], base: u64) -> (Sweep, bool) {
    let words = bytes.len() / 4;
    let (always, big) = arm_instructions(image, bytes);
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
    if !image.thumb_only && mostly_arm(always, words) {
        sweep_code(&mut sweep, image, bytes, base, ArmMode::Arm, big, &[]);
        return (sweep, false);
    }
    let end = base + bytes.len() as u64;
    let mut data = Vec::new();
    if let Some((table, size, handlers)) = vector_table(image, &|at| executable(image, at)) {
        if (base..end).contains(&table) {
            sweep.literal(table, size);
            data.push((table, table + size));
            sweep.vectors = table..table + size;
        }
        sweep.handlers = handlers
            .into_iter()
            .filter(|handler| (base..end).contains(handler))
            .collect();
    }
    let untouched = sweep.clone();
    sweep_code(&mut sweep, image, bytes, base, ArmMode::Thumb, big, &data);
    // Data swept as code names more data, where functions may lie.
    let regions = sweep.data_regions(base, end, &|site| !sweep.literals.contains(&(site & !3)));
    if !regions.is_empty() {
        data.extend(regions);
        data.sort_unstable();
        sweep = untouched;
        sweep_code(&mut sweep, image, bytes, base, ArmMode::Thumb, big, &data);
    }
    (sweep, true)
}

/// The functions that the processor itself enters, on a reset, an exception or an interrupt: the
/// handlers of an M-profile vector table.
pub(crate) fn handlers(image: &Image) -> FxHashSet<u64> {
    let table = vector_table(image, &|at| executable(image, at));
    let handlers = table.into_iter().flat_map(|(_, _, handlers)| handlers);
    handlers.map(|handler| handler & !1).collect()
}

/// The vector table of an M-profile image, which opens its lowest section, or fills one of its
/// own where the program keeps it elsewhere. Returns where the table is, its size, and the
/// handlers it gives, each with its Thumb bit.
fn vector_table(image: &Image, code: &dyn Fn(u64) -> bool) -> Option<(u64, u64, Vec<u64>)> {
    // The processor takes the address of a table that is aligned to this at least.
    const ALIGNMENT: u64 = 128;
    let mut sections: Vec<_> = image
        .sections
        .iter()
        .filter(|section| section.loaded && section.file_size > 0)
        .map(|section| (section.vaddr, section.size))
        .collect();
    sections.sort_unstable();
    let (lowest, others) = sections.split_first()?;
    vectors_at(image, lowest.0, code).or_else(|| {
        others.iter().find_map(|&(start, size)| {
            vectors_at(image, start, code)
                .filter(|(_, filled, _)| start % ALIGNMENT == 0 && *filled == size)
        })
    })
}

/// The vector table at `start`: the initial stack pointer, then the reset handler and the other
/// handlers of the 15 system exceptions and the interrupts, each the Thumb address of code or
/// zero where none is used.
fn vectors_at(
    image: &Image,
    start: u64,
    code: &dyn Fn(u64) -> bool,
) -> Option<(u64, u64, Vec<u64>)> {
    const SYSTEM: usize = 15;
    const MOST: usize = SYSTEM + 496;
    let bytes = image.bytes_from(start, 4 * (MOST as u64 + 1))?;
    let mut words = bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|word| image.value(word));
    // The processor clears the two lowest bits.
    let stack = words.next()? & !3;
    if stack == 0 || code(stack) {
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
    Some((start, size, handlers))
}

/// What a sweep over the instructions of a section learns.
#[derive(Clone, Default)]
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
    /// The parts of the padding that are instructions without effect.
    hints: FxHashSet<u64>,
    relocated: FxHashSet<u64>,
    /// Each instruction that moves the stack pointer, and how.
    stack: Vec<(u64, Stack)>,
    /// Where no instruction can be decoded.
    undecoded: Vec<u64>,
    /// The words that single loads relative to the pc read.
    constants: Vec<u64>,
    /// The handlers a vector table names, each with its Thumb bit.
    handlers: Vec<u64>,
    /// Where that table is.
    vectors: std::ops::Range<u64>,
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
        let labels: BTreeSet<u64> = self
            .constants
            .iter()
            .copied()
            .filter(|value| value & 1 == 0 && (base..end).contains(value))
            .filter(|value| !self.vectors.contains(value))
            .collect();
        if labels.is_empty() {
            return Vec::new();
        }
        // The sites outside the data found so far, with the function a call names and
        // the address each reaches.
        let calls = self
            .calls
            .iter()
            .map(|(site, target)| (*site, Some(target & !1), site + 4));
        let jumps = self
            .jumps
            .iter()
            .map(|(site, target)| (*site, None, *target));
        let mut outside: BTreeSet<(u64, Option<u64>, u64)> = calls
            .chain(jumps)
            .filter(|(site, ..)| code(*site))
            .collect();
        // How many of them name a function, and reach an address.
        let mut named: BTreeMap<u64, usize> = BTreeMap::new();
        let mut reached: BTreeMap<u64, usize> = BTreeMap::new();
        for start in &self.handlers {
            *named.entry(start & !1).or_default() += 1;
        }
        for (_, function, address) in &outside {
            if let Some(function) = function {
                *named.entry(*function).or_default() += 1;
            }
            *reached.entry(*address).or_default() += 1;
        }
        // Whether the one of `counts` at `address` was the last.
        let last = |counts: &mut BTreeMap<u64, usize>, address: u64| {
            let count = counts.get_mut(&address).expect("a site counted");
            *count -= 1;
            *count == 0 && counts.remove(&address).is_some()
        };
        let mut regions: BTreeMap<u64, u64> = BTreeMap::new();
        let mut open: Vec<u64> = labels
            .iter()
            .copied()
            .filter(|label| !named.contains_key(label) && !reached.contains_key(label))
            .collect();
        while let Some(from) = open.pop() {
            let until = named.range(from + 1..end).next().map_or(end, |(at, _)| *at);
            let (mut first, mut past) = (from, until);
            while let Some((&start, &stop)) = regions.range(..=past).next_back()
                && stop >= first
            {
                regions.remove(&start);
                (first, past) = (first.min(start), past.max(stop));
            }
            regions.insert(first, past);
            while let Some(&site) = outside.range((from, None, 0)..(until, None, 0)).next() {
                outside.remove(&site);
                let (_, function, address) = site;
                if let Some(function) = function
                    && last(&mut named, function)
                    && function < end
                {
                    let before = regions.range(..function).next_back();
                    if before.is_some_and(|(_, stop)| *stop == function)
                        || labels.contains(&function) && !reached.contains_key(&function)
                    {
                        open.push(function);
                    }
                }
                if last(&mut reached, address)
                    && labels.contains(&address)
                    && !named.contains_key(&address)
                {
                    open.push(address);
                }
            }
        }
        regions.into_iter().collect()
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
        let decodes = |start: u64, stop: u64| {
            let first = self.undecoded.partition_point(|at| *at < start);
            self.undecoded.get(first).is_none_or(|at| *at >= stop)
        };
        // Code that underflows the stack or holds what is no instruction is data, and
        // so is the code after an end in it, up to an instruction that other code reaches.
        let mut data_until: Option<u64> = None;
        let mut held = BTreeSet::new();
        for &first in std::iter::once(&base).chain(&resumes) {
            let after_data = data_until.is_some_and(|until| first <= until);
            let mut next = skip(first);
            // Padding ends at a multiple of four, so a nop before code elsewhere is the
            // first instruction of a function, unless something reaches the one after it.
            if next & 3 != 0
                && next > first
                && self.hints.contains(&(next - unit))
                && !jumps.contains_key(&next)
                && !found.contains(&(next | bit))
            {
                next -= unit;
            }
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
            let until = stop(next).min(called);
            if !jumps.contains_key(&next)
                && called != next
                && (after_data || underflows(next, until) || !decodes(next, until))
            {
                data_until = Some(until);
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

/// How an instruction that always runs moves the stack pointer.
fn stack_move(instruction: &Instruction) -> Option<Stack> {
    if let Some(added) = instruction.adds_to(SP) {
        return Some(Stack::By(-added));
    }
    match instruction.op {
        Op::Move {
            inverted: false,
            d: SP,
            operand:
                Operand::Register {
                    shift: Shift::Left,
                    amount: Amount::Constant(0),
                    ..
                },
            ..
        }
        | Op::Alu {
            op: Alu::Add,
            d: Some(SP),
            ..
        }
        | Op::Alu {
            op: Alu::Subtract,
            d: Some(SP),
            operand: Operand::Immediate { .. },
            ..
        } => Some(Stack::Restores),
        _ => (instruction.written() >> SP & 1 != 0).then_some(Stack::Unknown),
    }
}

/// Whether the instruction stores the link register for a frame, which a function that
/// has called another did before.
fn opens(instruction: &Instruction) -> bool {
    matches!(instruction.op, Op::TransferMultiple { load: false, n: SP, list, writeback: true, .. }
        if list >> LR & 1 != 0)
}

/// Whether the instruction returns, jumps to a register or traps.
fn leaves(instruction: &Instruction) -> bool {
    matches!(instruction.op, Op::BranchRegister { .. } | Op::Undefined(_)) || instruction.returns()
}

fn pads(instruction: &Instruction) -> bool {
    match instruction.op {
        Op::Hint(0) => true,
        Op::Move {
            inverted: false,
            d,
            operand:
                Operand::Register {
                    register,
                    shift: Shift::Left,
                    amount: Amount::Constant(0),
                },
            flags: false,
        } => d == register && instruction.condition.is_none(),
        _ => false,
    }
}

/// What the registers hold as far as the code before tells.
#[derive(Default)]
struct Known {
    /// The address an `adr` gave one.
    address: Option<(u8, u64)>,
    /// The constant that the flags compare one with.
    compared: Option<(u8, u32)>,
    /// How many values a branch lets one have, from zero.
    count: Option<(u8, u64)>,
}

impl Known {
    fn follow(&mut self, instruction: &Instruction, pc: u64, always: bool) {
        let written = instruction.written();
        let kept = |register: u8| written >> register & 1 == 0;
        self.address = self.address.filter(|(register, _)| kept(*register));
        self.compared = self
            .compared
            .filter(|(register, _)| kept(*register) && !instruction.changes_flags());
        self.count = self.count.filter(|(register, _)| kept(*register));
        match instruction.op {
            Op::ProgramAddress { d, .. } => {
                self.address = instruction.relative_address(pc).map(|to| (d, to));
            }
            Op::Alu {
                op: Alu::Subtract,
                d: None,
                n,
                operand: Operand::Immediate { value, .. },
                ..
            } if always => self.compared = Some((n, value)),
            Op::Branch { .. } => {
                let stays = instruction.condition.map(Cond::invert);
                self.count = self.bound(stays).or(self.count);
            }
            _ => {}
        }
    }

    fn address(&self, register: u8) -> Option<u64> {
        let (held, address) = self.address?;
        (held == register).then_some(address)
    }

    /// How many values the register compared has where the condition holds.
    fn bound(&self, condition: Option<Cond>) -> Option<(u8, u64)> {
        let (register, value) = self.compared?;
        match condition? {
            Cond::Ls => Some((register, u64::from(value) + 1)),
            Cond::Cc => Some((register, u64::from(value))),
            _ => None,
        }
    }

    /// How many entries a table has that the instruction indexes by the register.
    fn entries(&self, instruction: &Instruction, register: u8) -> Option<u64> {
        self.bound(instruction.condition)
            .or(self.count)
            .filter(|(bounded, _)| *bounded == register)
            .map(|(_, count)| count)
    }
}

/// Sweeps code of one mode whose instructions are big-endian as `big` says,
/// and whose data is in the image's order, past `known_data`.
fn sweep_code(
    sweep: &mut Sweep,
    image: &Image,
    bytes: &[u8],
    base: u64,
    mode: ArmMode,
    big: bool,
    known_data: &[(u64, u64)],
) {
    let thumb = mode == ArmMode::Thumb;
    let unit: usize = if thumb { 2 } else { 4 };
    let code: Cow<'_, [u8]> = if big {
        bytes
            .chunks_exact(unit)
            .flat_map(|unit| unit.iter().rev())
            .copied()
            .collect::<Vec<u8>>()
            .into()
    } else {
        bytes.into()
    };
    let data = |at: u64, size: usize| {
        let offset = usize::try_from(at.checked_sub(base)?).ok()?;
        Some(image.value(bytes.get(offset..offset + size)?))
    };
    let mut offset = 0;
    // The instructions an `it` makes conditional, which end nothing.
    let mut conditional = 0u32;
    let mut known = Known::default();
    // Where code may resume after an end and the padding and data after it.
    let mut resume = u64::MAX;
    // Where the code after a call goes on, and past the padding there.
    let mut called: Option<(u64, u64)> = None;
    while offset + unit <= code.len() {
        let pc = base + offset as u64;
        let before = known_data.partition_point(|(start, _)| *start <= pc);
        if let Some((_, end)) = known_data[..before].last()
            && pc < *end
        {
            known = Known::default();
            conditional = 0;
            offset = ((end - base) as usize).next_multiple_of(unit);
            continue;
        }
        // Data that a load before it read, where code ends, is no code. A
        // call that it follows does not return.
        if sweep.ends.last() == Some(&pc) || sweep.returns.last() == Some(&pc) {
            resume = pc;
            known = Known::default();
        }
        if resume == pc && sweep.literals.contains(&(pc & !3)) {
            resume += unit as u64;
            offset += unit;
            continue;
        }
        let rest = &code[offset..];
        let inside = conditional > 0;
        conditional = conditional.saturating_sub(1);
        // A function begins with an instruction that always runs.
        if !thumb && !matches!(rest[3], 0xe0..=0xef | 0xf2..=0xf5 | 0xfa | 0xfb) {
            sweep.data.insert(pc);
        }
        let Some(instruction) = arm32::instruction(rest, mode, inside) else {
            known = Known::default();
            sweep.undecoded.push(pc);
            offset += arm32::length(rest, mode);
            continue;
        };
        let size = u64::from(instruction.size);
        offset += usize::from(instruction.size);
        let always = !inside && instruction.condition.is_none();
        if always && let Some(stack) = stack_move(&instruction) {
            sweep.stack.push((pc, stack));
        }
        if rest[..unit].iter().all(|byte| *byte == 0) || pads(&instruction) {
            let padding = (pc..pc + size).step_by(unit);
            if pads(&instruction) {
                sweep.hints.extend(padding.clone());
            }
            sweep.padding.extend(padding);
            if resume == pc {
                resume += size;
            }
        }
        let after = called.take_if(|(_, next)| *next == pc);
        if let Some((end, _)) = after {
            if always && opens(&instruction) {
                sweep.ends.push(end);
            } else if sweep.padding.contains(&pc) {
                called = Some((end, pc + size));
            }
        }
        if matches!(instruction.op, Op::Call { .. } | Op::CallRegister { .. }) && always {
            called = Some((pc + size, pc + size));
        }
        if let Some((from, distance, size)) = instruction.loads() {
            let from = if from == PC {
                let word = instruction.literal_word(pc);
                sweep
                    .constants
                    .extend(word.and_then(|address| data(address, 4)));
                instruction.relative_address(pc)
            } else {
                known
                    .address(from)
                    .map(|address| address.wrapping_add_signed(distance))
            };
            if let Some(from) = from {
                sweep.literal(from, size);
            }
        }
        match instruction.op {
            Op::IfThen { mask, .. } => conditional = 4 - mask.trailing_zeros(),
            Op::Branch { .. } | Op::BranchZero { .. } => {
                let zero = matches!(instruction.op, Op::BranchZero { .. });
                if let Some(target) = instruction.target(pc) {
                    sweep.branch(pc, size, target, zero || !always);
                }
            }
            Op::Call { exchange, .. } => {
                if let Some(target) = instruction.target(pc)
                    && (exchange || target != pc + size || !sweep.inside_symbol(target))
                {
                    sweep.call(pc, size, target | u64::from(thumb != exchange));
                }
            }
            Op::BranchTable {
                n: PC,
                m,
                halfwords,
            } => {
                let table = pc + size;
                let width = if halfwords { 2 } else { 1 };
                let end = sweep.table(pc, table, width, known.entries(&instruction, m), |at| {
                    data(at, width as usize).map(|entry| table + entry * 2)
                });
                sweep.tables.push(table);
                offset = ((end - base) as usize).next_multiple_of(unit);
            }
            // A table of addresses that an `adr` put in the base.
            Op::Transfer {
                load: true,
                t: PC,
                address,
                ..
            } if let Offset::Register {
                register,
                shift: Shift::Left,
                amount: 2,
            } = address.offset
                && let Some(table) = known.address(address.base) =>
            {
                sweep.table(pc, table, 4, known.entries(&instruction, register), |at| {
                    data(at, 4)
                        .filter(|target| !thumb || target & 1 != 0)
                        .map(|target| target & !1)
                });
                sweep.tables.push(pc + size);
            }
            _ if always && leaves(&instruction) => sweep.end(pc, size),
            _ => {}
        }
        known.follow(&instruction, pc, always);
    }
}

#[cfg(test)]
mod tests {
    use vlk_loader::loader::discover::separate_data;
    use vlk_loader::loader::upsert;

    use super::*;

    #[test]
    fn data_swept_as_code_hides_no_function() {
        // ldr r0, [pc, #0]; bx lr; the address 0x1008; data that reads as a load of the
        // word at 0x1010 | movs; bx lr | movs; bx lr | bl 0x100c; bx lr
        let code = halves(&[
            0x4800, 0x4770, 0x1008, 0x0000, 0x4801, 0x4770, 0x2001, 0x4770, 0x2002, 0x4770, 0xf7ff,
            0xfffa, 0x4770,
        ]);
        let image = Image::from_code(vlk_base::target::Isa::Arm32, 0x1000, code.clone());
        assert_eq!(
            function_starts(&image, &code, 0x1000),
            [0x1001, 0x100d, 0x1011, 0x1015]
        );
    }

    #[test]
    fn code_after_a_vector_table_whose_address_is_loaded_is_code() {
        // The stack, 15 handlers at 0x1044 | movs; bx lr | ldr r0, [pc, #0]; bx lr;
        // the address of the table
        let mut code: Vec<u8> = 0x2000_1000u32.to_le_bytes().to_vec();
        code.extend(0x1045u32.to_le_bytes().repeat(15));
        code.extend(halves(&[0x2001, 0x4770, 0x4800, 0x4770, 0x1000, 0x0000]));
        let image = Image::from_code(vlk_base::target::Isa::Arm32, 0x1000, code.clone());
        assert_eq!(function_starts(&image, &code, 0x1000), [0x1041, 0x1045]);
    }

    #[test]
    fn the_handlers_of_a_vector_table_are_entered_by_the_processor() {
        // The stack, 15 handlers at 0x1040 | bx lr
        let mut code: Vec<u8> = 0x2000_0fffu32.to_le_bytes().to_vec();
        code.extend(0x1041u32.to_le_bytes().repeat(15));
        code.extend(halves(&[0x4770, 0xbf00]));
        let image = Image::from_code(vlk_base::target::Isa::Arm32, 0x1000, code.clone());
        assert_eq!(handlers(&image), FxHashSet::from_iter([0x1040]));
        code[4] = 0;
        let image = Image::from_code(vlk_base::target::Isa::Arm32, 0x1000, code);
        assert!(handlers(&image).is_empty());
    }

    #[test]
    fn code_known_to_be_thumb_is_swept_as_such() {
        // push {r3, lr}; b.n 0x1002; nop; b.n 0x1006, whose two words read as ARM instructions
        let code = halves(&[0xb508, 0xe7fe, 0xbf00, 0xe7fe]);
        let mut image = Image::from_code(vlk_base::target::Isa::Arm32, 0x1000, code.clone());
        assert_eq!(function_starts(&image, &code, 0x1000)[0], 0x1000);
        image.thumb_only = true;
        assert_eq!(function_starts(&image, &code, 0x1000)[0], 0x1001);
    }

    fn swept(code: &[u8], mode: ArmMode) -> Sweep {
        let image = Image::from_code(vlk_base::target::Isa::Arm32, 0x1000, code.to_vec());
        let mut sweep = Sweep::default();
        sweep_code(&mut sweep, &image, code, 0x1000, mode, false, &[]);
        sweep
    }

    fn halves(halfwords: &[u16]) -> Vec<u8> {
        halfwords
            .iter()
            .flat_map(|half| half.to_le_bytes())
            .collect()
    }

    fn thumb(halfwords: &[u16]) -> Sweep {
        swept(&halves(halfwords), ArmMode::Thumb)
    }

    fn arm(words: &[u32]) -> Sweep {
        let code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        swept(&code, ArmMode::Arm)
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
                // push {r4, lr}; bl 0x1000 | push {r3, lr}; pop {r3, pc}
                "a frame opened after a call",
                &[0xb510, 0xf7ff, 0xfffd, 0xb508, 0xbd08],
                &[0x1001, 0x1007],
            ),
            (
                // movs; bx lr | nop; bx lr | movs; movs; bx lr; nop | bx lr
                "a nop that is no padding",
                &[
                    0x2001, 0x4770, 0xbf00, 0x4770, 0x2001, 0x2002, 0x4770, 0xbf00, 0x4770,
                ],
                &[0x1001, 0x1005, 0x1009, 0x1011],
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
    fn a_table_has_the_entries_the_branch_before_it_leaves() {
        // cmp r0, #3; b<c> 0x1018; tbb [pc, r0]; the offsets 4, 5, 6 and, where 3 is
        // left, 7
        let cases = |branch: u16| {
            let sweep = thumb(&[0x2803, branch, 0xe8df, 0xf000, 0x0504, 0x0706]);
            let table: Vec<u64> = sweep.branches[1..].iter().map(|(_, to)| *to).collect();
            table
        };
        // bhi, bhs
        assert_eq!(cases(0xd809), [0x1010, 0x1012, 0x1014, 0x1016]);
        assert_eq!(cases(0xd209), [0x1010, 0x1012, 0x1014]);
    }

    #[test]
    fn data_that_only_data_names_is_found_however_long_the_chain() {
        // Each of the labels but the first is named by a word that reads as a call,
        // behind the label before it.
        let labels = 1 << 16;
        let (base, end) = (0x1000, 0x1000 + labels * 16);
        let label = |index| base + index * 16;
        let mut sweep = Sweep {
            constants: (0..labels).map(label).collect(),
            calls: (1..labels)
                .map(|index| (label(index - 1) + 8, label(index) | 1))
                .collect(),
            ..Sweep::default()
        };
        assert_eq!(sweep.data_regions(base, end, &|_| true), [(base, end)]);
        // A handler ends the first of two parts, and code reaches the second.
        sweep.handlers = vec![label(8) | 1];
        assert_eq!(sweep.data_regions(base, end, &|_| true), [(base, label(8))]);
    }

    #[test]
    fn what_follows_the_code_is_a_section_of_data() {
        // ldr r0, [pc, #0]; bx lr, and the address that loads; then the text there
        let mut code = halves(&[0x4800, 0x4770, 0x1008, 0]);
        code.extend_from_slice(b"text");
        for known in [None, Some(8), Some(12)] {
            let mut image = Image::from_code(vlk_base::target::Isa::Arm32, 0x1000, code.clone());
            image.thumb_only = true;
            upsert(
                &mut image.functions,
                0x1000,
                None,
                known.or(Some(12)),
                NameSource::Entry,
            );
            let function = image.functions.get_mut(&0x1000).expect("added");
            function.size_estimated = known.is_none();
            separate_data(&mut image, &super::super::Arm32);
            let data = known != Some(12);
            assert_eq!(image.is_code(0x1008), !data, "{known:?}");
            assert_eq!(
                image.functions[&0x1000].size,
                Some(if data { 8 } else { 12 })
            );
        }
    }

    #[test]
    fn data_that_reads_as_a_call_past_the_code_ends_with_the_code() {
        let (base, end) = (0x1000, 0x1010);
        let sweep = Sweep {
            constants: vec![base],
            calls: vec![(base + 8, end + 0x20)],
            ..Sweep::default()
        };
        assert_eq!(sweep.data_regions(base, end, &|_| true), [(base, end)]);
    }

    #[test]
    fn data_that_is_no_instruction_starts_no_function() {
        // mov r0, #1; bx lr | words of a table, one of them no instruction, and one that
        // reads as a return; mov r0, #3; bx lr
        let code = [
            0xe3a0_0001,
            0xe12f_ff1e,
            0xee0e_612c,
            0x9909_51ba,
            0x076d_c419,
            0xe12f_ff1e,
            0xe3a0_0003,
            0xe12f_ff1e,
        ];
        let mut sweep = arm(&code);
        assert_eq!(sweep.undecoded, [0x1010]);
        assert_eq!(sweep.starts(0x1000, 0x1020, 4, false), [0x1000]);
        // A call from the first function names the last one.
        sweep.calls = vec![(0x1000, 0x1018)];
        assert_eq!(sweep.starts(0x1000, 0x1020, 4, false), [0x1000, 0x1018]);
    }

    #[test]
    fn a_function_may_start_after_any_return() {
        for end in [
            // mov pc, lr; ldm fp, {fp, sp, pc}; ldm sp, {fp, sp, pc}
            0xe1a0_f00e,
            0xe89b_a800,
            0xe89d_a800,
        ] {
            // mov r0, #1; the return | mov r0, #2; bx lr
            let mut sweep = arm(&[0xe3a0_0001, end, 0xe3a0_0002, 0xe12f_ff1e]);
            assert_eq!(
                sweep.starts(0x1000, 0x1010, 4, false),
                [0x1000, 0x1008],
                "{end:#x}"
            );
        }
        // movs pc, lr leaves an exception, and mov pc, r3 may be a call.
        for other in [0xe1b0_f00e, 0xe1a0_f003] {
            let mut sweep = arm(&[0xe3a0_0001, other, 0xe3a0_0002, 0xe12f_ff1e]);
            assert_eq!(sweep.starts(0x1000, 0x1010, 4, false), [0x1000]);
        }
    }

    #[test]
    fn instructions_move_the_stack_by_their_encoded_amounts() {
        let moved = |code: &[u8], mode| {
            stack_move(&arm32::instruction(code, mode, false).expect("an instruction"))
        };
        let thumb = |code: &[u16]| moved(&halves(code), ArmMode::Thumb);
        let arm = |word: u32| moved(&word.to_le_bytes(), ArmMode::Arm);
        assert_eq!(thumb(&[0xb510]), Some(Stack::By(8)));
        assert_eq!(thumb(&[0xbd10]), Some(Stack::By(-8)));
        assert_eq!(thumb(&[0xb083]), Some(Stack::By(12)));
        assert_eq!(thumb(&[0x46bd]), Some(Stack::Restores));
        assert_eq!(thumb(&[0xe92d, 0x4ff0]), Some(Stack::By(36)));
        assert_eq!(thumb(&[0xe8bd, 0x8ff0]), Some(Stack::By(-36)));
        assert_eq!(thumb(&[0xf84d, 0xed08]), Some(Stack::By(8)));
        assert_eq!(thumb(&[0xf85d, 0x4b04]), Some(Stack::By(-4)));
        // strb.w r3, [sp, #-1]!, ldrh.w r3, [sp], #2, and ldr.w r3, [sp, #4]
        // without writeback
        assert_eq!(thumb(&[0xf80d, 0x3d01]), Some(Stack::By(1)));
        assert_eq!(thumb(&[0xf83d, 0x3b02]), Some(Stack::By(-2)));
        assert_eq!(thumb(&[0xf85d, 0x3c04]), None);
        // strd r4, r5, [sp, #-16]!, ldrd r4, r5, [sp], #16, and ldrd r4,
        // r5, [sp, #8] without writeback
        assert_eq!(thumb(&[0xe96d, 0x4504]), Some(Stack::By(16)));
        assert_eq!(thumb(&[0xe8fd, 0x4504]), Some(Stack::By(-16)));
        assert_eq!(thumb(&[0xe9dd, 0x4502]), None);
        assert_eq!(thumb(&[0xed2d, 0x8b04]), Some(Stack::By(16)));
        // sub.w sp, sp, #512 and subw sp, sp, #0x404
        assert_eq!(thumb(&[0xf5ad, 0x7d00]), Some(Stack::By(512)));
        assert_eq!(thumb(&[0xf2ad, 0x4d04]), Some(Stack::By(0x404)));
        assert_eq!(thumb(&[0xebad, 0x0d03]), Some(Stack::Unknown));
        assert_eq!(arm(0xe92d_4010), Some(Stack::By(8)));
        assert_eq!(arm(0xe8bd_8010), Some(Stack::By(-8)));
        assert_eq!(arm(0xe24d_d008), Some(Stack::By(8)));
        assert_eq!(arm(0xe28d_dc01), Some(Stack::By(-256)));
        assert_eq!(arm(0xe1a0_d00b), Some(Stack::Restores));
        // strd r4, r5, [sp, #-8]!, ldrd r4, r5, [sp], #8, and ldrd r4, r5,
        // [sp, #8] without writeback
        assert_eq!(arm(0xe16d_40f8), Some(Stack::By(8)));
        assert_eq!(arm(0xe0cd_40d8), Some(Stack::By(-8)));
        assert_eq!(arm(0xe1cd_40d8), None);
        assert_eq!(arm(0xe35d_0000), None);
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
