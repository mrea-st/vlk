use std::ops::Range;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashSet;

use super::flow::Pending;
use super::{Cfg, Lists, Place, has_unknown_cases, opaque};
use crate::ir::registers::by_word::{ByWord, RegisterSet, bits};
use crate::ir::visit::{
    for_each_read, for_each_write, statement_reads_register, statement_writes,
    statement_writes_register,
};
use crate::ir::{Block, Expr, FunctionIr, Operation, Stmt, StmtKind, TEMP_BASE};

/// The registers live as each block is entered and left, as bits over the
/// registers the function names; a block with an unmodeled effect may read
/// any of them.
pub struct Liveness {
    registers: Registers,
    implicit: Implicit,
    entering: Rows,
    leaving: Rows,
    /// The landing pads each block's calls unwind into.
    unwinds: Lists<super::Unwind>,
}

/// A set of the registers liveness is asked of for each block, all of as many words.
struct Rows {
    words: usize,
    held: Vec<u64>,
}

impl Rows {
    fn new(count: usize, words: usize) -> Self {
        Self {
            words,
            held: vec![0; count * words],
        }
    }

    fn of(&self, at: usize) -> &[u64] {
        &self.held[at * self.words..][..self.words]
    }

    fn of_mut(&mut self, at: usize) -> &mut [u64] {
        &mut self.held[at * self.words..][..self.words]
    }
}

/// The registers that hold a state every function shares, which no statement names.
#[derive(Clone, Copy)]
struct Implicit {
    sp: RegisterIndex,
    goroutine: Option<RegisterIndex>,
}

impl Implicit {
    fn of(ir: &FunctionIr) -> Self {
        Self {
            sp: vlk_arch::arch::stack_pointer(ir.isa),
            goroutine: ir.declaration.convention.goroutine(),
        }
    }

    /// A callee is entered with the stack pointer, and the caller goes on with the goroutine.
    fn read_by(self, stmt: &Stmt) -> Option<RegisterIndex> {
        match &stmt.kind {
            StmtKind::Call(_) => Some(self.sp),
            StmtKind::Ret { .. } => self.goroutine,
            _ => None,
        }
    }
}

/// The registers live at a point of a block, carried from its end to its start
/// by [`Live::before`].
#[derive(Clone)]
pub struct Live<'a> {
    liveness: &'a Liveness,
    block: usize,
    held: Vec<u64>,
}

/// The registers liveness is asked of. A set of them has a word for each 64 registers in
/// turn that some of these are among.
pub(super) struct Registers {
    /// Which of the 64 are of these, and the word they have in a set.
    words: ByWord<(u64, usize)>,
    /// The first register of each word, and which of the 64 are of these.
    named: Vec<(RegisterIndex, u64)>,
}

impl Registers {
    /// The registers the function's statements read and its stack pointer: no other is
    /// live anywhere. An unmodeled effect may read every register of the machine, so where
    /// one is, those are included, and all that the statements write.
    pub(super) fn of(ir: &FunctionIr) -> Self {
        let mut named = RegisterSet::default();
        let mut name = |register| named.insert(register);
        name(vlk_arch::arch::stack_pointer(ir.isa));
        let every = ir.code.blocks.iter().any(opaque);
        if every {
            vlk_arch::arch::machine_registers()
                .filter(|register| !vlk_arch::arch::rarely_named_slot(ir.isa, *register))
                .chain(crate::ir::FLAG_OPERANDS)
                .chain([crate::ir::EXCHANGE])
                .for_each(&mut name);
        }
        let goroutine = ir.declaration.convention.goroutine();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            if every {
                for_each_write(stmt, &mut name);
            } else if let Some(goroutine) = goroutine
                && statement_writes_register(stmt, goroutine)
            {
                name(goroutine);
            }
            for_each_read(stmt, &mut name);
        }
        let named: Vec<(RegisterIndex, u64)> = named.words().collect();
        let mut words = ByWord::default();
        for (word, (first, among)) in named.iter().enumerate() {
            *words.get_mut(*first) = (*among, word);
        }
        Self { words, named }
    }

    /// How many words a set over these takes.
    fn words(&self) -> usize {
        self.named.len()
    }

    /// Where the bit of `register` is in a set over these: its word and mask.
    fn place(&self, register: RegisterIndex) -> Option<(usize, u64)> {
        let (among, word) = *self.words.get(register)?;
        let bit = 1 << (register % 64);
        (among & bit != 0).then_some((word, bit))
    }

    /// Calls `see` with each word of a set that holds some of these that `stmt` writes, and
    /// their bits.
    fn for_each_write(&self, stmt: &Stmt, mut see: impl FnMut(usize, u64)) {
        let mut write = |register| {
            if let Some((word, bit)) = self.place(register) {
                see(word, bit);
            }
        };
        if let StmtKind::Assign { dest, .. } = &stmt.kind {
            return write(dest.index);
        }
        let writes = statement_writes(stmt);
        writes.others().for_each(write);
        for (first, written) in (0..).step_by(64).zip(writes.machine.words()) {
            if let Some((among, word)) = self.words.get(first)
                && among & written != 0
            {
                see(*word, among & written);
            }
        }
    }

    /// The registers of the set `held`, ascending.
    pub(super) fn held(&self, held: &[u64]) -> impl Iterator<Item = RegisterIndex> {
        // An opaque block sets the bits of other registers too.
        let words = held.iter().zip(&self.named);
        words.flat_map(|(held, (first, among))| bits(held & among).map(move |bit| first + bit))
    }
}

/// Adds `other` to `held`.
fn add(held: &mut [u64], other: &[u64]) {
    for (word, bits) in held.iter_mut().zip(other) {
        *word |= bits;
    }
}

/// Goes from what is live after `stmt` to what is live before it, where it
/// does not unwind.
fn step(registers: &Registers, implicit: Implicit, stmt: &Stmt, held: &mut [u64]) {
    step_keeping(registers, implicit, stmt, held, &mut []);
}

/// As [`step`], and takes from `kept` what `stmt` writes.
fn step_keeping(
    registers: &Registers,
    implicit: Implicit,
    stmt: &Stmt,
    held: &mut [u64],
    kept: &mut [u64],
) {
    if matches!(&stmt.kind, StmtKind::Unsupported { .. }) {
        held.fill(u64::MAX);
        return;
    }
    registers.for_each_write(stmt, |word, bit| {
        held[word] &= !bit;
        if let Some(kept) = kept.get_mut(word) {
            *kept &= !bit;
        }
    });
    let mut read = |register| {
        if let Some((word, bit)) = registers.place(register) {
            held[word] |= bit;
        }
    };
    for_each_read(stmt, &mut read);
    if let Some(register) = implicit.read_by(stmt) {
        read(register);
    }
}

/// Whether `stmt` leaves no value in the register it sets.
pub fn holds_nothing(stmt: &Stmt) -> bool {
    matches!(
        &stmt.kind,
        StmtKind::Assign {
            value: Expr::Apply {
                op: Operation::Undefined,
                ..
            },
            ..
        }
    )
}

/// What is read past the end of each block that no edge tells.
struct Ends {
    /// The blocks that read every register, wherever they are entered.
    opaque: Vec<bool>,
    /// For a block that ends in a switch with cases its table does not show, the
    /// registers of the machine that hold a value there: one of those cases may lead out
    /// of the function, to code that reads no others.
    outside: Vec<Option<Vec<u64>>>,
}

impl Ends {
    fn of(ir: &FunctionIr, registers: &Registers) -> Self {
        let machine: Vec<u64> = registers
            .named
            .iter()
            .map(|(first, among)| if *first < TEMP_BASE { *among } else { 0 })
            .collect();
        let held = |block: &Block| {
            let mut held = machine.clone();
            for stmt in &block.stmts {
                let value = !holds_nothing(stmt);
                registers.for_each_write(stmt, |word, bit| {
                    held[word] &= !bit;
                    if value {
                        held[word] |= machine[word] & bit;
                    }
                });
            }
            held
        };
        Self {
            opaque: ir
                .code
                .blocks
                .iter()
                .map(|block| !has_unknown_cases(block) && opaque(block))
                .collect(),
            outside: ir
                .code
                .blocks
                .iter()
                .map(|block| has_unknown_cases(block).then(|| held(block)))
                .collect(),
        }
    }

    /// Sets `live` to what is live where `block` ends.
    fn live(&self, cfg: &Cfg, block: usize, entering: &Rows, live: &mut [u64]) {
        live.fill(if self.opaque[block] { u64::MAX } else { 0 });
        if let Some(outside) = &self.outside[block] {
            add(live, outside);
        }
        for next in cfg.branches(block) {
            add(live, entering.of(*next));
        }
    }
}

/// The registers live as each block is entered, to the least fixed point: `enter` puts them
/// in place of what the set holds, given the block and what is known so far of every entry.
fn entering(cfg: &Cfg, words: usize, mut enter: impl FnMut(usize, &Rows, &mut [u64])) -> Rows {
    let mut entries = Rows::new(cfg.len(), words);
    let mut pending = Pending::backward(cfg);
    let mut live = vec![0; words];
    while let Some(block) = pending.pop() {
        enter(block, &entries, &mut live);
        let entry = entries.of_mut(block);
        if *entry != live[..] {
            entry.copy_from_slice(&live);
            for before in &cfg.predecessors[block] {
                pending.insert(*before);
            }
        }
    }
    entries
}

impl Liveness {
    pub fn of(ir: &FunctionIr) -> Self {
        Self::on(ir, &Cfg::with_unknown_cases(ir))
    }

    /// The registers live on the ways of `cfg`, a graph of `ir` with the unknown cases.
    pub fn on(ir: &FunctionIr, cfg: &Cfg) -> Self {
        let registers = Registers::of(ir);
        let words = registers.words();
        let implicit = Implicit::of(ir);
        // What the statements between two calls that unwind read before they write it, and
        // what they keep: a pair for each such stretch, the last of a block first.
        let mut stretches: Vec<u64> = Vec::new();
        let mut begins = Vec::with_capacity(ir.code.blocks.len() + 1);
        for (block, unwinds) in ir.code.blocks.iter().zip(cfg.unwinds.iter()) {
            begins.push(stretches.len());
            let mut end = block.stmts.len();
            let mut unwinds = unwinds.iter().rev().map(|unwind| unwind.position);
            let mut next = unwinds.next();
            loop {
                let start = next.unwrap_or(0);
                let begin = stretches.len();
                stretches.resize(begin + words, 0);
                stretches.resize(begin + 2 * words, u64::MAX);
                let (uses, kept) = stretches[begin..].split_at_mut(words);
                for stmt in block.stmts[start..end].iter().rev() {
                    step_keeping(&registers, implicit, stmt, uses, kept);
                }
                if next.is_none() {
                    break;
                }
                end = start;
                next = unwinds.find(|position| *position != start);
            }
        }
        begins.push(stretches.len());
        let ends = Ends::of(ir, &registers);
        let entering = entering(cfg, words, |block, entering, live| {
            ends.live(cfg, block, entering, live);
            if ends.opaque[block] {
                return;
            }
            let mut unwinds = cfg.unwinds[block].iter().rev().peekable();
            for stretch in stretches[begins[block]..begins[block + 1]].chunks_exact(2 * words) {
                let (uses, kept) = stretch.split_at(words);
                for ((word, used), kept) in live.iter_mut().zip(uses).zip(kept) {
                    *word = used | (*word & kept);
                }
                // The stretch began with a call: what its landing pads read is
                // live as it is made.
                if let Some(position) = unwinds.peek().map(|unwind| unwind.position) {
                    while let Some(unwind) = unwinds.next_if(|other| other.position == position) {
                        add(live, entering.of(unwind.pad));
                    }
                }
            }
        });
        let mut leaving = Rows::new(cfg.len(), words);
        for block in 0..cfg.len() {
            ends.live(cfg, block, &entering, leaving.of_mut(block));
        }
        Self {
            registers,
            implicit,
            entering,
            leaving,
            unwinds: cfg.unwinds.clone(),
        }
    }

    fn holds(&self, held: &[u64], register: RegisterIndex) -> bool {
        self.registers
            .place(register)
            .is_some_and(|(word, bit)| held[word] & bit != 0)
    }

    /// The registers it is asked of, ascending: each that a statement reads is among them.
    pub fn named(&self) -> impl Iterator<Item = RegisterIndex> {
        let named = self.registers.named.iter();
        named.flat_map(|(first, among)| bits(*among).map(move |bit| first + bit))
    }

    /// The registers live as `block` is entered, ascending.
    pub fn entering(&self, block: usize) -> impl Iterator<Item = RegisterIndex> {
        self.registers.held(self.entering.of(block))
    }

    /// Whether `register` is live as `block` is entered.
    pub fn enters(&self, block: usize, register: RegisterIndex) -> bool {
        self.holds(self.entering.of(block), register)
    }

    /// Whether `register` is live where `block` ends. A landing pad may read
    /// more: its calls leave the block before that.
    pub fn leaves(&self, block: usize, register: RegisterIndex) -> bool {
        self.holds(self.leaving.of(block), register)
    }

    /// The registers live where `block` ends.
    pub fn at_end(&self, block: usize) -> Live<'_> {
        Live {
            liveness: self,
            block,
            held: self.leaving.of(block).to_vec(),
        }
    }

    /// Whether a landing pad reads `register` that a call at one of `positions` of
    /// `block` unwinds into.
    pub fn unwound(&self, block: usize, positions: Range<usize>, register: RegisterIndex) -> bool {
        self.unwinds[block]
            .iter()
            .filter(|unwind| positions.contains(&unwind.position))
            .any(|unwind| self.enters(unwind.pad, register))
    }

    /// Whether anything reads what `register` holds before the statement at `from` of
    /// `block`, whose statements are `stmts`.
    pub fn read_after(
        &self,
        block: usize,
        stmts: &[Stmt],
        from: usize,
        register: RegisterIndex,
    ) -> bool {
        for (position, stmt) in stmts.iter().enumerate().skip(from) {
            if statement_reads_register(stmt, register)
                || matches!(&stmt.kind, StmtKind::Ret { .. })
                    && self.implicit.goroutine == Some(register)
                || matches!(&stmt.kind, StmtKind::Unsupported { .. })
            {
                return true;
            }
            if statement_writes_register(stmt, register) {
                return self.unwound(block, from..position + 1, register);
            }
        }
        self.leaves(block, register) || self.unwound(block, from..stmts.len(), register)
    }
}

impl Live<'_> {
    pub fn contains(&self, register: RegisterIndex) -> bool {
        self.liveness.holds(&self.held, register)
    }

    /// The registers live here, ascending.
    pub fn registers(&self) -> impl Iterator<Item = RegisterIndex> {
        self.liveness.registers.held(&self.held)
    }

    /// Goes from after `stmt`, the statement at `position` of the block, to
    /// before it.
    pub fn before(&mut self, position: usize, stmt: &Stmt) {
        step(
            &self.liveness.registers,
            self.liveness.implicit,
            stmt,
            &mut self.held,
        );
        let unwinds = &self.liveness.unwinds[self.block];
        let first = unwinds.partition_point(|unwind| unwind.position < position);
        for unwind in unwinds[first..]
            .iter()
            .take_while(|unwind| unwind.position == position)
        {
            add(&mut self.held, self.liveness.entering.of(unwind.pad));
        }
    }
}

/// The statements `droppable` takes that set only registers no path reads but to compute
/// others such.
pub fn unneeded(ir: &FunctionIr, droppable: impl Fn(&Stmt) -> bool) -> FxHashSet<Place> {
    unneeded_on(ir, &Cfg::with_unknown_cases(ir), droppable)
}

/// The statements [`unneeded`] gives where only the edges of `cfg` are taken.
pub fn unneeded_on(
    ir: &FunctionIr,
    cfg: &Cfg,
    droppable: impl Fn(&Stmt) -> bool,
) -> FxHashSet<Place> {
    let registers = Registers::of(ir);
    let ends = Ends::of(ir, &registers);
    let words = registers.words();
    let implicit = Implicit::of(ir);
    let droppable: Vec<Vec<bool>> = ir
        .code
        .blocks
        .iter()
        .map(|block| block.stmts.iter().map(&droppable).collect())
        .collect();
    // Goes from the end of `block` to its start and gives `see` the places of the
    // statements that are not needed.
    let walk = |block: usize, entering: &Rows, live: &mut [u64], see: &mut dyn FnMut(Place)| {
        ends.live(cfg, block, entering, live);
        if ends.opaque[block] {
            return;
        }
        let mut unwinds = cfg.unwinds[block].iter().rev().peekable();
        for (position, stmt) in ir.code.blocks[block].stmts.iter().enumerate().rev() {
            let mut needed = !droppable[block][position];
            if !needed {
                registers.for_each_write(stmt, |word, bit| needed |= live[word] & bit != 0);
            }
            if needed {
                step(&registers, implicit, stmt, live);
            } else {
                see(Place { block, position });
            }
            while let Some(unwind) = unwinds.next_if(|unwind| unwind.position == position) {
                add(live, entering.of(unwind.pad));
            }
        }
    };
    let entering = entering(cfg, words, |block, entering, live| {
        walk(block, entering, live, &mut |_| {});
    });
    let mut unneeded = FxHashSet::default();
    let mut live = vec![0u64; words];
    for block in 0..cfg.len() {
        walk(block, &entering, &mut live, &mut |place| {
            unneeded.insert(place);
        });
    }
    unneeded
}

/// The registers live on entry to each block.
pub fn live_in(ir: &FunctionIr) -> Vec<FxHashSet<RegisterIndex>> {
    let liveness = Liveness::of(ir);
    (0..ir.code.blocks.len())
        .map(|block| liveness.entering(block).collect())
        .collect()
}
