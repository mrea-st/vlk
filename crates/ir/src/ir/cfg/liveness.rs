use std::ops::Range;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};

use super::{Cfg, Place, backward, has_unknown_cases, opaque};
use crate::ir::visit::{
    for_each_read, for_each_write, statement_reads_register, statement_writes_register,
};
use crate::ir::{Block, Expr, FunctionIr, Operation, Stmt, StmtKind, TEMP_BASE};

/// The registers live as each block is entered and left, as bits over the
/// registers the function names; a block with an unmodeled effect may read
/// any of them.
pub struct Liveness {
    registers: Registers,
    implicit: Implicit,
    entering: Vec<Vec<u64>>,
    leaving: Vec<Vec<u64>>,
    /// The landing pads each block's calls unwind into.
    unwinds: Vec<Vec<super::Unwind>>,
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

/// The registers liveness is asked of, ascending: the words of a set of them that
/// are not empty, each with how many registers the words before hold.
pub(super) struct Registers {
    named: FxHashMap<RegisterIndex, (u64, usize)>,
    pub(super) ascending: Vec<RegisterIndex>,
}

impl Registers {
    /// The registers the function's statements read and its stack pointer: no other is
    /// live anywhere. An unmodeled effect may read every register of the machine, so where
    /// one is, those are included, and all that the statements write.
    pub(super) fn of(ir: &FunctionIr) -> Self {
        let mut named: FxHashMap<RegisterIndex, (u64, usize)> = FxHashMap::default();
        let mut name = |register: RegisterIndex| {
            named.entry(register / 64).or_default().0 |= 1 << (register % 64);
        };
        name(vlk_arch::arch::stack_pointer(ir.isa));
        let every = ir.code.blocks.iter().any(opaque);
        if every {
            vlk_arch::arch::machine_registers()
                .filter(|register| !vlk_arch::arch::rarely_named_slot(ir.isa, *register))
                .chain(crate::ir::FLAG_OPERANDS)
                .chain([crate::ir::EXCHANGE])
                .for_each(&mut name);
        }
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            if every {
                for_each_write(stmt, &mut name);
            } else if let Some(goroutine) = ir.declaration.convention.goroutine()
                && statement_writes_register(stmt, goroutine)
            {
                name(goroutine);
            }
            for_each_read(stmt, &mut name);
        }
        let mut words: Vec<_> = named.iter_mut().collect();
        words.sort_unstable_by_key(|(word, _)| **word);
        let mut ascending = Vec::new();
        for (word, (held, before)) in words {
            *before = ascending.len();
            ascending.extend(bits(*held).map(|bit| word * 64 + bit as RegisterIndex));
        }
        Self { named, ascending }
    }

    /// Where the bit of `register` is in a set over these: its word and mask.
    fn place(&self, register: RegisterIndex) -> Option<(usize, u64)> {
        let (named, before) = self.named.get(&(register / 64))?;
        let bit = register % 64;
        if named >> bit & 1 == 0 {
            return None;
        }
        let at = before + (named & ((1 << bit) - 1)).count_ones() as usize;
        Some((at / 64, 1 << (at % 64)))
    }

    /// The registers of the set `held`, ascending.
    fn held(&self, held: &[u64]) -> impl Iterator<Item = RegisterIndex> {
        // An opaque block sets the bits past the last register too.
        held.iter()
            .enumerate()
            .flat_map(|(word, &held)| bits(held).map(move |bit| word * 64 + bit))
            .map_while(|at| self.ascending.get(at).copied())
    }
}

/// The positions of the bits set in `word`, ascending.
fn bits(mut word: u64) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        (word != 0).then(|| {
            let bit = word.trailing_zeros() as usize;
            word &= word - 1;
            bit
        })
    })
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
    for_each_write(stmt, |written| {
        if let Some((word, bit)) = registers.place(written) {
            held[word] &= !bit;
            if let Some(kept) = kept.get_mut(word) {
                *kept &= !bit;
            }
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
        let mut machine = vec![0; registers.ascending.len().div_ceil(64)];
        for (at, _) in registers
            .ascending
            .iter()
            .enumerate()
            .take_while(|(_, register)| **register < TEMP_BASE)
        {
            machine[at / 64] |= 1 << (at % 64);
        }
        let held = |block: &Block| {
            let mut held = machine.clone();
            for stmt in &block.stmts {
                let value = !holds_nothing(stmt);
                for_each_write(stmt, |written| {
                    if let Some((word, bit)) = registers.place(written) {
                        held[word] &= !bit;
                        if value {
                            held[word] |= machine[word] & bit;
                        }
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
    fn live(&self, cfg: &Cfg, block: usize, entering: &[Vec<u64>], live: &mut [u64]) {
        live.fill(if self.opaque[block] { u64::MAX } else { 0 });
        if let Some(outside) = &self.outside[block] {
            add(live, outside);
        }
        for next in cfg.branches(block) {
            add(live, &entering[*next]);
        }
    }
}

impl Liveness {
    pub fn of(ir: &FunctionIr) -> Self {
        Self::on(ir, &Cfg::with_unknown_cases(ir))
    }

    /// The registers live on the ways of `cfg`, a graph of `ir` with the unknown cases.
    pub fn on(ir: &FunctionIr, cfg: &Cfg) -> Self {
        let registers = Registers::of(ir);
        let words = registers.ascending.len().div_ceil(64);
        let implicit = Implicit::of(ir);
        // What the statements between two calls that unwind read before they
        // write it, and what they write: one pair for each such stretch, the
        // last of the block first.
        let stretches: Vec<Vec<(Vec<u64>, Vec<u64>)>> = ir
            .code
            .blocks
            .iter()
            .zip(&cfg.unwinds)
            .map(|(block, unwinds)| {
                let mut stretches = Vec::new();
                let mut end = block.stmts.len();
                let mut starts: Vec<usize> = unwinds.iter().map(|unwind| unwind.position).collect();
                starts.dedup();
                for start in starts.into_iter().rev().chain([0]) {
                    let mut uses = vec![0; words];
                    let mut kept = vec![u64::MAX; words];
                    for stmt in block.stmts[start..end].iter().rev() {
                        step_keeping(&registers, implicit, stmt, &mut uses, &mut kept);
                    }
                    stretches.push((uses, kept));
                    end = start;
                }
                stretches
            })
            .collect();
        let ends = Ends::of(ir, &registers);
        let entering = backward(cfg, &vec![0u64; words], |block, entering, live| {
            ends.live(cfg, block, entering, live);
            if ends.opaque[block] {
                return;
            }
            let mut unwinds = cfg.unwinds[block].iter().rev().peekable();
            for (uses, kept) in &stretches[block] {
                for ((word, used), kept) in live.iter_mut().zip(uses).zip(kept) {
                    *word = used | (*word & kept);
                }
                // The stretch began with a call: what its landing pads read is
                // live as it is made.
                if let Some(position) = unwinds.peek().map(|unwind| unwind.position) {
                    while let Some(unwind) = unwinds.next_if(|other| other.position == position) {
                        add(live, &entering[unwind.pad]);
                    }
                }
            }
        });
        let leaving = (0..cfg.len())
            .map(|block| {
                let mut leaving = vec![0; words];
                ends.live(cfg, block, &entering, &mut leaving);
                leaving
            })
            .collect();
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

    /// The registers live as `block` is entered, ascending.
    pub fn entering(&self, block: usize) -> impl Iterator<Item = RegisterIndex> {
        self.registers.held(&self.entering[block])
    }

    /// Whether `register` is live as `block` is entered.
    pub fn enters(&self, block: usize, register: RegisterIndex) -> bool {
        self.holds(&self.entering[block], register)
    }

    /// Whether `register` is live where `block` ends. A landing pad may read
    /// more: its calls leave the block before that.
    pub fn leaves(&self, block: usize, register: RegisterIndex) -> bool {
        self.holds(&self.leaving[block], register)
    }

    /// The registers live where `block` ends.
    pub fn at_end(&self, block: usize) -> Live<'_> {
        Live {
            liveness: self,
            block,
            held: self.leaving[block].clone(),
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
            add(&mut self.held, &self.liveness.entering[unwind.pad]);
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
    let words = registers.ascending.len().div_ceil(64);
    let implicit = Implicit::of(ir);
    let droppable: Vec<Vec<bool>> = ir
        .code
        .blocks
        .iter()
        .map(|block| block.stmts.iter().map(&droppable).collect())
        .collect();
    // Goes from the end of `block` to its start and gives `see` the places of the
    // statements that are not needed.
    let walk =
        |block: usize, entering: &[Vec<u64>], live: &mut [u64], see: &mut dyn FnMut(Place)| {
            ends.live(cfg, block, entering, live);
            if ends.opaque[block] {
                return;
            }
            let mut unwinds = cfg.unwinds[block].iter().rev().peekable();
            for (position, stmt) in ir.code.blocks[block].stmts.iter().enumerate().rev() {
                let mut needed = !droppable[block][position];
                if !needed {
                    for_each_write(stmt, |written| {
                        needed |= registers
                            .place(written)
                            .is_some_and(|(word, bit)| live[word] & bit != 0);
                    });
                }
                if needed {
                    step(&registers, implicit, stmt, live);
                } else {
                    see(Place { block, position });
                }
                while let Some(unwind) = unwinds.next_if(|unwind| unwind.position == position) {
                    add(live, &entering[unwind.pad]);
                }
            }
        };
    let entering = backward(cfg, &vec![0u64; words], |block, entering, live| {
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
    liveness
        .entering
        .iter()
        .map(|held| liveness.registers.held(held).collect())
        .collect()
}
