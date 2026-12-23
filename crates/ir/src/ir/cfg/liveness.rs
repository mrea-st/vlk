use std::ops::Range;

use rustc_hash::FxHashSet;

use super::{Cfg, Place, backward, opaque};
use crate::ir::visit::{
    for_each_read, for_each_write, statement_reads_register, statement_writes_register,
};
use crate::ir::{FunctionIr, Stmt, StmtKind};

/// The registers live as each block is entered and left, as bits over the
/// registers the function names; a block with an unmodeled effect may read
/// any of them.
pub struct Liveness {
    registers: Registers,
    sp: u16,
    entering: Vec<Vec<u64>>,
    leaving: Vec<Vec<u64>>,
    /// The landing pads each block's calls unwind into.
    unwinds: Vec<Vec<super::Unwind>>,
}

/// The registers live at a point of a block, carried from its end to its start
/// by [`Live::before`].
#[derive(Clone)]
pub struct Live<'a> {
    liveness: &'a Liveness,
    block: usize,
    held: Vec<u64>,
}

/// The registers liveness is asked of, ascending: a set over all registers,
/// and for each word of it how many registers the words before hold.
pub(super) struct Registers {
    named: Vec<u64>,
    before: Vec<u16>,
    pub(super) ascending: Vec<u16>,
}

impl Registers {
    /// The registers the function's statements name and its stack pointer. An
    /// unmodeled effect may read every register of the machine, so where one
    /// is, those are included.
    pub(super) fn of(ir: &FunctionIr) -> Self {
        let mut named = vec![0u64; usize::from(u16::MAX) / 64 + 1];
        let mut name = |register: u16| {
            named[usize::from(register) / 64] |= 1 << (register % 64);
        };
        name(vlk_arch::arch::stack_pointer(ir.isa));
        if ir.blocks.iter().any(opaque) {
            vlk_arch::arch::machine_registers()
                .filter(|register| !vlk_arch::arch::rarely_named_slot(ir.isa, *register))
                .chain(crate::ir::FLAG_OPERANDS)
                .chain([crate::ir::EXCHANGE])
                .for_each(&mut name);
        }
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            for_each_write(stmt, &mut name);
            for_each_read(stmt, &mut name);
        }
        let mut before = Vec::with_capacity(named.len());
        let mut ascending = Vec::new();
        for (word, &held) in named.iter().enumerate() {
            before.push(ascending.len() as u16);
            ascending.extend(bits(held).map(|bit| (word * 64 + bit) as u16));
        }
        Self {
            named,
            before,
            ascending,
        }
    }

    /// Where the bit of `register` is in a set over these: its word and mask.
    fn place(&self, register: u16) -> Option<(usize, u64)> {
        let (word, bit) = (usize::from(register) / 64, register % 64);
        if self.named[word] >> bit & 1 == 0 {
            return None;
        }
        let lower = self.named[word] & ((1 << bit) - 1);
        let at = usize::from(self.before[word]) + lower.count_ones() as usize;
        Some((at / 64, 1 << (at % 64)))
    }

    /// The registers of the set `held`, ascending.
    fn held(&self, held: &[u64]) -> impl Iterator<Item = u16> {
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
fn step(registers: &Registers, sp: u16, stmt: &Stmt, held: &mut [u64]) {
    if matches!(&stmt.kind, StmtKind::Unsupported { .. }) {
        held.fill(u64::MAX);
        return;
    }
    for_each_write(stmt, |written| {
        if let Some((word, bit)) = registers.place(written) {
            held[word] &= !bit;
        }
    });
    let mut read = |register| {
        if let Some((word, bit)) = registers.place(register) {
            held[word] |= bit;
        }
    };
    for_each_read(stmt, &mut read);
    // A callee is entered with the stack pointer.
    if matches!(&stmt.kind, StmtKind::Call(_)) {
        read(sp);
    }
}

impl Liveness {
    pub fn of(ir: &FunctionIr) -> Self {
        Self::with(ir, &Cfg::of(ir))
    }

    /// The liveness of `ir`, whose graph is `cfg`.
    pub fn with(ir: &FunctionIr, cfg: &Cfg) -> Self {
        let registers = Registers::of(ir);
        let words = registers.ascending.len().div_ceil(64);
        let sp = vlk_arch::arch::stack_pointer(ir.isa);
        // What the statements between two calls that unwind read before they
        // write it, and what they write: one pair for each such stretch, the
        // last of the block first.
        let stretches: Vec<Vec<(Vec<u64>, Vec<u64>)>> = ir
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
                        step(&registers, sp, stmt, &mut uses);
                        step(&registers, sp, stmt, &mut kept);
                    }
                    stretches.push((uses, kept));
                    end = start;
                }
                stretches
            })
            .collect();
        let opaque: Vec<bool> = ir.blocks.iter().map(opaque).collect();
        let entering = backward(cfg, &vec![0u64; words], |block, entering, live| {
            live.fill(0);
            if opaque[block] {
                live.fill(u64::MAX);
                return;
            }
            for next in cfg.branches(block) {
                add(live, &entering[*next]);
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
                let mut leaving = vec![if opaque[block] { u64::MAX } else { 0 }; words];
                for next in cfg.branches(block) {
                    add(&mut leaving, &entering[*next]);
                }
                leaving
            })
            .collect();
        Self {
            registers,
            sp,
            entering,
            leaving,
            unwinds: cfg.unwinds.clone(),
        }
    }

    fn holds(&self, held: &[u64], register: u16) -> bool {
        self.registers
            .place(register)
            .is_some_and(|(word, bit)| held[word] & bit != 0)
    }

    /// Whether `register` is live as `block` is entered.
    pub fn enters(&self, block: usize, register: u16) -> bool {
        self.holds(&self.entering[block], register)
    }

    /// Whether `register` is live where `block` ends. A landing pad may read
    /// more: its calls leave the block before that.
    pub fn leaves(&self, block: usize, register: u16) -> bool {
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
    pub fn unwound(&self, block: usize, positions: Range<usize>, register: u16) -> bool {
        self.unwinds[block]
            .iter()
            .filter(|unwind| positions.contains(&unwind.position))
            .any(|unwind| self.enters(unwind.pad, register))
    }

    /// Whether anything reads what `register` holds before the statement at `from` of
    /// `block`, whose statements are `stmts`.
    pub fn read_after(&self, block: usize, stmts: &[Stmt], from: usize, register: u16) -> bool {
        for (position, stmt) in stmts.iter().enumerate().skip(from) {
            if statement_reads_register(stmt, register)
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
    pub fn contains(&self, register: u16) -> bool {
        self.liveness.holds(&self.held, register)
    }

    /// The registers live here, ascending.
    pub fn registers(&self) -> impl Iterator<Item = u16> {
        self.liveness.registers.held(&self.held)
    }

    /// Goes from after `stmt`, the statement at `position` of the block, to
    /// before it.
    pub fn before(&mut self, position: usize, stmt: &Stmt) {
        step(
            &self.liveness.registers,
            self.liveness.sp,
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
pub fn unneeded(ir: &FunctionIr, cfg: &Cfg, droppable: impl Fn(&Stmt) -> bool) -> FxHashSet<Place> {
    let registers = Registers::of(ir);
    let words = registers.ascending.len().div_ceil(64);
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let droppable: Vec<Vec<bool>> = ir
        .blocks
        .iter()
        .map(|block| block.stmts.iter().map(&droppable).collect())
        .collect();
    // Goes from the end of `block` to its start and gives `see` the places of the
    // statements that are not needed.
    let walk =
        |block: usize, entering: &[Vec<u64>], live: &mut [u64], see: &mut dyn FnMut(Place)| {
            if opaque(&ir.blocks[block]) {
                live.fill(u64::MAX);
                return;
            }
            live.fill(0);
            for next in cfg.branches(block) {
                add(live, &entering[*next]);
            }
            let mut unwinds = cfg.unwinds[block].iter().rev().peekable();
            for (position, stmt) in ir.blocks[block].stmts.iter().enumerate().rev() {
                let mut needed = !droppable[block][position];
                if !needed {
                    for_each_write(stmt, |written| {
                        needed |= registers
                            .place(written)
                            .is_some_and(|(word, bit)| live[word] & bit != 0);
                    });
                }
                if needed {
                    step(&registers, sp, stmt, live);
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
pub fn live_in(ir: &FunctionIr) -> Vec<FxHashSet<u16>> {
    let liveness = Liveness::of(ir);
    liveness
        .entering
        .iter()
        .map(|held| liveness.registers.held(held).collect())
        .collect()
}
