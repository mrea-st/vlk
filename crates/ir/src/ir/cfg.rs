use std::sync::{Arc, OnceLock};

use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet};
use vlk_types::types::CallKind;

use crate::ir::{Block, Expr, FunctionIr, Stmt, StmtKind};

mod dominators;
mod flow;
mod lists;
mod liveness;
pub use dominators::{Dominators, reverse_postorder};
pub use flow::{
    Forward, Place, agree, analysis, backward, common, forward, forward_on_known_ways, leaving,
    replace, visit,
};
pub use lists::Lists;
pub use liveness::{Live, Liveness, holds_nothing, unneeded, unneeded_on};

/// The landing pads of a function, each with the ranges of code whose calls
/// unwind into it.
pub type LandingPads = [(u64, Vec<(u64, u64)>)];

/// The block at each start. Where blocks repeat a start, the first one is
/// the block every branch to that address enters.
pub fn index(blocks: &[Block]) -> FxHashMap<u64, usize> {
    let mut index = FxHashMap::with_capacity_and_hasher(blocks.len(), FxBuildHasher);
    for (position, block) in blocks.iter().enumerate() {
        index.entry(block.start).or_insert(position);
    }
    index
}

/// Where control goes from the start of each block, past blocks that only jump or are
/// empty. A circle of such blocks ends where it is entered.
pub struct JumpEnds(FxHashMap<u64, u64>);

impl JumpEnds {
    pub fn new(blocks: &[Block], index: &FxHashMap<u64, usize>) -> JumpEnds {
        let next = |block: usize| match blocks[block].stmts.as_slice() {
            [
                Stmt {
                    kind: StmtKind::Br { target, .. },
                    ..
                },
            ] => Some(*target),
            [] => blocks.get(block + 1).map(|next| next.start),
            _ => None,
        };
        let mut ends: Vec<Option<u64>> = vec![None; blocks.len()];
        let mut passed: Vec<Option<usize>> = vec![None; blocks.len()];
        for first in 0..blocks.len() {
            let mut way: Vec<usize> = Vec::new();
            let mut block = first;
            let end = loop {
                if let Some(end) = ends[block] {
                    break end;
                }
                if let Some(entered) = passed[block] {
                    for around in &way[entered..] {
                        ends[*around] = Some(blocks[*around].start);
                    }
                    break blocks[block].start;
                }
                passed[block] = Some(way.len());
                way.push(block);
                let Some(target) = next(block) else {
                    break blocks[block].start;
                };
                let Some(target) = index.get(&target) else {
                    break target;
                };
                block = *target;
            };
            for block in way {
                ends[block].get_or_insert(end);
            }
        }
        JumpEnds(
            index
                .iter()
                .filter_map(|(start, block)| Some((*start, ends[*block]?)))
                .collect(),
        )
    }

    pub fn of(&self, start: u64) -> u64 {
        self.0.get(&start).copied().unwrap_or(start)
    }
}

/// A call that may leave its block for a landing pad.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unwind {
    /// The call's position in its block. Later statements have not run.
    pub position: usize,
    /// The block of the landing pad.
    pub pad: usize,
}

/// The control flow graph of a function's blocks. The constructor names which
/// ways out of a block are its edges; a way out to a place that is no block of
/// the function is no edge, and [`Cfg::leaves`] tells of it.
#[derive(Clone, Debug)]
pub struct Cfg {
    pub index: FxHashMap<u64, usize>,
    /// Where each block of the function starts.
    starts: Vec<u64>,
    /// The blocks each block leads to: those its last statement names, in its
    /// order and as often as it names them, then its landing pads, each once.
    pub successors: Lists<usize>,
    /// The blocks each block is entered from, in block order, one for each edge.
    pub predecessors: Lists<usize>,
    /// The calls of each block that unwind into a landing pad, in order.
    /// In [`Cfg::open`], a branch before the last statement of a block is one too.
    pub unwinds: Lists<Unwind>,
    /// The last block of [`Cfg::open`], which is none of the function: where control
    /// may go anywhere it goes there, and from there to each block. None where no
    /// such way is.
    pub anywhere: Option<usize>,
    /// How many of the successors are no landing pads.
    branches: Vec<usize>,
    leaves: Vec<bool>,
    order: OnceLock<Vec<usize>>,
    reached: OnceLock<Vec<bool>>,
    dominators: OnceLock<Dominators>,
    loops: OnceLock<Vec<Option<usize>>>,
}

/// What a graph works out on use is no part of it.
impl PartialEq for Cfg {
    fn eq(&self, other: &Self) -> bool {
        self.index == other.index
            && self.starts == other.starts
            && self.successors == other.successors
            && self.predecessors == other.predecessors
            && self.unwinds == other.unwinds
            && self.anywhere == other.anywhere
            && self.branches == other.branches
            && self.leaves == other.leaves
    }
}

impl Cfg {
    /// Edges where a branch, a switch or running on leads, and from each
    /// protected call to its landing pad.
    pub fn of(ir: &FunctionIr) -> Arc<Cfg> {
        super::blocks::graph(ir)
    }

    /// The edges of [`Cfg::of`], for blocks not yet in a function.
    pub fn new(blocks: &[Block], landing_pads: &LandingPads) -> Cfg {
        Cfg::build(blocks, landing_pads, false)
    }

    fn build(blocks: &[Block], landing_pads: &LandingPads, open: bool) -> Cfg {
        let index = index(blocks);
        let sites = Sites::new(landing_pads);
        let pads: Vec<Option<usize>> = landing_pads
            .iter()
            .map(|(pad, _)| index.get(pad).copied())
            .collect();
        let mut successors = Lists::with_capacity(blocks.len());
        let mut branches = Vec::with_capacity(blocks.len());
        let mut unwinds = Lists::with_capacity(blocks.len());
        let mut leaves = Vec::with_capacity(blocks.len());
        let anywhere = blocks.len();
        let mut strays = false;
        let mut next = Vec::new();
        let mut unwinding = Vec::new();
        for (block, code) in blocks.iter().enumerate() {
            let mut outside = matches!(
                code.stmts.last(),
                Some(Stmt {
                    kind: StmtKind::BrIndirect { .. },
                    ..
                })
            );
            for target in code.stmts.last().into_iter().flat_map(Stmt::targets) {
                match index.get(target) {
                    Some(target) => next.push(*target),
                    None => outside = true,
                }
            }
            if runs_on(code.stmts.last()) && block + 1 < blocks.len() {
                next.push(block + 1);
            }
            if open && outside {
                next.push(anywhere);
            }
            outside |= has_unknown_cases(code);
            branches.push(next.len());
            for (position, stmt) in code.stmts.iter().enumerate() {
                // Most statements neither branch nor unwind.
                if matches!(&stmt.kind, StmtKind::Assign { .. } | StmtKind::Store { .. }) {
                    continue;
                }
                // The edges are those of the last statement.
                if position + 1 < code.stmts.len() && stmt.targets().next().is_some() {
                    outside = true;
                    if open {
                        unwinding.push(Unwind {
                            position,
                            pad: anywhere,
                        });
                    }
                }
                if sites.is_empty() || !may_unwind(stmt) {
                    continue;
                }
                for site in sites.entered(blocks, block, stmt.at) {
                    outside |= pads[site].is_none();
                    if let Some(pad) = pads[site].or(open.then_some(anywhere)) {
                        unwinding.push(Unwind { position, pad });
                    }
                }
            }
            for unwind in &unwinding {
                if !next[branches[block]..].contains(&unwind.pad) {
                    next.push(unwind.pad);
                }
            }
            strays |= next.contains(&anywhere);
            successors.push(next.drain(..));
            unwinds.push(unwinding.drain(..));
            leaves.push(outside);
        }
        if strays {
            branches.push(blocks.len());
            successors.push(0..blocks.len());
            unwinds.push([]);
            leaves.push(false);
        }
        Cfg {
            predecessors: successors.reversed(),
            starts: blocks.iter().map(|block| block.start).collect(),
            index,
            successors,
            unwinds,
            anywhere: strays.then_some(anywhere),
            branches,
            leaves,
            order: OnceLock::new(),
            reached: OnceLock::new(),
            dominators: OnceLock::new(),
            loops: OnceLock::new(),
        }
    }

    /// Whether this, which [`Cfg::new`] made with the same landing pads, is also what it makes
    /// of `blocks`.
    pub(super) fn is_of(&self, blocks: &[Block], landing_pads: &LandingPads) -> bool {
        let starts = blocks.iter().map(|block| block.start);
        if !starts.eq(self.starts.iter().copied()) {
            return false;
        }
        let sites = Sites::new(landing_pads);
        blocks.iter().enumerate().all(|(block, code)| {
            let last = code.stmts.last();
            let mut leaves = last
                .is_some_and(|stmt| matches!(stmt.kind, StmtKind::BrIndirect { .. }))
                || has_unknown_cases(code);
            let mut next = self.branches(block).iter().peekable();
            for target in last.into_iter().flat_map(Stmt::targets) {
                let same = next.next_if(|next| self.starts[**next] == *target);
                if same.is_none() && self.index.contains_key(target) {
                    return false;
                }
                leaves |= same.is_none();
            }
            if runs_on(last) && block + 1 < blocks.len() && next.next() != Some(&(block + 1)) {
                return false;
            }
            let mut unwinds = self.unwinds[block].iter();
            for (position, stmt) in code.stmts.iter().enumerate() {
                if matches!(&stmt.kind, StmtKind::Assign { .. } | StmtKind::Store { .. }) {
                    continue;
                }
                leaves |= position + 1 < code.stmts.len() && stmt.targets().next().is_some();
                if sites.is_empty() || !may_unwind(stmt) {
                    continue;
                }
                for site in sites.entered(blocks, block, stmt.at) {
                    match self.index.get(&landing_pads[site].0) {
                        Some(&pad) if unwinds.next() == Some(&Unwind { position, pad }) => {}
                        Some(_) => return false,
                        None => leaves = true,
                    }
                }
            }
            next.next().is_none() && unwinds.next().is_none() && leaves == self.leaves[block]
        })
    }

    /// The edges of [`Cfg::of`] without those into landing pads: for a
    /// question about runs in which no call unwinds.
    pub fn normal(blocks: &[Block]) -> Cfg {
        Cfg::new(blocks, &[])
    }

    /// The edges of [`Cfg::new`], and ways through [`Cfg::anywhere`] to every block from
    /// each that may lead where none is known: for what must hold wherever such a jump
    /// goes. The cases a switch does not show are no edges, as in every graph but
    /// [`Cfg::with_unknown_cases`]; [`forward`] follows them.
    pub fn open(blocks: &[Block], landing_pads: &LandingPads) -> Cfg {
        Cfg::build(blocks, landing_pads, true)
    }

    /// The edges of [`Cfg::of`] and one from each switch with cases its table does
    /// not show to every block such a case may lead to.
    pub fn with_unknown_cases(ir: &FunctionIr) -> Arc<Cfg> {
        if !ir.code.blocks.iter().any(has_unknown_cases) {
            return Cfg::of(ir);
        }
        let mut cfg = Cfg::new(&ir.code.blocks, &ir.code.landing_pads);
        let mut successors = Lists::with_capacity(cfg.len());
        let mut branches = Vec::with_capacity(cfg.len());
        for (block, next) in cfg.successors.iter().enumerate() {
            let mut known = cfg.branches(block).to_vec();
            if has_unknown_cases(&ir.code.blocks[block]) {
                known.extend(cfg.unknown_cases(block).filter(|case| !next.contains(case)));
            }
            branches.push(known.len());
            successors.push(known.iter().chain(cfg.landing_pads(block)).copied());
        }
        cfg.predecessors = successors.reversed();
        cfg.successors = successors;
        cfg.branches = branches;
        Arc::new(cfg)
    }

    /// The blocks a case that its table does not show may lead to from the switch that
    /// ends `block`: any after it, and any but the first that no edge leads to.
    pub fn unknown_cases(&self, block: usize) -> impl Iterator<Item = usize> {
        self.after([block])
            .into_iter()
            .enumerate()
            .filter(|(next, after)| *after || *next != 0 && self.predecessors[*next].is_empty())
            .map(|(next, _)| next)
    }

    pub fn len(&self) -> usize {
        self.successors.len()
    }

    pub fn is_empty(&self) -> bool {
        self.successors.is_empty()
    }

    /// The successors of `block` that are no landing pads of its calls.
    pub fn branches(&self, block: usize) -> &[usize] {
        &self.successors[block][..self.branches[block]]
    }

    /// The landing pads of the calls in `block`, each once.
    pub fn landing_pads(&self, block: usize) -> &[usize] {
        &self.successors[block][self.branches[block]..]
    }

    /// Whether `block` may also lead to a place no edge names: through an
    /// indirect jump, a switch with cases its table does not show, a branch
    /// before its last statement, or a branch or landing pad at an address that
    /// starts no block.
    pub fn leaves(&self, block: usize) -> bool {
        self.leaves[block]
    }

    /// The blocks a path from the entry reaches, in reverse postorder: each
    /// after all its predecessors but those behind it in a loop.
    pub fn order(&self) -> &[usize] {
        self.order
            .get_or_init(|| dominators::reverse_postorder(&self.successors))
    }

    /// Whether a path from the entry reaches each block.
    pub fn reached(&self) -> &[bool] {
        self.reached.get_or_init(|| {
            let mut reached = vec![false; self.len()];
            for block in self.order() {
                reached[*block] = true;
            }
            reached
        })
    }

    /// Whether a path from the entry reaches the block at `start`.
    pub fn reaches(&self, start: u64) -> bool {
        self.index
            .get(&start)
            .is_some_and(|block| self.reached()[*block])
    }

    /// How many edges lead to the block at `start`.
    pub fn entries(&self, start: u64) -> usize {
        self.index
            .get(&start)
            .map_or(0, |block| self.predecessors[*block].len())
    }

    /// The blocks a path from the entry reaches, none when one of them may lead
    /// to a place no edge names.
    pub fn reached_within(&self) -> Option<&[bool]> {
        let leaves = self.order().iter().any(|block| self.leaves(*block));
        (!leaves).then(|| self.reached())
    }

    pub fn dominators(&self) -> &Dominators {
        self.dominators
            .get_or_init(|| Dominators::new(&self.successors, &self.predecessors))
    }

    /// The loop each block belongs to, numbering the strongly connected parts
    /// of the graph; none for a block on no cycle.
    pub fn loops(&self) -> &[Option<usize>] {
        self.loops
            .get_or_init(|| loop_components(&self.successors, &self.predecessors))
    }

    /// Each loop's header and the blocks of the loop.
    pub fn natural_loops(&self) -> Vec<(usize, FxHashSet<usize>)> {
        let dominators = self.dominators();
        (0..self.successors.len())
            .filter_map(|header| {
                let latches: Vec<usize> = self.predecessors[header]
                    .iter()
                    .copied()
                    .filter(|latch| dominators.dominates(header, *latch))
                    .collect();
                if latches.is_empty() {
                    return None;
                }
                Some((header, self.loop_body(header, latches)))
            })
            .collect()
    }

    /// The blocks of the loop that `latches` close at `header`.
    pub fn loop_body(&self, header: usize, latches: Vec<usize>) -> FxHashSet<usize> {
        let mut body = FxHashSet::from_iter([header]);
        let mut pending = latches;
        while let Some(block) = pending.pop() {
            if body.insert(block) {
                pending.extend(self.predecessors[block].iter().copied());
            }
        }
        body
    }

    /// The blocks some path from one of `starts` enters, which holds a start
    /// only where a path leads back to it.
    pub fn after(&self, starts: impl IntoIterator<Item = usize>) -> Vec<bool> {
        let mut seen = vec![false; self.len()];
        let mut pending: Vec<usize> = starts
            .into_iter()
            .flat_map(|start| &self.successors[start])
            .copied()
            .collect();
        while let Some(block) = pending.pop() {
            if !std::mem::replace(&mut seen[block], true) {
                pending.extend(&self.successors[block]);
            }
        }
        seen
    }
}

/// Whether a block with this last statement may run on into the next.
pub fn runs_on(terminator: Option<&Stmt>) -> bool {
    !terminator.is_some_and(|stmt| {
        matches!(
            stmt.kind,
            StmtKind::Br { .. }
                | StmtKind::BrIndirect { .. }
                | StmtKind::Switch { .. }
                | StmtKind::Ret { .. }
                | StmtKind::Trap(_)
                | StmtKind::ExceptionReturn
        )
    })
}

/// Whether `stmt` may unwind into a landing pad: a call, or an instruction with unmodeled
/// effects. The callee of a tail call unwinds into the caller.
fn may_unwind(stmt: &Stmt) -> bool {
    match &stmt.kind {
        StmtKind::Call(call) => call.kind != CallKind::Tail,
        StmtKind::Unsupported { .. } => true,
        _ => false,
    }
}

/// The ranges of code that landing pads protect, by where they start.
struct Sites {
    /// The bounds of each range, and which of the landing pads protects it.
    ranges: Vec<(u64, u64, usize)>,
    /// The greatest end of the ranges up to each.
    ends: Vec<u64>,
}

impl Sites {
    fn new(landing_pads: &LandingPads) -> Self {
        let mut ranges: Vec<(u64, u64, usize)> = landing_pads
            .iter()
            .enumerate()
            .flat_map(|(pad, (_, sites))| sites.iter().map(move |&(from, to)| (from, to, pad)))
            .filter(|(from, to, _)| from < to)
            .collect();
        ranges.sort_unstable();
        let ends = ranges
            .iter()
            .scan(0, |end, (_, to, _)| {
                *end = (*end).max(*to);
                Some(*end)
            })
            .collect();
        Self { ranges, ends }
    }

    fn is_empty(&self) -> bool {
        self.ranges.is_empty()
    }

    /// The landing pads whose ranges [`unwinds_into`] finds for what unwinds at `at` in
    /// `block`, in their order.
    fn entered(&self, blocks: &[Block], block: usize, at: Option<u64>) -> Vec<usize> {
        let (first, begun) = match at {
            Some(at) => (at, self.ranges.partition_point(|(from, ..)| *from <= at)),
            None => {
                let end = blocks.get(block + 1).map_or(u64::MAX, |next| next.start);
                let begun = self.ranges.partition_point(|(from, ..)| *from < end);
                (blocks[block].start, begun)
            }
        };
        let mut pads: Vec<usize> = (0..begun)
            .rev()
            .take_while(|range| self.ends[*range] > first)
            .map(|range| self.ranges[range])
            .filter(|(_, to, _)| *to > first)
            .map(|(.., pad)| pad)
            .collect();
        pads.sort_unstable();
        pads.dedup();
        pads
    }
}

/// Whether what unwinds at `at` in `block` enters the landing pad that protects `sites`;
/// where the address is not known, whether a site overlaps the block.
pub fn unwinds_into(blocks: &[Block], block: usize, at: Option<u64>, sites: &[(u64, u64)]) -> bool {
    let start = blocks[block].start;
    let end = blocks.get(block + 1).map_or(u64::MAX, |next| next.start);
    sites.iter().any(|&(from, to)| match at {
        Some(at) => from <= at && at < to,
        None => from < to && start < to && from < end,
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Closure {
    /// As [`Closure::Branches`], where an instruction the lifter does not model says which
    /// registers it reads and writes.
    Named,
    /// Every branch and every landing pad names one of the blocks.
    Branches,
    /// Every branch names one of the blocks, no call unwinds to a landing
    /// pad, and the last block does not run on past the end.
    Function,
}

/// Whether the blocks hold all of their control flow: no statement with
/// unmodeled effects, no jump to an unknown target or on raw flags.
pub fn closed(blocks: &[Block], landing_pads: &LandingPads, closure: Closure) -> bool {
    let whole = closure == Closure::Function;
    if whole
        && blocks
            .last()
            .is_some_and(|block| runs_on(block.stmts.last()))
    {
        return false;
    }
    let cfg = Cfg::new(blocks, landing_pads);
    (0..cfg.len()).all(|block| {
        !cfg.leaves(block)
            && (!whole || cfg.unwinds[block].is_empty())
            && blocks[block].stmts.iter().all(|stmt| {
                let named = closure == Closure::Named
                    && matches!(
                        &stmt.kind,
                        StmtKind::Unsupported {
                            reads: Some(_),
                            writes: Some(_),
                            ..
                        }
                    );
                named
                    || !matches!(
                        &stmt.kind,
                        StmtKind::Unsupported { .. }
                            | StmtKind::BrifFlags { .. }
                            | StmtKind::Switch {
                                default: None,
                                open: true,
                                ..
                            }
                    )
            })
    })
}

/// The loop each block belongs to, numbering the strongly connected parts of the
/// graph; `None` for a block on no cycle.
fn loop_components(successors: &Lists<usize>, predecessors: &Lists<usize>) -> Vec<Option<usize>> {
    let count = successors.len();
    // Kosaraju: finishing order on the graph, then the reversed graph.
    let mut finished = Vec::with_capacity(count);
    let mut visited = vec![false; count];
    for root in 0..count {
        if visited[root] {
            continue;
        }
        visited[root] = true;
        let mut stack = vec![(root, 0usize)];
        while let Some((block, next)) = stack.last_mut() {
            if let Some(successor) = successors[*block].get(*next).copied() {
                *next += 1;
                if !visited[successor] {
                    visited[successor] = true;
                    stack.push((successor, 0));
                }
            } else {
                finished.push(*block);
                stack.pop();
            }
        }
    }
    let mut component = vec![None; count];
    let mut assigned = vec![false; count];
    let mut number = 0;
    for root in finished.into_iter().rev() {
        if assigned[root] {
            continue;
        }
        let mut members = vec![root];
        assigned[root] = true;
        component[root] = Some(number);
        let mut pending = vec![root];
        while let Some(block) = pending.pop() {
            for from in &predecessors[block] {
                if !assigned[*from] {
                    assigned[*from] = true;
                    component[*from] = Some(number);
                    members.push(*from);
                    pending.push(*from);
                }
            }
        }
        let cyclic = members.len() > 1 || successors[root].contains(&root);
        if !cyclic {
            component[root] = None;
        }
        number += 1;
    }
    component
}

/// Whether `block` ends in a switch with cases its table does not show.
pub fn has_unknown_cases(block: &Block) -> bool {
    matches!(
        block.stmts.last(),
        Some(Stmt {
            kind: StmtKind::Switch { open: true, .. },
            ..
        })
    )
}

/// Whether `block` holds an instruction with unmodeled effects or may lead to
/// code not known here, either of which may read anything: it keeps every
/// definition and reads everything.
pub fn opaque(block: &Block) -> bool {
    block.stmts.iter().any(|stmt| {
        matches!(
            &stmt.kind,
            StmtKind::Unsupported { .. }
                | StmtKind::BrIndirect { .. }
                | StmtKind::Switch { open: true, .. }
        )
    })
}

/// The value of the last return that is not a tail call, which returns
/// whatever its callee does.
pub fn own_return(blocks: &[Block]) -> Option<&Expr> {
    own_returns(blocks).last()
}

/// Whether `stmts` end by returning what their last call leaves, unchanged.
pub fn returns_call(stmts: &[Stmt]) -> bool {
    matches!(
        stmts,
        [.., call @ Stmt { kind: StmtKind::Call(_), .. }, Stmt { kind: StmtKind::Ret { value: Expr::Reg { index, .. }, .. }, .. }]
            if *index == vlk_arch::arch::RETURN
                || call.call_outputs().iter().any(|output| output.dest.index == *index)
    )
}

/// The values the function returns itself, in block order, leaving out
/// those a call it ends with returns.
pub fn own_returns(blocks: &[Block]) -> impl Iterator<Item = &Expr> {
    blocks
        .iter()
        .filter_map(|block| match block.stmts.as_slice() {
            stmts if returns_call(stmts) => None,
            [
                ..,
                Stmt {
                    kind: StmtKind::Ret { value, .. },
                    ..
                },
            ] => Some(value),
            _ => None,
        })
}

/// Starts for blocks added to a function: addresses that no block starts at and no
/// branch names.
pub struct UnusedStarts {
    next: u64,
    used: FxHashSet<u64>,
}

impl UnusedStarts {
    pub fn of(ir: &FunctionIr) -> Self {
        let mut used: FxHashSet<u64> = ir.code.blocks.iter().map(|block| block.start).collect();
        used.extend(
            ir.code
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .flat_map(Stmt::targets),
        );
        used.extend(ir.code.landing_pads.iter().map(|(pad, _)| *pad));
        Self {
            next: 0xf000_0000_0000_0000,
            used,
        }
    }

    pub fn take(&mut self) -> u64 {
        while !self.used.insert(self.next) {
            self.next = self.next.wrapping_add(1);
        }
        self.next
    }
}

#[cfg(test)]
mod tests;
