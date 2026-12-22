use std::cell::OnceCell;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::ir::visit::{for_each_read, for_each_write};
use crate::ir::{Block, Expr, FunctionIr, Stmt};

mod dominators;
mod flow;
pub use dominators::Dominators;
pub use flow::{backward, forward_meet, visit_forward};

/// The block at each start. Where blocks repeat a start, the first one is
/// the block every branch to that address enters.
pub fn index(blocks: &[Block]) -> FxHashMap<u64, usize> {
    let mut index = FxHashMap::default();
    for (position, block) in blocks.iter().enumerate() {
        index.entry(block.start).or_insert(position);
    }
    index
}

/// The blocks each block is entered from, in block order, one entry per edge.
pub fn predecessors(successors: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut predecessors = vec![Vec::new(); successors.len()];
    for (block, next) in successors.iter().enumerate() {
        for successor in next {
            predecessors[*successor].push(block);
        }
    }
    predecessors
}

/// The control flow graph of a function's blocks, built once for the passes
/// that walk it.
pub struct Cfg {
    pub index: FxHashMap<u64, usize>,
    pub successors: Vec<Vec<usize>>,
    pub predecessors: Vec<Vec<usize>>,
    dominators: OnceCell<Dominators>,
}

impl Cfg {
    /// Normal edges and the landing pads of protected calls; an unknown jump
    /// leads nowhere.
    pub fn new(blocks: &[Block], landing_pads: &[(u64, Vec<(u64, u64)>)]) -> Cfg {
        let index = index(blocks);
        let successors = merged_successors(blocks, landing_pads, &index);
        Cfg::with(index, successors)
    }

    pub fn of(ir: &FunctionIr) -> Cfg {
        Cfg::new(&ir.blocks, &ir.landing_pads)
    }

    /// Normal edges only, where a jump to an unknown target falls through.
    pub fn normal(blocks: &[Block]) -> Cfg {
        let index = index(blocks);
        let successors = normal_table(blocks, &index, UnknownBranch::Fallthrough);
        Cfg::with(index, successors)
    }

    fn with(index: FxHashMap<u64, usize>, successors: Vec<Vec<usize>>) -> Cfg {
        let predecessors = predecessors(&successors);
        Cfg {
            index,
            successors,
            predecessors,
            dominators: OnceCell::new(),
        }
    }

    /// The dominator tree, computed when first asked for.
    pub fn dominators(&self) -> &Dominators {
        self.dominators
            .get_or_init(|| Dominators::new(&self.successors, &self.predecessors))
    }
}

/// The blocks a path from the entry block reaches.
pub fn reach(successors: &[Vec<usize>]) -> Vec<bool> {
    let mut seen = vec![false; successors.len()];
    let mut pending = vec![0];
    while let Some(at) = pending.pop() {
        if at < seen.len() && !std::mem::replace(&mut seen[at], true) {
            pending.extend(&successors[at]);
        }
    }
    seen
}

/// How many edges, normal and exceptional, enter each block, by its start.
pub fn predecessor_counts(ir: &FunctionIr) -> FxHashMap<u64, usize> {
    let mut counts: FxHashMap<u64, usize> = FxHashMap::default();
    for edges in all_edges(&ir.blocks, &ir.landing_pads) {
        for successor in edges.normal.into_iter().chain(edges.exceptional) {
            *counts.entry(ir.blocks[successor].start).or_default() += 1;
        }
    }
    counts
}

/// Normal successors and the landing pads of protected calls in each block.
/// Unwinding can leave before the block's later statements execute.
pub fn all_successors(ir: &FunctionIr) -> Vec<Vec<usize>> {
    merged_successors(&ir.blocks, &ir.landing_pads, &index(&ir.blocks))
}

pub fn all_edges(
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) -> Vec<BlockSuccessors> {
    let index = index(blocks);
    (0..blocks.len())
        .map(|block| edges(blocks, block, landing_pads, &index))
        .collect()
}

/// The normal successors of each block, where a jump to an unknown target
/// falls through.
pub fn block_successors(blocks: &[Block]) -> Vec<Vec<usize>> {
    normal_table(blocks, &index(blocks), UnknownBranch::Fallthrough)
}

/// The normal successors of each block, where a jump to an unknown target
/// leads nowhere.
pub fn known_successors(blocks: &[Block]) -> Vec<Vec<usize>> {
    normal_table(blocks, &index(blocks), UnknownBranch::Stop)
}

/// Whether a call in block `block`, at instruction `at` when known, may unwind into the
/// landing pad that protects `sites`: one at a known instruction where a site holds it,
/// one at none where a site overlaps the block.
pub fn unwinds_into(blocks: &[Block], block: usize, at: Option<u64>, sites: &[(u64, u64)]) -> bool {
    let start = blocks[block].start;
    let end = blocks.get(block + 1).map_or(u64::MAX, |next| next.start);
    sites.iter().any(|&(from, to)| match at {
        Some(at) => from <= at && at < to,
        None => from < to && start < to && from < end,
    })
}

fn merged_successors(
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    index: &FxHashMap<u64, usize>,
) -> Vec<Vec<usize>> {
    (0..blocks.len())
        .map(|block| edges(blocks, block, landing_pads, index).merged())
        .collect()
}

fn normal_table(
    blocks: &[Block],
    index: &FxHashMap<u64, usize>,
    unknown_branch: UnknownBranch,
) -> Vec<Vec<usize>> {
    (0..blocks.len())
        .map(|block| {
            normal_successors(
                blocks[block].stmts.last(),
                (block + 1 < blocks.len()).then_some(block + 1),
                |address| index.get(&address).copied(),
                unknown_branch,
            )
        })
        .collect()
}

pub struct BlockSuccessors {
    pub normal: Vec<usize>,
    pub exceptional: Vec<usize>,
    pub unknown_normal: bool,
    pub unknown_exceptional: bool,
}

impl BlockSuccessors {
    pub fn merged(self) -> Vec<usize> {
        let mut out = self.normal;
        for next in self.exceptional {
            if !out.contains(&next) {
                out.push(next);
            }
        }
        out
    }
}

fn edges(
    blocks: &[Block],
    index: usize,
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    starts: &FxHashMap<u64, usize>,
) -> BlockSuccessors {
    let find = |address| starts.get(&address).copied();
    let block = &blocks[index];
    let unknown_normal = matches!(
        block.stmts.last(),
        Some(Stmt::BrIndirect { .. } | Stmt::Br { target: None, .. })
    );
    let mut edges = BlockSuccessors {
        normal: if unknown_normal {
            Vec::new()
        } else {
            normal_successors(
                block.stmts.last(),
                (index + 1 < blocks.len()).then_some(index + 1),
                find,
                UnknownBranch::Fallthrough,
            )
        },
        exceptional: Vec::new(),
        unknown_normal,
        unknown_exceptional: false,
    };
    if !block
        .stmts
        .iter()
        .any(|stmt| matches!(stmt, Stmt::Call { .. } | Stmt::Unsupported { .. }))
    {
        return edges;
    }
    let start = block.start;
    let end = blocks.get(index + 1).map_or(u64::MAX, |next| next.start);
    for (pad, sites) in landing_pads {
        if !sites
            .iter()
            .any(|(from, to)| from < to && start < *to && *from < end)
        {
            continue;
        }
        match find(*pad) {
            Some(next) if !edges.exceptional.contains(&next) => edges.exceptional.push(next),
            Some(_) => {}
            None => edges.unknown_exceptional = true,
        }
    }
    edges
}

/// The blocks a path from the entry reaches over normal edges and landing
/// pads, or none when a block it reaches may go somewhere unknown.
pub fn reachable(blocks: &[Block], landing_pads: &[(u64, Vec<(u64, u64)>)]) -> Option<Vec<bool>> {
    let index = index(blocks);
    let mut seen = vec![false; blocks.len()];
    let mut pending = vec![0];
    while let Some(at) = pending.pop() {
        if at >= blocks.len() || std::mem::replace(&mut seen[at], true) {
            continue;
        }
        let edges = edges(blocks, at, landing_pads, &index);
        if edges.unknown_normal || edges.unknown_exceptional {
            return None;
        }
        pending.extend(edges.normal);
        pending.extend(edges.exceptional);
    }
    Some(seen)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Closure {
    /// Every branch names one of the blocks, and no call has a landing pad.
    Branches,
    /// Every branch names one of the blocks, no call unwinds to a landing
    /// pad, and the last block does not run on past the end.
    Function,
}

/// Whether the blocks hold all of their control flow: no statement with
/// unmodeled effects, no jump to an unknown target or on raw flags.
pub fn closed(blocks: &[Block], landing_pads: &[(u64, Vec<(u64, u64)>)], closure: Closure) -> bool {
    let ends = match closure {
        Closure::Branches => landing_pads.is_empty(),
        Closure::Function => blocks.last().is_none_or(|block| {
            matches!(
                block.stmts.last(),
                Some(
                    Stmt::Ret { .. }
                        | Stmt::Trap { .. }
                        | Stmt::ExceptionReturn { .. }
                        | Stmt::Br {
                            target: Some(_),
                            ..
                        }
                        | Stmt::Switch { .. }
                )
            )
        }),
    };
    if !ends {
        return false;
    }
    let index = index(blocks);
    let known = |target: &u64| index.contains_key(target);
    blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .all(|stmt| match stmt {
            Stmt::Unsupported { .. }
            | Stmt::BrIndirect { .. }
            | Stmt::BrifFlags { .. }
            | Stmt::Br { target: None, .. } => false,
            Stmt::Br {
                target: Some(target),
                ..
            }
            | Stmt::Brif { target, .. } => known(target),
            Stmt::Switch { cases, default, .. } => {
                default.as_ref().is_some_and(known) && cases.iter().all(|(_, target)| known(target))
            }
            _ => true,
        })
        && (landing_pads.is_empty()
            || (0..blocks.len()).all(|block| {
                let edges = edges(blocks, block, landing_pads, &index);
                edges.exceptional.is_empty() && !edges.unknown_exceptional
            }))
}

/// The starts of the blocks a path from the entry reaches.
pub fn reached(ir: &FunctionIr) -> FxHashSet<u64> {
    ir.blocks
        .iter()
        .zip(reach(&all_successors(ir)))
        .filter(|(_, seen)| *seen)
        .map(|(block, _)| block.start)
        .collect()
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum UnknownBranch {
    Fallthrough,
    Stop,
}

/// Normal edges in terminator order, retaining repeated destinations.
pub fn normal_successors(
    terminator: Option<&Stmt>,
    fallthrough: Option<usize>,
    find: impl Fn(u64) -> Option<usize>,
    unknown_branch: UnknownBranch,
) -> Vec<usize> {
    let mut out = Vec::new();
    match terminator {
        Some(Stmt::Br {
            target: Some(target),
            ..
        }) => out.extend(find(*target)),
        Some(Stmt::Brif { target, .. }) | Some(Stmt::BrifFlags { target, .. }) => {
            out.extend(find(*target));
            out.extend(fallthrough);
        }
        Some(Stmt::Switch { cases, default, .. }) => {
            for (_, target) in cases {
                out.extend(find(*target));
            }
            if let Some(target) = default {
                out.extend(find(*target));
            }
        }
        Some(Stmt::Ret { .. })
        | Some(Stmt::BrIndirect { .. })
        | Some(Stmt::Trap { .. } | Stmt::ExceptionReturn { .. }) => {}
        Some(Stmt::Br { target: None, .. }) if unknown_branch == UnknownBranch::Stop => {}
        _ => out.extend(fallthrough),
    }
    out
}

/// The blocks that can reach themselves: the bodies of the loops.
pub fn cyclic_blocks(ir: &FunctionIr) -> FxHashSet<usize> {
    let successors = block_successors(&ir.blocks);
    let mut cyclic = FxHashSet::default();
    let mut seen = vec![usize::MAX; ir.blocks.len()];
    let mut stack = Vec::new();
    for start in 0..ir.blocks.len() {
        stack.clear();
        stack.extend(successors[start].iter().copied());
        while let Some(next) = stack.pop() {
            if next == start {
                cyclic.insert(start);
                break;
            }
            if std::mem::replace(&mut seen[next], start) != start {
                stack.extend(successors[next].iter().copied());
            }
        }
    }
    cyclic
}

/// The loop each block belongs to, numbering the strongly connected parts of the
/// graph; `None` for a block on no cycle.
pub fn loop_components(successors: &[Vec<usize>]) -> Vec<Option<usize>> {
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
    let mut reverse = vec![Vec::new(); count];
    for (from, next) in successors.iter().enumerate() {
        for to in next {
            reverse[*to].push(from);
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
            for from in &reverse[block] {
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

/// An unmodeled instruction or an indirect jump may read anything, so a block
/// holding one keeps every definition and reads everything.
pub fn opaque(block: &Block) -> bool {
    block.stmts.iter().any(|stmt| {
        matches!(
            stmt,
            Stmt::Unsupported { .. } | Stmt::BrIndirect { .. } | Stmt::Br { target: None, .. }
        )
    })
}

/// The registers live as each block is entered and left, as bits over the
/// registers the function names; a block with an unmodeled effect may read
/// any of them.
struct Liveness {
    registers: Registers,
    entering: Vec<Vec<u64>>,
    successors: Vec<Vec<usize>>,
}

/// The registers liveness is asked of, ascending: a set over all registers,
/// and for each word of it how many registers the words before hold.
struct Registers {
    named: Vec<u64>,
    before: Vec<u16>,
    ascending: Vec<u16>,
}

impl Registers {
    /// The registers the function's statements name and its stack pointer. An
    /// unmodeled effect may read every register of the machine, so where one
    /// is, those are included.
    fn of(ir: &FunctionIr) -> Self {
        let mut named = vec![0u64; usize::from(u16::MAX) / 64 + 1];
        let mut name = |register: u16| {
            named[usize::from(register) / 64] |= 1 << (register % 64);
        };
        name(vlk_arch::arch::stack_pointer(ir.isa));
        if ir.blocks.iter().any(opaque) {
            vlk_arch::arch::machine_registers()
                .filter(|register| !vlk_arch::arch::avx512_slot(ir.isa, *register))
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
    fn place(&self, register: u16) -> (usize, u64) {
        let (word, bit) = (usize::from(register) / 64, register % 64);
        let lower = self.named[word] & ((1 << bit) - 1);
        let at = usize::from(self.before[word]) + lower.count_ones() as usize;
        (at / 64, 1 << (at % 64))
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

impl Liveness {
    fn of(ir: &FunctionIr) -> Self {
        let count = ir.blocks.len();
        let registers = Registers::of(ir);
        let words = registers.ascending.len().div_ceil(64);
        let place = |register| registers.place(register);
        let mut uses = vec![vec![0u64; words]; count];
        let mut defs = vec![vec![0u64; words]; count];
        let sp = vlk_arch::arch::stack_pointer(ir.isa);
        for ((block, uses), defs) in ir.blocks.iter().zip(&mut uses).zip(&mut defs) {
            for stmt in block.stmts.iter().rev() {
                for_each_write(stmt, |written| {
                    let (word, bit) = place(written);
                    uses[word] &= !bit;
                    defs[word] |= bit;
                });
                let mut read = |register| {
                    let (word, bit) = place(register);
                    uses[word] |= bit;
                };
                for_each_read(stmt, &mut read);
                // A callee is entered with the stack pointer.
                if matches!(stmt, Stmt::Call { .. }) {
                    read(sp);
                }
            }
            if opaque(block) {
                uses.fill(u64::MAX);
            }
        }
        let successors = all_successors(ir);
        // The sets only grow, so this reaches a fixpoint.
        let entering = backward(
            &successors,
            &vec![0u64; words],
            |leaving, entry| {
                for (word, bits) in leaving.iter_mut().zip(entry) {
                    *word |= bits;
                }
            },
            |index, live| {
                for ((word, used), defined) in live.iter_mut().zip(&uses[index]).zip(&defs[index]) {
                    *word = used | (*word & !defined);
                }
            },
        );
        Self {
            registers,
            entering,
            successors,
        }
    }

    fn set(&self, live: &[u64]) -> FxHashSet<u16> {
        // An opaque block sets the bits past the last register too.
        live.iter()
            .enumerate()
            .flat_map(|(word, &held)| bits(held).map(move |bit| word * 64 + bit))
            .map_while(|at| self.registers.ascending.get(at).copied())
            .collect()
    }

    fn live_in(&self) -> Vec<FxHashSet<u16>> {
        self.entering.iter().map(|bits| self.set(bits)).collect()
    }

    fn live_out(&self, blocks: &[Block]) -> Vec<FxHashSet<u16>> {
        let mut leaving = vec![0u64; self.registers.ascending.len().div_ceil(64)];
        blocks
            .iter()
            .zip(&self.successors)
            .map(|(block, successors)| {
                leaving.fill(if opaque(block) { u64::MAX } else { 0 });
                for successor in successors {
                    for (word, bits) in leaving.iter_mut().zip(&self.entering[*successor]) {
                        *word |= bits;
                    }
                }
                self.set(&leaving)
            })
            .collect()
    }
}

/// The registers live on entry to each block.
pub fn live_in(ir: &FunctionIr) -> Vec<FxHashSet<u16>> {
    Liveness::of(ir).live_in()
}

/// The registers live where each block leaves.
pub fn live_out(ir: &FunctionIr) -> Vec<FxHashSet<u16>> {
    Liveness::of(ir).live_out(&ir.blocks)
}

/// Both [`live_in`] and [`live_out`].
pub fn live_in_and_out(ir: &FunctionIr) -> (Vec<FxHashSet<u16>>, Vec<FxHashSet<u16>>) {
    let liveness = Liveness::of(ir);
    (liveness.live_in(), liveness.live_out(&ir.blocks))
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
        [.., call @ Stmt::Call { .. }, Stmt::Ret { value: Expr::Reg { index, .. }, .. }]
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
            [.., Stmt::Ret { value, .. }] => Some(value),
            _ => None,
        })
}

#[cfg(test)]
mod tests;
