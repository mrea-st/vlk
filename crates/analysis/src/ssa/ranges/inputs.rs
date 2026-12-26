//! What a pass over the blocks again computes the facts of each from, so that it leaves out
//! those it would find as they are.

use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::cfg::Lists;
use vlk_ir::ir::visit::for_each_expr_read;
use vlk_ir::ir::{Expr, StmtKind};

use super::{ENTRY, MAX_DEFINITION_DEPTH, Ranges, Ssa};

/// What the facts of the blocks after loops depend on. A block reads values, and what
/// branches before it tell of them; what a branch tells depends on values and on the
/// branches before that one.
pub(super) struct Inputs {
    /// Those the φs read, which may be set after them in the block itself.
    joined: Lists<RegisterIndex>,
    values: Lists<RegisterIndex>,
    branches: Lists<usize>,
    told: Lists<RegisterIndex>,
    told_by: Lists<usize>,
    /// Whether the φs of each block ask what a branch tells before the pass comes to that.
    /// Later blocks get the same answer, so such φs are joined in every pass and not listed
    /// here.
    pub(super) early: Vec<bool>,
}

/// How far the facts are, by the number of changes so far: to a fact, or to which edges can
/// run.
#[derive(Default)]
pub(super) struct Progress {
    pub(super) time: u32,
    /// How often the bounds of each φ moved.
    pub(super) moves: Vec<u8>,
    /// When each value last changed.
    pub(super) changed: Vec<u32>,
    /// When an edge into each block was last found to run.
    pub(super) entered: Vec<u32>,
    /// When what the edges out of each block tell last changed, by its own values and by
    /// those of the branches before it too.
    told: Vec<(u32, u32)>,
    pub(super) evaluated: Vec<Evaluated>,
    /// How the block being evaluated comes out.
    pub(super) current: Evaluated,
}

/// How a block came out when it was last evaluated.
#[derive(Clone, Copy, Default)]
pub(super) struct Evaluated {
    pub(super) begun: u32,
    pub(super) done: u32,
    /// The earliest that what it was told of an edge may be from.
    pub(super) asked: u32,
    /// Whether joining what was computed once more changes nothing.
    pub(super) settled: bool,
    /// Whether each fact is just what was computed.
    pub(super) exact: bool,
}

impl Progress {
    pub(super) fn new(blocks: usize, values: usize) -> Self {
        Self {
            time: 0,
            moves: vec![0; values],
            changed: vec![0; values],
            entered: vec![0; blocks],
            told: vec![(0, 0); blocks],
            evaluated: vec![Evaluated::default(); blocks],
            current: Evaluated::default(),
        }
    }

    fn last_change(&self, values: &[RegisterIndex]) -> u32 {
        let changed = |value: &RegisterIndex| Ranges::index(*value).map(|at| self.changed[at]);
        values.iter().filter_map(changed).max().unwrap_or(0)
    }

    /// Whether evaluating `block` again would change nothing.
    pub(super) fn stays(&self, block: usize, inputs: &Inputs, narrowing: bool) -> bool {
        let last = self.evaluated[block];
        let kept = if narrowing { last.exact } else { last.settled };
        let told = |branch: &usize| self.told[*branch].1 <= last.asked;
        kept && self.entered[block] <= last.begun
            && self.last_change(&inputs.joined[block]) <= last.begun
            && self.last_change(&inputs.values[block]) <= last.done
            && inputs.branches[block].iter().all(told)
    }

    /// Notes when what the edges out of `block` tell changed, once a pass is through it.
    pub(super) fn pass(&mut self, block: usize, inputs: &Inputs) {
        let own = self.last_change(&inputs.told[block]);
        let before = inputs.told_by[block]
            .iter()
            .map(|branch| self.told[*branch].0);
        self.told[block] = (own, before.fold(own, u32::max));
    }
}

impl Inputs {
    /// Those of the blocks `looped`, given where each block is in the order of a pass.
    pub(super) fn of(ranges: &Ranges, looped: &[usize], positions: &[usize]) -> Self {
        let ssa = ranges.ssa;
        let count = ssa.ir.code.blocks.len();
        let mut inputs = Self {
            joined: Lists::with_capacity(count),
            values: Lists::with_capacity(count),
            branches: Lists::with_capacity(count),
            told: Lists::with_capacity(count),
            told_by: Lists::with_capacity(count),
            early: vec![false; count],
        };
        let mut listed = vec![false; count];
        for block in looped {
            listed[*block] = true;
        }
        for (block, listed) in listed.into_iter().enumerate() {
            let mut joined = Reads::default();
            let (mut read, mut told) = (Reads::default(), Reads::default());
            if listed {
                if !ssa.phis[block].is_empty() {
                    for phi in &ssa.phis[block] {
                        for (from, arg) in ssa.predecessors[block].iter().zip(&phi.args) {
                            joined.value(ranges, *arg, if *from == ENTRY { block } else { *from });
                        }
                    }
                    let from = ssa.predecessors[block].iter().copied();
                    joined.branches.extend(from.filter(|from| *from != ENTRY));
                    inputs.early[block] = (joined.branches.iter()).any(|branch| {
                        positions[*branch] >= positions[block] && chooses(ssa, *branch)
                    });
                    if inputs.early[block] {
                        joined = Reads::default();
                    }
                    read.branches.append(&mut joined.branches);
                }
                let stmts = &ssa.ir.code.blocks[block].stmts;
                for stmt in stmts {
                    if let StmtKind::Assign { value, .. } = &stmt.kind {
                        read.expression(ranges, value, block);
                    }
                }
                let compared: [Option<&Expr>; 2] = match stmts.last().map(|stmt| &stmt.kind) {
                    Some(StmtKind::Brif { lhs, rhs, .. }) => [Some(lhs), Some(rhs)],
                    Some(StmtKind::Switch { index, .. }) => [Some(index), None],
                    _ => [None, None],
                };
                for expr in compared.into_iter().flatten() {
                    read.expression(ranges, expr, block);
                    told.expression(ranges, expr, block);
                    ranges.visit_constrained(expr, MAX_DEFINITION_DEPTH, &mut |expr| {
                        if let Expr::Select(select) = expr {
                            for side in [&select.lhs, &select.rhs] {
                                for_each_expr_read(side, &mut |value| told.values.push(value));
                            }
                        }
                    });
                }
            }
            inputs.joined.push(joined.values);
            read.push_to(&mut inputs.values, &mut inputs.branches);
            told.push_to(&mut inputs.told, &mut inputs.told_by);
        }
        inputs
    }
}

/// The values something reads, and the blocks whose branches narrow them there.
#[derive(Default)]
struct Reads {
    values: Vec<RegisterIndex>,
    branches: Vec<usize>,
}

impl Reads {
    fn value(&mut self, ranges: &Ranges, value: RegisterIndex, block: usize) {
        self.values.push(value);
        let guards = ranges.guards(value).iter();
        let guards = guards.filter(|guard| ranges.dominates(**guard, block));
        self.branches
            .extend(guards.map(|guard| ranges.ssa.predecessors[*guard][0]));
    }

    fn expression(&mut self, ranges: &Ranges, expr: &Expr, block: usize) {
        for_each_expr_read(expr, &mut |value| self.value(ranges, value, block));
    }

    fn push_to(mut self, values: &mut Lists<RegisterIndex>, branches: &mut Lists<usize>) {
        self.values.sort_unstable();
        self.values.dedup();
        self.branches.sort_unstable();
        self.branches.dedup();
        values.push(self.values);
        branches.push(self.branches);
    }
}

/// Whether `block` ends in a choice between ways, which tells of what it depends on.
pub(super) fn chooses(ssa: &Ssa, block: usize) -> bool {
    let last = ssa.ir.code.blocks[block].stmts.last();
    last.is_some_and(|stmt| matches!(&stmt.kind, StmtKind::Brif { .. } | StmtKind::Switch { .. }))
}
