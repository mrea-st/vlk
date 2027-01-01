//! What the branches around and in the loops of a function tell of them: tests at the end of
//! a loop that already hold where it is entered, so that the loop can be written with its
//! test first, and steps that stay within the counter's type.

use std::cell::OnceCell;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use super::counters::{ExactSteps, changes_by_itself, compared, exact_steps, low};
use crate::ssa::ranges::{Ranges, decide};
use crate::ssa::{ENTRY, Ssa};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, Select, StmtKind};

/// A branch taken where `cond` holds of the low `width` bits of its operands.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Test {
    pub at: Option<u64>,
    pub cond: Cond,
    pub width: u8,
    pub lhs: Expr,
    pub rhs: Expr,
}

#[derive(Default)]
pub struct Loops {
    /// The tests that end a pass of a loop and hold wherever the loop is entered, as they let
    /// it go on, each with the branches that lead into the loop exactly where it holds.
    pub held_on_entry: FxHashMap<Test, Vec<Test>>,
    pub exact_steps: ExactSteps,
}

impl Loops {
    #[must_use]
    pub fn of(ir: &FunctionIr) -> Self {
        let Some(ssa) = crate::ssa::build(ir) else {
            return Self::default();
        };
        let values = Values::of(ir, &ssa);
        Self {
            held_on_entry: held_on_entry(ir, &values),
            exact_steps: exact_steps(ir, &values),
        }
    }
}

fn held_on_entry(ir: &FunctionIr, values: &Values<'_>) -> FxHashMap<Test, Vec<Test>> {
    let mut found: FxHashMap<Test, Option<Vec<Test>>> = FxHashMap::default();
    for block in 0..ir.code.blocks.len() {
        for &header in &values.ssa.cfg.successors[block] {
            if !values.dominates(header, block) {
                continue;
            }
            let Some(test) = values.branch(ir, block, header) else {
                continue;
            };
            let guards = values.guards(block, header);
            // One instruction can end two loops alike once blocks are copied.
            found
                .entry(test)
                .and_modify(|known| {
                    *known = known.take().zip(guards.clone()).map(|(mut known, guards)| {
                        known.retain(|guard| guards.contains(guard));
                        known
                    });
                })
                .or_insert(guards);
        }
    }
    found
        .into_iter()
        .filter_map(|(test, guards)| Some((test, guards?)))
        .collect()
}

/// An edge that is the only one into a block, by the blocks it leads from and to.
type Edge = (usize, usize);

/// What holds on edges, by what it is of.
type OnEdges<K, T> = OnceCell<FxHashMap<K, Vec<(Edge, T)>>>;

pub(super) struct Values<'a> {
    ir: &'a FunctionIr,
    pub(super) ssa: &'a Ssa,
    pub(super) ranges: Ranges<'a>,
    starts: FxHashMap<u64, usize>,
    /// The block each value but those of the entry is defined in.
    pub(super) blocks: FxHashMap<RegisterIndex, usize>,
    assigned: FxHashMap<RegisterIndex, (&'a Expr, u8)>,
    /// The edges taken by a comparison of the low bits of two values, by their number and the
    /// values, with the condition that holds of them.
    branches: OnEdges<(u8, Expr, Expr), Cond>,
    /// The comparisons that hold on each edge, by the value whose low 32 or 64 bits they
    /// compare.
    comparisons: [OnEdges<Expr, Test>; 2],
}

impl<'a> Values<'a> {
    pub(super) fn of(ir: &'a FunctionIr, ssa: &'a Ssa) -> Self {
        let mut blocks = FxHashMap::default();
        let mut assigned = FxHashMap::default();
        for (block, contents) in ssa.ir.code.blocks.iter().enumerate() {
            blocks.extend(ssa.phis[block].iter().map(|phi| (phi.value, block)));
            for (position, stmt) in contents.stmts.iter().enumerate() {
                blocks.extend(ssa.defined((block, position)).map(|value| (value, block)));
                if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
                    assigned.insert(dest.index, (value, dest.width));
                }
            }
        }
        Self {
            ir,
            ssa,
            ranges: Ranges::solve(ssa),
            starts: vlk_ir::ir::cfg::index(&ssa.ir.code.blocks),
            blocks,
            assigned,
            branches: OnceCell::new(),
            comparisons: Default::default(),
        }
    }

    pub(super) fn dominates(&self, one: usize, other: usize) -> bool {
        let dominators = self.ssa.cfg.dominators();
        dominators.reachable(other) && dominators.dominates(one, other)
    }

    /// The branch that ends block `from` of `ir`, as it goes to `to` only.
    fn branch(&self, ir: &FunctionIr, from: usize, to: usize) -> Option<Test> {
        let stmt = ir.code.blocks[from].stmts.last()?;
        let StmtKind::Brif {
            cond,
            width,
            lhs,
            rhs,
            target,
            ..
        } = &stmt.kind
        else {
            return None;
        };
        let taken = self.starts.get(target) == Some(&to);
        (taken != (to == from + 1)).then(|| Test {
            at: stmt.at,
            cond: if taken { *cond } else { cond.invert() },
            width: *width,
            lhs: lhs.clone(),
            rhs: rhs.clone(),
        })
    }

    /// The branches equivalent to the test that leads from `latch` back to `header`, or
    /// `None` where the test may fail as the loop is entered.
    fn guards(&self, latch: usize, header: usize) -> Option<Vec<Test>> {
        let test = self.branch(&self.ssa.ir, latch, header)?;
        let body = self.ssa.cfg.loop_body(header, vec![latch]);
        let mut common: Option<Vec<Test>> = None;
        for (slot, &from) in self.ssa.predecessors[header].iter().enumerate() {
            if from == ENTRY {
                return None;
            }
            if body.contains(&from) || !self.ranges.executable(from) {
                continue;
            }
            let entered = Test {
                lhs: self.entering(&test.lhs, header, slot, &body)?,
                rhs: self.entering(&test.rhs, header, slot, &body)?,
                ..test.clone()
            };
            let guards = self.holds(&entered, from, header)?;
            match &mut common {
                Some(common) => common.retain(|guard| guards.contains(guard)),
                None => common = Some(guards),
            }
        }
        common
    }

    /// `expr`, read at the end of a pass, with the values it would read where predecessor
    /// `slot` enters the loop.
    fn entering(
        &self,
        expr: &Expr,
        header: usize,
        slot: usize,
        body: &FxHashSet<usize>,
    ) -> Option<Expr> {
        if changes_by_itself(expr) {
            return None;
        }
        let mut expr = expr.clone();
        if let Expr::Reg { index, .. } = &mut expr {
            if self
                .blocks
                .get(index)
                .is_some_and(|block| body.contains(block))
            {
                let register = self.ssa.register_of(*index);
                *index = self.ssa.phis[header]
                    .iter()
                    .find(|phi| self.ssa.register_of(phi.value) == register)?
                    .args[slot];
            }
            return Some(expr);
        }
        for child in vlk_ir::ir::visit::children_mut(&mut expr) {
            *child = self.entering(child, header, slot, body)?;
        }
        Some(expr)
    }

    /// Whether `test` holds on the edge from `from` to `to`, by the branches on every way
    /// there: those that go there exactly where it holds.
    pub(super) fn holds(&self, test: &Test, from: usize, to: usize) -> Option<Vec<Test>> {
        let sought = self.settled(test);
        let mut held = [&test.lhs, &test.rhs]
            .map(|side| self.ranges.eval_on(side, from, to))
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .is_some_and(|facts| {
                decide(test.cond, facts[0], facts[1], u32::from(test.width)) == Some(true)
            });
        let mut same = Vec::new();
        let operands = (sought.width, sought.lhs, sought.rhs);
        let branches = self.branches.get_or_init(|| {
            let mut found: FxHashMap<_, Vec<_>> = FxHashMap::default();
            for edge in self.only_edges() {
                for (operands, cond) in self.branch_on(edge) {
                    found.entry(operands).or_default().push((edge, cond));
                }
            }
            found
        });
        let here = self.branch_on((from, to)).into_iter();
        let here = here.filter(|(compared, _)| *compared == operands);
        let above = self.above(branches.get(&operands), from);
        for (edge, known) in here
            .map(|(_, cond)| ((from, to), cond))
            .chain(above.copied())
        {
            if implies(known, sought.cond) {
                held = true;
                if known == sought.cond {
                    same.extend(self.branch(self.ir, edge.0, edge.1));
                }
            }
        }
        held.then_some(same)
    }

    /// What the branch taken on `edge` compares, with either operand first, and the condition
    /// that holds of it.
    fn branch_on(&self, edge: Edge) -> Vec<((u8, Expr, Expr), Cond)> {
        let Some(known) =
            (self.branch(&self.ssa.ir, edge.0, edge.1)).map(|test| self.settled(&test))
        else {
            return Vec::new();
        };
        let swapped = swapped(known.clone()).filter(|_| known.lhs != known.rhs);
        (std::iter::once(known).chain(swapped))
            .map(|test| ((test.width, test.lhs, test.rhs), test.cond))
            .collect()
    }

    /// The edges that are the only one into a block, each before those on the way to it.
    fn only_edges(&self) -> impl Iterator<Item = Edge> {
        let cfg = &self.ssa.cfg;
        let unreached = (0..cfg.len()).filter(|block| !cfg.reached()[*block]);
        (cfg.order().iter().rev().copied().chain(unreached)).filter_map(|block| {
            match self.ssa.predecessors[block][..] {
                [from] if from != ENTRY => Some((from, block)),
                _ => None,
            }
        })
    }

    /// Those of `found`, in the order of [`Self::only_edges`], that every way to `block`
    /// passes.
    fn above<'f, T>(
        &self,
        found: Option<&'f Vec<(Edge, T)>>,
        block: usize,
    ) -> impl Iterator<Item = &'f (Edge, T)> {
        let dominators = self.ssa.cfg.dominators();
        (found.into_iter().flatten()).filter(move |((_, to), _)| dominators.dominates(*to, block))
    }

    /// The comparisons of the low `bits`, 32 or 64, of `value` that hold on `edge` and on the
    /// edges every way to `block` passes, those of the nearest first.
    pub(super) fn compared_above(
        &self,
        value: &Expr,
        bits: u32,
        edge: Option<Edge>,
        block: usize,
    ) -> Vec<(Edge, Test)> {
        let found = self.comparisons[usize::from(bits == 64)].get_or_init(|| {
            let mut found: FxHashMap<_, Vec<_>> = FxHashMap::default();
            for edge in self.only_edges() {
                for test in self.compared_on(edge) {
                    let value = self.source(low(&test.lhs, bits), bits as u8);
                    found.entry(value).or_default().push((edge, test));
                }
            }
            found
        });
        let here = edge.into_iter().flat_map(|edge| {
            let tests = self.compared_on(edge).into_iter();
            tests
                .filter(|test| self.source(low(&test.lhs, bits), bits as u8) == *value)
                .map(move |test| (edge, test))
        });
        here.chain(self.above(found.get(value), block).cloned())
            .collect()
    }

    /// The comparisons that hold where `edge` is taken, each with either operand first.
    fn compared_on(&self, edge: Edge) -> Vec<Test> {
        let mut held = Vec::new();
        let mut next = self.branch(&self.ssa.ir, edge.0, edge.1);
        while let Some(test) = next {
            next = chosen(&test).map(|(compared, arm)| {
                held.push(compared);
                arm
            });
            held.push(test);
        }
        let swapped: Vec<Test> = held.iter().cloned().filter_map(swapped).collect();
        held.extend(swapped);
        held
    }

    /// `test` between the values its operands were first given.
    fn settled(&self, test: &Test) -> Test {
        let (cond, width, lhs, rhs) = compared(test.cond, test.width, &test.lhs, &test.rhs)
            .unwrap_or((test.cond, test.width, &test.lhs, &test.rhs));
        Test {
            at: None,
            cond,
            width,
            lhs: self.source(lhs, width),
            rhs: self.source(rhs, width),
        }
    }

    /// What the low `width` bits of `expr` are the low bits of.
    pub(super) fn source<'e>(&'e self, mut expr: &'e Expr, width: u8) -> Expr {
        let bits = mask(u32::from(width));
        let mut kept = expr;
        loop {
            match expr {
                Expr::Const(value, _) => return Expr::number(value & bits),
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                    ..
                } if matches!(rhs.as_ref(), Expr::Const(mask, _) if mask & bits == bits) => {
                    expr = lhs;
                }
                Expr::Reg { index, width: read } if *read >= width => {
                    kept = expr;
                    match self.assigned.get(index) {
                        Some((value, written)) if *written >= width => expr = value,
                        _ => return Expr::reg(*index, 64),
                    }
                }
                _ => {
                    return match kept {
                        Expr::Reg { index, width: read } if *read >= width => Expr::reg(*index, 64),
                        _ => expr.clone(),
                    };
                }
            }
        }
    }
}

/// Where `test` compares a choice with zero and only one arm can meet it: the comparison
/// that chooses that arm, and `test` of the arm.
fn chosen(test: &Test) -> Option<(Test, Test)> {
    let Select {
        cond,
        width,
        lhs,
        rhs,
        then,
        els,
    } = test.lhs.as_select()?;
    if !matches!(test.cond, Cond::Eq | Cond::Ne) || !matches!(test.rhs, Expr::Const(0, _)) {
        return None;
    }
    let may = |arm: &Expr| match arm {
        Expr::Const(value, _) => {
            (value & mask(u32::from(test.width)) == 0) == (test.cond == Cond::Eq)
        }
        _ => true,
    };
    let (cond, arm) = match (may(then), may(els)) {
        (true, false) => (*cond, then),
        (false, true) => (cond.invert(), els),
        _ => return None,
    };
    let compared = Test {
        at: None,
        cond,
        width: *width,
        lhs: lhs.clone(),
        rhs: rhs.clone(),
    };
    let arm = Test {
        lhs: arm.clone(),
        ..test.clone()
    };
    Some((compared, arm))
}

fn swapped(test: Test) -> Option<Test> {
    Some(Test {
        cond: test.cond.swap()?,
        lhs: test.rhs,
        rhs: test.lhs,
        ..test
    })
}

/// Whether `other` holds of any two values `cond` holds of.
fn implies(cond: Cond, other: Cond) -> bool {
    cond == other
        || matches!(
            (cond, other),
            (Cond::Eq, Cond::Le | Cond::Ge | Cond::Ls | Cond::Cs)
                | (Cond::Lt, Cond::Le | Cond::Ne)
                | (Cond::Gt, Cond::Ge | Cond::Ne)
                | (Cond::Cc, Cond::Ls | Cond::Ne)
                | (Cond::Hi, Cond::Cs | Cond::Ne)
        )
}

#[cfg(test)]
mod tests;
