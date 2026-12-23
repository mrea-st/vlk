//! Tests at the end of a loop that already hold where the loop is entered, so that the
//! loop can be written with its test first.

use rustc_hash::{FxHashMap, FxHashSet};

use super::counters::compared;
use crate::ssa::ranges::{Ranges, decide};
use crate::ssa::{ENTRY, Ssa};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, Operation, StmtKind};

/// A branch taken where `cond` holds of the low `width` bits of its operands.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Test {
    pub at: Option<u64>,
    pub cond: Cond,
    pub width: u8,
    pub lhs: Expr,
    pub rhs: Expr,
}

/// The tests that end a pass of a loop and hold wherever the loop is entered, as they let
/// it go on, each with the branches that lead into the loop exactly where it holds.
#[must_use]
pub fn held_on_entry(ir: &FunctionIr) -> FxHashMap<Test, Vec<Test>> {
    let Some(ssa) = crate::ssa::build(ir) else {
        return FxHashMap::default();
    };
    let values = Values::of(ir, &ssa);
    let mut found: FxHashMap<Test, Option<Vec<Test>>> = FxHashMap::default();
    for block in 0..ir.blocks.len() {
        for &header in &ssa.cfg.successors[block] {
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

struct Values<'a> {
    ir: &'a FunctionIr,
    ssa: &'a Ssa,
    ranges: Ranges<'a>,
    starts: FxHashMap<u64, usize>,
    /// The block each value but those of the entry is defined in.
    blocks: FxHashMap<u16, usize>,
    assigned: FxHashMap<u16, (&'a Expr, u8)>,
}

impl<'a> Values<'a> {
    fn of(ir: &'a FunctionIr, ssa: &'a Ssa) -> Self {
        let mut blocks = FxHashMap::default();
        let mut assigned = FxHashMap::default();
        for (block, contents) in ssa.ir.blocks.iter().enumerate() {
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
            starts: vlk_ir::ir::cfg::index(&ssa.ir.blocks),
            blocks,
            assigned,
        }
    }

    fn dominates(&self, one: usize, other: usize) -> bool {
        let dominators = self.ssa.cfg.dominators();
        dominators.reachable(other) && dominators.dominates(one, other)
    }

    /// The branch that ends block `from` of `ir`, as it goes to `to` only.
    fn branch(&self, ir: &FunctionIr, from: usize, to: usize) -> Option<Test> {
        let stmt = ir.blocks[from].stmts.last()?;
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
            at: stmt.origin(),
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
        let body = self.natural_loop(latch, header);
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

    fn natural_loop(&self, latch: usize, header: usize) -> FxHashSet<usize> {
        let mut body = FxHashSet::from_iter([header]);
        let mut pending = vec![latch];
        while let Some(block) = pending.pop() {
            if body.insert(block) {
                pending.extend(self.ssa.cfg.predecessors[block].iter().copied());
            }
        }
        body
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
        if vlk_ir::ir::visit::reads_memory(expr)
            || matches!(
                expr,
                Expr::Apply {
                    op: Operation::Undefined,
                    ..
                }
            )
        {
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
    fn holds(&self, test: &Test, from: usize, to: usize) -> Option<Vec<Test>> {
        let sought = self.settled(test);
        let mut held = [&test.lhs, &test.rhs]
            .map(|side| self.ranges.eval_on(side, from, to))
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .is_some_and(|facts| {
                decide(test.cond, facts[0], facts[1], u32::from(test.width)) == Some(true)
            });
        let mut same = Vec::new();
        let mut edge = Some((from, to));
        let mut block = from;
        loop {
            if let Some((from, to)) = edge
                && let Some(guard) = self.branch(&self.ssa.ir, from, to)
            {
                let known = self.settled(&guard);
                if let Some(known) = [Some(known.clone()), swapped(known)]
                    .into_iter()
                    .flatten()
                    .find(|known| {
                        (known.width, &known.lhs, &known.rhs)
                            == (sought.width, &sought.lhs, &sought.rhs)
                    })
                    && implies(known.cond, sought.cond)
                {
                    held = true;
                    if known.cond == sought.cond {
                        same.extend(self.branch(self.ir, from, to));
                    }
                }
            }
            let entered = block;
            edge = match self.ssa.predecessors[entered][..] {
                [from] if from != ENTRY => Some((from, entered)),
                _ => None,
            };
            match self.ssa.cfg.dominators().idom[entered] {
                Some(parent) if parent != entered => block = parent,
                _ => break,
            }
        }
        held.then_some(same)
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
    fn source<'e>(&'e self, mut expr: &'e Expr, width: u8) -> Expr {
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
