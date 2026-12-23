//! Loop counters whose steps stay within the values of their signed type.

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::cfg::Cfg;
use vlk_ir::ir::semantics::{mask, sign_extend};
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, Stmt, StmtKind};

/// The register `stmt` adds one to, and the width it keeps of the sum,
/// when it does nothing else.
#[must_use]
pub fn step(stmt: &Stmt) -> Option<(u16, u32)> {
    let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
        return None;
    };
    let (sum, bits) = match value {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(kept, _) if *kept == mask(32)) => {
            (lhs.as_ref(), 32)
        }
        value => (value, 64),
    };
    let bits = bits.min(u32::from(dest.width));
    match sum {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(1, _))
            && matches!(lhs.as_ref(), Expr::Reg { index, width }
                if *index == dest.index && u32::from(*width) >= bits)
            && matches!(bits, 32 | 64) =>
        {
            Some((dest.index, bits))
        }
        _ => None,
    }
}

/// The steps of loop counters, by the instruction each comes from and the
/// register it steps, that never take the counter past the largest value
/// of its signed width: in each pass, a test before the step keeps the
/// counter below some value, or one after it lets the loop go on only
/// while the counter has not reached a bound the loop does not change and
/// the counter starts below.
#[must_use]
pub fn exact_steps(ir: &FunctionIr) -> FxHashSet<(u64, u16)> {
    let cfg = Cfg::of(ir);
    let loops = natural_loops(&cfg);
    let mut verdicts: FxHashMap<(u64, u16), bool> = FxHashMap::default();
    for (block, contents) in ir.blocks.iter().enumerate() {
        for (position, stmt) in contents.stmts.iter().enumerate() {
            let (Some(at), Some((register, bits))) = (stmt.at, step(stmt)) else {
                continue;
            };
            let counter = Counter {
                ir,
                cfg: &cfg,
                block,
                position,
                register,
                bits,
            };
            let exact = loops
                .iter()
                .filter(|(_, body)| body.contains(&block))
                .min_by_key(|(_, body)| body.len())
                .is_some_and(|(header, body)| counter.exact(*header, body));
            *verdicts.entry((at, register)).or_insert(true) &= exact;
        }
    }
    verdicts
        .into_iter()
        .filter_map(|(key, exact)| exact.then_some(key))
        .collect()
}

/// Each loop's header and the blocks of the loop.
pub(crate) fn natural_loops(cfg: &Cfg) -> Vec<(usize, FxHashSet<usize>)> {
    let dominators = cfg.dominators();
    (0..cfg.successors.len())
        .filter_map(|header| {
            let latches: Vec<usize> = cfg.predecessors[header]
                .iter()
                .copied()
                .filter(|latch| dominators.dominates(header, *latch))
                .collect();
            if latches.is_empty() {
                return None;
            }
            Some((header, loop_body(cfg, header, latches)))
        })
        .collect()
}

/// The blocks of the loop that `latches` close at `header`.
pub(crate) fn loop_body(cfg: &Cfg, header: usize, latches: Vec<usize>) -> FxHashSet<usize> {
    let mut body = FxHashSet::from_iter([header]);
    let mut pending = latches;
    while let Some(block) = pending.pop() {
        if body.insert(block) {
            pending.extend(cfg.predecessors[block].iter().copied());
        }
    }
    body
}

/// The test that ends a block, and the blocks it goes to: `taken` where the condition
/// holds of the low `width` bits of the operands.
struct Exit<'a> {
    cond: Cond,
    width: u32,
    lhs: &'a Expr,
    rhs: &'a Expr,
    taken: usize,
    next: usize,
}

/// What a compared operand holds: the counter, or another value.
#[derive(Clone, Copy, PartialEq)]
enum Side {
    Counter,
    Other,
}

struct Counter<'a> {
    ir: &'a FunctionIr,
    cfg: &'a Cfg,
    block: usize,
    position: usize,
    register: u16,
    bits: u32,
}

impl Counter<'_> {
    fn exact(&self, header: usize, body: &FxHashSet<usize>) -> bool {
        let writes: Vec<(usize, usize)> = body
            .iter()
            .flat_map(|block| {
                self.ir.blocks[*block]
                    .stmts
                    .iter()
                    .enumerate()
                    .filter(|(_, stmt)| {
                        vlk_ir::ir::visit::statement_writes_register(stmt, self.register)
                    })
                    .map(move |(position, _)| (*block, position))
            })
            .collect();
        writes == [(self.block, self.position)]
            && self.once_a_pass(header, body)
            && self.only_narrow_writes()
            && (self.tested_before(body) || self.tested_after(header, body))
    }

    /// Whether the step runs at most once between two entries to the header.
    fn once_a_pass(&self, header: usize, body: &FxHashSet<usize>) -> bool {
        if self.block == header {
            return true;
        }
        let mut seen = FxHashSet::default();
        let mut pending = self.cfg.successors[self.block].clone();
        while let Some(block) = pending.pop() {
            if block == self.block {
                return false;
            }
            if block != header && body.contains(&block) && seen.insert(block) {
                pending.extend(self.cfg.successors[block].iter().copied());
            }
        }
        true
    }

    /// Whether every write of the counter leaves no bits above its width.
    fn only_narrow_writes(&self) -> bool {
        let limit = mask(self.bits);
        self.ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, self.register))
            .all(|stmt| match &stmt.kind {
                StmtKind::Assign { dest, value, .. } => {
                    u32::from(dest.width) <= self.bits
                        || match value {
                            Expr::Const(value, _) => *value <= limit,
                            Expr::Bin {
                                op: BinOp::And,
                                rhs,
                                ..
                            } => matches!(rhs.as_ref(), Expr::Const(kept, _) if *kept <= limit),
                            _ => false,
                        }
                }
                _ => false,
            })
    }

    /// The test that ends `block`.
    fn test(&self, block: usize) -> Option<Exit<'_>> {
        let Some(Stmt {
            kind:
                StmtKind::Brif {
                    cond,
                    width,
                    lhs,
                    rhs,
                    target,
                    ..
                },
            ..
        }) = self.ir.blocks[block].stmts.last()
        else {
            return None;
        };
        let taken = self.cfg.index.get(target).copied()?;
        let next = block + 1;
        let (cond, width, lhs, rhs) = compared(*cond, *width, lhs, rhs)?;
        (next < self.ir.blocks.len()).then_some(Exit {
            cond,
            width: u32::from(width),
            lhs,
            rhs,
            taken,
            next,
        })
    }

    fn side(&self, expr: &Expr) -> Side {
        if matches!(expr, Expr::Reg { index, .. } if *index == self.register) {
            Side::Counter
        } else {
            Side::Other
        }
    }

    /// The condition that holds of the counter and `bound`, in that order,
    /// where the test of `block` goes to `to`.
    fn relation(&self, block: usize, to: usize) -> Option<(Cond, Expr)> {
        let Exit {
            cond,
            width,
            lhs,
            rhs,
            taken,
            next,
        } = self.test(block)?;
        if taken == next {
            return None;
        }
        let cond = if to == taken {
            cond
        } else if to == next {
            cond.invert()
        } else {
            return None;
        };
        match (self.side(lhs), self.side(rhs)) {
            (Side::Counter, Side::Other) => Some((cond, rhs.clone())),
            (Side::Other, Side::Counter) => Some((cond.swap()?, lhs.clone())),
            _ => None,
        }
        .filter(|(cond, bound)| {
            match cond {
                Cond::Lt => width == self.bits,
                // Values that agree in the counter's bits agree in all.
                Cond::Ne => width >= self.bits && narrow(bound, self.bits),
                _ => false,
            }
        })
    }

    /// Whether a test before the step in the same pass lets it run only
    /// with the counter below some value.
    fn tested_before(&self, body: &FxHashSet<usize>) -> bool {
        let dominators = self.cfg.dominators();
        body.iter().any(|&test| {
            test != self.block
                && dominators.dominates(test, self.block)
                && self.cfg.successors[test].iter().any(|&to| {
                    self.cfg.predecessors[to] == [test]
                        && dominators.dominates(to, self.block)
                        && self
                            .relation(test, to)
                            .is_some_and(|(cond, _)| cond == Cond::Lt)
                })
        })
    }

    /// Whether every way back to the header passes, after the step, a test
    /// that goes on only while the counter is below a bound or has not
    /// reached it, and the counter enters the loop below that bound.
    fn tested_after(&self, header: usize, body: &FxHashSet<usize>) -> bool {
        let dominators = self.cfg.dominators();
        let latches: Vec<usize> = self.cfg.predecessors[header]
            .iter()
            .copied()
            .filter(|latch| body.contains(latch))
            .collect();
        let mut bounds = Vec::new();
        for &latch in &latches {
            if !dominators.dominates(self.block, latch) {
                return false;
            }
            let Some(relation) = self.relation(latch, header) else {
                return false;
            };
            bounds.push(relation);
        }
        let Some((cond, bound)) = bounds.first().cloned() else {
            return false;
        };
        if bounds.iter().any(|other| *other != (cond, bound.clone())) {
            return false;
        }
        let Some(start) = self.entry_constant(header, body) else {
            return false;
        };
        let largest = (mask(self.bits) >> 1) as i64;
        match cond {
            Cond::Lt => start < largest,
            Cond::Ne => {
                self.invariant(&bound)
                    && self
                        .lowest(&bound, header, body)
                        .is_some_and(|lowest| start < lowest)
            }
            _ => false,
        }
    }

    /// The constant the counter holds on every entry to the loop, as a
    /// signed value of its width.
    fn entry_constant(&self, header: usize, body: &FxHashSet<usize>) -> Option<i64> {
        let mut found = None;
        for &entry in &self.cfg.predecessors[header] {
            if body.contains(&entry) {
                continue;
            }
            let value = self.reaching_constant(entry)?;
            if found.is_some_and(|found| found != value) {
                return None;
            }
            found = Some(value);
        }
        found
    }

    /// The constant last written to the counter on the way to the end of
    /// `block`, followed back through blocks with one predecessor.
    fn reaching_constant(&self, mut block: usize) -> Option<i64> {
        let mut seen = FxHashSet::default();
        while seen.insert(block) {
            for stmt in self.ir.blocks[block].stmts.iter().rev() {
                if !vlk_ir::ir::visit::statement_writes_register(stmt, self.register) {
                    continue;
                }
                let StmtKind::Assign {
                    value: Expr::Const(value, _),
                    ..
                } = &stmt.kind
                else {
                    return None;
                };
                return Some(sign_extend(*value & mask(self.bits), self.bits));
            }
            let [previous] = self.cfg.predecessors[block].as_slice() else {
                return None;
            };
            block = *previous;
        }
        None
    }

    /// Whether `bound` holds the same value everywhere: a constant, or a
    /// register nothing writes.
    fn invariant(&self, bound: &Expr) -> bool {
        match bound {
            Expr::Const(..) => true,
            Expr::Reg { index, .. } => !self
                .ir
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, *index)),
            _ => false,
        }
    }

    /// The least signed value `bound` can hold where the loop is entered,
    /// as the tests on the way there show.
    fn lowest(&self, bound: &Expr, header: usize, body: &FxHashSet<usize>) -> Option<i64> {
        if let Expr::Const(value, _) = bound {
            return Some(sign_extend(*value & mask(self.bits), self.bits));
        }
        let dominators = self.cfg.dominators();
        let mut lowest: Option<i64> = None;
        let mut block = header;
        while let Some(parent) = dominators.idom[block] {
            if !body.contains(&parent)
                && let Some(Exit {
                    cond,
                    width,
                    lhs,
                    rhs,
                    taken,
                    next,
                }) = self.test(parent)
                && width == self.bits
            {
                let toward = [taken, next].into_iter().find(|&to| {
                    to != parent
                        && self.cfg.predecessors[to] == [parent]
                        && (to == header || dominators.dominates(to, header))
                });
                let cond = match toward {
                    Some(to) if to == taken && taken != next => Some(cond),
                    Some(to) if to == next && taken != next => Some(cond.invert()),
                    _ => None,
                };
                let limit = match (cond, lhs == bound, rhs == bound, lhs, rhs) {
                    (Some(cond), true, false, _, Expr::Const(value, _)) => Some((cond, *value)),
                    (Some(cond), false, true, Expr::Const(value, _), _) => {
                        cond.swap().map(|cond| (cond, *value))
                    }
                    _ => None,
                };
                let value = |value: u64| sign_extend(value & mask(self.bits), self.bits);
                let least = match limit {
                    Some((Cond::Gt, limit)) => value(limit).checked_add(1),
                    Some((Cond::Ge, limit)) => Some(value(limit)),
                    _ => None,
                };
                if let Some(least) = least {
                    lowest = Some(lowest.map_or(least, |lowest| lowest.max(least)));
                }
            }
            block = parent;
        }
        lowest
    }
}

/// The comparison a test makes, seen through a flag it makes of one: a
/// test of whether `cond ? 1 : 0` is zero.
pub(super) fn compared<'e>(
    cond: Cond,
    width: u8,
    lhs: &'e Expr,
    rhs: &'e Expr,
) -> Option<(Cond, u8, &'e Expr, &'e Expr)> {
    let Expr::Select {
        cond: inner,
        width: inner_width,
        lhs: left,
        rhs: right,
        then,
        els,
        ..
    } = lhs
    else {
        return Some((cond, width, lhs, rhs));
    };
    let holds = match (then.as_ref(), els.as_ref(), rhs, cond) {
        (Expr::Const(1, _), Expr::Const(0, _), Expr::Const(0, _), Cond::Ne)
        | (Expr::Const(0, _), Expr::Const(1, _), Expr::Const(0, _), Cond::Eq) => true,
        (Expr::Const(1, _), Expr::Const(0, _), Expr::Const(0, _), Cond::Eq)
        | (Expr::Const(0, _), Expr::Const(1, _), Expr::Const(0, _), Cond::Ne) => false,
        _ => return None,
    };
    let inner = if holds { *inner } else { inner.invert() };
    Some((inner, *inner_width, left, right))
}

/// Whether `expr` holds no bits above the low `bits`.
fn narrow(expr: &Expr, bits: u32) -> bool {
    match expr {
        Expr::Const(value, _) => *value <= mask(bits),
        Expr::Reg { width, .. } => u32::from(*width) <= bits,
        _ => false,
    }
}

#[cfg(test)]
mod tests;
