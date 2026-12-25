//! Branches on what a list holds that make no difference: a compiler may give
//! the arguments in registers and those past them a loop of their own, which
//! are the same once each takes its argument with `va_arg`.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::cfg::{Cfg, Liveness, runs_on};
use vlk_ir::ir::visit::rename_registers;
use vlk_ir::ir::{Cond, Expr, FunctionIr, Stmt, StmtKind};

use super::{List, reads_slots};

/// Drops each branch on a field of `list` whose two ways do the same.
pub(super) fn join(ir: &mut FunctionIr, list: &List) {
    let fields = list.fields();
    while drop_branch(ir, list.sp, &fields) {}
}

/// Drops one such branch, if there is any.
fn drop_branch(ir: &mut FunctionIr, sp: RegisterIndex, fields: &[(i64, u8)]) -> bool {
    let cfg = Cfg::of(ir);
    let mut reached = cfg.reached().iter();
    ir.code.blocks.retain(|_| reached.next() == Some(&true));
    if (0..ir.code.blocks.len()).all(|block| on_field(ir, block, sp, fields).is_none()) {
        return false;
    }
    join_chains(ir);
    let (cfg, liveness) = (Cfg::of(ir), Liveness::of(ir));
    let found = (0..ir.code.blocks.len()).find(|block| {
        let mut ways = Ways {
            ir,
            cfg: &cfg,
            liveness: &liveness,
            sp,
            fields,
            assumed: FxHashSet::default(),
        };
        ways.branch(*block)
            .is_some_and(|(taken, next)| ways.same(taken, next))
    });
    if let Some(block) = found {
        ir.code.blocks[block].stmts.pop();
    }
    found.is_some()
}

/// Makes one block of those that only follow each other, as two ways may take the same
/// arguments in blocks cut at other places.
fn join_chains(ir: &mut FunctionIr) {
    let cfg = Cfg::of(ir);
    let follows = |block: &usize| match cfg.predecessors[*block].as_slice() {
        [before] => cfg.successors[*before] == [*block],
        _ => false,
    };
    let starts: Vec<u64> = (0..ir.code.blocks.len())
        .filter(follows)
        .map(|block| ir.code.blocks[block].start)
        .collect();
    for start in starts {
        super::region::join_only_successor(ir, start);
    }
}

/// Where the branch on one of `fields` leads that ends `block`.
fn on_field(ir: &FunctionIr, block: usize, sp: RegisterIndex, fields: &[(i64, u8)]) -> Option<u64> {
    let stmt = ir.code.blocks[block].stmts.last()?;
    let StmtKind::Brif { target, .. } = &stmt.kind else {
        return None;
    };
    stmt.operands()
        .into_iter()
        .any(|expr| reads_slots(expr, sp, fields))
        .then_some(*target)
}

struct Ways<'a> {
    ir: &'a FunctionIr,
    cfg: &'a Cfg,
    liveness: &'a Liveness,
    sp: RegisterIndex,
    fields: &'a [(i64, u8)],
    /// The blocks that do the same if those compared after them do.
    assumed: FxHashSet<(usize, usize)>,
}

/// How a block ends.
enum End {
    To(usize),
    Branch {
        cond: Cond,
        width: u8,
        sides: [Expr; 2],
        taken: usize,
        next: usize,
    },
    Out,
}

impl Ways<'_> {
    /// Where the block goes that ends with a branch on a field of the list.
    fn branch(&self, block: usize) -> Option<(usize, usize)> {
        let target = on_field(self.ir, block, self.sp, self.fields)?;
        let taken = *self.cfg.index.get(&target)?;
        (block + 1 < self.ir.code.blocks.len()).then_some((taken, block + 1))
    }

    /// The first block on the way from `block` that does more than go on.
    fn past_empty(&self, mut block: usize) -> usize {
        for _ in 0..self.ir.code.blocks.len() {
            match self.parts(block) {
                Some(([], End::To(next))) => block = next,
                _ => break,
            }
        }
        block
    }

    /// The blocks that do something on the way from `block`: itself, or the
    /// two that one with only such a branch goes to.
    fn from(&self, block: usize) -> Option<Vec<usize>> {
        let block = self.past_empty(block);
        let only = |block: usize| {
            self.branch(block)
                .filter(|_| self.ir.code.blocks[block].stmts.len() == 1)
        };
        let Some((taken, next)) = only(block) else {
            return Some(vec![block]);
        };
        let (taken, next) = (self.past_empty(taken), self.past_empty(next));
        (only(taken).is_none() && only(next).is_none()).then(|| vec![taken, next])
    }

    fn same(&mut self, one: usize, other: usize) -> bool {
        let (Some(ones), Some(others)) = (self.from(one), self.from(other)) else {
            return false;
        };
        ones.iter()
            .all(|one| others.iter().all(|other| self.blocks(*one, *other)))
    }

    fn blocks(&mut self, one: usize, other: usize) -> bool {
        if one == other || !self.assumed.insert((one, other)) {
            return true;
        }
        let (Some((stmts, end)), Some((others, other_end))) = (self.parts(one), self.parts(other))
        else {
            return false;
        };
        if stmts.len() != others.len() || self.cfg.unwinds[one] != self.cfg.unwinds[other] {
            return false;
        }
        // The registers of `other` that end with it, by those of `one`.
        let mut renamed: FxHashMap<RegisterIndex, RegisterIndex> = FxHashMap::default();
        for (stmt, theirs) in stmts.iter().zip(others) {
            let mut theirs = theirs.clone();
            for operand in theirs.operands_mut() {
                rename_registers(operand, &renamed);
            }
            let (mut written, mut written_there) = (Vec::new(), Vec::new());
            vlk_ir::ir::visit::for_each_write(stmt, |register| written.push(register));
            vlk_ir::ir::visit::for_each_write(&theirs, |register| written_there.push(register));
            if written.len() != written_there.len() {
                return false;
            }
            for (register, there) in written.into_iter().zip(written_there) {
                renamed.remove(&there);
                if register == there {
                    continue;
                }
                if self.liveness.leaves(one, register)
                    || self.liveness.leaves(other, there)
                    || self.liveness.unwound(one, 0..stmts.len(), register)
                    || self.liveness.unwound(other, 0..stmts.len(), there)
                    || self.mentions(other, register)
                {
                    return false;
                }
                renamed.insert(there, register);
            }
            match &mut theirs.kind {
                StmtKind::Assign { dest, .. } => {
                    dest.index = renamed.get(&dest.index).copied().unwrap_or(dest.index);
                }
                StmtKind::Machine { outputs, .. } => {
                    for dest in outputs {
                        dest.index = renamed.get(&dest.index).copied().unwrap_or(dest.index);
                    }
                }
                _ => {}
            }
            if stmt.kind != theirs.kind {
                return false;
            }
        }
        match (end, other_end) {
            (End::Out, End::Out) => true,
            (End::To(one), End::To(other)) => self.same(one, other),
            (
                End::Branch {
                    cond,
                    width,
                    sides,
                    taken,
                    next,
                },
                End::Branch {
                    cond: other_cond,
                    width: other_width,
                    sides: mut other_sides,
                    taken: other_taken,
                    next: other_next,
                },
            ) => {
                for side in &mut other_sides {
                    rename_registers(side, &renamed);
                }
                if width != other_width || sides != other_sides {
                    return false;
                }
                if cond == other_cond {
                    self.same(taken, other_taken) && self.same(next, other_next)
                } else {
                    cond == other_cond.invert()
                        && self.same(taken, other_next)
                        && self.same(next, other_taken)
                }
            }
            _ => false,
        }
    }

    fn mentions(&self, block: usize, register: RegisterIndex) -> bool {
        self.ir.code.blocks[block].stmts.iter().any(|stmt| {
            let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
            writes.contains(&register) || reads.contains(&register)
        })
    }

    /// The statements of a block before the branch that ends it, and its end.
    fn parts(&self, block: usize) -> Option<(&[Stmt], End)> {
        let stmts = self.ir.code.blocks[block].stmts.as_slice();
        let next = || Some(block + 1).filter(|next| *next < self.ir.code.blocks.len());
        let index = |target: &u64| self.cfg.index.get(target).copied();
        match stmts.last().map(|last| &last.kind) {
            Some(StmtKind::Br { target }) => {
                Some((&stmts[..stmts.len() - 1], End::To(index(target)?)))
            }
            Some(StmtKind::Brif {
                cond,
                width,
                lhs,
                rhs,
                target,
            }) => Some((
                &stmts[..stmts.len() - 1],
                End::Branch {
                    cond: *cond,
                    width: *width,
                    sides: [lhs.clone(), rhs.clone()],
                    taken: index(target)?,
                    next: next()?,
                },
            )),
            _ if self.cfg.successors[block].is_empty() => Some((stmts, End::Out)),
            _ if runs_on(stmts.last()) && self.cfg.successors[block] == [block + 1] => {
                Some((stmts, End::To(next()?)))
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests;
