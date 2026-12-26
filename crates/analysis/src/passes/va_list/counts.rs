//! The register counts a list may hold at each place of a function: each block
//! runs once for every count it may be entered with, and a branch on the count
//! goes only where that count leads.

use std::collections::BTreeSet;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashMap;
use vlk_ir::ir::cfg::Cfg;
use vlk_ir::ir::frame::apart;
use vlk_ir::ir::memory::{MayWrite, may_write};
use vlk_ir::ir::semantics::{constant, holds, mask, sign_extend};
use vlk_ir::ir::va_list::{Arg, expansion, is_list_access};
use vlk_ir::ir::{Expr, FunctionIr, MachineInstruction, Origin, Stmt, StmtKind};

use super::{List, slot, takes_address};

pub(super) struct Counts<'a> {
    ir: &'a FunctionIr,
    classes: &'a [List],
    list: &'a List,
    /// Whether the code takes the address of the list, so that what does not
    /// name the list may write it.
    reached: bool,
    /// The counts each block may be entered with; none where the list has no count.
    entering: Vec<BTreeSet<i64>>,
}

/// What a run knows before a statement.
#[derive(Clone)]
struct Known {
    count: Option<i64>,
    registers: FxHashMap<RegisterIndex, u64>,
}

impl<'a> Counts<'a> {
    pub(super) fn of(ir: &'a FunctionIr, classes: &'a [List], class: usize) -> Self {
        let list = &classes[class];
        let mut counts = Self {
            ir,
            classes,
            list,
            reached: ir
                .code
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .filter(|stmt| !is_list_access(stmt))
                .any(|stmt| match &stmt.kind {
                    StmtKind::Store { addr, value, .. } => {
                        slot(addr, list.sp).is_none() && takes_address(addr, list)
                            || takes_address(value, list)
                    }
                    _ => stmt
                        .operands()
                        .into_iter()
                        .any(|expr| takes_address(expr, list)),
                }),
            entering: vec![BTreeSet::new(); ir.code.blocks.len()],
        };
        if list.offset().is_none() {
            return counts;
        }
        let cfg = Cfg::of(ir);
        let mut pending: Vec<(usize, i64)> =
            list.states().into_iter().map(|count| (0, count)).collect();
        while let Some((block, count)) = pending.pop() {
            if !counts.entering[block].insert(count) {
                continue;
            }
            let known = counts.run(block, ir.code.blocks[block].stmts.len(), count);
            let left = counts.possible(known.count);
            for next in counts.successors(&cfg, block, &known) {
                pending.extend(left.iter().map(|count| (next, *count)));
            }
        }
        counts
    }

    /// The counts the list may hold before the statement at `at`; none where
    /// it has no count or nothing leads there.
    pub(super) fn before(&self, (block, position): (usize, usize)) -> Vec<i64> {
        let found: BTreeSet<i64> = self.entering[block]
            .iter()
            .flat_map(|count| self.possible(self.run(block, position, *count).count))
            .collect();
        found.into_iter().collect()
    }

    fn possible(&self, count: Option<i64>) -> Vec<i64> {
        count.map_or_else(|| self.list.states(), |count| vec![count])
    }

    fn successors(&self, cfg: &Cfg, block: usize, known: &Known) -> Vec<usize> {
        if let Some(Stmt {
            kind:
                StmtKind::Brif {
                    cond,
                    width,
                    lhs,
                    rhs,
                    target,
                },
            ..
        }) = self.ir.code.blocks[block].stmts.last()
            && let (Some(lhs), Some(rhs)) = (self.value(lhs, known), self.value(rhs, known))
        {
            let next = if holds(*cond, lhs, rhs, u32::from(*width)) {
                cfg.index.get(target).copied()
            } else {
                Some(block + 1).filter(|next| *next < self.ir.code.blocks.len())
            };
            return next.into_iter().collect();
        }
        cfg.successors[block].to_vec()
    }

    fn run(&self, block: usize, until: usize, count: i64) -> Known {
        let mut known = Known {
            count: Some(count),
            registers: FxHashMap::default(),
        };
        for stmt in &self.ir.code.blocks[block].stmts[..until] {
            self.step(stmt, &mut known);
        }
        known
    }

    /// The bytes of the count.
    fn field(&self) -> Option<(i64, u8)> {
        Some((
            self.list.offset()?,
            self.list.layout.list.descriptor().counter,
        ))
    }

    fn value(&self, expr: &Expr, known: &Known) -> Option<u64> {
        let register = |register| Some((*known.registers.get(&register)?, Origin::Number));
        let field = |load: &Expr| {
            let Expr::Load {
                addr,
                width,
                signed,
            } = load
            else {
                return None;
            };
            if self.field()? != (slot(addr, self.list.sp)?, *width) {
                return None;
            }
            let Expr::Const(value, origin) = self.list.counter(known.count?) else {
                return None;
            };
            let value = if *signed {
                sign_extend(value, u32::from(*width) * 8) as u64
            } else {
                value
            };
            Some((value, origin))
        };
        Some(constant(expr, &register, &field)?.0)
    }

    fn step(&self, stmt: &Stmt, known: &mut Known) {
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                let value = self.value(value, known).filter(|_| dest.width >= 32);
                known.registers.remove(&dest.index);
                if let Some(value) = value {
                    let value = value & mask(u32::from(dest.width));
                    known.registers.insert(dest.index, value);
                }
            }
            StmtKind::Store {
                addr, value, width, ..
            } => match slot(addr, self.list.sp) {
                Some(at) if Some((at, *width)) == self.field() => {
                    let stored = self
                        .value(value, known)
                        .map(|value| Expr::number(value & mask(u32::from(*width) * 8)));
                    known.count = self
                        .list
                        .states()
                        .into_iter()
                        .find(|count| stored.as_ref() == Some(&self.list.counter(*count)));
                }
                Some(at) => {
                    if self
                        .field()
                        .is_some_and(|field| !apart(field, (at, *width)))
                    {
                        known.count = None;
                    }
                }
                None if self.reached => known.count = None,
                None => {}
            },
            StmtKind::Machine {
                instruction:
                    MachineInstruction::VaStart(_)
                    | MachineInstruction::VaCopy(_)
                    | MachineInstruction::VaEnd(_),
                ..
            } => {
                for store in expansion(stmt, self.ir.big_endian).into_iter().flatten() {
                    self.step(&store, known);
                }
            }
            StmtKind::Machine {
                instruction: MachineInstruction::VaArg(arg),
                inputs,
                ..
            } => {
                let from = inputs.first().and_then(|list| slot(list, self.list.sp));
                if from == Some(self.list.base) {
                    known.count = known.count.and_then(|count| self.taken(*arg, count));
                }
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    known.registers.remove(&register);
                });
            }
            _ => {
                if self.reached && !matches!(may_write(stmt), MayWrite::Nothing) {
                    known.count = None;
                }
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    known.registers.remove(&register);
                });
            }
        }
    }

    /// The count after `arg` where it was `count`.
    fn taken(&self, arg: Arg, count: i64) -> Option<i64> {
        let pairs = self.classes.iter().any(|class| class.pair);
        let class = self.classes.iter().find(|class| {
            class.floating == arg.float && class.pair == (pairs && !arg.float && arg.width == 8)
        })?;
        Some(if class.offset() == self.list.offset() {
            class.after(count)
        } else {
            count
        })
    }
}
