//! Undefined values in statements other than assignments, read there through registers.

use std::collections::BTreeSet;

use vlk_ir::ir::{Block, Expr, Operation, RegRef, Stmt, StmtKind};

use super::Application;
use super::run::{observable, same_kind};
use super::side::undefined_count;
use crate::boundary::returned_values;
use crate::registers_read;

/// Why a refutation of a rewrite of such a statement may be of a right one.
pub(super) const HANDED_ON: &str =
    "a statement other than an assignment hands on an undefined value";

/// Whether a statement of `blocks` other than an assignment applies the undefined value.
pub(super) fn handed_on(blocks: &[Block]) -> bool {
    blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(applies_undefined)
}

fn applies_undefined(stmt: &Stmt) -> bool {
    observable(stmt)
        && stmt
            .operands()
            .into_iter()
            .any(|expr| undefined_count(expr) > 0)
}

/// The operands of `stmt`, of a return each value it hands back.
fn operands(stmt: &Stmt) -> Vec<&Expr> {
    let operands = stmt.operands().into_iter();
    operands.flat_map(returned_values).collect()
}

fn operands_mut(stmt: &mut Stmt) -> Vec<&mut Expr> {
    let operands = stmt.operands_mut().into_iter();
    operands
        .flat_map(|expr| match expr {
            Expr::Apply {
                op: Operation::Results,
                args,
            } => args.iter_mut().collect(),
            expr => vec![expr],
        })
        .collect()
}

/// `application` with each operand that has an undefined value on either side, in a
/// statement other than an assignment, assigned to a register before the statement on both
/// sides and read from it. The assignments then pair as any two of one place do. Where one
/// side of a block has more stores, those without such an operand are left out. None when there
/// is no such operand, or the statements it is in do not pair.
pub(super) fn assigned(application: &Application) -> Option<Application> {
    let sides = [&application.before, &application.after];
    let mut registers = BTreeSet::new();
    let mut found = false;
    for stmt in sides.into_iter().flatten().flat_map(|block| &block.stmts) {
        found |= applies_undefined(stmt);
        for expr in stmt.operands() {
            registers_read(expr, &mut registers);
        }
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            registers.insert(register);
        });
    }
    if !found {
        return None;
    }
    let first = registers
        .last()
        .map_or(Some(0), |register| register.checked_add(1))?;
    let mut assigned = application.clone();
    assigned.scratch_reads.clear();
    for (index, (old, new)) in application
        .before
        .iter()
        .zip(&application.after)
        .enumerate()
    {
        let paired = |block: &Block, stores: bool| -> Vec<usize> {
            let pairs = |stmt: &Stmt| {
                observable(stmt)
                    && (stores
                        || !matches!(stmt.kind, StmtKind::Store { .. })
                        || applies_undefined(stmt))
            };
            (0..block.stmts.len())
                .filter(|&at| pairs(&block.stmts[at]))
                .collect()
        };
        let (mut at_old, mut at_new) = (paired(old, true), paired(new, true));
        if at_old.len() != at_new.len() {
            (at_old, at_new) = (paired(old, false), paired(new, false));
        }
        if at_old.len() != at_new.len() {
            return None;
        }
        // The operands of each pair to assign, by where they stand.
        let mut moved = [Vec::new(), Vec::new()];
        let mut next = first;
        for (&at_old, &at_new) in at_old.iter().zip(&at_new) {
            let (a, b) = (&old.stmts[at_old], &new.stmts[at_new]);
            if !applies_undefined(a) && !applies_undefined(b) {
                continue;
            }
            let [x, y] = [a, b].map(operands);
            if !same_kind(a, b) || x.len() != y.len() {
                return None;
            }
            let mut operands = Vec::new();
            for (operand, (x, y)) in x.into_iter().zip(y).enumerate() {
                if undefined_count(x) + undefined_count(y) > 0 {
                    operands.push((operand, next));
                    next = next.checked_add(1)?;
                }
            }
            moved[0].push((at_old, operands.clone()));
            moved[1].push((at_new, operands));
        }
        let [before, after] = moved.map(|moved| moved.into_iter().peekable());
        let start = old.start;
        for ((block, mut moved), original) in [
            (&mut assigned.before[index], before),
            (&mut assigned.after[index], after),
        ]
        .into_iter()
        .zip([true, false])
        {
            let mut offsets = assigned.frames.as_mut().map(|frames| {
                let side = if original {
                    &mut frames.before
                } else {
                    &mut frames.after
                };
                let given = std::mem::take(&mut side[index]);
                (&mut side[index], given)
            });
            let mut stmts = Vec::new();
            for (at, mut stmt) in std::mem::take(&mut block.stmts).into_iter().enumerate() {
                if let Some((_, operands)) = moved.next_if(|(moved, _)| *moved == at) {
                    let origin = stmt.at;
                    let mut values = operands_mut(&mut stmt);
                    for (operand, register) in operands {
                        let value =
                            std::mem::replace(&mut *values[operand], Expr::reg(register, 64));
                        stmts.push(Stmt {
                            at: origin,
                            kind: StmtKind::Assign {
                                dest: RegRef {
                                    index: register,
                                    width: 64,
                                },
                                value,
                            },
                        });
                    }
                }
                // Scratch a call passes by is named by where the call stands.
                if original && let Some(scratch) = application.scratch_reads.get(&(start, at)) {
                    let place = (start, stmts.len());
                    assigned.scratch_reads.insert(place, scratch.clone());
                }
                stmts.push(stmt);
                // An assignment before the statement leaves the stack pointer where it is.
                if let Some((offsets, given)) = &mut offsets {
                    offsets.resize(stmts.len(), given[at]);
                }
            }
            block.stmts = stmts;
        }
    }
    Some(assigned)
}
