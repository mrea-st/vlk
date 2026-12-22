//! Undefined values in statements other than assignments, read there through registers.

use std::collections::BTreeSet;

use vlk_ir::ir::{Block, Expr, RegRef, Stmt};

use super::Application;
use super::run::{observable, same_kind};
use super::side::undefined_count;
use crate::smt::validate::{expressions, expressions_mut, registers_read};

/// Why an application with such a statement is not checked where [`assigned`] does not
/// have it proved.
pub(super) const HANDED_ON: &str =
    "a statement other than an assignment hands on an undefined value";

/// `application` with each operand that has an undefined value on either side, in a
/// statement other than an assignment, assigned to a register before the statement on both
/// sides and read from it. The assignments then pair as any two of one place do. None when
/// there is no such operand, or the statements it is in do not pair.
pub(super) fn assigned(application: &Application) -> Option<Application> {
    let undefined = |stmt: &Stmt| {
        observable(stmt)
            && expressions(stmt)
                .into_iter()
                .any(|expr| undefined_count(expr) > 0)
    };
    let sides = [&application.before, &application.after];
    let mut registers = BTreeSet::new();
    let mut found = false;
    for stmt in sides.into_iter().flatten().flat_map(|block| &block.stmts) {
        found |= undefined(stmt);
        for expr in expressions(stmt) {
            registers_read(expr, &mut registers);
        }
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            registers.insert(register);
        });
    }
    if !found {
        return None;
    }
    let first = registers.last().map_or(0, |register| register + 1);
    let mut assigned = application.clone();
    assigned.scratch_reads.clear();
    for (index, (old, new)) in application
        .before
        .iter()
        .zip(&application.after)
        .enumerate()
    {
        let paired = |block: &Block| -> Vec<usize> {
            (0..block.stmts.len())
                .filter(|&at| observable(&block.stmts[at]))
                .collect()
        };
        let (at_old, at_new) = (paired(old), paired(new));
        if at_old.len() != at_new.len() {
            return None;
        }
        // The operands of each pair to assign, by where they stand.
        let mut moved: [Vec<(usize, Vec<(usize, u16)>)>; 2] = [Vec::new(), Vec::new()];
        let mut next = first;
        for (&at_old, &at_new) in at_old.iter().zip(&at_new) {
            let (a, b) = (&old.stmts[at_old], &new.stmts[at_new]);
            if !undefined(a) && !undefined(b) {
                continue;
            }
            let (x, y) = (expressions(a), expressions(b));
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
            let mut stmts = Vec::new();
            for (at, mut stmt) in std::mem::take(&mut block.stmts).into_iter().enumerate() {
                if let Some((_, operands)) = moved.next_if(|(moved, _)| *moved == at) {
                    let origin = stmt.origin();
                    let mut values = expressions_mut(&mut stmt);
                    for (operand, register) in operands {
                        let value = std::mem::replace(values[operand], Expr::reg(register, 64));
                        stmts.push(Stmt::Assign {
                            at: origin,
                            dest: RegRef {
                                index: register,
                                width: 64,
                            },
                            value,
                        });
                    }
                }
                // Scratch a call passes by is named by where the call stands.
                if original && let Some(scratch) = application.scratch_reads.get(&(start, at)) {
                    let place = (start, stmts.len());
                    assigned.scratch_reads.insert(place, scratch.clone());
                }
                stmts.push(stmt);
            }
            block.stmts = stmts;
        }
    }
    Some(assigned)
}
