//! Stores that write apart from one another may be made in any order.

use vlk_ir::ir::{BinOp, Block, Expr, Stmt};

use super::Application;
use super::run::observable;

/// `application` with each run of stores the rewritten side makes in an
/// order of its own put in the original's, when the stores commute and
/// store the original's values.
pub(super) fn stores_in_order(application: &Application) -> Option<Application> {
    let mut ordered = application.clone();
    let mut changed = false;
    for (old, new) in application.before.iter().zip(&mut ordered.after) {
        changed |= follow(old, new, application.pointer_bits());
    }
    changed.then_some(ordered)
}

fn follow(old: &Block, new: &mut Block, pointer_bits: u32) -> bool {
    let old: Vec<&Stmt> = old.stmts.iter().filter(|stmt| observable(stmt)).collect();
    // Stores pair by position only between blocks that make as many.
    if new.stmts.iter().filter(|stmt| observable(stmt)).count() != old.len() {
        return false;
    }
    let mut changed = false;
    let mut seen = 0;
    let mut start = 0;
    while start < new.stmts.len() {
        let end = start
            + new.stmts[start..]
                .iter()
                .take_while(|stmt| matches!(stmt, Stmt::Store { .. }))
                .count();
        if end > start + 1
            && commute(&new.stmts[start..end], pointer_bits)
            && let Some(original) = old.get(seen..seen + (end - start))
            && let Some(order) = matching(original, &new.stmts[start..end])
        {
            let run: Vec<Stmt> = order
                .iter()
                .map(|&at| new.stmts[start + at].clone())
                .collect();
            if run[..] != new.stmts[start..end] {
                new.stmts.splice(start..end, run);
                changed = true;
            }
        }
        let next = end.max(start + 1);
        seen += new.stmts[start..next]
            .iter()
            .filter(|stmt| observable(stmt))
            .count();
        start = next;
    }
    changed
}

/// For each original store in turn, a rewritten store of the same value
/// and width: of several, the first not yet taken.
fn matching(original: &[&Stmt], run: &[Stmt]) -> Option<Vec<usize>> {
    let key = |stmt: &Stmt| match stmt {
        Stmt::Store { value, width, .. } => Some((value.clone(), *width)),
        _ => None,
    };
    let keys: Vec<_> = run.iter().map(key).collect::<Option<_>>()?;
    let mut taken = vec![false; run.len()];
    let mut order = Vec::with_capacity(run.len());
    for stmt in original {
        let wanted = key(stmt)?;
        let at = (0..keys.len()).find(|&at| !taken[at] && keys[at] == wanted)?;
        taken[at] = true;
        order.push(at);
    }
    Some(order)
}

/// Whether the stores of `run` write apart at constant offsets from one
/// register, all in one turn of the address space, and store values that read no memory.
fn commute(run: &[Stmt], pointer_bits: u32) -> bool {
    let mut base = None;
    let mut spans = Vec::with_capacity(run.len());
    for stmt in run {
        let Stmt::Store {
            addr, value, width, ..
        } = stmt
        else {
            return false;
        };
        let Some((register, offset)) = place(addr) else {
            return false;
        };
        if *base.get_or_insert(register) != register || reads_memory(value) {
            return false;
        }
        spans.push((i128::from(offset), i128::from(offset) + i128::from(*width)));
    }
    spans.sort_unstable();
    spans.windows(2).all(|pair| pair[0].1 <= pair[1].0)
        && spans
            .first()
            .zip(spans.last())
            .is_none_or(|(first, last)| last.1 - first.0 <= 1 << pointer_bits)
}

/// The register and the constant offset from it that `addr` is.
fn place(addr: &Expr) -> Option<(u16, i64)> {
    match addr {
        Expr::Reg { index, width: 64 } => Some((*index, 0)),
        Expr::Bin { op, lhs, rhs } => {
            let Expr::Const(delta) = rhs.as_ref() else {
                return None;
            };
            let (register, offset) = place(lhs)?;
            match op {
                BinOp::Add => Some((register, offset.checked_add(*delta as i64)?)),
                BinOp::Sub => Some((register, offset.checked_sub(*delta as i64)?)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn reads_memory(expr: &Expr) -> bool {
    matches!(expr, Expr::Load { .. })
        || vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(reads_memory)
}
