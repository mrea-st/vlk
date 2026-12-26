//! The two halves of an extended value where one is a variable and the other the
//! expression it was computed as: written alike, they are seen to be one value.

use super::sources::{Place, Sources};
use crate::passes::copies::{DEEPEST, expr_size, nodes};
use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::visit::{self, children, children_mut};
use vlk_ir::ir::{BinOp, Expr, ExtendedOp, FunctionIr, Operation, Select, Stmt, StmtKind};

pub fn join_halves(ir: &mut FunctionIr) {
    if vlk_arch::arch::x87_registers(ir.isa).is_empty()
        || !ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| stmt.operands().into_iter().any(reads_pairs))
    {
        return;
    }
    crate::observer::checked("passes::x87::join_halves", ir, |ir| {
        // A variable gives way to what it was computed from before, which ends.
        let mut growth = nodes(ir);
        while sweep(ir, &mut growth) {}
    });
}

fn reads_pairs(expr: &Expr) -> bool {
    pairs(expr).is_some() || children(expr).into_iter().any(reads_pairs)
}

/// The arguments of an operation on extended values, two for each.
fn pairs(expr: &Expr) -> Option<&Vec<Expr>> {
    match expr {
        Expr::Apply {
            op: Operation::RoundExtended(_) | Operation::LongDouble,
            args,
        } => Some(args),
        Expr::Apply {
            op: Operation::Extended(op),
            args,
        } if !matches!(op, ExtendedOp::IntegerSignificand | ExtendedOp::IntegerTop) => Some(args),
        _ => None,
    }
}

/// The other half of the value `half` is one of.
fn other(half: &Expr) -> Option<Expr> {
    match half {
        Expr::Apply { op, args } => {
            let op = match *op {
                Operation::ExtendSignificand { from, .. } => Operation::ExtendTop(from),
                Operation::ExtendTop(from) => Operation::ExtendSignificand { from, quiet: true },
                Operation::Extended(op) => Operation::Extended(match op {
                    ExtendedOp::Significand(op) => ExtendedOp::Top(op),
                    ExtendedOp::Top(op) => ExtendedOp::Significand(op),
                    ExtendedOp::IntegerSignificand => ExtendedOp::IntegerTop,
                    ExtendedOp::IntegerTop => ExtendedOp::IntegerSignificand,
                    _ => return None,
                }),
                _ => return None,
            };
            Some(Expr::apply(op, args.clone()))
        }
        Expr::Select(select) => {
            let Select {
                cond,
                width,
                lhs,
                rhs,
                then,
                els,
                ..
            } = &**select;
            Some(Expr::select(
                *cond,
                *width,
                lhs.clone(),
                rhs.clone(),
                other(then)?,
                other(els)?,
            ))
        }
        _ => None,
    }
}

/// Joins what it can from the first statement to the last, and tells whether it did.
/// `growth` is the number of nodes it may add: each half repeats the operands.
fn sweep(ir: &mut FunctionIr, growth: &mut usize) -> bool {
    let mut swept = false;
    let mut sources = Sources::of(ir);
    let mut totals = FxHashMap::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        count(stmt, &mut totals);
    }
    for block in 0..ir.code.blocks.len() {
        let mut position = 0;
        while position < ir.code.blocks[block].stmts.len() {
            let stmts = &ir.code.blocks[block].stmts;
            // The halves of one value read their operands together.
            let length = match (&stmts[position], stmts.get(position + 1)) {
                (
                    Stmt {
                        kind: StmtKind::Assign { value, .. },
                        ..
                    },
                    Some(Stmt {
                        kind: StmtKind::Assign { value: next, .. },
                        ..
                    }),
                ) if other(value).as_ref() == Some(next) => 2,
                _ => 1,
            };
            let mut here = FxHashMap::default();
            for stmt in &stmts[position..position + length] {
                count(stmt, &mut here);
            }
            let whole = |register: RegisterIndex| here.get(&register) == totals.get(&register);
            let before = *growth;
            let mut changed: Vec<Stmt> = stmts[position..position + length].to_vec();
            let mut any = false;
            for (offset, stmt) in changed.iter_mut().enumerate() {
                let at = (block, position + offset);
                for operand in stmt.operands_mut() {
                    any |= join(operand, &sources, &whole, growth, at, ir);
                }
            }
            // The first half may write what the second is computed from: then both stay.
            if let [
                Stmt {
                    kind: StmtKind::Assign { value, .. },
                    ..
                },
                Stmt {
                    kind: StmtKind::Assign { value: next, .. },
                    ..
                },
            ] = changed.as_slice()
                && other(value).as_ref() != Some(next)
            {
                *growth = before;
                any = false;
            }
            if any {
                for (register, count) in here {
                    *totals.entry(register).or_default() -= count;
                }
                for stmt in &changed {
                    count(stmt, &mut totals);
                    if let StmtKind::Assign { dest, value } = &stmt.kind
                        && let Some(definition) = sources.single.get_mut(&dest.index)
                    {
                        definition.value = value.clone();
                    }
                }
                ir.code.blocks[block]
                    .stmts
                    .splice(position..position + length, changed);
                swept = true;
                continue;
            }
            position += length;
        }
    }
    swept
}

fn count(stmt: &Stmt, counts: &mut FxHashMap<RegisterIndex, usize>) {
    fn within(expr: &Expr, counts: &mut FxHashMap<RegisterIndex, usize>) {
        if let Expr::Reg { index, .. } = expr {
            *counts.entry(*index).or_default() += 1;
        }
        for child in children(expr) {
            within(child, counts);
        }
    }
    for operand in stmt.operands() {
        within(operand, counts);
    }
}

fn join(
    expr: &mut Expr,
    sources: &Sources,
    whole: &dyn Fn(RegisterIndex) -> bool,
    growth: &mut usize,
    at: Place,
    ir: &FunctionIr,
) -> bool {
    let mut changed = false;
    if pairs(expr).is_some()
        && let Expr::Apply { args, .. } = expr
    {
        for index in (0..args.len()).step_by(2) {
            if let Some([low, high]) = uncopied(&args[index], &args[index + 1], sources, at, ir) {
                args[index] = low;
                args[index + 1] = high;
                changed = true;
                continue;
            }
            let Some(joined) = joined(&args[index], &args[index + 1], sources, whole, at, ir)
            else {
                continue;
            };
            let before = &args[index..index + 2];
            // What nothing else reads moves here.
            let moved = before
                .iter()
                .all(|half| !visit::reads_any(half, |register| !whole(register)));
            let added = if moved {
                0
            } else {
                let size = |halves: &[Expr]| halves.iter().map(expr_size).sum::<usize>();
                size(&joined).saturating_sub(size(before))
            };
            if added <= *growth && !joined.iter().any(|half| visit::deeper_than(half, DEEPEST)) {
                *growth -= added;
                let [low, high] = joined;
                args[index] = low;
                args[index + 1] = high;
                changed = true;
            }
        }
    }
    for child in children_mut(expr) {
        changed |= join(child, sources, whole, growth, at, ir);
    }
    changed
}

/// The halves with what each was copied from in its place: where only one was copied,
/// the other names the value they belong to.
fn uncopied(
    low: &Expr,
    high: &Expr,
    sources: &Sources,
    at: Place,
    ir: &FunctionIr,
) -> Option<[Expr; 2]> {
    let source = |half: &Expr| {
        let (_, value) = defined(half, sources, at, ir)?;
        matches!(value, Expr::Reg { width: 64, .. }).then(|| value.clone())
    };
    let copied = |half: &Expr| {
        matches!(half, Expr::Reg { index, .. } if sources.single.get(index)
            .is_some_and(|definition| matches!(definition.value, Expr::Reg { .. })))
    };
    match (source(low), source(high)) {
        (Some(low), Some(high)) => Some([low, high]),
        (Some(source), None) if !copied(high) => Some([source, high.clone()]),
        (None, Some(source)) if !copied(low) => Some([low.clone(), source]),
        _ => None,
    }
}

/// The variable `expr` is, and what it was computed as, where that is still the same.
fn defined<'a>(
    expr: &Expr,
    sources: &'a Sources,
    at: Place,
    ir: &FunctionIr,
) -> Option<(RegisterIndex, &'a Expr)> {
    let Expr::Reg { index, width: 64 } = expr else {
        return None;
    };
    let definition = sources.single.get(index)?;
    let value = &definition.value;
    (definition.dest.width == 64
        && sources.unchanged(ir, std::slice::from_ref(value), definition.at, at))
    .then_some((*index, value))
}

fn joined(
    low: &Expr,
    high: &Expr,
    sources: &Sources,
    whole: &dyn Fn(RegisterIndex) -> bool,
    at: Place,
    ir: &FunctionIr,
) -> Option<[Expr; 2]> {
    // A change of the sign is made on the top half alone.
    if let Expr::Bin {
        op: op @ (BinOp::Xor | BinOp::And),
        width,
        lhs,
        rhs,
        ..
    } = high
        && matches!(rhs.as_ref(), Expr::Const(0x8000 | 0x7fff, _))
    {
        let [low, high] = joined(low, lhs, sources, whole, at, ir)?;
        return Some([low, Expr::op(*op, *width, high, rhs.as_ref().clone())]);
    }
    let defined = |half| defined(half, sources, at, ir);
    let values = match (defined(low), defined(high)) {
        (Some((low, significand)), Some((high, top))) if whole(low) && whole(high) => {
            [significand.clone(), top.clone()]
        }
        (Some((_, significand)), None) => [significand.clone(), high.clone()],
        (None, Some((_, top))) => [low.clone(), top.clone()],
        _ => return None,
    };
    (other(&values[0]).as_ref() == Some(&values[1])).then_some(values)
}

#[cfg(test)]
mod tests;
