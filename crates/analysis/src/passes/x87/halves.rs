//! The two halves of an extended value where one is a variable and the other the
//! expression it was computed as: written alike, they are seen to be one value.

use super::definitions::{Definitions, Place};
use rustc_hash::FxHashMap;
use vlk_ir::ir::visit::{children, children_mut};
use vlk_ir::ir::{BinOp, Expr, ExtendedOp, FunctionIr, Operation, Stmt, StmtKind};

/// The nodes an expression may grow to: each half repeats the operands.
const LARGEST: usize = 64;

/// The changes made to one function at most.
const ROUNDS: usize = 1000;

pub fn join_halves(ir: &mut FunctionIr) {
    if vlk_arch::arch::x87_registers(ir.isa).is_empty()
        || !ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| stmt.operands().into_iter().any(reads_pairs))
    {
        return;
    }
    crate::passes::checked("passes::x87::join_halves", ir, |ir| {
        let _ = (0..ROUNDS).all(|_| step(ir));
    });
}

fn reads_pairs(expr: &Expr) -> bool {
    pairs(expr).is_some() || children(expr).into_iter().any(reads_pairs)
}

/// The arguments of an operation on extended values, two for each.
fn pairs(expr: &Expr) -> Option<&Vec<Expr>> {
    match expr {
        Expr::Apply {
            op: Operation::RoundExtended(_) | Operation::LongDouble(2),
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
                Operation::ExtendSignificand(from) => Operation::ExtendTop(from),
                Operation::ExtendTop(from) => Operation::ExtendSignificand(from),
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
        Expr::Select {
            cond,
            lhs,
            rhs,
            then,
            els,
        } => Some(Expr::Select {
            cond: *cond,
            lhs: lhs.clone(),
            rhs: rhs.clone(),
            then: Box::new(other(then)?),
            els: Box::new(other(els)?),
        }),
        _ => None,
    }
}

fn step(ir: &mut FunctionIr) -> bool {
    let definitions = Definitions::of(ir);
    let mut totals = FxHashMap::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        count(stmt, &mut totals);
    }
    for block in 0..ir.blocks.len() {
        let mut position = 0;
        while position < ir.blocks[block].stmts.len() {
            let stmts = &ir.blocks[block].stmts;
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
            let whole = |register: u16| here.get(&register) == totals.get(&register);
            let mut changed: Vec<Stmt> = stmts[position..position + length].to_vec();
            let mut any = false;
            for (offset, stmt) in changed.iter_mut().enumerate() {
                let at = (block, position + offset);
                for operand in stmt.operands_mut() {
                    any |= join(operand, &definitions, &whole, at, ir);
                }
            }
            if any {
                // What was counted no longer holds.
                ir.blocks[block]
                    .stmts
                    .splice(position..position + length, changed);
                return true;
            }
            position += length;
        }
    }
    false
}

fn count(stmt: &Stmt, counts: &mut FxHashMap<u16, usize>) {
    fn within(expr: &Expr, counts: &mut FxHashMap<u16, usize>) {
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
    definitions: &Definitions,
    whole: &dyn Fn(u16) -> bool,
    at: Place,
    ir: &FunctionIr,
) -> bool {
    let mut changed = false;
    if pairs(expr).is_some()
        && let Expr::Apply { args, .. } = expr
    {
        for index in (0..args.len()).step_by(2) {
            if let Some([low, high]) = uncopied(&args[index], &args[index + 1], definitions, at, ir)
            {
                args[index] = low;
                args[index + 1] = high;
                changed = true;
                continue;
            }
            let Some(joined) = joined(&args[index], &args[index + 1], definitions, whole, at, ir)
            else {
                continue;
            };
            let size: usize = args.iter().map(crate::passes::copies::expr_size).sum();
            let more: usize = joined.iter().map(crate::passes::copies::expr_size).sum();
            if size + more <= LARGEST {
                let [low, high] = joined;
                args[index] = low;
                args[index + 1] = high;
                changed = true;
            }
        }
    }
    for child in children_mut(expr) {
        changed |= join(child, definitions, whole, at, ir);
    }
    changed
}

/// The halves with what each was copied from in its place: where only one was copied,
/// the other names the value they belong to.
fn uncopied(
    low: &Expr,
    high: &Expr,
    definitions: &Definitions,
    at: Place,
    ir: &FunctionIr,
) -> Option<[Expr; 2]> {
    let source = |half: &Expr| {
        let (_, value) = defined(half, definitions, at, ir)?;
        matches!(value, Expr::Reg { width: 64, .. }).then(|| value.clone())
    };
    let copied = |half: &Expr| {
        matches!(half, Expr::Reg { index, .. } if definitions.single.get(index)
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
    definitions: &'a Definitions,
    at: Place,
    ir: &FunctionIr,
) -> Option<(u16, &'a Expr)> {
    let Expr::Reg { index, width: 64 } = expr else {
        return None;
    };
    let definition = definitions.single.get(index)?;
    let value = &definition.value;
    (definition.dest.width == 64
        && definitions.unchanged(ir, std::slice::from_ref(value), definition.at, at))
    .then_some((*index, value))
}

fn joined(
    low: &Expr,
    high: &Expr,
    definitions: &Definitions,
    whole: &dyn Fn(u16) -> bool,
    at: Place,
    ir: &FunctionIr,
) -> Option<[Expr; 2]> {
    // A change of the sign is made on the top half alone.
    if let Expr::Bin {
        op: op @ (BinOp::Xor | BinOp::And),
        lhs,
        rhs,
    } = high
        && matches!(rhs.as_ref(), Expr::Const(0x8000 | 0x7fff))
    {
        let [low, high] = joined(low, lhs, definitions, whole, at, ir)?;
        return Some([low, Expr::bin(*op, high, rhs.as_ref().clone())]);
    }
    let defined = |half| defined(half, definitions, at, ir);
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
