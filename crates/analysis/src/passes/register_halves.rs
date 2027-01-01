//! A variable of two values of 32 bits that the code sets and reads apart, as the two
//! single-precision registers that make up a double-precision one of 32-bit ARM, as a
//! variable for each.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::visit::{
    children, children_mut, collect_reads, faults, for_each_named_write, statement_reads,
};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt, StmtKind, VALUE_BASE, VARIABLE_BASE};

use crate::ssa::demand::{operand_demand, statement_demand};

const LOW: u64 = 0xffff_ffff;
const HIGH: u64 = !LOW;

/// The variables of the low and the high half of each variable that is split.
type Halves = FxHashMap<RegisterIndex, [RegisterIndex; 2]>;

pub fn split(ir: &mut FunctionIr) {
    crate::observer::checked("passes::register_halves::split", ir, |ir| {
        let halves = split_halves(ir);
        if !halves.is_empty() {
            let mut variables: Vec<RegisterIndex> = halves.into_values().flatten().collect();
            variables.sort_unstable();
            crate::ssa::split_variables(ir, &variables);
        }
    });
}

fn split_halves(ir: &mut FunctionIr) -> Halves {
    let mut halves = Halves::default();
    let mut unused = None;
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Assign { dest, value } = &stmt.kind
            && dest.width == 64
            && (VARIABLE_BASE..VALUE_BASE).contains(&dest.index)
            && joins_halves(value)
            && !halves.contains_key(&dest.index)
        {
            let unused = unused.get_or_insert_with(|| ir.unused_variables());
            let (Some(low), Some(high)) = (unused.next(), unused.next()) else {
                return Halves::default();
            };
            halves.insert(dest.index, [low, high]);
        }
    }
    // A half one of them reads of another is there only where that one is split too.
    while !halves.is_empty() {
        let mut whole = FxHashSet::default();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            if touches(stmt, &halves) && rewritten(stmt, &halves).is_none() {
                whole.extend(statement_reads(stmt));
                for_each_named_write(stmt, |register| {
                    whole.insert(register);
                });
            }
        }
        if whole.is_empty() {
            break;
        }
        halves.retain(|variable, _| !whole.contains(variable));
    }
    if halves.is_empty() {
        return halves;
    }
    for block in &mut ir.code.blocks {
        let named = |stmt: &Stmt| touches(stmt, &halves);
        if block.stmts.iter().any(named) {
            block.stmts = (std::mem::take(&mut block.stmts).into_iter())
                .flat_map(|stmt| {
                    (named(&stmt).then(|| rewritten(&stmt, &halves)).flatten())
                        .unwrap_or_else(|| vec![stmt])
                })
                .collect();
        }
    }
    for (variable, [low, _]) in &halves {
        if let Some(register) = ir.code.variable_registers.remove(variable) {
            ir.code.variable_registers.insert(*low, register);
        }
    }
    halves
}

/// Whether `value` is put together from two halves, or has an upper one alone.
fn joins_halves(value: &Expr) -> bool {
    let is_high = |half: &Expr| match half {
        Expr::Bin { op, rhs, .. } => match op {
            BinOp::Shl => rhs.known_bits() == Some(32),
            BinOp::And => rhs.known_bits() == Some(HIGH),
            _ => false,
        },
        _ => half
            .known_bits()
            .is_some_and(|bits| bits & LOW == 0 && bits != 0),
    };
    is_high(value)
        || matches!(value, Expr::Bin { op: BinOp::Or, lhs, rhs, .. } if is_high(lhs) || is_high(rhs))
}

fn touches(stmt: &Stmt, halves: &Halves) -> bool {
    let mut found = statement_reads(stmt)
        .iter()
        .any(|register| halves.contains_key(register));
    for_each_named_write(stmt, |register| found |= halves.contains_key(&register));
    found
}

/// What `stmt`, which names a variable of `halves`, is with them split, and nothing where it
/// uses one whole.
fn rewritten(stmt: &Stmt, halves: &Halves) -> Option<Vec<Stmt>> {
    let place = |kind| Stmt { at: stmt.at, kind };
    if let StmtKind::Assign { dest, value } = &stmt.kind
        && let Some([low, high]) = halves.get(&dest.index)
    {
        if dest.width != 64 {
            return None;
        }
        let low_value = cut(value, LOW, halves)?.low(32);
        let high_value = shifted(cut(value, HIGH, halves)?, 32);
        if effects(&low_value) + effects(&high_value) != effects(value) {
            return None;
        }
        let reads = |value: &Expr, register: &RegisterIndex| {
            let mut read = FxHashSet::default();
            collect_reads(value, &mut read);
            read.contains(register)
        };
        let sets = |index: RegisterIndex, value: Expr| {
            let dest = RegRef { index, width: 64 };
            (!matches!(&value, Expr::Reg { index: same, .. } if *same == index))
                .then(|| place(StmtKind::Assign { dest, value }))
        };
        // Neither may set what the other still reads.
        let crossed = [reads(&high_value, low), reads(&low_value, high)];
        let mut set = [sets(*low, low_value), sets(*high, high_value)];
        match crossed {
            [true, true] if set.iter().all(Option::is_some) => return None,
            [true, _] => set.reverse(),
            _ => {}
        }
        return Some(set.into_iter().flatten().collect());
    }
    let mut written = false;
    for_each_named_write(stmt, |register| written |= halves.contains_key(&register));
    if written {
        return None;
    }
    let needs: Vec<u64> = (stmt.operands().into_iter())
        .zip(statement_demand(stmt, |_| u64::MAX))
        .map(|(_, needed)| needed)
        .collect();
    let mut stmt = stmt.clone();
    for (operand, needed) in stmt.operands_mut().into_iter().zip(needs) {
        let value = cut(operand, needed, halves)?;
        if effects(&value) != effects(operand) {
            return None;
        }
        *operand = value;
    }
    (!touches(&stmt, halves)).then(|| vec![stmt])
}

/// How many loads and divisions `expr` makes.
fn effects(expr: &Expr) -> usize {
    let own = match expr {
        Expr::Load { .. } => true,
        Expr::Bin {
            op: BinOp::DivS | BinOp::DivU | BinOp::ModS | BinOp::ModU,
            ..
        } => faults(expr),
        _ => false,
    };
    usize::from(own) + children(expr).into_iter().map(effects).sum::<usize>()
}

/// An expression with the `needed` bits of `expr` that reads the variables of `halves` by
/// half, and nothing where it needs bits of both.
fn cut(expr: &Expr, needed: u64, halves: &Halves) -> Option<Expr> {
    if matches!(expr, Expr::Const(..)) {
        return Some(expr.clone());
    }
    if crate::ssa::ranges::of(expr).possible() & needed == 0 {
        return Some(Expr::number(0));
    }
    if let Expr::Reg { index, width } = expr {
        let Some([low, high]) = halves.get(index) else {
            return Some(expr.clone());
        };
        let needed = needed & vlk_ir::ir::semantics::mask(u32::from(*width));
        return if needed & HIGH == 0 {
            Some(Expr::reg(*low, (*width).min(32)))
        } else if needed & LOW == 0 {
            let high = Expr::reg(*high, 32);
            Some(Expr::bin(BinOp::Shl, high, Expr::number(32)))
        } else {
            None
        };
    }
    let needs = operand_demand(expr, needed);
    let mut result = expr.clone();
    for (child, needed) in children_mut(&mut result).into_iter().zip(needs) {
        *child = cut(child, needed, halves)?;
    }
    Some(match result {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if lhs.known_bits() == Some(0)
            || rhs.known_bits().is_some_and(|kept| kept & needed == 0) =>
        {
            Expr::number(0)
        }
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if rhs.known_bits() == Some(HIGH) && high_half(&lhs).is_some() => *lhs,
        Expr::Bin {
            op: BinOp::Shl | BinOp::Shr,
            lhs,
            ..
        } if lhs.known_bits() == Some(0) => Expr::number(0),
        Expr::Bin {
            op: BinOp::Shr,
            lhs,
            rhs,
            ..
        } if let Some(count @ 32..64) = rhs.known_bits() => shifted(*lhs, count),
        Expr::Bin {
            op: op @ (BinOp::Or | BinOp::Xor),
            lhs,
            rhs,
            ..
        } => Expr::bin(op, *lhs, *rhs),
        other => other,
    })
}

/// What `expr` shifts left by 32 bits, where that has no more.
fn high_half(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Bin {
            op: BinOp::Shl,
            lhs,
            rhs,
            ..
        } if rhs.known_bits() == Some(32) && crate::ssa::ranges::of(lhs).possible() & HIGH == 0 => {
            Some(lhs)
        }
        _ => None,
    }
}

/// `expr >> count`, for a count of 32 or more.
fn shifted(expr: Expr, count: u64) -> Expr {
    match (high_half(&expr), count) {
        (Some(half), 32) => half.clone(),
        (Some(half), _) => Expr::bin(BinOp::Shr, half.clone(), Expr::number(count - 32)),
        _ if expr.known_bits() == Some(0) => expr,
        _ => Expr::bin(BinOp::Shr, expr, Expr::number(count)),
    }
}

#[cfg(test)]
mod tests;
