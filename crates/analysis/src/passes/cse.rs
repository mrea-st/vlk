use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::visit::{children, children_mut, unused_temporaries};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Select, Stmt, StmtKind};

#[cfg(test)]
mod tests;

/// Common-subexpression elimination within each statement: a pure subtree
/// repeated in one statement is bound once to a `t<n>` temporary.
pub fn cse(ir: &mut FunctionIr) {
    crate::observer::checked("passes::cse::cse", ir, cse_unchecked)
}

fn cse_unchecked(ir: &mut FunctionIr) {
    let repeating: Vec<(usize, usize)> = (0..ir.code.blocks.len())
        .flat_map(|block| (0..ir.code.blocks[block].stmts.len()).map(move |at| (block, at)))
        .filter(|(block, at)| {
            counts(&ir.code.blocks[*block].stmts[*at])
                .values()
                .any(|count| *count > 1)
        })
        .collect();
    if repeating.is_empty() {
        return;
    }
    // Indices no statement or annotation names, so a binding never takes
    // a temporary that is live elsewhere or has a fixed role.
    let temporaries = unused_temporaries(ir);
    for (block, at) in repeating.into_iter().rev() {
        let stmts = &mut ir.code.blocks[block].stmts;
        let original = &stmts[at];
        let mut stmt = original.clone();
        let mut sharing = Sharing {
            counts: counts(original),
            bound: FxHashMap::default(),
            pending: Vec::new(),
            available: temporaries.iter().copied(),
        };
        for (operand, original) in stmt.operands_mut().into_iter().zip(original.operands()) {
            sharing.bind(operand, original, false, 0);
        }
        let pending = sharing.pending;
        stmts.splice(at..=at, pending.into_iter().chain([stmt]));
    }
}

/// How often each subtree worth a temporary occurs in `stmt`. What a call or a machine
/// instruction is given stays in its place.
fn counts(stmt: &Stmt) -> FxHashMap<&Expr, usize> {
    let mut counts = FxHashMap::default();
    if !matches!(&stmt.kind, StmtKind::Call(_) | StmtKind::Machine { .. }) {
        for operand in stmt.operands() {
            count_nodes(operand, &mut counts);
        }
    }
    counts
}

/// Counts the subtrees of `expr`, and gives whether it reads no memory: a load may be
/// volatile, so a subtree that contains one is never shared.
fn count_nodes<'a>(expr: &'a Expr, counts: &mut FxHashMap<&'a Expr, usize>) -> bool {
    let mut load_free = !matches!(expr, Expr::Load { .. });
    for child in children(expr) {
        load_free &= count_nodes(child, counts);
    }
    if load_free && has_operator(expr) {
        *counts.entry(expr).or_default() += 1;
    }
    load_free
}

struct Sharing<'a, I> {
    counts: FxHashMap<&'a Expr, usize>,
    /// The place in `pending` of what each value is bound by.
    bound: FxHashMap<Expr, usize>,
    pending: Vec<Stmt>,
    available: I,
}

impl<I: Iterator<Item = RegisterIndex>> Sharing<'_, I> {
    /// Binds the repeated subtrees of `expr`, which is still `original`. `conditional`
    /// holds inside an arm of a select, which runs only when chosen; `outer` is how
    /// often the subtree being bound around `expr` occurs.
    fn bind(&mut self, expr: &mut Expr, original: &Expr, conditional: bool, outer: usize) {
        let count = self.counts.get(original).copied().unwrap_or(0);
        // A part repeated only as often as the subtree around it is shared
        // through that subtree's temporary.
        let width = if count > 1 && count > outer {
            binding_width(original)
        } else {
            None
        };
        // A binding runs before the statement, whichever arm a select chooses.
        let binds = width.is_some() && (!conditional || safe_to_speculate(original));
        let enclosing = if binds { count } else { outer };
        let select = matches!(original, Expr::Select(_));
        let pairs = children_mut(expr).into_iter().zip(children(original));
        for (at, (child, original)) in pairs.enumerate() {
            // The two compared values come before the arms.
            self.bind(
                child,
                original,
                conditional || (select && at >= 2),
                enclosing,
            );
        }
        let Some(width) = width else {
            return;
        };
        let index = match self.bound.get(expr) {
            Some(place) => {
                let StmtKind::Assign { dest, value } = &mut self.pending[*place].kind else {
                    unreachable!("a value is bound by an assignment");
                };
                value.join_origins(expr);
                dest.index
            }
            None if !binds => return,
            None => {
                let Some(index) = self.available.next() else {
                    return;
                };
                self.bound.insert(expr.clone(), self.pending.len());
                self.pending
                    .push(Stmt::assign(RegRef { index, width }, expr.clone()));
                index
            }
        };
        *expr = Expr::Reg { index, width };
    }
}

/// Whether `expr` computes something. A read of a register's low part is as cheap as
/// the register.
fn has_operator(expr: &Expr) -> bool {
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => {
            !matches!(lhs.as_ref(), Expr::Reg { .. })
                || !matches!(rhs.as_ref(), Expr::Const(0xff | 0xffff | 0xffff_ffff, _))
        }
        Expr::Bin { .. } | Expr::Select(_) | Expr::SignExtend { .. } | Expr::Apply { .. } => true,
        Expr::Reg { .. } | Expr::Const(..) | Expr::Load { .. } => false,
    }
}

/// The width of a temporary for `expr`, when its value fits the width it is meaningful at.
fn binding_width(expr: &Expr) -> Option<u8> {
    // A constant expression has no width of its own.
    let bits = vlk_ir::ir::semantics::width(expr);
    if !(1..=64).contains(&bits) {
        return None;
    }
    // A narrow temporary keeps only its low bits.
    if bits < 64 && crate::ssa::ranges::of(expr).hi > vlk_ir::ir::semantics::mask(bits) {
        return None;
    }
    u8::try_from(bits).ok()
}

/// Whether `expr` can be computed where its select does not choose it:
/// integer arithmetic that cannot fault.
fn safe_to_speculate(expr: &Expr) -> bool {
    match expr {
        Expr::Reg { width: 1..=64, .. } | Expr::Const(..) => true,
        Expr::SignExtend {
            width: 1..=8,
            value,
        } => safe_to_speculate(value),
        Expr::Bin {
            op:
                BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::MulHigh
                | BinOp::MulHighS
                | BinOp::And
                | BinOp::Or
                | BinOp::Xor
                | BinOp::Shl
                | BinOp::Shr
                | BinOp::Sar,
            lhs,
            rhs,
            ..
        } => safe_to_speculate(lhs) && safe_to_speculate(rhs),
        Expr::Select(select) => {
            let Select {
                lhs,
                rhs,
                then,
                els,
                ..
            } = &**select;
            [lhs, rhs, then, els].into_iter().all(safe_to_speculate)
        }
        _ => false,
    }
}
