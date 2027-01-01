//! Which loaded bytes the code only tests bits of. A test of some bits of a wider integer
//! reads the byte they are in, so its width is the compiler's choice and not the field's.

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, Stmt, StmtKind, visit};

/// What becomes of a value, the least telling of its width first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Use {
    /// Bits of it under a constant mask are compared with zero.
    Tested,
    /// It is compared with zero whole.
    Compared,
    Other,
    /// It is a float of so many bytes.
    Float(u8),
}

/// Calls `see` with each operand of `expr`, whose value is `used` so, and its use.
pub(super) fn for_each_operand<'e>(expr: &'e Expr, used: Use, mut see: impl FnMut(&'e Expr, Use)) {
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if let Expr::Const(mask, _) = **rhs => see(
            lhs,
            match used {
                Use::Compared if mask & 0xff != 0xff => Use::Tested,
                used => used,
            },
        ),
        Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
            ..
        } => {
            see(lhs, used);
            see(rhs, used);
        }
        Expr::Select(select) => {
            see(&select.lhs, compared(select.cond, &select.rhs));
            see(&select.rhs, Use::Other);
            see(&select.then, Use::Other);
            see(&select.els, Use::Other);
        }
        Expr::Apply { op, args } => {
            let used = (op.argument_precision())
                .map_or(Use::Other, |precision| Use::Float(precision.bits() / 8));
            args.iter().for_each(|arg| see(arg, used));
        }
        _ => visit::for_each_child(expr, |child| see(child, Use::Other)),
    }
}

fn compared(cond: Cond, with: &Expr) -> Use {
    match (cond, with) {
        (Cond::Eq | Cond::Ne, Expr::Const(0, _)) => Use::Compared,
        _ => Use::Other,
    }
}

/// The use of the operand of `stmt` at `at`, but for one that a variable is set to.
fn direct(stmt: &Stmt, at: usize) -> Use {
    match &stmt.kind {
        StmtKind::Brif { cond, rhs, .. } if at == 0 => compared(*cond, rhs),
        _ => Use::Other,
    }
}

/// The uses of the variables that a byte is loaded into, None of one that nothing reads.
pub(super) struct Uses(FxHashMap<RegisterIndex, Option<Use>>);

impl Uses {
    pub(super) fn of(ir: &FunctionIr) -> Self {
        let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
        let mut uses = Uses(FxHashMap::default());
        uses.0.extend(stmts().filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if holds_byte(value) => Some((dest.index, None)),
            _ => None,
        }));
        if uses.0.is_empty() {
            return uses;
        }
        for stmt in stmts() {
            for (at, operand) in stmt.operands().into_iter().enumerate() {
                uses.read(operand, direct(stmt, at));
            }
            for register in stmt.unnamed_call_reads() {
                uses.note(register, Use::Other);
            }
            for (_, register) in stmt.preserved_output_sources() {
                uses.note(register, Use::Other);
            }
        }
        uses
    }

    fn read(&mut self, expr: &Expr, used: Use) {
        if let Expr::Reg { index, .. } = expr {
            self.note(*index, used);
        }
        for_each_operand(expr, used, |operand, used| self.read(operand, used));
    }

    fn note(&mut self, register: RegisterIndex, used: Use) {
        if let Some(known) = self.0.get_mut(&register) {
            *known = Some(used).max(*known);
        }
    }

    /// The use of the operand of `stmt` at `at`.
    pub(super) fn of_operand(&self, stmt: &Stmt, at: usize) -> Use {
        match &stmt.kind {
            StmtKind::Assign { dest, .. } => {
                let used = self.0.get(&dest.index).copied().flatten();
                used.unwrap_or(Use::Other)
            }
            _ => direct(stmt, at),
        }
    }
}

/// Whether `value` is a loaded byte, or bits of some.
fn holds_byte(value: &Expr) -> bool {
    match value {
        Expr::Load { width, .. } => *width == 1,
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(**rhs, Expr::Const(..)) => holds_byte(lhs),
        Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
            ..
        } => holds_byte(lhs) || holds_byte(rhs),
        _ => false,
    }
}
