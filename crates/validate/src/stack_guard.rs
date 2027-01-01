//! The value that the check for a smashed stack compares its copy with, which stays what it was
//! as the function runs.

use vlk_arch::arch::{RegisterIndex, stack_pointer};
use vlk_ir::ir::visit::{children_mut, reads_register};
use vlk_ir::ir::{Expr, FunctionIr, StmtKind};
use vlk_types::types::Registers;

/// Stands for the guard: no machine has a register of this number.
const GUARD: RegisterIndex = Registers::LIMIT - 2;

/// The pass that drops the checks.
pub(super) const SITE: &str = "analysis::drop_stack_protector";

/// The one load from outside the frame that the branches `after` lacks compare a value with.
pub(super) fn of(before: &FunctionIr, after: &FunctionIr) -> Option<Expr> {
    let sp = stack_pointer(before.isa);
    let kept = |kind: &StmtKind| {
        let mut last = after.code.blocks.iter().filter_map(|it| it.stmts.last());
        last.any(|stmt| stmt.kind == *kind)
    };
    let mut guards = Vec::new();
    for stmt in (before.code.blocks.iter()).filter_map(|block| block.stmts.last()) {
        if let StmtKind::Brif { lhs, rhs, .. } = &stmt.kind
            && !kept(&stmt.kind)
        {
            guards.extend([lhs, rhs].into_iter().filter(
                |side| matches!(side, Expr::Load { addr, .. } if !reads_register(addr, sp)),
            ));
        }
    }
    guards.dedup();
    match guards[..] {
        [guard] => Some(guard.clone()),
        _ => None,
    }
}

/// Has every load of `guard` read one value that nothing changes.
pub(super) fn keep(ir: &mut FunctionIr, guard: &Expr) {
    fn replace(expr: &mut Expr, guard: &Expr) {
        if expr == guard {
            *expr = Expr::reg(GUARD, vlk_ir::ir::semantics::width(guard) as u8);
            return;
        }
        for child in children_mut(expr) {
            replace(child, guard);
        }
    }
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for expr in stmt.operands_mut() {
            replace(expr, guard);
        }
    }
}

#[cfg(test)]
mod tests;
