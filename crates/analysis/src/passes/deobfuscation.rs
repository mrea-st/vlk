use serde::Serialize;

use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind};

mod dispatcher;
#[cfg(test)]
mod tests;

#[derive(Debug, Default, Clone, Copy, Serialize, serde::Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Simplification {
    pub simplified: bool,
    /// Conditional branches proved constant.
    pub predicates_removed: usize,
    /// Distinct constant states whose dispatcher tests were bypassed.
    pub dispatcher_states_removed: usize,
    /// Mixed bitwise/arithmetic expression trees replaced by shorter equivalents.
    pub mba_expressions_simplified: usize,
}

impl Simplification {
    pub(crate) fn new(predicates: usize, dispatcher_states: usize, mba_expressions: usize) -> Self {
        Self {
            simplified: predicates + dispatcher_states + mba_expressions != 0,
            predicates_removed: predicates,
            dispatcher_states_removed: dispatcher_states,
            mba_expressions_simplified: mba_expressions,
        }
    }

    pub(crate) fn add(&mut self, other: Self) {
        *self = Self::new(
            self.predicates_removed + other.predicates_removed,
            self.dispatcher_states_removed + other.dispatcher_states_removed,
            self.mba_expressions_simplified + other.mba_expressions_simplified,
        );
    }
}

/// Undoes what is left of obfuscation once the types are known. Gives what it found, and
/// whether it changed the function.
pub(crate) fn simplify(ir: &mut FunctionIr) -> (Simplification, bool) {
    vlk_base::timing::scope!("deobfuscation::simplify");
    let mba = super::mba::simplify(ir);
    let branches = ir.code.blocks.iter().any(|block| {
        matches!(
            block.stmts.last(),
            Some(
                Stmt {
                    kind: StmtKind::Brif { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::Switch { .. },
                    ..
                }
            )
        )
    });
    if !branches {
        return (Simplification::new(0, 0, mba), mba != 0);
    }
    let facts = crate::ssa::propagate_facts(ir);
    let states = dispatcher::remove(ir);
    let changes = Simplification::new(facts.branches, states, mba);
    let changed = facts.changed || changes.simplified;
    if changed {
        super::copies::copy_propagate(ir);
        super::simplify::simplify(ir);
        super::dce::dce(ir);
    }
    (changes, changed)
}

// Only total register arithmetic can disappear: a memory access or a division
// could fault even when its value cancels from the result.
fn total(expr: &Expr) -> bool {
    match expr {
        Expr::Const(..) | Expr::Reg { width: 1..=64, .. } => true,
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor,
            lhs,
            rhs,
            ..
        } => total(lhs) && total(rhs),
        _ => false,
    }
}
