//! The numbers the code of functions uses, as the lifted statements hold them. Addresses
//! that are only read, written or jumped to are not among them.

use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use vlk_arch::arch::RegisterIndex;

use crate::ir::{Expr, Stmt, StmtKind};
use crate::lift::known_registers::resolve;

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
pub struct Constant {
    #[serde(
        serialize_with = "crate::addr::serialize",
        deserialize_with = "crate::addr::deserialize"
    )]
    pub instruction: u64,
    #[serde(
        serialize_with = "crate::addr::serialize",
        deserialize_with = "crate::addr::deserialize"
    )]
    pub value: u64,
    #[serde(
        serialize_with = "crate::addr::serialize",
        deserialize_with = "crate::addr::deserialize"
    )]
    pub function: u64,
}

/// Calls `add` for each number `stmt` holds, and for the one it puts together from what
/// the registers of `values` hold.
pub(super) fn of_statement(
    stmt: &Stmt,
    values: &FxHashMap<RegisterIndex, Expr>,
    add: &mut impl FnMut(u64),
) {
    if let StmtKind::Store { value, .. } = &stmt.kind {
        in_expression(value, add);
        return;
    }
    for operand in stmt.operands() {
        in_expression(operand, add);
    }
    if let StmtKind::Assign { dest, value, .. } = &stmt.kind
        && !matches!(value, Expr::Const(..) | Expr::Reg { .. })
        && let Expr::Const(whole, _) = resolve(value, values)
    {
        add(whole & (u64::MAX >> (64 - u32::from(dest.width.clamp(1, 64)))));
    }
}

fn in_expression(expr: &Expr, add: &mut impl FnMut(u64)) {
    match expr {
        Expr::Const(value, _) => add(*value),
        Expr::Load { .. } => {}
        _ => {
            for child in crate::ir::visit::children(expr) {
                in_expression(child, add);
            }
        }
    }
}
