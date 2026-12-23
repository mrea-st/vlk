//! Constructors for tests, which take the width of a comparison or of an operation that
//! reads a sign from the wider operand.

use super::{BinOp, Cond, Expr, Stmt, semantics};

/// The width of a comparison that no instruction gives one.
pub fn comparison_width(lhs: &Expr, rhs: &Expr) -> u8 {
    semantics::operand_width(lhs, rhs) as u8
}

impl Expr {
    #[must_use]
    pub fn truth(cond: Cond, lhs: Expr, rhs: Expr) -> Self {
        Expr::choice(cond, lhs, rhs, Expr::number(1), Expr::number(0))
    }

    #[must_use]
    pub fn choice(cond: Cond, lhs: Expr, rhs: Expr, then: Expr, els: Expr) -> Self {
        Expr::select(cond, comparison_width(&lhs, &rhs), lhs, rhs, then, els)
    }

    /// The operation at the width its operands give it: one that reads a sign at the wider
    /// of theirs, any other whole.
    #[must_use]
    pub fn inferred(op: BinOp, lhs: Expr, rhs: Expr) -> Self {
        let width = if op.reads_sign() {
            comparison_width(&lhs, &rhs)
        } else {
            64
        };
        Expr::op(op, width, lhs, rhs)
    }

    /// The operation with nothing folded.
    #[must_use]
    pub fn unfolded(op: BinOp, lhs: Expr, rhs: Expr) -> Self {
        Expr::Bin {
            op,
            width: if op.reads_sign() {
                comparison_width(&lhs, &rhs)
            } else {
                64
            },
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }
}

impl Stmt {
    #[must_use]
    pub fn brif(cond: Cond, lhs: Expr, rhs: Expr, target: u64) -> Self {
        Stmt::branch_if(cond, comparison_width(&lhs, &rhs), lhs, rhs, target)
    }
}
