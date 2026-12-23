use super::{Block, Expr, RegRef, Stmt};

pub const DIRECTION: u16 = super::x86_64::DIRECTION;

pub const ADDRESS: u16 = u16::MAX;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Analysis,
    Execution,
}

/// Names the address of the instruction whose statements follow.
pub(super) fn marker(address: u64) -> Stmt {
    Stmt::assign(
        RegRef {
            index: ADDRESS,
            width: 64,
        },
        Expr::number(address),
    )
}

/// A run knows what a call left on the x87 stack.
pub(super) fn drop_unknown_results(blocks: &mut [Block]) {
    for block in blocks {
        block
            .stmts
            .retain(|stmt| !super::x86_64::unknown_results(stmt));
    }
}
