use super::machine::{Decoded, Machine};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{Block, Expr, RegRef, ReturnInstruction, Stmt, StmtKind, Trap};
use vlk_types::types::CallKind;

pub const DIRECTION: RegisterIndex = super::x86_64::DIRECTION;

pub const ADDRESS: RegisterIndex = RegisterIndex::MAX;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Analysis,
    Execution {
        /// Whether the caller reads the flags that the function leaves.
        returns_flags: bool,
    },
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

/// What only a run needs to know of an instruction.
pub(super) struct Facts {
    next: u64,
    returned: Option<ReturnInstruction>,
    breakpoint: bool,
}

impl Facts {
    pub(super) fn of<M: Machine>(machine: &M, decoded: &Decoded<M::Instruction>) -> Self {
        Self {
            next: decoded.next,
            returned: machine.returned(&decoded.instruction),
            breakpoint: machine.is_breakpoint(&decoded.instruction),
        }
    }

    /// Notes them in the statements of the instruction.
    pub(super) fn note(&self, stmts: &mut [Stmt]) {
        for stmt in stmts {
            match &mut stmt.kind {
                StmtKind::Call(call) if call.kind != CallKind::Tail => call.next = Some(self.next),
                StmtKind::Ret { instruction, .. } => {
                    *instruction = self.returned.clone().map(Box::new);
                }
                StmtKind::Trap(trap) if self.breakpoint => *trap = Trap::Breakpoint,
                _ => {}
            }
        }
    }
}

/// A run knows what a call left on the x87 stack.
pub(super) fn drop_unknown_results(blocks: &mut [Block]) {
    for block in blocks {
        block
            .stmts
            .retain(|stmt| !super::x86_64::unknown_results(stmt));
    }
}
