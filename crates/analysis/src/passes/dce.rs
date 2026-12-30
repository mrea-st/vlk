use rustc_hash::FxHashSet;
use vlk_ir::ir::cfg::{Cfg, Place, holds_nothing, unneeded, unneeded_on};
use vlk_ir::ir::visit::{faults, reads_memory};
use vlk_ir::ir::{BinOp, Block, Expr, FunctionIr, Stmt, StmtKind};

use vlk_ir::ir::frame::MayBeVolatile;

/// Drops the assignments whose value no path uses. An assignment only others such read, as
/// a counter of a loop that nothing else looks at, goes with them.
pub fn dce(ir: &mut FunctionIr) {
    crate::observer::checked("passes::dce::dce", ir, dce_unchecked)
}

fn dce_unchecked(ir: &mut FunctionIr) {
    drop_self_copies_unchecked(ir);
    let volatile = MayBeVolatile::of(ir);
    let popped = pops(ir);
    // A read that may be volatile stays; dead arithmetic, even a division, is removed.
    let dropped = unneeded(ir, |stmt| match &stmt.kind {
        StmtKind::Assign { value, .. } => {
            !volatile.reads(value) || stmt.at.is_some_and(|at| popped.contains(&at))
        }
        _ => reads_state(stmt),
    });
    remove(ir, &dropped);
}

/// The instructions that read the word at the stack pointer and move the pointer past it. One
/// whose word nothing uses only gives back the room of a local, volatile or not.
fn pops(ir: &FunctionIr) -> FxHashSet<u64> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let is_sp = |expr: &Expr| matches!(expr, Expr::Reg { index, .. } if *index == sp);
    ir.code
        .blocks
        .iter()
        .flat_map(|block| block.stmts.windows(2))
        .filter_map(|pair| {
            let [read, moved] = pair else { return None };
            let (
                StmtKind::Assign {
                    value: Expr::Load { addr, width, .. },
                    ..
                },
                StmtKind::Assign {
                    dest,
                    value:
                        Expr::Bin {
                            op: BinOp::Add,
                            lhs,
                            rhs,
                            ..
                        },
                    ..
                },
            ) = (&read.kind, &moved.kind)
            else {
                return None;
            };
            let past = matches!(**rhs, Expr::Const(by, _) if by == u64::from(*width));
            (read.at == moved.at && is_sp(addr) && dest.index == sp && is_sp(lhs) && past)
                .then_some(read.at)
                .flatten()
        })
        .collect()
}

/// Drops each branch whose two ways come to the same place with nothing on them.
pub fn drop_idle_branches(ir: &mut FunctionIr) {
    crate::observer::checked("passes::dce::drop_idle_branches", ir, |ir| {
        for block in 0..ir.code.blocks.len() {
            let Some(Stmt {
                kind: StmtKind::Brif {
                    lhs, rhs, target, ..
                },
                ..
            }) = ir.code.blocks[block].stmts.last()
            else {
                continue;
            };
            let next = ir.code.blocks[block + 1..]
                .iter()
                .find(|next| next.start == *target || !next.stmts.is_empty());
            if next.is_some_and(|next| next.start == *target)
                && ![lhs, rhs]
                    .into_iter()
                    .any(|side| reads_memory(side) || faults(side))
            {
                ir.code.blocks[block].stmts.pop();
            }
        }
    });
}

/// Drops the statements at the places in `dropped`.
pub fn remove(ir: &mut FunctionIr, dropped: &FxHashSet<Place>) {
    if dropped.is_empty() {
        return;
    }
    for (block, body) in ir.code.blocks.iter_mut().enumerate() {
        let mut position = 0;
        body.stmts.retain(|_| {
            position += 1;
            !dropped.contains(&Place {
                block,
                position: position - 1,
            })
        });
    }
}

/// Drops the copies of a register into itself, as a restore becomes after a call that left
/// the register alone.
pub fn drop_self_copies(ir: &mut FunctionIr) {
    crate::observer::checked("passes::dce::drop_self_copies", ir, |ir| {
        drop_self_copies_unchecked(ir);
    })
}

fn drop_self_copies_unchecked(ir: &mut FunctionIr) {
    let is_self_copy = |stmt: &Stmt| {
        matches!(&stmt.kind, StmtKind::Assign {
            dest,
            value: Expr::Reg { index, width: 64 },
            ..
        } if dest.width == 64 && *index == dest.index)
    };
    let holds_one = |block: &Block| block.stmts.iter().any(is_self_copy);
    if let Some(first) = ir.code.blocks.iter().position(holds_one) {
        for block in &mut ir.code.blocks[first..] {
            block.stmts.retain(|stmt| !is_self_copy(stmt));
        }
    }
}

/// Drops the reads of a status or control register that the passes
/// before left unread.
pub fn drop_unread_state(ir: &mut FunctionIr) {
    if ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(reads_state)
    {
        dce(ir);
    }
}

/// Drops the assignments that leave a register without a value where no read is seen to
/// follow. A case a switch does not show may lead to one, which finds nothing either way.
pub fn drop_unset(ir: &mut FunctionIr) {
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    if !stmts.any(holds_nothing) {
        return;
    }
    crate::observer::checked("passes::dce::drop_unset", ir, |ir| {
        let dropped = unneeded_on(ir, &Cfg::of(ir), holds_nothing);
        remove(ir, &dropped);
    });
}

/// Whether `stmt` only reads a status or control register, which changes nothing.
fn reads_state(stmt: &Stmt) -> bool {
    use vlk_ir::ir::MachineInstruction::{ArmFloatStatus, ArmSpecial, X87Word};
    matches!(
        &stmt.kind,
        StmtKind::Machine {
            instruction: ArmFloatStatus { write: false }
                | ArmSpecial { write: false, .. }
                | X87Word { .. },
            ..
        }
    )
}

#[cfg(test)]
mod tests;
