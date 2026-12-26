//! Rewrites of the tree that say the same in fewer statements.

use super::structure::node;
use super::{Call, Ctx, Expr, Node, Stmt, StmtKind};
use vlk_analysis::passes::copies::truncated;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{BinOp, VARIABLE_BASE};

pub(super) fn apply(nodes: &mut Vec<Node>, ctx: &Ctx<'_>) {
    node::for_each_sequence(nodes, &mut |nodes| {
        drop_marks_after_calls(nodes);
        drop_argument_counts(nodes);
        if !ctx.void_return {
            return_values(nodes);
        }
    });
}

/// A call known not to return ends in a trap that is no instruction of its own.
fn drop_marks_after_calls(nodes: &mut Vec<Node>) {
    let mut call: Option<Option<u64>> = None;
    nodes.retain(|node| {
        let mark = matches!(node, Node::Stmt(Stmt { at, kind: StmtKind::Trap(_) })
            if call.is_some_and(|call| at.is_none() || *at == call));
        call = match node {
            Node::Stmt(
                stmt @ Stmt {
                    kind: StmtKind::Call(_),
                    ..
                },
            ) => Some(stmt.at),
            _ => None,
        };
        !mark
    });
}

/// The number of vector registers that carry arguments, which a convention passes beside
/// them, is no part of the call as C writes it.
fn drop_argument_counts(nodes: &mut Vec<Node>) {
    let mut at = 0;
    while at < nodes.len() {
        if let Node::Stmt(Stmt {
            kind:
                StmtKind::Assign {
                    dest,
                    value: Expr::Const(0..=8, _),
                    ..
                },
            ..
        }) = &nodes[at]
            && only_counts(dest.index, &nodes[at + 1..])
        {
            nodes.remove(at);
        } else {
            at += 1;
        }
    }
}

/// Whether the next call, whose arguments are known, is what reads `register` first, and only
/// beside them.
fn only_counts(register: RegisterIndex, rest: &[Node]) -> bool {
    for node in rest {
        let Node::Stmt(stmt) = node else {
            return false;
        };
        match &stmt.kind {
            StmtKind::Call(call)
                if let Call {
                    args: Some(_),
                    convention,
                    ..
                } = &**call =>
            {
                return convention.call_extra().contains(&register)
                    && !stmt
                        .operands()
                        .into_iter()
                        .any(|operand| vlk_ir::ir::visit::reads_register(operand, register));
            }
            StmtKind::Assign { .. } | StmtKind::Store { .. }
                if !vlk_ir::ir::visit::statement_reads_register(stmt, register)
                    && !vlk_ir::ir::visit::statement_writes_register(stmt, register) => {}
            _ => return false,
        }
    }
    false
}

/// A value assigned only to be returned right away is returned; a constant also through the
/// mask a narrow return puts on it.
fn return_values(nodes: &mut Vec<Node>) {
    let Some(
        [
            Node::Stmt(Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            }),
            Node::Stmt(Stmt {
                kind: StmtKind::Ret {
                    value: returned, ..
                },
                ..
            }),
        ],
    ) = nodes.last_chunk()
    else {
        return;
    };
    if dest.index < VARIABLE_BASE {
        return;
    }
    let value = match (returned, value) {
        (Expr::Reg { index, width }, _) if *index == dest.index => {
            let whole = dest.width == *width
                || matches!(value, Expr::Const(value, _)
                    if dest.width < 64 && *value >> dest.width == 0);
            if !whole {
                return;
            }
            truncated(value, dest.width)
        }
        (
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            },
            Expr::Const(..),
        ) if matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == dest.index) => {
            if !matches!(rhs.as_ref(), Expr::Const(..)) {
                return;
            }
            Expr::bin(BinOp::And, value.clone(), rhs.as_ref().clone())
        }
        _ => return,
    };
    let assignment = nodes.len() - 2;
    nodes.remove(assignment);
    if let Some(Node::Stmt(Stmt {
        kind: StmtKind::Ret {
            value: returned, ..
        },
        ..
    })) = nodes.last_mut()
    {
        *returned = value;
    }
}

#[cfg(test)]
mod tests;
