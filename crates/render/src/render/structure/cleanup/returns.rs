use crate::render::structure::Node;
use crate::render::structure::node::{for_each, has_label, writes};
use vlk_ir::ir::{Stmt, StmtKind};

/// Returns the constant a variable holds on each path to a return, where
/// the path set it last, and drops assignments nothing reads any more.
pub(crate) fn return_known_constants(nodes: &mut Vec<Node>) {
    use vlk_ir::ir::Expr;
    type Known = rustc_hash::FxHashMap<u16, Expr>;
    fn walk(nodes: &mut [Node], known: &mut Known) {
        for node in nodes.iter_mut() {
            // A jump into a nested body can bypass the assignments before it.
            if !known.is_empty() && has_label(std::slice::from_ref(node)) {
                known.clear();
            }
            match node {
                Node::Stmt(Stmt {
                    kind: StmtKind::Ret { value, .. },
                    ..
                }) => {
                    let replaced = match value {
                        Expr::Reg { index, width } => known
                            .get(index)
                            .map(|constant| constant.clone().low(*width)),
                        Expr::Bin {
                            op: vlk_ir::ir::BinOp::And,
                            lhs,
                            rhs,
                            ..
                        } => match (lhs.as_ref(), rhs.as_ref()) {
                            (Expr::Reg { index, width }, mask @ Expr::Const(..)) => {
                                known.get(index).map(|constant| {
                                    let read = constant.clone().low(*width);
                                    Expr::bin(vlk_ir::ir::BinOp::And, read, mask.clone())
                                })
                            }
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(replaced) = replaced {
                        *value = replaced;
                    }
                }
                Node::Stmt(stmt) => {
                    vlk_ir::ir::visit::for_each_write(stmt, |written| {
                        known.remove(&written);
                    });
                    if let StmtKind::Assign {
                        dest,
                        value: constant @ Expr::Const(..),
                        ..
                    } = &stmt.kind
                        && dest.index >= vlk_ir::ir::VARIABLE_BASE
                        && dest.width == 64
                    {
                        known.insert(dest.index, constant.clone());
                    }
                }
                Node::If { then, els, .. } => {
                    walk(then, &mut known.clone());
                    walk(els, &mut known.clone());
                    if !known.is_empty() {
                        let mut written = writes(then);
                        written.extend(writes(els));
                        known.retain(|variable, _| !written.contains(variable));
                    }
                }
                // A loop's body may run after its own later writes; a
                // label may be entered from anywhere.
                other => {
                    for child in other.bodies_mut() {
                        walk(child, &mut Known::default());
                    }
                    if matches!(other, Node::Label(_)) {
                        known.clear();
                    }
                    if !known.is_empty() {
                        let written = writes(std::slice::from_ref(other));
                        known.retain(|variable, _| !written.contains(variable));
                    }
                }
            }
        }
    }
    walk(nodes, &mut Known::default());
    let mut read = rustc_hash::FxHashSet::default();
    for_each(nodes, &mut |node| match node {
        Node::Stmt(stmt) => vlk_ir::ir::visit::collect_statement_reads(stmt, &mut read),
        _ => {
            for operand in node.operands() {
                vlk_ir::ir::visit::collect_reads(operand, &mut read);
            }
        }
    });
    drop_unread(nodes, &read);
}

/// Drops the assignments of constants to variables `read` does not hold,
/// and those right before a return that does not read them.
fn drop_unread(nodes: &mut Vec<Node>, read: &rustc_hash::FxHashSet<u16>) {
    nodes.retain(|node| {
        !matches!(node, Node::Stmt(Stmt { kind: StmtKind::Assign { dest, value: vlk_ir::ir::Expr::Const(..), .. }, .. })
            if dest.index >= vlk_ir::ir::VARIABLE_BASE && !read.contains(&dest.index))
    });
    let mut index = 0;
    while index + 1 < nodes.len() {
        if let (
            Node::Stmt(Stmt {
                kind:
                    StmtKind::Assign {
                        dest,
                        value: vlk_ir::ir::Expr::Const(..),
                        ..
                    },
                ..
            }),
            Node::Stmt(
                ret @ Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                },
            ),
        ) = (&nodes[index], &nodes[index + 1])
            && dest.index >= vlk_ir::ir::VARIABLE_BASE
            && !vlk_ir::ir::visit::statement_reads_register(ret, dest.index)
        {
            nodes.remove(index);
            continue;
        }
        index += 1;
    }
    for node in nodes.iter_mut() {
        for child in node.bodies_mut() {
            drop_unread(child, read);
        }
    }
}

#[cfg(test)]
mod tests;
