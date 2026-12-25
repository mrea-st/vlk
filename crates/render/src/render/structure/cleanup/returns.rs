use crate::render::structure::Node;
use crate::render::structure::node::{ends, has_label, read_counts, writes};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{Stmt, StmtKind};

/// Returns the constant a variable holds on each path to a return, where
/// the path set it last, and drops assignments nothing reads any more.
pub(crate) fn return_known_constants(nodes: &mut Vec<Node>) {
    use vlk_ir::ir::Expr;
    type Known = rustc_hash::FxHashMap<RegisterIndex, Expr>;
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
                    let mut other = known.clone();
                    walk(then, known);
                    walk(els, &mut other);
                    if ends(then) {
                        *known = other;
                    } else if !ends(els) {
                        known.retain(|variable, value| other.get(variable) == Some(value));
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
    drop_unread_constants(nodes, |_| false);
}

/// Drops the assignments of constants to variables nothing reads that are not
/// to be `kept`, and those right before a return that does not read them.
pub(crate) fn drop_unread_constants(nodes: &mut Vec<Node>, kept: impl Fn(RegisterIndex) -> bool) {
    let read = read_counts(nodes);
    drop_unread(
        nodes,
        &|variable| kept(variable) || read.contains_key(&variable),
        &kept,
    );
}

fn drop_unread(
    nodes: &mut Vec<Node>,
    read: &impl Fn(RegisterIndex) -> bool,
    kept: &impl Fn(RegisterIndex) -> bool,
) {
    nodes.retain(|node| {
        !matches!(node, Node::Stmt(Stmt { kind: StmtKind::Assign { dest, value: vlk_ir::ir::Expr::Const(..), .. }, .. })
            if dest.index >= vlk_ir::ir::VARIABLE_BASE && !read(dest.index))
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
            && !kept(dest.index)
            && !vlk_ir::ir::visit::statement_reads_register(ret, dest.index)
        {
            nodes.remove(index);
            continue;
        }
        index += 1;
    }
    for node in nodes.iter_mut() {
        for child in node.bodies_mut() {
            drop_unread(child, read, kept);
        }
    }
}

#[cfg(test)]
mod tests;
