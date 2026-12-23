//! A compiler lowers `if (a && b)` to two branches sharing where the test fails, so the
//! block after the condition has two entries and needs a goto. Joined, the condition is
//! one test whose second part runs only when needed, as in C.

use rustc_hash::FxHashMap;

use super::Node;
use vlk_ir::ir::cfg::predecessor_counts;
use vlk_ir::ir::{Cond, Expr, FunctionIr, Stmt, StmtKind};

const MAX_TESTS: usize = 4;

pub(super) fn fold_conditions(nodes: &mut Vec<Node>) {
    for body in nodes.iter_mut().flat_map(Node::bodies_mut) {
        fold_conditions(body);
    }
    let mut at = 0;
    while at < nodes.len() {
        if let Some(combined) = nested_guard(&nodes[at]) {
            nodes[at] = combined;
            continue;
        }
        if let Some(next) = nodes.get(at + 1)
            && let Some(combined) = terminal_guards(&nodes[at], next)
        {
            nodes[at] = combined;
            nodes.remove(at + 1);
            continue;
        }
        at += 1;
    }
}

/// The only side of an `if` with code, when its test compares values.
fn guarded(node: &Node) -> Option<&[Node]> {
    match node {
        Node::If {
            cond, then, els, ..
        } if value_comparison(*cond) => match (then.as_slice(), els.as_slice()) {
            ([], []) => None,
            (body, []) | ([], body) => Some(body),
            _ => None,
        },
        _ => None,
    }
}

/// The value that is not zero where the code [`guarded`] finds runs.
fn guard(node: &Node) -> Option<Expr> {
    let Node::If {
        cond,
        lhs,
        rhs,
        then,
        ..
    } = node
    else {
        return None;
    };
    let condition = truth(*cond, lhs, rhs);
    Some(if then.is_empty() {
        truth(Cond::Eq, &condition, &Expr::Const(0))
    } else {
        condition
    })
}

fn combined_guard(first: Expr, second: Expr, body: &[Node], either: bool) -> Option<Node> {
    let (then, els) = if either {
        (Expr::Const(1), second)
    } else {
        (second, Expr::Const(0))
    };
    let condition = Expr::Select {
        cond: Cond::Ne,
        lhs: Box::new(first),
        rhs: Box::new(Expr::Const(0)),
        then: Box::new(then),
        els: Box::new(els),
    };
    if comparison_count(&condition) > MAX_TESTS {
        return None;
    }
    Some(Node::If {
        cond: Cond::Ne,
        lhs: condition,
        rhs: Expr::Const(0),
        then: body.to_vec(),
        els: Vec::new(),
        at: None,
    })
}

fn nested_guard(node: &Node) -> Option<Node> {
    let Some([inner]) = guarded(node) else {
        return None;
    };
    let body = guarded(inner)?;
    combined_guard(guard(node)?, guard(inner)?, body, false)
}

fn terminal_guards(first: &Node, second: &Node) -> Option<Node> {
    use super::merge_exits::same_statement;

    let (Some(body), Some(other)) = (guarded(first), guarded(second)) else {
        return None;
    };
    let (Some((last, prefix)), Some((other_last, other_prefix))) =
        (body.split_last(), other.split_last())
    else {
        return None;
    };
    let same = match (last, other_last) {
        (
            Node::Stmt(
                one @ (Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::Br { .. },
                    ..
                }),
            ),
            Node::Stmt(two),
        ) => same_statement(one, two),
        (
            Node::Stmt(Stmt {
                kind: StmtKind::Trap,
                ..
            }),
            Node::Stmt(Stmt {
                kind: StmtKind::Trap,
                ..
            }),
        )
        | (
            Node::Stmt(Stmt {
                kind: StmtKind::ExceptionReturn,
                ..
            }),
            Node::Stmt(Stmt {
                kind: StmtKind::ExceptionReturn,
                ..
            }),
        )
        | (Node::Break { .. }, Node::Break { .. })
        | (Node::Continue { .. }, Node::Continue { .. }) => true,
        _ => false,
    };
    if !same || prefix.len() != other_prefix.len() {
        return None;
    }
    for (one, two) in prefix.iter().zip(other_prefix) {
        let (
            Node::Stmt(
                one @ (Stmt {
                    kind: StmtKind::Assign { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::Store { .. },
                    ..
                }),
            ),
            Node::Stmt(two),
        ) = (one, two)
        else {
            return None;
        };
        if !same_statement(one, two) {
            return None;
        }
    }
    let mut shared = body.to_vec();
    super::node::merge_origins(&mut shared, other);
    combined_guard(guard(first)?, guard(second)?, &shared, true)
}

/// The function with each block that only tests, entered from one test
/// alone and going where that test goes on one side, joined into it.
pub(super) fn short_circuited(ir: &FunctionIr) -> Option<FunctionIr> {
    if ir.blocks.iter().any(|block| {
        matches!(
            block.stmts.last(),
            Some(Stmt {
                kind: StmtKind::BrIndirect { .. },
                ..
            })
        )
    }) {
        return None;
    }
    let mut ir = ir.clone();
    let mut changed = false;
    let mut block = 0;
    let mut entries = predecessor_counts(&ir);
    let mut index = block_positions(&ir);
    while block < ir.blocks.len() {
        match join(&ir, &entries, &index, block) {
            Some((stmt, removed)) => {
                *ir.blocks[block].stmts.last_mut().expect("a test") = stmt;
                ir.blocks.remove(removed);
                entries = predecessor_counts(&ir);
                index = block_positions(&ir);
                changed = true;
                // The joined test may complete the one before it in turn.
                block = block.saturating_sub(1);
            }
            None => block += 1,
        }
    }
    changed.then_some(ir)
}

fn block_positions(ir: &FunctionIr) -> FxHashMap<u64, usize> {
    vlk_ir::ir::cfg::index(&ir.blocks)
}

// These conditions read processor flags rather than compare the two values.
fn value_comparison(cond: Cond) -> bool {
    !matches!(cond, Cond::Mi | Cond::Pl | Cond::Vs | Cond::Vc)
}

fn test(stmt: Option<&Stmt>) -> Option<(Cond, &Expr, &Expr, u64)> {
    match stmt {
        Some(Stmt {
            kind:
                StmtKind::Brif {
                    cond,
                    lhs,
                    rhs,
                    target,
                    ..
                },
            ..
        }) if value_comparison(*cond) => Some((*cond, lhs, rhs, *target)),
        _ => None,
    }
}

/// The test ending `block` joined with the block after it, or the one it
/// branches to, when that one only tests and nothing else enters it: the
/// new test and the position of the block it takes in.
fn join(
    ir: &FunctionIr,
    entries: &FxHashMap<u64, usize>,
    index: &FxHashMap<u64, usize>,
    block: usize,
) -> Option<(Stmt, usize)> {
    let Some((first, lhs, rhs, taken)) = test(ir.blocks[block].stmts.last()) else {
        return None;
    };
    let starts = |position: usize| ir.blocks.get(position).map(|block| block.start);
    let Some(fallthrough) = starts(block + 1) else {
        return None;
    };
    let position = |start: u64| index.get(&start).copied();
    let same = |one: u64, other: u64| same_place(ir, index, one, other);
    let first_test = || (first, lhs.clone(), rhs.clone());
    for second in [Some(block + 1), position(taken)].into_iter().flatten() {
        let candidate = &ir.blocks[second];
        if second == 0
            || second == block
            || entries.get(&candidate.start) != Some(&1)
            || candidate.stmts.len() != 1
        {
            continue;
        }
        let Some((cond, other_lhs, other_rhs, other)) = test(candidate.stmts.last()) else {
            continue;
        };
        let Some(after) = starts(second + 1) else {
            continue;
        };
        if [other, after].contains(&candidate.start) {
            continue;
        }
        let holds = truth(cond, other_lhs, other_rhs);
        let fails = truth(cond.invert(), other_lhs, other_rhs);
        let (test, then, els, target) = if second == block + 1 {
            if same(other, taken) {
                // a || b goes where both go; otherwise on.
                (first_test(), Expr::Const(1), holds, taken)
            } else if same(after, taken) {
                // !a && b goes where b goes; otherwise where both go.
                (
                    (first.invert(), lhs.clone(), rhs.clone()),
                    holds,
                    Expr::Const(0),
                    other,
                )
            } else {
                continue;
            }
        } else if same(other, fallthrough) {
            // a && !b goes where b falls; otherwise on.
            (first_test(), fails, Expr::Const(0), after)
        } else if same(after, fallthrough) {
            // a && b goes where b goes; otherwise on.
            (first_test(), holds, Expr::Const(0), other)
        } else {
            continue;
        };
        let (cond, lhs, rhs) = test;
        let joined = Expr::Select {
            cond,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
            then: Box::new(then),
            els: Box::new(els),
        };
        if comparison_count(&joined) > MAX_TESTS {
            continue;
        }
        let stmt = Stmt {
            at: None,
            kind: StmtKind::Brif {
                cond: Cond::Ne,
                lhs: joined,
                rhs: Expr::Const(0),
                target,
            },
        };
        return Some((stmt, second));
    }
    None
}

/// Whether going to `one` does what going to `other` does: they lead to
/// the same block, or to blocks that only return the same value.
fn same_place(ir: &FunctionIr, index: &FxHashMap<u64, usize>, one: u64, other: u64) -> bool {
    let (one, other) = (
        follow_branches(ir, index, one),
        follow_branches(ir, index, other),
    );
    if one == other {
        return true;
    }
    let stmts = |start: u64| {
        index
            .get(&start)
            .map(|position| ir.blocks[*position].stmts.as_slice())
    };
    match (stmts(one), stmts(other)) {
        (
            Some(
                [
                    Stmt {
                        kind: StmtKind::Ret { value: a, .. },
                        ..
                    },
                ],
            ),
            Some(
                [
                    Stmt {
                        kind: StmtKind::Ret { value: b, .. },
                        ..
                    },
                ],
            ),
        ) => a == b,
        (
            Some(
                [
                    Stmt {
                        kind: StmtKind::Trap,
                        ..
                    },
                ],
            ),
            Some(
                [
                    Stmt {
                        kind: StmtKind::Trap,
                        ..
                    },
                ],
            ),
        )
        | (
            Some(
                [
                    Stmt {
                        kind: StmtKind::ExceptionReturn,
                        ..
                    },
                ],
            ),
            Some(
                [
                    Stmt {
                        kind: StmtKind::ExceptionReturn,
                        ..
                    },
                ],
            ),
        ) => true,
        _ => false,
    }
}

/// Where control goes from a block start, past blocks that only jump or are empty.
pub(super) fn follow_branches(
    ir: &FunctionIr,
    index: &FxHashMap<u64, usize>,
    mut target: u64,
) -> u64 {
    for _ in 0..8 {
        let Some(position) = index.get(&target).copied() else {
            break;
        };
        match ir.blocks[position].stmts.as_slice() {
            [
                Stmt {
                    kind: StmtKind::Br { target: next, .. },
                    ..
                },
            ] if *next != target => target = *next,
            [] if let Some(next) = ir.blocks.get(position + 1) => target = next.start,
            _ => break,
        }
    }
    target
}

/// A test as a truth value, one when it holds; a joined test already is one.
fn truth(cond: Cond, lhs: &Expr, rhs: &Expr) -> Expr {
    if cond == Cond::Ne && matches!(rhs, Expr::Const(0)) && is_truth(lhs) {
        return lhs.clone();
    }
    Expr::Select {
        cond,
        lhs: Box::new(lhs.clone()),
        rhs: Box::new(rhs.clone()),
        then: Box::new(Expr::Const(1)),
        els: Box::new(Expr::Const(0)),
    }
}

fn is_truth(expr: &Expr) -> bool {
    match expr {
        Expr::Select { then, els, .. } => [then, els]
            .into_iter()
            .all(|value| matches!(value.as_ref(), Expr::Const(0 | 1)) || is_truth(value)),
        _ => false,
    }
}

fn comparison_count(expr: &Expr) -> usize {
    match expr {
        Expr::Select { lhs, then, els, .. } => {
            let own = if is_truth(lhs) {
                comparison_count(lhs)
            } else {
                1
            };
            own + [then, els]
                .into_iter()
                .map(|value| {
                    if is_truth(value) {
                        comparison_count(value)
                    } else {
                        0
                    }
                })
                .sum::<usize>()
        }
        _ => 0,
    }
}

#[cfg(test)]
mod tests;
