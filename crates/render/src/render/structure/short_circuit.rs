//! A compiler lowers `if (a && b)` to two branches sharing where the test fails, so the
//! block after the condition has two entries and needs a goto. Joined, the condition is
//! one test whose second part runs only when needed, as in C.

use rustc_hash::FxHashMap;

use super::Node;
use vlk_ir::ir::cfg::{Cfg, JumpEnds};
use vlk_ir::ir::{Cond, Expr, FunctionIr, Select, Stmt, StmtKind};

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
        width,
        lhs,
        rhs,
        then,
        ..
    } = node
    else {
        return None;
    };
    let condition = truth(*cond, *width, lhs, rhs);
    Some(if then.is_empty() {
        truth(Cond::Eq, 64, &condition, &Expr::number(0))
    } else {
        condition
    })
}

fn combined_guard(first: Expr, second: Expr, body: &[Node], either: bool) -> Option<Node> {
    let (then, els) = if either {
        (Expr::number(1), second)
    } else {
        (second, Expr::number(0))
    };
    let condition = Expr::select(Cond::Ne, 64, first, Expr::number(0), then, els);
    if comparison_count(&condition) > MAX_TESTS {
        return None;
    }
    Some(Node::If {
        width: 64,
        cond: Cond::Ne,
        lhs: condition,
        rhs: Expr::number(0),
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
                kind: StmtKind::Trap(_),
                ..
            }),
            Node::Stmt(Stmt {
                kind: StmtKind::Trap(_),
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
    if ir.code.blocks.iter().any(|block| {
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
    let graph = Cfg::of(ir);
    let index = &graph.index;
    let ends = JumpEnds::new(&ir.code.blocks, index);
    let mut entries: Vec<usize> = graph.predecessors.iter().map(<[_]>::len).collect();
    let mut joined: Option<FunctionIr> = None;
    let mut following: Vec<usize> = (1..=ir.code.blocks.len()).collect();
    let mut taken_in = vec![false; ir.code.blocks.len()];
    let mut block = 0;
    while block < ir.code.blocks.len() {
        let current = joined.as_ref().unwrap_or(ir);
        let found = if taken_in[block] {
            None
        } else {
            join(current, &entries, index, &ends, &following, block)
        };
        let Some((stmt, second)) = found else {
            block += 1;
            continue;
        };
        let leads = |ir: &FunctionIr, following: &[usize], block: usize| {
            let last = ir.code.blocks[block].stmts.last();
            let mut next: Vec<usize> = last
                .into_iter()
                .flat_map(Stmt::targets)
                .filter_map(|target| index.get(target).copied())
                .collect();
            next.extend((following[block] < ir.code.blocks.len()).then_some(following[block]));
            next
        };
        for left in [block, second] {
            for next in leads(current, &following, left) {
                entries[next] -= 1;
            }
        }
        let current = joined.get_or_insert_with(|| ir.clone());
        *current.code.blocks[block].stmts.last_mut().expect("a test") = stmt;
        taken_in[second] = true;
        // What fell to the block taken in falls to the one after it.
        if following[block] == second {
            following[block] = following[second];
        }
        for next in leads(current, &following, block) {
            entries[next] += 1;
        }
        // The joined test may complete the one before it in turn.
        block = (0..block)
            .rev()
            .find(|before| !taken_in[*before])
            .unwrap_or(block);
    }
    let mut joined = joined?;
    let mut taken_in = taken_in.into_iter();
    joined
        .code
        .blocks
        .retain(|_| taken_in.next() == Some(false));
    Some(joined)
}

// These conditions read processor flags rather than compare the two values.
fn value_comparison(cond: Cond) -> bool {
    !matches!(cond, Cond::Mi | Cond::Pl | Cond::Vs | Cond::Vc)
}

fn test(stmt: Option<&Stmt>) -> Option<(Cond, u8, &Expr, &Expr, u64)> {
    match stmt {
        Some(Stmt {
            kind:
                StmtKind::Brif {
                    cond,
                    width,
                    lhs,
                    rhs,
                    target,
                    ..
                },
            ..
        }) if value_comparison(*cond) => Some((*cond, *width, lhs, rhs, *target)),
        _ => None,
    }
}

/// The test ending `block` joined with the block after it, or the one it
/// branches to, when that one only tests and nothing else enters it: the
/// new test and the position of the block it takes in.
fn join(
    ir: &FunctionIr,
    entries: &[usize],
    index: &FxHashMap<u64, usize>,
    ends: &JumpEnds,
    following: &[usize],
    block: usize,
) -> Option<(Stmt, usize)> {
    let (first, width, lhs, rhs, taken) = test(ir.code.blocks[block].stmts.last())?;
    let starts = |position: usize| ir.code.blocks.get(position).map(|block| block.start);
    let next = following[block];
    let fallthrough = starts(next)?;
    let position = |start: u64| index.get(&start).copied();
    let same = |one: u64, other: u64| same_place(ir, index, ends, one, other);
    let first_test = || (first, lhs.clone(), rhs.clone());
    for second in [Some(next), position(taken)].into_iter().flatten() {
        let candidate = &ir.code.blocks[second];
        if second == 0 || second == block || entries[second] != 1 || candidate.stmts.len() != 1 {
            continue;
        }
        let Some((cond, other_width, other_lhs, other_rhs, other)) = test(candidate.stmts.last())
        else {
            continue;
        };
        let Some(after) = starts(following[second]) else {
            continue;
        };
        if [other, after].contains(&candidate.start) {
            continue;
        }
        let holds = truth(cond, other_width, other_lhs, other_rhs);
        let fails = truth(cond.invert(), other_width, other_lhs, other_rhs);
        let (test, then, els, target) = if second == next {
            if same(other, taken) {
                // a || b goes where both go; otherwise on.
                (first_test(), Expr::number(1), holds, taken)
            } else if same(after, taken) {
                // !a && b goes where b goes; otherwise where both go.
                (
                    (first.invert(), lhs.clone(), rhs.clone()),
                    holds,
                    Expr::number(0),
                    other,
                )
            } else {
                continue;
            }
        } else if same(other, fallthrough) {
            // a && !b goes where b falls; otherwise on.
            (first_test(), fails, Expr::number(0), after)
        } else if same(after, fallthrough) {
            // a && b goes where b goes; otherwise on.
            (first_test(), holds, Expr::number(0), other)
        } else {
            continue;
        };
        let (cond, lhs, rhs) = test;
        let joined = Expr::select(cond, width, lhs, rhs, then, els);
        if comparison_count(&joined) > MAX_TESTS {
            continue;
        }
        let stmt = Stmt::branch_if(Cond::Ne, 64, joined, Expr::number(0), target);
        return Some((stmt, second));
    }
    None
}

/// Whether going to `one` does what going to `other` does: they lead to
/// the same block, or to blocks that only return the same value.
fn same_place(
    ir: &FunctionIr,
    index: &FxHashMap<u64, usize>,
    ends: &JumpEnds,
    one: u64,
    other: u64,
) -> bool {
    let (one, other) = (ends.of(one), ends.of(other));
    if one == other {
        return true;
    }
    let stmts = |start: u64| {
        index
            .get(&start)
            .map(|position| ir.code.blocks[*position].stmts.as_slice())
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
                        kind: StmtKind::Trap(_),
                        ..
                    },
                ],
            ),
            Some(
                [
                    Stmt {
                        kind: StmtKind::Trap(_),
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

/// A test as a truth value, one when it holds; a joined test already is one.
fn truth(cond: Cond, width: u8, lhs: &Expr, rhs: &Expr) -> Expr {
    if cond == Cond::Ne && matches!(rhs, Expr::Const(0, _)) && is_truth(lhs) {
        return lhs.clone();
    }
    Expr::holds(cond, width, lhs.clone(), rhs.clone())
}

fn is_truth(expr: &Expr) -> bool {
    match expr {
        Expr::Select(select) => [&select.then, &select.els]
            .into_iter()
            .all(|value| matches!(value, Expr::Const(0 | 1, _)) || is_truth(value)),
        _ => false,
    }
}

fn comparison_count(expr: &Expr) -> usize {
    match expr {
        Expr::Select(select) => {
            let Select { lhs, then, els, .. } = &**select;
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
