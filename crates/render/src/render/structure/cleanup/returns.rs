use super::terminates;
use crate::render::structure::Node;
use crate::render::structure::node::{for_each, has_label, jumps, leaves, writes};
use rustc_hash::FxHashMap;
use vlk_ir::ir::{Stmt, StmtKind};

const TAIL_STATEMENTS: usize = 6;

pub(super) const TAIL_LINES: usize = 8;

pub(crate) fn flatten_early_returns(nodes: &mut Vec<Node>) {
    for node in nodes.iter_mut() {
        for child in node.bodies_mut() {
            flatten_early_returns(child);
        }
    }

    let leaves_early = |node: &Node| matches!(node, Node::If { then, els, .. } if !els.is_empty() && terminates(then));
    if !nodes.iter().any(leaves_early) {
        return;
    }
    let mut flattened = Vec::with_capacity(nodes.len());
    for node in nodes.drain(..) {
        match node {
            Node::If {
                at,
                cond,
                width,
                lhs,
                rhs,
                then,
                els,
                ..
            } if !els.is_empty() && terminates(&then) => {
                flattened.push(Node::If {
                    width,
                    cond,
                    lhs,
                    rhs,
                    then,
                    els: Vec::new(),
                    at,
                });
                flattened.extend(els);
            }
            other => flattened.push(other),
        }
    }
    *nodes = flattened;
}

/// Replaces each jump to a label that only runs a few statements before returning, or
/// trapping after a call that does not return, with those statements. A one-line tail
/// such as `return f(x);` is copied to every jump.
pub(crate) fn inline_return_tails(nodes: &mut Vec<Node>) {
    /// Whether `nodes` fit in `remaining` statements, jumping only to
    /// `known` tails; the first label looked up and not known goes to
    /// `missing`.
    fn bounded(
        nodes: &[Node],
        remaining: &mut usize,
        known: &FxHashMap<u64, Vec<Node>>,
        missing: &mut Vec<u64>,
    ) -> bool {
        fn cleanup(nodes: &[Node]) -> bool {
            nodes.iter().any(|node| match node {
                Node::Stmt(
                    Stmt {
                        kind: StmtKind::Store { .. },
                        ..
                    }
                    | Stmt {
                        kind: StmtKind::Call(_),
                        ..
                    },
                ) => true,
                Node::If { then, els, .. } => cleanup(then) || cleanup(els),
                _ => false,
            })
        }
        for node in nodes {
            if let Node::Stmt(Stmt {
                kind: StmtKind::Br { target, .. },
                ..
            }) = node
            {
                let Some(tail) = known.get(target) else {
                    missing.push(*target);
                    return false;
                };
                if !cleanup(tail) || !bounded(tail, remaining, known, missing) {
                    return false;
                }
                continue;
            }
            let Some(left) = remaining.checked_sub(1) else {
                return false;
            };
            *remaining = left;
            match node {
                Node::Stmt(
                    Stmt {
                        kind: StmtKind::Assign { .. },
                        ..
                    }
                    | Stmt {
                        kind: StmtKind::Store { .. },
                        ..
                    }
                    | Stmt {
                        kind: StmtKind::Call(_),
                        ..
                    }
                    | Stmt {
                        kind: StmtKind::Unsupported { .. },
                        ..
                    }
                    | Stmt {
                        kind: StmtKind::Ret { .. },
                        ..
                    }
                    | Stmt {
                        kind: StmtKind::Trap(_),
                        ..
                    }
                    | Stmt {
                        kind: StmtKind::ExceptionReturn,
                        ..
                    },
                ) => {}
                Node::Stmt(Stmt {
                    kind: StmtKind::Brif { target, .. },
                    ..
                }) => {
                    let Some(tail) = known.get(target) else {
                        missing.push(*target);
                        return false;
                    };
                    if !cleanup(tail) || !bounded(tail, remaining, known, missing) {
                        return false;
                    }
                }
                Node::If { then, els, .. } => {
                    if !bounded(then, remaining, known, missing)
                        || !bounded(els, remaining, known, missing)
                    {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        true
    }
    /// Each label in order, with where in `reach` the statements that run
    /// after it are, as far as a tail can reach.
    fn collect<'a>(
        nodes: &'a [Node],
        following: &[&'a Node],
        candidates: &mut Vec<(u64, std::ops::Range<usize>)>,
        reach: &mut Vec<&'a Node>,
    ) {
        for index in 0..nodes.len() {
            if let Node::Label(label) = nodes[index] {
                // Each statement but a jump to a tail takes one of the
                // bounded statements, and the jump ends the tail.
                let start = reach.len();
                reach.extend(
                    nodes[index + 1..]
                        .iter()
                        .chain(following.iter().copied())
                        .filter(|node| !matches!(node, Node::Label(_)))
                        .take(TAIL_STATEMENTS + 2),
                );
                candidates.push((label, start..reach.len()));
            }
            if let Node::If { then, els, .. } = &nodes[index] {
                // Either arm falls through to the enclosing sequence. Keep
                // only as much of that sequence as a bounded tail can use.
                let continuation: Vec<&Node> = nodes[index + 1..]
                    .iter()
                    .chain(following.iter().copied())
                    .filter(|node| !matches!(node, Node::Label(_)))
                    .take(TAIL_STATEMENTS + 1)
                    .collect();
                collect(then, &continuation, candidates, reach);
                collect(els, &continuation, candidates, reach);
            } else {
                // Loop bodies repeat and switch cases may fall into another
                // case, so neither inherits the enclosing continuation.
                for child in nodes[index].bodies() {
                    collect(child, &[], candidates, reach);
                }
            }
        }
    }
    /// The tail that starts with `reach`, when it ends within the bound.
    fn tail(
        reach: &[&Node],
        known: &FxHashMap<u64, Vec<Node>>,
        missing: &mut Vec<u64>,
    ) -> Option<Vec<Node>> {
        let mut tail = Vec::new();
        let mut remaining = TAIL_STATEMENTS + 1;
        for next in reach {
            if !bounded(std::slice::from_ref(*next), &mut remaining, known, missing) {
                return None;
            }
            let mut expanded = vec![(*next).clone()];
            replace(&mut expanded, known, missing);
            tail.extend(expanded);
            if leaves(&tail) {
                return Some(tail);
            }
        }
        None
    }
    fn replace(nodes: &mut Vec<Node>, tails: &FxHashMap<u64, Vec<Node>>, missing: &mut Vec<u64>) {
        let mut index = 0;
        while index < nodes.len() {
            if let Node::Stmt(Stmt {
                at,
                kind:
                    StmtKind::Brif {
                        cond,
                        width,
                        lhs,
                        rhs,
                        target,
                        ..
                    },
            }) = &nodes[index]
            {
                let Some(tail) = tails.get(target) else {
                    missing.push(*target);
                    index += 1;
                    continue;
                };
                nodes[index] = Node::If {
                    width: *width,
                    cond: *cond,
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                    then: tail.clone(),
                    els: Vec::new(),
                    at: *at,
                };
                index += 1;
                continue;
            }
            if let Node::Stmt(Stmt {
                kind: StmtKind::Br { target, .. },
                ..
            }) = &nodes[index]
            {
                let Some(tail) = tails.get(target) else {
                    missing.push(*target);
                    index += 1;
                    continue;
                };
                let tail = tail.clone();
                let length = tail.len();
                nodes.splice(index..=index, tail);
                index += length;
                continue;
            }
            for child in nodes[index].bodies_mut() {
                replace(child, tails, missing);
            }
            index += 1;
        }
    }
    let mut candidates = Vec::new();
    let mut reach = Vec::new();
    collect(nodes, &[], &mut candidates, &mut reach);
    let mut tails = FxHashMap::default();
    // A cleanup may jump to another short cleanup before returning or
    // resuming unwinding. Only expand tails already known to terminate;
    // cycles stay as branches, and the expanded body keeps the same bound.
    // A label tried before is tried again only once a label it missed is
    // known: nothing else it looked at changes.
    let mut missed: Vec<Option<Vec<u64>>> = vec![None; candidates.len()];
    for _ in 0..=TAIL_STATEMENTS {
        let mut found = FxHashMap::default();
        for ((label, range), missed) in candidates.iter().zip(&mut missed) {
            if tails.contains_key(label)
                || missed
                    .as_ref()
                    .is_some_and(|missed| !missed.iter().any(|target| tails.contains_key(target)))
            {
                continue;
            }
            let mut missing = Vec::new();
            if let Some(tail) = tail(&reach[range.clone()], &tails, &mut missing) {
                found.insert(*label, tail);
            }
            *missed = Some(missing);
        }
        if found.is_empty() {
            break;
        }
        tails.extend(found);
    }
    let counts = jumps(nodes);
    tails.retain(|label, tail| {
        let added = added_lines(tail);
        added.saturating_mul(counts.get(label).copied().unwrap_or(0)) <= TAIL_LINES
    });
    if !tails.is_empty() {
        replace(nodes, &tails, &mut Vec::new());
    }
}

/// How many more lines a copy of `tail` takes than the goto it replaces:
/// one per statement before the last, but a return of what a call just
/// returned prints with the call.
fn added_lines(tail: &[Node]) -> usize {
    let fused = matches!(
        tail,
        [
            ..,
            Node::Stmt(Stmt {
                kind: StmtKind::Call(_),
                ..
            }),
            Node::Stmt(Stmt {
                kind: StmtKind::Ret { .. },
                ..
            })
        ]
    );
    let lines: usize = tail
        .iter()
        .map(|node| match node {
            Node::If { then, els, .. } => {
                2 + added_lines(then)
                    + usize::from(!then.is_empty())
                    + if els.is_empty() {
                        0
                    } else {
                        1 + added_lines(els) + 1
                    }
            }
            _ => 1,
        })
        .sum();
    lines.saturating_sub(1 + usize::from(fused))
}

/// Returns the constant a variable holds on each path to a return, where
/// the path set it last, and drops assignments nothing reads any more.
pub(crate) fn return_known_constants(nodes: &mut Vec<Node>) {
    use vlk_ir::ir::Expr;
    type Known = rustc_hash::FxHashMap<u16, u64>;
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
                        Expr::Reg { index, .. } => known.get(index).map(|c| Expr::number(*c)),
                        Expr::Bin {
                            op: vlk_ir::ir::BinOp::And,
                            lhs,
                            rhs,
                            ..
                        } => match (lhs.as_ref(), rhs.as_ref()) {
                            (Expr::Reg { index, .. }, Expr::Const(mask, _)) => {
                                known.get(index).map(|c| Expr::number(c & mask))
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
                        value: Expr::Const(c, _),
                        ..
                    } = &mut stmt.kind
                        && dest.index >= vlk_ir::ir::VARIABLE_BASE
                        && dest.width == 64
                    {
                        known.insert(dest.index, *c);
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
