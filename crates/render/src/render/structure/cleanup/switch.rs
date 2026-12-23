use crate::render::structure::Node;
use crate::render::structure::node::{breaks_out, ends, jumps, leaves, merge_origins, read_counts};
use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::visit::unmasked;
use vlk_ir::ir::{Call, Cond, Expr, Stmt, StmtKind};

/// Places a continuation in the case that reaches it, letting the other
/// cases break directly to the shared exit after the switch.
pub(crate) fn fold_switch_exits(nodes: &mut Vec<Node>) {
    for position in (0..nodes.len()).rev() {
        let Node::Switch { arms, default, .. } = &nodes[position] else {
            continue;
        };
        let bodies: Vec<_> = arms
            .iter()
            .map(|(_, body)| body)
            .chain(default.iter())
            .collect();
        if bodies.iter().any(|body| !ends(body)) {
            continue;
        }
        let exits: usize = bodies.iter().map(|body| switch_breaks(body)).sum();
        if exits == 0 {
            continue;
        }
        let targets: FxHashSet<u64> = bodies
            .iter()
            .flat_map(|body| jumps(body).into_keys())
            .collect();
        let destination = nodes[position + 1..]
            .iter()
            .position(|node| matches!(node, Node::Label(label) if targets.contains(label)))
            .map(|offset| position + 1 + offset);
        let Some(destination) = destination else {
            continue;
        };
        let skipped = &nodes[position + 1..destination];
        if skipped.is_empty()
            || breaks_out(skipped)
            || (exits != 1
                && (skipped.len() > 3
                    || skipped.iter().any(|node| {
                        !matches!(
                            node,
                            Node::Stmt(
                                Stmt {
                                    kind: StmtKind::Assign { .. },
                                    ..
                                } | Stmt {
                                    kind: StmtKind::Store { .. },
                                    ..
                                }
                            )
                        )
                    })))
        {
            continue;
        }
        let Node::Label(target) = nodes[destination] else {
            continue;
        };
        let skipped: Vec<_> = nodes.drain(position + 1..destination).collect();
        let Node::Switch { arms, default, .. } = &mut nodes[position] else {
            unreachable!("the switch remains in place");
        };
        for body in arms
            .iter_mut()
            .map(|(_, body)| body)
            .chain(default.iter_mut())
        {
            extend_switch_exits(body, &skipped, target);
        }
    }
    for node in nodes {
        for body in node.bodies_mut() {
            fold_switch_exits(body);
        }
    }
}

fn switch_breaks(nodes: &[Node]) -> usize {
    nodes
        .iter()
        .map(|node| match node {
            Node::Break { .. } => 1,
            Node::If { then, els, .. } => switch_breaks(then) + switch_breaks(els),
            _ => 0,
        })
        .sum()
}

fn extend_switch_exits(nodes: &mut Vec<Node>, tail: &[Node], target: u64) {
    let mut out = Vec::new();
    for mut node in nodes.drain(..) {
        match &mut node {
            Node::Break { .. } => out.extend_from_slice(tail),
            Node::Stmt(Stmt {
                kind: StmtKind::Br {
                    target: address, ..
                },
                ..
            }) if *address == target => {
                node = Node::Break { at: None };
            }
            Node::If { then, els, .. } => {
                extend_switch_exits(then, tail, target);
                extend_switch_exits(els, tail, target);
            }
            _ => {}
        }
        out.push(node);
    }
    *nodes = out;
}

/// Orders case bodies along their edges so those edges can
/// fall through. Bodies are moved once, without copying a shared suffix.
pub(crate) fn order_switch_cases(nodes: &mut [Node]) {
    for node in nodes {
        for body in node.bodies_mut() {
            order_switch_cases(body);
        }
        let Node::Switch { arms, default, .. } = node else {
            continue;
        };
        // Reordering an existing fallthrough would change its destination.
        if arms.iter().any(|(_, body)| !ends(body)) {
            continue;
        }
        let mut position = 0;
        while position < arms.len() {
            let [
                Node::Stmt(Stmt {
                    kind: StmtKind::Br { target, .. },
                    ..
                }),
            ] = arms[position].1.as_slice()
            else {
                position += 1;
                continue;
            };
            let destination = arms.iter().position(|(_, body)| starts_at(body, *target));
            if let Some(destination) = destination {
                let (values, _) = arms.remove(position);
                let destination = destination - usize::from(destination > position);
                arms[destination].0.extend(values);
            } else {
                position += 1;
            }
        }
        let mut first = rustc_hash::FxHashMap::default();
        for (position, (_, body)) in arms.iter().enumerate() {
            for node in body {
                let Node::Label(label) = node else {
                    break;
                };
                first.entry(*label).or_insert(position);
            }
        }
        let next: Vec<Option<usize>> = arms
            .iter()
            .map(|(_, body)| match body.last() {
                Some(Node::Stmt(Stmt {
                    kind: StmtKind::Br { target, .. },
                    ..
                })) => first.get(target).copied(),
                _ => jumps(body)
                    .keys()
                    .filter_map(|target| first.get(target).copied())
                    .min(),
            })
            .collect();
        let mut incoming = vec![false; arms.len()];
        for destination in next.iter().flatten() {
            incoming[*destination] = true;
        }
        let starts = (0..arms.len())
            .filter(|position| !incoming[*position])
            .chain(0..arms.len());
        let mut pending: Vec<_> = arms.drain(..).map(Some).collect();
        for start in starts {
            let mut position = start;
            while let Some(arm) = pending[position].take() {
                arms.push(arm);
                match next[position] {
                    Some(destination) => position = destination,
                    None => break,
                }
            }
        }
        for position in 0..arms.len() {
            let next = arms
                .get(position + 1)
                .map(|(_, body)| body)
                .or(default.as_ref());
            let target = next.and_then(|body| match body.first() {
                Some(Node::Label(target)) => Some(*target),
                _ => None,
            });
            let Some(target) = target else {
                continue;
            };
            let body = &mut arms[position].1;
            // Let the forward-exit folds see the next case without moving it.
            body.push(Node::Label(target));
            super::fold_forward_exits(body);
            super::fold_label_branches(body);
            super::drop_jumps_to_next(body, None);
            body.pop();
        }
    }
}

fn starts_at(body: &[Node], target: u64) -> bool {
    body.iter()
        .take_while(|node| matches!(node, Node::Label(_)))
        .any(|node| matches!(node, Node::Label(label) if *label == target))
}

fn same_call(left: &Stmt, right: &Stmt) -> bool {
    match (left, right) {
        (
            Stmt {
                kind:
                    StmtKind::Call(Call {
                        kind,
                        target,
                        through,
                        convention,
                        args,
                        floats_named,
                        outputs,
                        clobbers,
                        via,
                        ..
                    }),
                ..
            },
            Stmt {
                kind:
                    StmtKind::Call(Call {
                        kind: other_kind,
                        target: other_target,
                        through: other_through,
                        convention: other_convention,
                        args: other_args,
                        floats_named: other_floats_named,
                        outputs: other_outputs,
                        clobbers: other_clobbers,
                        via: other_via,
                        ..
                    }),
                ..
            },
        ) => {
            (
                kind,
                target,
                through,
                convention,
                args,
                floats_named,
                outputs,
                clobbers,
                via,
            ) == (
                other_kind,
                other_target,
                other_through,
                other_convention,
                other_args,
                other_floats_named,
                other_outputs,
                other_clobbers,
                other_via,
            )
        }
        _ => false,
    }
}

fn same_body(left: &[Node], right: &[Node], merge_calls: bool) -> bool {
    use crate::render::structure::merge_exits::same_statement;

    left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|(left, right)| match (left, right) {
                (
                    Node::Stmt(
                        left @ Stmt {
                            kind: StmtKind::Call(_),
                            ..
                        },
                    ),
                    Node::Stmt(
                        right @ Stmt {
                            kind: StmtKind::Call(_),
                            ..
                        },
                    ),
                ) if merge_calls => same_call(left, right),
                (Node::Stmt(left), Node::Stmt(right)) => same_statement(left, right),
                (Node::Break { .. }, Node::Break { .. }) => true,
                (
                    Node::If {
                        cond,
                        width,
                        lhs,
                        rhs,
                        then,
                        els,
                        ..
                    },
                    Node::If {
                        cond: other_cond,
                        width: other_width,
                        lhs: other_lhs,
                        rhs: other_rhs,
                        then: other_then,
                        els: other_els,
                        ..
                    },
                ) => {
                    cond == other_cond
                        && width == other_width
                        && lhs == other_lhs
                        && rhs == other_rhs
                        && same_body(then, other_then, merge_calls)
                        && same_body(els, other_els, merge_calls)
                }
                (
                    Node::Switch {
                        width,
                        index,
                        arms,
                        default,
                        ..
                    },
                    Node::Switch {
                        width: other_width,
                        index: other_index,
                        arms: other_arms,
                        default: other_default,
                        ..
                    },
                ) => {
                    width == other_width
                        && index == other_index
                        && arms.len() == other_arms.len()
                        && arms.iter().zip(other_arms).all(
                            |((values, body), (other_values, other_body))| {
                                values == other_values && same_body(body, other_body, merge_calls)
                            },
                        )
                        && match (default, other_default) {
                            (None, None) => true,
                            (Some(body), Some(other)) => same_body(body, other, merge_calls),
                            _ => false,
                        }
                }
                _ => false,
            })
}

/// A number equal for any two bodies `same_body` accepts.
fn body_digest(body: &[Node]) -> u64 {
    use std::hash::{Hash, Hasher};

    let mut hasher = rustc_hash::FxHasher::default();
    body.len().hash(&mut hasher);
    for node in body {
        match node {
            Node::Stmt(Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            }) => (0u8, dest, value).hash(&mut hasher),
            Node::Stmt(Stmt {
                kind: StmtKind::Store {
                    addr, value, width, ..
                },
                ..
            }) => (1u8, addr, value, width).hash(&mut hasher),
            Node::Stmt(Stmt {
                kind: StmtKind::Ret { value, .. },
                ..
            }) => (2u8, value).hash(&mut hasher),
            Node::Stmt(Stmt {
                kind: StmtKind::Br { target, .. },
                ..
            }) => (3u8, target).hash(&mut hasher),
            Node::Stmt(_) => 4u8.hash(&mut hasher),
            Node::Break { .. } => 5u8.hash(&mut hasher),
            Node::If { .. } => 6u8.hash(&mut hasher),
            Node::Switch { .. } => 7u8.hash(&mut hasher),
            _ => 8u8.hash(&mut hasher),
        }
    }
    hasher.finish()
}

/// Shares identical label-free case bodies, straight-line tails, and successive case prefixes.
pub(crate) fn share_switch_tails(nodes: &mut [Node], merge_calls: bool) {
    use crate::render::structure::merge_exits::{Statement, comparable_statement};

    let key = |body: &[Node]| -> Option<Vec<Option<Statement>>> {
        if !ends(body) {
            return None;
        }
        let mut out = Vec::new();
        for (position, node) in body.iter().enumerate() {
            match node {
                Node::Break { .. } if position + 1 == body.len() => out.push(None),
                Node::Stmt(stmt) => {
                    let Some(stmt) = comparable_statement(stmt) else {
                        return None;
                    };
                    if matches!(stmt, Statement::Branch(_))
                        || (matches!(stmt, Statement::Return(_)) && position + 1 != body.len())
                    {
                        return None;
                    }
                    out.push(Some(stmt));
                }
                _ => return None,
            }
        }
        Some(out)
    };
    for node in nodes {
        for body in node.bodies_mut() {
            share_switch_tails(body, merge_calls);
        }
        if let Some(shared) = share_case_prefixes(node) {
            *node = shared;
            continue;
        }
        let Node::Switch { arms, default, .. } = node else {
            continue;
        };
        if arms.iter().any(|(_, body)| !ends(body)) {
            continue;
        }
        let mut digests: Vec<u64> = arms.iter().map(|(_, body)| body_digest(body)).collect();
        let mut position = 0;
        while position < arms.len() {
            let duplicate = (0..position).find(|other| {
                digests[*other] == digests[position]
                    && same_body(&arms[*other].1, &arms[position].1, merge_calls)
            });
            if let Some(other) = duplicate {
                digests.remove(position);
                let (values, body) = arms.remove(position);
                merge_origins(&mut arms[other].1, &body);
                arms[other].0.extend(values);
            } else {
                position += 1;
            }
        }
        let mut keys: Vec<_> = arms.iter().map(|(_, body)| key(body)).collect();
        keys.extend(default.iter().map(|body| key(body)));
        let mut next = vec![None; keys.len()];
        let mut incoming = vec![false; keys.len()];
        for source in 0..arms.len() {
            let Some(body) = &keys[source] else {
                continue;
            };
            let destination = (0..keys.len())
                .filter(|destination| *destination != source && !incoming[*destination])
                .filter(|destination| {
                    let Some(tail) = &keys[*destination] else {
                        return false;
                    };
                    // A lone break has no body to share.
                    tail.iter().any(Option::is_some)
                        && (tail.len() < body.len()
                            || (*destination == arms.len() && tail.len() == body.len()))
                        && body.ends_with(tail)
                })
                .max_by_key(|destination| keys[*destination].as_ref().map(Vec::len));
            if let Some(destination) = destination {
                next[source] = Some(destination);
                incoming[destination] = true;
            }
        }
        let default_start = if default.is_some() {
            let mut start = arms.len();
            while let Some(source) = next
                .iter()
                .position(|destination| *destination == Some(start))
            {
                start = source;
            }
            Some(start)
        } else {
            None
        };
        let starts: Vec<_> = (0..arms.len())
            .filter(|position| !incoming[*position] && Some(*position) != default_start)
            .chain(default_start.filter(|start| *start < arms.len()))
            .collect();
        let mut pending: Vec<_> = arms.drain(..).map(Some).collect();
        for start in starts {
            let mut position = start;
            while position < pending.len() {
                let Some((values, mut body)) = pending[position].take() else {
                    break;
                };
                if let Some(destination) = next[position] {
                    let tail_len = keys[destination].as_ref().map_or(0, Vec::len);
                    let shared = &body[body.len() - tail_len..];
                    if destination < pending.len() {
                        if let Some((_, other)) = &mut pending[destination] {
                            merge_origins(other, shared);
                        }
                    } else if let Some(other) = default {
                        merge_origins(other, shared);
                    }
                    body.truncate(body.len() - tail_len);
                }
                arms.push((values, body));
                match next[position] {
                    Some(destination) => position = destination,
                    None => break,
                }
            }
        }
    }
}

/// Consecutive cases that extend the preceding body can share its statements.
fn share_case_prefixes(node: &Node) -> Option<Node> {
    use crate::render::structure::merge_exits::comparable_statement;

    let Node::Switch {
        width,
        index: index @ Expr::Reg {
            index: register, ..
        },
        arms,
        default: Some(default),
        ..
    } = node
    else {
        return None;
    };
    if !matches!(default.as_slice(), [Node::Break { .. }])
        || arms.len() < 3
        || !matches!(width, 8 | 16 | 32 | 64)
    {
        return None;
    }
    let mut ordered: Vec<_> = arms.iter().collect();
    ordered.sort_by_key(|(values, _)| values.iter().min().copied());
    let mut expected = 0i64;
    let mut previous = Vec::new();
    let mut bodies: Vec<(i64, Vec<Node>)> = Vec::new();
    let mut saved = 0usize;
    for (values, body) in ordered {
        let mut values = values.clone();
        values.sort_unstable();
        if values.is_empty() || !matches!(body.last(), Some(Node::Break { .. })) {
            return None;
        }
        for value in values {
            if value != expected {
                return None;
            }
            let Some(next) = expected.checked_add(1) else {
                return None;
            };
            expected = next;
        }
        let mut keys = Vec::new();
        for node in &body[..body.len() - 1] {
            let Node::Stmt(
                stmt @ (Stmt {
                    kind: StmtKind::Assign { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::Store { .. },
                    ..
                }),
            ) = node
            else {
                return None;
            };
            if matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == *register) {
                return None;
            }
            let Some(key) = comparable_statement(stmt) else {
                return None;
            };
            keys.push(key);
        }
        if !keys.starts_with(&previous) {
            return None;
        }
        let mut offset = 0;
        for (_, shared) in &mut bodies {
            let end = offset + shared.len();
            merge_origins(shared, &body[offset..end]);
            offset = end;
        }
        saved = saved.saturating_add(previous.len());
        bodies.push((expected - 1, body[previous.len()..body.len() - 1].to_vec()));
        previous = keys;
    }
    // Each range test adds a condition and a closing brace.
    if saved <= bodies.len().saturating_mul(2) {
        return None;
    }
    let mut tail = Vec::new();
    let mut lower = None;
    for (last, body) in bodies {
        if let Some(lower) = lower {
            if !body.is_empty() {
                tail.push(Node::If {
                    width: *width,
                    cond: Cond::Hi,
                    lhs: index.clone(),
                    rhs: Expr::number(lower as u64),
                    then: body,
                    els: Vec::new(),
                    at: None,
                });
            }
        } else {
            tail.extend(body);
        }
        lower = Some(last);
    }
    Some(Node::If {
        width: *width,
        cond: Cond::Ls,
        lhs: index.clone(),
        rhs: Expr::number((expected - 1) as u64),
        then: tail,
        els: Vec::new(),
        at: None,
    })
}

/// A bounds check `v = x - k; if (v > n) t else switch (x)` covering `k..=k+n` makes `t`
/// the default; `if (x == c) t` right before the switch is a case when `t` leaves. A `t`
/// with a `break` for an enclosing loop is never taken.
pub(crate) fn absorb_switch_tests(nodes: &mut Vec<Node>) {
    let reads = read_counts(nodes);
    absorb_switch_tests_in_nodes(nodes, &reads);
}

fn absorb_switch_tests_in_nodes(nodes: &mut Vec<Node>, reads: &FxHashMap<u16, usize>) {
    for node in nodes.iter_mut() {
        for body in node.bodies_mut() {
            absorb_switch_tests_in_nodes(body, reads);
        }
    }
    let mut index = 0;
    while index < nodes.len() {
        if index + 1 < nodes.len() && absorb_bounds_check(nodes, index, reads) {
            continue;
        }
        if index + 1 < nodes.len() && absorb_equality(nodes, index) {
            index = index.saturating_sub(1);
            continue;
        }
        index += 1;
    }
}

/// `nodes[index]` sets `v = x - k` and `nodes[index + 1]` checks `v`'s
/// bound around a switch on `x`.
fn absorb_bounds_check(nodes: &mut Vec<Node>, index: usize, reads: &FxHashMap<u16, usize>) -> bool {
    let Node::Stmt(Stmt {
        kind: StmtKind::Assign { dest, value, .. },
        ..
    }) = &nodes[index]
    else {
        return false;
    };
    let Node::If {
        cond,
        width: tested,
        lhs,
        rhs: Expr::Const(bound, _),
        then,
        els,
        ..
    } = &nodes[index + 1]
    else {
        return false;
    };
    if !matches!(narrowed(lhs, *tested), Expr::Reg { index, .. } if index == dest.index) {
        return false;
    }
    // The values that take the switch: `v <= last`.
    let (last, inside, outside) = match cond {
        Cond::Hi => (*bound, els, then),
        Cond::Ls => (*bound, then, els),
        Cond::Cs if *bound > 0 => (*bound - 1, els, then),
        Cond::Cc if *bound > 0 => (*bound - 1, then, els),
        _ => return false,
    };
    let [
        Node::Switch {
            width,
            index: switched,
            arms,
            default: None,
            ..
        },
    ] = inside.as_slice()
    else {
        return false;
    };
    let read = narrowed(switched, *width);
    // The difference must tell every value the switch does.
    let (base, offset) = match unmasked(value, vlk_ir::ir::semantics::width(&read)) {
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Sub,
            lhs,
            rhs,
            ..
        } => match rhs.as_ref() {
            Expr::Const(k, _) => (lhs.as_ref(), *k),
            _ => return false,
        },
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Add,
            lhs,
            rhs,
            ..
        } => match rhs.as_ref() {
            Expr::Const(k, _) => (lhs.as_ref(), k.wrapping_neg()),
            _ => return false,
        },
        _ => return false,
    };
    if read != narrowed(base, *tested) || breaks_out(outside) {
        return false;
    }
    let first = offset as i64;
    let values: FxHashSet<i64> = arms
        .iter()
        .flat_map(|(values, _)| values)
        .copied()
        .collect();
    let covered = (0..=last).all(|step| values.contains(&first.wrapping_add(step as i64)));
    if !covered {
        return false;
    }
    let switch = Node::Switch {
        width: *width,
        index: switched.clone(),
        arms: arms.clone(),
        default: Some(outside.clone()),
        at: None,
    };
    let variable = dest.index;
    nodes[index + 1] = switch;
    // The difference only fed the check.
    if reads.get(&variable) == Some(&1) {
        nodes.remove(index);
    }
    true
}

/// What a comparison at `at` bits reads of `expr`; a register read through a mask of its
/// low bits, as the read of that many bits it is: `x0 & 0xffffffff` and `w0` read the same.
fn narrowed(expr: &Expr, at: u8) -> Expr {
    let expr = expr.clone().low(at);
    match &expr {
        Expr::Bin {
            op: vlk_ir::ir::BinOp::And,
            lhs,
            rhs,
            ..
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, width }, Expr::Const(mask @ (0xff | 0xffff | 0xffff_ffff), _))
                if u32::from(*width) >= mask.count_ones() =>
            {
                Expr::Reg {
                    index: *index,
                    width: mask.count_ones() as u8,
                }
            }
            _ => expr,
        },
        _ => expr,
    }
}

/// `nodes[index]` is `if (x == c) t` with `t` leaving, and the switch on
/// `x` follows it or is all of its `else`; or the same as
/// `if (x != c) switch else t`.
fn absorb_equality(nodes: &mut Vec<Node>, index: usize) -> bool {
    let Node::If {
        cond,
        width: tested,
        lhs,
        rhs: Expr::Const(value, _),
        then,
        els,
        ..
    } = &nodes[index]
    else {
        return false;
    };
    let (taken, other) = match cond {
        Cond::Eq => (then, els),
        Cond::Ne => (els, then),
        _ => return false,
    };
    let inside = match other.as_slice() {
        [Node::Switch { .. }] => true,
        [] if *cond == Cond::Eq => false,
        _ => return false,
    };
    let switch = if inside {
        &other[0]
    } else {
        match nodes.get(index + 1) {
            Some(node @ Node::Switch { .. }) => node,
            _ => return false,
        }
    };
    let Node::Switch {
        width,
        index: switched,
        arms,
        default,
        ..
    } = switch
    else {
        return false;
    };
    let value = *value as i64;
    if narrowed(switched, *width) != narrowed(lhs, *tested)
        || !(0..1 << 31).contains(&value)
        || !leaves(taken)
        || breaks_out(taken)
        || arms.iter().any(|(values, _)| values.contains(&value))
    {
        return false;
    }
    let mut arms = arms.clone();
    let at = arms
        .iter()
        .position(|(values, _)| values.iter().min().is_some_and(|first| *first > value))
        .unwrap_or(arms.len());
    arms.insert(at, (vec![value], taken.clone()));
    let joined = Node::Switch {
        width: *width,
        index: switched.clone(),
        arms,
        default: default.clone(),
        at: None,
    };
    if inside {
        nodes[index] = joined;
    } else {
        nodes[index + 1] = joined;
        nodes.remove(index);
    }
    true
}

#[cfg(test)]
mod tests;
