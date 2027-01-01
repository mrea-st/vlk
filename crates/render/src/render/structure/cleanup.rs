mod returns;
mod switch;

pub(crate) use returns::{drop_unread_constants, return_known_constants};
pub(crate) use switch::absorb_equalities;
pub(crate) use switch::order_switch_cases;
pub(crate) use switch::share_switch_tails;

use super::node::{self, breaks_out, continues_out, ends, has_label, leaves, repeats_well, writes};
use crate::render::structure::Node;
use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{BinOp, Cond, Expr, Operation, Stmt, StmtKind};

/// Moves the code some ways out of a construct skip into the ways that run it, where that
/// repeats few lines, so that all of them go on to the same place without a jump.
pub(super) fn fold_forward_exits(nodes: &mut Vec<Node>, entries: &FxHashSet<u64>) {
    fold_skipped(nodes, None, node::NESTING, &mut Ways::of(nodes, entries));
}

/// The ways to each label that no code before it runs on into.
struct Ways<'a> {
    /// How often each is jumped to or entered from outside.
    counts: FxHashMap<u64, usize>,
    entries: &'a FxHashSet<u64>,
}

impl<'a> Ways<'a> {
    fn of(nodes: &[Node], entries: &'a FxHashSet<u64>) -> Self {
        let mut counts = node::jumps(nodes);
        for entry in entries {
            *counts.entry(*entry).or_default() += 1;
        }
        Ways { counts, entries }
    }

    fn to(&self, label: u64) -> usize {
        self.counts.get(&label).copied().unwrap_or(0)
    }
}

/// The same, where the end of `nodes` runs on to `follow` and `room` levels may nest in them.
fn fold_skipped(nodes: &mut Vec<Node>, follow: Option<u64>, room: usize, ways: &mut Ways<'_>) {
    let inner = room.saturating_sub(1);
    for position in (0..nodes.len()).rev() {
        let next = match nodes.get(position + 1) {
            Some(Node::Label(label)) => Some(*label),
            Some(_) => None,
            None => follow,
        };
        fold_arms(&mut nodes[position], next, inner, ways);
        while let Some(target) = fold_after(nodes, position, follow, room, ways) {
            // The arms now run on to the label, which can take in jumps nested deeper.
            fold_arms(&mut nodes[position], Some(target), inner, ways);
        }
    }
}

fn fold_arms(node: &mut Node, follow: Option<u64>, room: usize, ways: &mut Ways<'_>) {
    let follow = follow.filter(|_| matches!(node, Node::If { .. }));
    for body in node.bodies_mut() {
        fold_skipped(body, follow, room, ways);
    }
}

/// A way out of a construct to what stands after it.
enum Way {
    Falls,
    Breaks,
    Jumps {
        target: u64,
        /// Whether it stands where the construct ends anyway.
        last: bool,
    },
    /// A test that leaves, with no place for more code.
    Tests,
}

/// Where code leads to what stands after the construct it is in.
#[derive(Clone, Copy)]
struct Outward {
    /// Where it ends.
    end: bool,
    /// By `break`.
    breaks: bool,
}

impl Outward {
    const END: Self = Self {
        end: true,
        breaks: false,
    };
}

/// Asks `replace` for the code in place of each way out of `nodes`: those of `outward`, and
/// by a jump to one of `targets`. Code none of the jumps stand in ends in one place.
fn ways_out(
    nodes: &mut Vec<Node>,
    outward: Outward,
    targets: &[u64],
    replace: &mut dyn FnMut(Way) -> Option<Vec<Node>>,
) {
    let mut position = 0;
    let mut end = outward.end && !ends(nodes);
    while position < nodes.len() {
        let last = outward.end && position + 1 == nodes.len();
        let here = Outward {
            end: last,
            ..outward
        };
        let node = &mut nodes[position];
        let descends = match node {
            Node::If { .. } => (last || outward.breaks) && leads_out(node, here, targets),
            Node::Switch { .. }
            | Node::Forever { .. }
            | Node::While { .. }
            | Node::DoWhile { .. } => last && leads_out(node, Outward::END, targets),
            _ => false,
        };
        if descends {
            end &= !last;
            let inner = match node {
                Node::If { .. } => here,
                _ => Outward {
                    end: false,
                    breaks: true,
                },
            };
            if matches!(node, Node::While { .. } | Node::DoWhile { .. }) {
                replace(Way::Tests);
            }
            for body in node.bodies_mut() {
                ways_out(body, inner, targets, replace);
            }
        }
        let code = match &nodes[position] {
            Node::Break { .. } if outward.breaks => replace(Way::Breaks),
            Node::Stmt(Stmt {
                kind: StmtKind::Br { target },
                ..
            }) if (last || outward.breaks) && targets.contains(target) => replace(Way::Jumps {
                target: *target,
                last,
            }),
            _ => None,
        };
        match code {
            Some(code) => {
                let length = code.len();
                nodes.splice(position..=position, code);
                position += length;
                if last {
                    break;
                }
            }
            None => position += 1,
        }
    }
    if end {
        nodes.extend(replace(Way::Falls).into_iter().flatten());
    }
}

/// Whether a `break` or a jump to one of `targets` leads out of `node`.
fn leads_out(node: &Node, outward: Outward, targets: &[u64]) -> bool {
    match node {
        Node::Break { .. } => outward.breaks,
        Node::Stmt(Stmt {
            kind: StmtKind::Br { target },
            ..
        }) => (outward.end || outward.breaks) && targets.contains(target),
        Node::If { then, els, .. } => [then, els].into_iter().any(|body| {
            let count = body.len();
            body.iter().enumerate().any(|(position, node)| {
                let here = Outward {
                    end: outward.end && position + 1 == count,
                    ..outward
                };
                leads_out(node, here, targets)
            })
        }),
        Node::Switch { .. } | Node::Forever { .. } | Node::While { .. } | Node::DoWhile { .. }
            if outward.end =>
        {
            // Its own `break` alone leaves it where it ends.
            fn jumps_to(nodes: &[Node], targets: &[u64]) -> bool {
                nodes.iter().any(|node| match node {
                    Node::Stmt(Stmt {
                        kind: StmtKind::Br { target },
                        ..
                    }) => targets.contains(target),
                    Node::If { then, els, .. } => jumps_to(then, targets) || jumps_to(els, targets),
                    _ => false,
                })
            }
            node.bodies().any(|body| jumps_to(body, targets))
        }
        _ => false,
    }
}

/// Moves the code between the construct at `position` and a label some ways out of it jump
/// to into its other ways out. Gives the label.
fn fold_after(
    nodes: &mut Vec<Node>,
    position: usize,
    follow: Option<u64>,
    room: usize,
    ways: &mut Ways<'_>,
) -> Option<u64> {
    if !matches!(
        nodes[position],
        Node::If { .. } | Node::Switch { .. } | Node::Forever { .. }
    ) {
        return None;
    }
    let start = position + 1;
    let first = match nodes.get(start)? {
        Node::Label(label) => Some(*label),
        _ => None,
    };
    // A jump there leads on like the label itself.
    let ends = nodes[start..]
        .iter()
        .enumerate()
        .skip(1)
        .filter_map(|(offset, node)| match node {
            Node::Label(label)
            | Node::Stmt(Stmt {
                kind: StmtKind::Br { target: label },
                ..
            }) => Some((start + offset, *label)),
            _ => None,
        })
        .chain(follow.map(|label| (nodes.len(), label)));
    let (end, target) = ends
        .into_iter()
        .find(|(_, label)| leads_out(&nodes[position], Outward::END, &[*label]))?;
    let mut targets = vec![target];
    targets.extend(first);

    let mut construct = vec![nodes.remove(position)];
    let (mut others, mut skipping, mut entering, mut tests) = (0, 0, 0, false);
    let mut falls_only = true;
    ways_out(&mut construct, Outward::END, &targets, &mut |way| {
        match way {
            Way::Falls => others += 1,
            Way::Breaks => {
                others += 1;
                falls_only = false;
            }
            Way::Tests => tests = true,
            Way::Jumps { target: to, last } => {
                if to == target {
                    skipping += 1;
                } else {
                    entering += 1;
                    falls_only &= last;
                }
            }
        }
        None
    });
    // The label before the code stays with it unless all jumps to it are replaced.
    let first = first.filter(|label| ways.to(*label) == entering);
    let copies = others + if first.is_some() { entering } else { 0 };
    let code = &nodes[position + usize::from(first.is_some())..end - 1];
    let plain = |node: &Node| {
        matches!(
            node,
            Node::Stmt(Stmt {
                kind: StmtKind::Assign { .. } | StmtKind::Store { .. } | StmtKind::Call(_),
                ..
            })
        )
    };
    // Code jumped to from elsewhere takes its label along where it has one place to go, if that
    // leaves fewer jumps.
    let inside = node::jumps(code);
    let entered = |label: u64| ways.to(label) > inside.get(&label).copied().unwrap_or(0);
    let labels = || {
        code.iter().filter_map(|node| match node {
            Node::Label(label) => Some(*label),
            _ => None,
        })
    };
    let moves = copies == 1
        && falls_only
        && skipping > entering
        && !labels().any(|label| ways.entries.contains(&label));
    let fits = !tests
        && (moves || !labels().any(entered))
        && copies > 0
        && node::height(code) < room
        && if copies == 1 {
            falls_only || !breaks_out(code) && !continues_out(code)
        } else {
            code.iter().all(plain)
                && repeats_well(node::lines(code) * (copies - 1), skipping + copies - others)
        };
    if !fits {
        nodes.insert(position, construct.remove(0));
        return None;
    }
    let mut code: Vec<Node> = nodes.drain(position..end - 1).collect();
    if first.is_some() {
        code.remove(0);
    }
    *ways.counts.entry(target).or_default() -= skipping;
    let mut remaining = copies;
    let mut take = || {
        remaining -= 1;
        if remaining == 0 {
            std::mem::take(&mut code)
        } else {
            code.clone()
        }
    };
    ways_out(&mut construct, Outward::END, &targets, &mut |way| {
        let (mut code, last) = match way {
            Way::Falls => (take(), true),
            Way::Breaks => (take(), false),
            Way::Jumps { target: to, last } if to == target => (Vec::new(), last),
            Way::Jumps { last, .. } if first.is_some() => (take(), last),
            _ => return None,
        };
        if !last {
            code.push(Node::Break { at: None });
        }
        Some(code)
    });
    let mut construct = construct.remove(0);
    invert_empty(&mut construct);
    nodes.insert(position, construct);
    Some(target)
}

/// Drops each `if` with nothing on either side, unless its test can fail or reads memory.
pub(super) fn drop_empty_branches(nodes: &mut Vec<Node>) {
    use vlk_ir::ir::visit::{faults, reads_memory};
    for node in nodes.iter_mut() {
        node.bodies_mut().for_each(drop_empty_branches);
    }
    nodes.retain(|node| {
        !matches!(node, Node::If { lhs, rhs, then, els, .. }
            if then.is_empty()
                && els.is_empty()
                && [lhs, rhs].iter().all(|side| !faults(side) && !reads_memory(side)))
    });
}

/// An `if` whose first side is empty tests the opposite.
pub(super) fn invert_empty(node: &mut Node) {
    if let Node::If {
        cond, then, els, ..
    } = node
        && then.is_empty()
        && !els.is_empty()
    {
        *cond = cond.invert();
        std::mem::swap(then, els);
    }
}

/// `if (a != k) { one } else { other }` with the equality first, unless `other` goes on as an
/// `else if`.
pub(super) fn put_equalities_first(nodes: &mut Vec<Node>) {
    for node in nodes {
        if let Node::If {
            cond: cond @ Cond::Ne,
            then,
            els,
            ..
        } = node
            && !then.is_empty()
            && !els.is_empty()
            && !matches!(els[..], [Node::If { .. }])
        {
            *cond = Cond::Eq;
            std::mem::swap(then, els);
        }
    }
}

/// Whether the last node jumps, for which no code is left where its label comes next.
fn jumps_last(nodes: &[Node]) -> bool {
    matches!(
        nodes.last(),
        Some(Node::Stmt(Stmt {
            kind: StmtKind::Br { .. },
            ..
        }))
    )
}

/// `if (c) { leave } else { rest }` as `if (c) leave; rest`, and the same
/// with the sides swapped, so the code that goes on stays at the top level.
pub(super) fn flatten_exits(nodes: &mut Vec<Node>) {
    let mut flat = Vec::with_capacity(nodes.len());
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
            } if !then.is_empty() && !els.is_empty() && (ends(&then) || ends(&els)) => {
                let (cond, leave, rest) = if ends(&then) && !(jumps_last(&then) && ends(&els)) {
                    (cond, then, els)
                } else {
                    (cond.invert(), els, then)
                };
                flat.push(Node::If {
                    width,
                    cond,
                    lhs,
                    rhs,
                    then: leave,
                    els: Vec::new(),
                    at,
                });
                flat.extend(rest);
            }
            other => flat.push(other),
        }
    }
    // `if (c) { long; leave } short; leave` reads better as
    // `if (!c) { short; leave } long; leave`.
    let mut longer = None;
    let (mut size, mut leaves) = (0, false);
    for (position, node) in flat.iter().enumerate().rev() {
        if matches!(node, Node::Label(_)) {
            break;
        }
        let own = node::size(std::slice::from_ref(node));
        if leaves
            && let Node::If { then, els, .. } = node
            && els.is_empty()
            && size + 1 < own
            && ends(then)
        {
            longer = Some(position);
        }
        size += own;
        leaves |= ends(std::slice::from_ref(node));
    }
    if let Some(position) = longer.filter(|_| !jumps_last(&flat)) {
        let rest: Vec<Node> = flat.drain(position + 1..).collect();
        let Node::If { cond, then, .. } = &mut flat[position] else {
            unreachable!("matched above");
        };
        *cond = cond.invert();
        let long = std::mem::replace(then, rest);
        flat.extend(long);
    }
    *nodes = flat;
}

pub(crate) fn prune_unreachable(nodes: &mut Vec<Node>) {
    let mut reachable = true;
    nodes.retain(|node| match node {
        Node::Stmt(stmt) => {
            if !reachable {
                return false;
            }
            reachable = vlk_ir::ir::cfg::runs_on(Some(stmt));
            true
        }
        Node::Label(_) => {
            reachable = true;
            true
        }
        Node::Break { .. } | Node::Continue { .. } => {
            if !reachable {
                return false;
            }
            reachable = false;
            true
        }
        // Nothing after an `if` or a `switch` runs when every way through
        // it leaves. A jump may go to a label in one that nothing runs on to.
        Node::If { .. } | Node::Switch { .. } => {
            if !reachable && !node::has_label(std::slice::from_ref(node)) {
                return false;
            }
            reachable = !ends(std::slice::from_ref(node));
            true
        }
        // Only a `break` leaves a `for (;;)`; a label after it is reached
        // by its own jumps.
        Node::Forever { body } => {
            reachable = breaks_out(body);
            true
        }
        Node::DoWhile { .. } | Node::While { .. } => {
            reachable = true;
            true
        }
    });
    for body in nodes.iter_mut().flat_map(Node::bodies_mut) {
        prune_unreachable(body);
    }
}

/// `for (;;) { if (c) { s } r }` with `s` never running into `r` and `r` leaving is
/// `while (c) { s } r`; a body ending `if (c) continue; t` with `t` leaving is
/// `do { ... } while (c); t` when nothing before it continues.
pub(crate) fn shape_forever_loops(nodes: &mut Vec<Node>) {
    for node in nodes.iter_mut() {
        for body in node.bodies_mut() {
            shape_forever_loops(body);
        }
    }
    if !nodes
        .iter()
        .any(|node| matches!(node, Node::Forever { .. }))
    {
        return;
    }
    let mut shaped = Vec::with_capacity(nodes.len());
    for node in std::mem::take(nodes) {
        let Node::Forever { body } = node else {
            shaped.push(node);
            continue;
        };
        if breaks_out(&body) {
            shaped.push(Node::Forever { body });
            continue;
        }
        let done = |tail: &[Node]| leaves(tail) && !continues_out(tail);
        if let [Node::If { then, els, .. }, rest @ ..] = body.as_slice()
            && els.is_empty()
            && leaves(then)
            && done(rest)
        {
            let mut body = body;
            let rest = body.split_off(1);
            let Some(Node::If {
                cond,
                width,
                lhs,
                rhs,
                mut then,
                at,
                ..
            }) = body.pop()
            else {
                unreachable!("the body starts with an if");
            };
            if matches!(then.last(), Some(Node::Continue { .. })) {
                then.pop();
            }
            shaped.push(Node::While {
                width,
                prefix: Vec::new(),
                cond,
                lhs,
                rhs,
                body: then,
                at,
            });
            shaped.extend(rest);
            continue;
        }
        let test = body.iter().position(|node| {
            matches!(node, Node::If { then, els, .. }
                if els.is_empty() && matches!(then.as_slice(), [Node::Continue { .. }]))
        });
        if let Some(test) = test
            && done(&body[test + 1..])
            && !continues_out(&body[..test])
        {
            let mut body = body;
            let tail = body.split_off(test + 1);
            let Some(Node::If {
                cond,
                width,
                lhs,
                rhs,
                at,
                ..
            }) = body.pop()
            else {
                unreachable!("the test is an if");
            };
            shaped.push(Node::DoWhile {
                width,
                cond,
                lhs,
                rhs,
                body,
                at,
            });
            shaped.extend(tail);
            continue;
        }
        shaped.push(Node::Forever { body });
    }
    *nodes = shaped;
}

/// Writes `if (c) continue; t` at the end of a loop's body as
/// `if (!c) { t }`: running off the end of the body goes on with the loop
/// as `continue` does. A tail with a label stays, as jumps enter it.
pub(crate) fn fold_trailing_continues(nodes: &mut [Node]) {
    for node in nodes.iter_mut() {
        if let Node::Forever { body } | Node::DoWhile { body, .. } | Node::While { body, .. } = node
        {
            fold_tail(body);
        }
        for body in node.bodies_mut() {
            fold_trailing_continues(body);
        }
    }
    fn fold_tail(body: &mut Vec<Node>) {
        let Some(test) = body.iter().rposition(|node| {
            matches!(node, Node::If { then, els, .. }
                if els.is_empty() && matches!(then.as_slice(), [Node::Continue { .. }]))
        }) else {
            return;
        };
        if body[test + 1..]
            .iter()
            .any(|node| matches!(node, Node::Label(_)))
        {
            return;
        }
        let tail = body.split_off(test + 1);
        let Some(Node::If {
            cond,
            width,
            lhs,
            rhs,
            at,
            ..
        }) = body.pop()
        else {
            unreachable!("the test is an if");
        };
        if !tail.is_empty() {
            body.push(Node::If {
                width,
                cond: cond.invert(),
                lhs,
                rhs,
                then: tail,
                els: Vec::new(),
                at,
            });
        }
    }
}

pub(crate) fn prune_labels(nodes: &mut Vec<Node>, used: &FxHashSet<u64>) {
    nodes.retain(|node| match node {
        Node::Label(address) => used.contains(address),
        _ => true,
    });
    for node in nodes.iter_mut() {
        for child in node.bodies_mut() {
            prune_labels(child, used);
        }
    }
}

/// How many of the last nodes are plain steps and leave at the end, and how many lines but
/// one they take.
fn way_out(nodes: &[Node]) -> Option<(usize, usize)> {
    let (last, rest) = nodes.split_last()?;
    let leaves = match last {
        Node::Break { .. } | Node::Continue { .. } => true,
        Node::Stmt(stmt) => matches!(
            stmt.kind,
            StmtKind::Ret { .. }
                | StmtKind::Trap(_)
                | StmtKind::ExceptionReturn
                | StmtKind::Br { .. }
        ),
        _ => false,
    };
    if !leaves {
        return None;
    }
    let step = |node: &'_ Node| match node {
        Node::Stmt(stmt) => match &stmt.kind {
            StmtKind::Assign { dest, .. } => Some(Some(dest.index)),
            StmtKind::Store { .. } | StmtKind::Call(_) => Some(None),
            _ => None,
        },
        _ => None,
    };
    let before = rest
        .iter()
        .rev()
        .take_while(|node| step(node).is_some())
        .count();
    // What only names the value returned, or never comes back, is one line with the end.
    let joined = match last {
        Node::Stmt(Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        }) => returned(value).is_some() && rest.last().and_then(step) == Some(returned(value)),
        Node::Stmt(Stmt {
            kind: StmtKind::Trap(_),
            ..
        }) => before > 0,
        _ => false,
    };
    let lines = node::lines(&nodes[rest.len() - before..]);
    Some((before + 1, lines - 1 - usize::from(joined)))
}

/// Whether a way out with `more` lines than one stands before `nested` without being repeated.
fn leaves_early(more: usize, nested: &[Node]) -> bool {
    more == 0 || ends(nested)
}

fn returns(nodes: &[Node]) -> bool {
    node::any(
        nodes,
        &|node| matches!(node, Node::Stmt(stmt) if matches!(stmt.kind, StmtKind::Ret { .. })),
    )
}

/// Whether the last node returns what it first has to compute. Code with no other return
/// goes on to it.
fn computes_last(nodes: &[Node]) -> bool {
    fn named(value: &Expr) -> bool {
        match value {
            Expr::Reg { .. } | Expr::Const(..) | Expr::Load { .. } => true,
            Expr::SignExtend { value, .. } => named(value),
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } => named(lhs) && matches!(rhs.as_ref(), Expr::Const(..)),
            Expr::Apply {
                op: Operation::Results,
                args,
            } => args.iter().all(named),
            _ => false,
        }
    }
    matches!(
        nodes.last(),
        Some(Node::Stmt(Stmt { kind: StmtKind::Ret { value, .. }, .. })) if !named(value)
    )
}

fn returned(value: &Expr) -> Option<RegisterIndex> {
    match value {
        Expr::Reg { index, .. } => Some(*index),
        _ => None,
    }
}

/// `if (c) { nested } leave;` as `if (!c) leave; nested; leave;`, and the same where both
/// sides only choose what is returned.
pub(super) fn leave_early(nodes: &mut Vec<Node>) {
    while let Some((count, more)) = way_out(nodes)
        && let Some(position) = (nodes.len() - count).checked_sub(1)
    {
        let jump = jumps_last(nodes);
        let computes = computes_last(nodes);
        let chosen = match &nodes[nodes.len() - 1] {
            Node::Stmt(Stmt {
                kind: StmtKind::Ret { value, .. },
                ..
            }) if count == 1 => returned(value),
            _ => None,
        };
        let Node::If {
            cond, then, els, ..
        } = &mut nodes[position]
        else {
            break;
        };
        if node::height(then) > node::height(els) {
            *cond = cond.invert();
            std::mem::swap(then, els);
        }
        let chooses = |body: &[Node]| {
            matches!(
                body.last(),
                Some(Node::Stmt(Stmt { kind: StmtKind::Assign { dest, .. }, .. }))
                    if Some(dest.index) == chosen
            )
        };
        if node::height(els) == 0 && !(chooses(then) && chooses(els))
            || !leaves_early(more, els)
            || (jump || computes && !returns(els)) && !ends(then) && !ends(els)
        {
            invert_empty(&mut nodes[position]);
            break;
        }
        let nested = std::mem::take(els);
        let falls = !ends(then);
        let end = nodes.len();
        let leave = nodes[end - count..].to_vec();
        if falls && let Node::If { then, .. } = &mut nodes[position] {
            then.extend(leave);
        }
        let rest = if ends(&nested) { end } else { position + 1 };
        nodes.splice(position + 1..rest, nested);
    }
    for body in nodes.iter_mut().flat_map(Node::bodies_mut) {
        leave_early(body);
    }
}

/// `if (c) { do { ... } while (c); }` as `while (c) { ... }`.
pub(super) fn join_loop_guards(nodes: &mut [Node]) {
    for node in nodes {
        for body in node.bodies_mut() {
            join_loop_guards(body);
        }
        let Node::If {
            cond,
            width,
            lhs,
            rhs,
            then,
            els,
            ..
        } = &mut *node
        else {
            continue;
        };
        let guarded = els.is_empty()
            && matches!(
                then.as_slice(),
                [Node::DoWhile { cond: again, width: at, lhs: left, rhs: right, .. }]
                    if again == cond && at == width && left == lhs && right == rhs
            );
        if guarded
            && let Some(Node::DoWhile {
                at,
                cond,
                width,
                lhs,
                rhs,
                body,
            }) = then.pop()
        {
            *node = Node::While {
                width,
                at,
                prefix: Vec::new(),
                cond,
                lhs,
                rhs,
                body,
            };
        }
    }
}

/// Drops the labels nothing jumps to and the code nothing reaches, but keeps the labels that
/// tell where `break` and `continue` lead.
pub(super) fn prune_plain_labels(nodes: &mut Vec<Node>, entries: &FxHashSet<u64>) {
    let mut used = entries.clone();
    used.extend(node::jumps(nodes).into_keys());
    node::for_each_sequence(nodes, &mut |nodes| {
        for pair in nodes.windows(2) {
            if let [Node::Label(label), Node::Forever { .. }]
            | [
                Node::Forever { .. } | Node::Switch { .. },
                Node::Label(label),
            ] = pair
            {
                used.insert(*label);
            }
        }
    });
    prune_labels(nodes, &used);
    prune_unreachable(nodes);
}

/// After a test that leaves unless `n >= 1`, `i = 0; do { ...; i += 1; } while (i != n);`
/// runs as `while (i < n)`. The body may change neither `i` nor `n` but at its last step.
pub(crate) fn undo_loop_inversion(nodes: &mut Vec<Node>) {
    let jumps = node::jumps(nodes);
    invert_loops(nodes, &FxHashSet::default(), &jumps);
}

/// Whether a jump from elsewhere goes to a label in `nodes`.
fn entered(nodes: &[Node], jumps: &FxHashMap<u64, usize>) -> bool {
    let own = node::jumps(nodes);
    node::any(
        nodes,
        &|node| matches!(node, Node::Label(label) if own.get(label) != jumps.get(label)),
    )
}

/// A register as a comparison reads it: how many of its bits, and at which width.
type Compared = (RegisterIndex, u8, u8);

/// The same, with `known` the registers an enclosing test leaves at least one, and `jumps`
/// how many go to each label of the function.
fn invert_loops(nodes: &mut Vec<Node>, known: &FxHashSet<Compared>, jumps: &FxHashMap<u64, usize>) {
    use vlk_ir::ir::{BinOp, Cond};
    let register = |expr: &Expr| match expr {
        Expr::Reg { index, .. } => Some(*index),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => match lhs.as_ref() {
            Expr::Reg { index, .. } => Some(*index),
            _ => None,
        },
        _ => None,
    };
    let compared = |expr: &Expr, at: u8| {
        let read = match expr {
            Expr::Reg { width, .. } => *width,
            _ => 32,
        };
        register(expr).map(|index| (index, read.min(at), at))
    };
    let below_one = |cond: &Cond, lhs: Option<Compared>, rhs: &Expr| match (cond, lhs, rhs) {
        (Cond::Lt, Some(n), Expr::Const(1, _)) | (Cond::Le, Some(n), Expr::Const(0, _)) => Some(n),
        _ => None,
    };
    let mut known = known.clone();
    let mut index = 0;
    while index < nodes.len() {
        let mut kept = known.clone();
        if !kept.is_empty() {
            let changed = std::slice::from_ref(&nodes[index]);
            let written = writes(changed);
            kept.retain(|(register, ..)| !written.contains(register));
            // A jump to a label may come from before the test.
            if has_label(changed) {
                kept.clear();
            }
        }
        for child in nodes[index].bodies_mut() {
            invert_loops(child, &kept, jumps);
        }
        let before = std::mem::replace(&mut known, kept);
        // What a test that leaves here guarantees holds for what follows.
        if let Node::If {
            cond,
            width,
            lhs,
            rhs,
            then,
            els,
            ..
        } = &nodes[index]
            && els.is_empty()
            && leaves(then)
            && let Some(limit) = below_one(cond, compared(lhs, *width), rhs)
        {
            known.insert(limit);
        }
        let Node::DoWhile {
            cond: Cond::Ne,
            width,
            lhs,
            rhs,
            body,
            ..
        } = &nodes[index]
        else {
            index += 1;
            continue;
        };
        let Some((
            Node::Stmt(Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            }),
            rest,
        )) = body.split_last()
        else {
            index += 1;
            continue;
        };
        let counter = dest.index;
        let steps = matches!(value, Expr::Bin { op: BinOp::Add, lhs: base, rhs: one, .. }
            if register(base) == Some(counter) && matches!(one.as_ref(), Expr::Const(1, _)))
            || matches!(value, Expr::Bin { op: BinOp::And, lhs: inner, rhs: mask, .. }
                if matches!(mask.as_ref(), Expr::Const(0xffff_ffff, _))
                    && matches!(inner.as_ref(), Expr::Bin { op: BinOp::Add, lhs: base, rhs: one, .. }
                        if register(base) == Some(counter) && matches!(one.as_ref(), Expr::Const(1, _))));
        let limit = match (compared(lhs, *width), compared(rhs, *width)) {
            (Some(a), Some(b)) if a.0 == counter => Some(b),
            (Some(a), Some(b)) if b.0 == counter => Some(a),
            _ => None,
        };
        let Some((limit, ..)) = limit.filter(|limit| steps && before.contains(limit)) else {
            index += 1;
            continue;
        };
        let written = writes(rest);
        if written.contains(&counter) || written.contains(&limit) || entered(body, jumps) {
            index += 1;
            continue;
        }
        let mut start = None;
        let reversed_nodes = nodes[..index].iter().enumerate().rev();
        for (at, before) in reversed_nodes {
            match before {
                Node::Stmt(Stmt {
                    kind: StmtKind::Assign { dest, value, .. },
                    ..
                }) if dest.index == counter => {
                    if matches!(value, Expr::Const(0, _)) {
                        start = Some(at);
                    }
                    break;
                }
                Node::Stmt(
                    stmt @ (Stmt {
                        kind: StmtKind::Assign { .. },
                        ..
                    }
                    | Stmt {
                        kind: StmtKind::Store { .. },
                        ..
                    }),
                ) => {
                    let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
                    if writes.contains(&counter) || reads.contains(&counter) {
                        break;
                    }
                }
                _ => break,
            }
        }
        let Some(start) = start else {
            index += 1;
            continue;
        };
        let Node::DoWhile {
            width,
            lhs,
            rhs,
            body,
            at,
            ..
        } = nodes[index].clone()
        else {
            index += 1;
            continue;
        };
        let (lhs, rhs) = if register(&lhs) == Some(counter) {
            (lhs, rhs)
        } else {
            (rhs, lhs)
        };
        nodes[index] = Node::While {
            width,
            prefix: Vec::new(),
            cond: Cond::Lt,
            lhs,
            rhs,
            body,
            at,
        };
        // The counter's start goes right before the loop, as a `for` has it.
        let init = nodes.remove(start);
        nodes.insert(index - 1, init);
        index += 1;
    }
}

/// Drops a jump to the label that comes next anyway: at the end of a
/// sequence, or of an `if` branch, that the label follows.
pub(crate) fn drop_jumps_to_next(nodes: &mut Vec<Node>, follow: Option<u64>) {
    let mut index = 0;
    while index < nodes.len() {
        let next = match nodes.get(index + 1) {
            Some(Node::Label(label)) => Some(*label),
            Some(_) => None,
            None => follow,
        };
        match &mut nodes[index] {
            Node::Stmt(Stmt {
                at,
                kind: StmtKind::Br { target },
            }) if Some(*target) == next => {
                nodes.remove(index);
                continue;
            }
            Node::If { then, els, .. } => {
                drop_jumps_to_next(then, next);
                drop_jumps_to_next(els, next);
                invert_empty(&mut nodes[index]);
            }
            node => {
                for body in node.bodies_mut() {
                    drop_jumps_to_next(body, None);
                }
            }
        }
        index += 1;
    }
}

/// Code both arms of an `if` end with, from the same instructions, runs once after it:
/// `if (c) { a; x; } else { b; x; }` reads `if (c) { a; } else { b; } x;`. A branch
/// that ends as the code after it does, `if (c) { x; } b; x;` with `x` never falling
/// through, reads `if (!c) { b; } x;`. Code with a label stays where gotos reach it.
pub(super) fn hoist_shared_tails(nodes: &mut Vec<Node>) {
    for node in nodes.iter_mut() {
        for child in node.bodies_mut() {
            hoist_shared_tails(child);
        }
    }
    let mut at = 0;
    while at < nodes.len() {
        let Node::If { then, els, .. } = &nodes[at] else {
            at += 1;
            continue;
        };
        let shared = then
            .iter()
            .rev()
            .zip(els.iter().rev())
            .take_while(|(one, other)| one == other && !has_label(std::slice::from_ref(one)))
            .count();
        let after = nodes.len().saturating_sub(then.len());
        let repeated = els.is_empty()
            && !then.is_empty()
            && after > at + 1
            && ends(then)
            && nodes[after..] == then[..]
            && way_out(then).is_none_or(|(count, more)| {
                let nested = &nodes[at + 1..after];
                count < then.len() || node::height(nested) == 0 || !leaves_early(more, nested)
            })
            && !has_label(&nodes[at + 1..]);
        let Node::If {
            cond, then, els, ..
        } = &mut nodes[at]
        else {
            unreachable!("matched above");
        };
        if shared > 0 && shared < then.len().max(els.len()) {
            let tail = then.split_off(then.len() - shared);
            els.truncate(els.len() - shared);
            if then.is_empty() {
                std::mem::swap(then, els);
                *cond = cond.invert();
            }
            nodes.splice(at + 1..at + 1, tail);
        } else if repeated {
            *cond = cond.invert();
            then.clear();
            let skipped: Vec<Node> = nodes.drain(at + 1..after).collect();
            if let Node::If { then, .. } = &mut nodes[at] {
                *then = skipped;
            }
        } else {
            at += 1;
        }
    }
}

#[cfg(test)]
mod tests;
