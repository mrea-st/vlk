//! Jumps that structure makes needless: those to where the code goes next, those `break`
//! and `continue` stand for, and those to code that reads better repeated.

use rustc_hash::{FxHashMap, FxHashSet};

use super::node::{self, Node, breaks_out, repeats_well};
use vlk_ir::ir::{Block, Stmt, StmtKind};

/// Drops each jump to where the code goes next, and turns those out of a loop or switch, or
/// back to a loop's start, into `break` and `continue`.
pub(super) fn resolve(nodes: &mut Vec<Node>) {
    resolve_to(nodes, &Next::default(), &mut Vec::new());
}

/// What falling off the end of a sequence reaches: the labels that stand
/// there before any code, or where a jump there leads, and at the end of a
/// loop body its header again.
#[derive(Clone, Default)]
struct Next {
    labels: Vec<u64>,
    repeat: Option<u64>,
}

impl Next {
    fn reaches(&self, target: u64) -> bool {
        self.labels.contains(&target) || self.repeat == Some(target)
    }
}

/// What runs once the node at `position` completes, `next` being what the
/// end of the sequence reaches.
fn next_after_node(nodes: &[Node], position: usize, next: &Next) -> Next {
    let mut labels = Vec::new();
    for node in &nodes[position + 1..] {
        match node {
            Node::Label(label) => labels.push(*label),
            Node::Stmt(Stmt {
                kind: StmtKind::Br { target, .. },
                ..
            }) => {
                labels.push(*target);
                return Next {
                    labels,
                    repeat: None,
                };
            }
            _ => {
                return Next {
                    labels,
                    repeat: None,
                };
            }
        }
    }
    labels.extend(next.labels.iter().copied());
    Next {
        labels,
        repeat: next.repeat,
    }
}

#[derive(Clone)]
enum Enclosing {
    Loop { header: Option<u64>, follow: Next },
    Switch { follow: Next },
}

fn resolve_to(nodes: &mut Vec<Node>, next: &Next, enclosing: &mut Vec<Enclosing>) {
    let mut position = 0;
    while position < nodes.len() {
        let after = next_after_node(nodes, position, next);
        let header = label_before(nodes, position);
        match &mut nodes[position] {
            Node::Stmt(Stmt {
                at,
                kind: StmtKind::Br { target },
            }) => match jump(*target, &after, enclosing, *at) {
                Some(node) => nodes[position] = node,
                None => {
                    nodes.remove(position);
                    continue;
                }
            },
            Node::If { then, els, .. } => {
                resolve_to(then, &after, enclosing);
                resolve_to(els, &after, enclosing);
            }
            Node::Forever { body } => {
                enclosing.push(Enclosing::Loop {
                    header,
                    follow: after.clone(),
                });
                let repeat = Next {
                    labels: Vec::new(),
                    repeat: header,
                };
                resolve_to(body, &repeat, enclosing);
                enclosing.pop();
                super::cleanup::prune_unreachable(body);
                let leaving = (!breaks_out(body))
                    .then(|| leave_by_break(&mut [body], &after, enclosing))
                    .flatten();
                if let Some(node) = leaving {
                    nodes.insert(position + 1, node);
                }
            }
            Node::Switch { arms, default, .. } => {
                let bodies = arms.iter().map(|(_, body)| body).chain(default.as_ref());
                let leaving = switch_leaves_to(bodies, &after, enclosing);
                enclosing.push(Enclosing::Switch {
                    follow: match leaving {
                        Some(target) => Next {
                            labels: vec![target],
                            repeat: None,
                        },
                        None => after.clone(),
                    },
                });
                for (_, body) in arms.iter_mut() {
                    resolve_to(body, &Next::default(), enclosing);
                }
                if let Some(body) = default.as_mut() {
                    resolve_to(body, &Next::default(), enclosing);
                }
                enclosing.pop();
                let mut bodies: Vec<&mut Vec<Node>> = arms
                    .iter_mut()
                    .map(|(_, body)| body)
                    .chain(default.as_mut())
                    .collect();
                for body in bodies.iter_mut() {
                    super::cleanup::prune_unreachable(body);
                }
                let leaving = match leaving {
                    Some(target) => jump(target, &after, enclosing, None),
                    None => (bodies.iter().all(|body| !breaks_out(body)))
                        .then(|| leave_by_break(&mut bodies, &after, enclosing))
                        .flatten(),
                };
                if let Some(node) = leaving {
                    nodes.insert(position + 1, node);
                }
            }
            _ => {}
        }
        position += 1;
    }
}

/// Where a `break` in the switch with `bodies` had better lead than to the next turn of the
/// loop it ends, which `continue` reaches too: to the place outside most jumps in it go to.
fn switch_leaves_to<'a>(
    bodies: impl Iterator<Item = &'a Vec<Node>>,
    after: &Next,
    enclosing: &[Enclosing],
) -> Option<u64> {
    after.repeat?;
    let mut inside = enclosing.to_vec();
    inside.push(Enclosing::Switch {
        follow: after.clone(),
    });
    let mut counts: FxHashMap<u64, usize> = FxHashMap::default();
    let mut labels = FxHashSet::default();
    for body in bodies {
        for (target, count) in jumps_out(body) {
            *counts.entry(target).or_default() += count;
        }
        node::for_each(body, &mut |node| {
            if let Node::Label(label) = node {
                labels.insert(*label);
            }
        });
    }
    if after.labels.iter().any(|label| counts.contains_key(label)) {
        return None;
    }
    counts
        .into_iter()
        .filter(|(target, _)| {
            !labels.contains(target)
                && matches!(
                    jump(*target, &Next::default(), &inside, None),
                    Some(Node::Stmt(_))
                )
        })
        .max_by_key(|(target, count)| (*count, std::cmp::Reverse(*target)))
        .map(|(target, _)| target)
}

/// The jumps in `nodes` a `break` could stand for, by where they go.
fn jumps_out(nodes: &[Node]) -> FxHashMap<u64, usize> {
    fn count(nodes: &[Node], counts: &mut FxHashMap<u64, usize>) {
        for node in nodes {
            match node {
                Node::Stmt(Stmt {
                    kind: StmtKind::Br { target, .. },
                    ..
                }) => *counts.entry(*target).or_default() += 1,
                Node::If { then, els, .. } => {
                    count(then, counts);
                    count(els, counts);
                }
                _ => {}
            }
        }
    }
    let mut counts = FxHashMap::default();
    count(nodes, &mut counts);
    counts
}

/// For a loop or switch whose end is never reached, the goto its `bodies` make most often
/// becomes `break` and follows the construct, so exits sent from deep inside to one place
/// read as one `break` each.
fn leave_by_break(
    bodies: &mut [&mut Vec<Node>],
    after: &Next,
    enclosing: &[Enclosing],
) -> Option<Node> {
    fn replace(nodes: &mut [Node], target: u64) {
        for node in nodes {
            match node {
                Node::Stmt(Stmt {
                    at,
                    kind: StmtKind::Br { target: jump },
                }) if *jump == target => *node = Node::Break { at: *at },
                Node::If { then, els, .. } => {
                    replace(then, target);
                    replace(els, target);
                }
                _ => {}
            }
        }
    }
    let mut counts: FxHashMap<u64, usize> = FxHashMap::default();
    let mut inside = FxHashSet::default();
    for body in bodies.iter() {
        for (target, count) in jumps_out(body) {
            *counts.entry(target).or_default() += count;
        }
        node::for_each(body, &mut |node| {
            if let Node::Label(label) = node {
                inside.insert(*label);
            }
        });
    }
    // A jump to code inside the construct stays where it is.
    counts.retain(|target, _| !inside.contains(target));
    let Some((target, _)) = counts
        .into_iter()
        .max_by_key(|(target, count)| (*count, std::cmp::Reverse(*target)))
    else {
        return None;
    };
    for body in bodies.iter_mut() {
        replace(body, target);
    }
    jump(target, after, enclosing, None)
}

/// A jump to `target` given what the code reaches next; None when falling
/// through already gets there.
fn jump(target: u64, after: &Next, enclosing: &[Enclosing], at: Option<u64>) -> Option<Node> {
    if after.reaches(target) {
        return None;
    }
    // `continue` inside a switch still goes on with the loop around it.
    let innermost_loop = enclosing
        .iter()
        .rev()
        .find_map(|construct| match construct {
            Enclosing::Loop { header, .. } => Some(*header),
            Enclosing::Switch { .. } => None,
        })
        .flatten();
    match enclosing.last() {
        Some(Enclosing::Loop { header, .. }) if *header == Some(target) => {
            Some(Node::Continue { at })
        }
        Some(Enclosing::Loop { follow, .. }) | Some(Enclosing::Switch { follow })
            if follow.reaches(target) =>
        {
            Some(Node::Break { at })
        }
        _ if innermost_loop == Some(target) => Some(Node::Continue { at }),
        _ => Some(Node::Stmt(Stmt {
            at,
            kind: StmtKind::Br { target },
        })),
    }
}

/// The sequences of a tree, to walk what runs after a label.
#[derive(Default)]
struct Flow<'a> {
    sequences: Vec<Sequence<'a>>,
    /// The sequence that holds each label, and where in it.
    labels: FxHashMap<u64, (usize, usize)>,
}

struct Sequence<'a> {
    nodes: &'a [Node],
    /// Where its end leads.
    after: After,
    /// Where a `break` in it leads.
    breaks: After,
    /// Where a `continue` in it leads.
    continues: After,
}

#[derive(Clone, Copy)]
enum After {
    /// The place in another sequence.
    Place(usize, usize),
    /// The start of the loop it is the body of.
    Label(u64),
    /// A test, or another case.
    Elsewhere,
}

impl<'a> Flow<'a> {
    fn add(&mut self, nodes: &'a [Node], after: After, breaks: After, continues: After) {
        let sequence = self.sequences.len();
        self.sequences.push(Sequence {
            nodes,
            after,
            breaks,
            continues,
        });
        for (position, node) in nodes.iter().enumerate() {
            let inner = match node {
                Node::Label(label) => {
                    self.labels.insert(*label, (sequence, position));
                    continue;
                }
                Node::If { .. } => After::Place(sequence, position + 1),
                Node::Forever { .. } | Node::While { .. } => match label_before(nodes, position) {
                    Some(label) => After::Label(label),
                    None => After::Elsewhere,
                },
                _ => After::Elsewhere,
            };
            let next = After::Place(sequence, position + 1);
            let (breaks, continues) = match node {
                Node::Switch { .. } => (next, continues),
                Node::Forever { .. } | Node::While { .. } | Node::DoWhile { .. } => (next, inner),
                _ => (breaks, continues),
            };
            for body in node.bodies() {
                self.add(body, inner, breaks, continues);
            }
        }
    }

    /// The code from `label` on that takes the place of a jump there: up to each place it
    /// comes to that code around the jump may reach by itself, or until it leaves, in at
    /// most `lines` lines.
    fn tails(&self, label: u64, lines: usize) -> Vec<Tail> {
        let mut tails = Vec::new();
        let mut nodes: Vec<Node> = Vec::new();
        let mut seen = FxHashSet::default();
        let Some(mut place) = self.labels.get(&label).copied() else {
            return tails;
        };
        while node::lines(&nodes) <= lines {
            let sequence = &self.sequences[place.0];
            let leads = match sequence.nodes.get(place.1) {
                None => Some(sequence.after),
                Some(Node::Break { .. }) => Some(sequence.breaks),
                Some(Node::Continue { .. }) => Some(sequence.continues),
                Some(_) => None,
            };
            let reached = match sequence.nodes.get(place.1) {
                _ if let Some(after) = leads => match after {
                    After::Place(sequence, position) => {
                        place = (sequence, position);
                        continue;
                    }
                    After::Label(start) => Some(start),
                    After::Elsewhere => break,
                },
                None => break,
                Some(Node::Label(label)) => {
                    if !seen.insert(*label) {
                        break;
                    }
                    if !nodes.is_empty() {
                        tails.push(Tail {
                            nodes: nodes.clone(),
                            onward: Some(*label),
                        });
                    }
                    None
                }
                Some(Node::Stmt(Stmt {
                    kind: StmtKind::Br { target, .. },
                    ..
                })) => Some(*target),
                Some(node) => {
                    let Some(copy) = self.copy(node, lines) else {
                        break;
                    };
                    nodes.push(copy);
                    if node::leaves(&nodes) {
                        if node::lines(&nodes) <= lines {
                            tails.push(Tail {
                                nodes,
                                onward: None,
                            });
                        }
                        break;
                    }
                    None
                }
            };
            let Some(onward) = reached else {
                place.1 += 1;
                continue;
            };
            tails.push(Tail {
                nodes: nodes.clone(),
                onward: Some(onward),
            });
            match self.labels.get(&onward) {
                Some(next) if !seen.contains(&onward) => place = *next,
                _ => break,
            }
        }
        tails
    }

    /// `node` as it reads elsewhere: only code that runs the same there, with the jumps in
    /// it replaced by what they lead to.
    fn copy(&self, node: &Node, lines: usize) -> Option<Node> {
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
            ) => Some(node.clone()),
            Node::If {
                at,
                cond,
                width,
                lhs,
                rhs,
                then,
                els,
            } => {
                let side = |body: &[Node]| {
                    let mut copies = Vec::new();
                    for node in body {
                        if let Node::Stmt(Stmt {
                            kind: StmtKind::Br { target, .. },
                            ..
                        }) = node
                        {
                            let leaving = self
                                .tails(*target, lines.checked_sub(1)?)
                                .pop()
                                .filter(|tail| tail.onward.is_none())?;
                            copies.extend(leaving.nodes);
                            break;
                        }
                        copies.push(self.copy(node, lines.checked_sub(1)?)?);
                    }
                    Some(copies)
                };
                Some(Node::If {
                    width: *width,
                    at: *at,
                    cond: *cond,
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                    then: side(then)?,
                    els: side(els)?,
                })
            }
            _ => None,
        }
    }
}

struct Tail {
    nodes: Vec<Node>,
    /// Where the code goes on after its last statement, if it does.
    onward: Option<u64>,
}

/// The statements at `start` when they are few and leave, without the jumps between them.
pub(super) fn leaving_code<'a>(
    blocks: &'a [Block],
    index: &FxHashMap<u64, usize>,
    start: u64,
) -> Option<Vec<&'a Stmt>> {
    let mut code = Vec::new();
    let mut address = start;
    for _ in 0..=node::REPEATED_LINES {
        let block = *index.get(&address)?;
        let mut next = blocks.get(block + 1).map(|next| next.start);
        for stmt in &blocks[block].stmts {
            match &stmt.kind {
                StmtKind::Assign { .. }
                | StmtKind::Store { .. }
                | StmtKind::Call(_)
                | StmtKind::Unsupported { .. } => code.push(stmt),
                StmtKind::Ret { .. } | StmtKind::Trap(_) | StmtKind::ExceptionReturn => {
                    code.push(stmt);
                    return Some(code).filter(|code| lines_of(code) <= node::REPEATED_LINES + 1);
                }
                StmtKind::Br { target, .. } => next = Some(*target),
                _ => return None,
            }
        }
        address = next?;
    }
    None
}

/// How many lines the code at `start` takes when it is short and leaves.
pub(super) fn leaving_lines(
    blocks: &[Block],
    index: &FxHashMap<u64, usize>,
    start: u64,
) -> Option<usize> {
    leaving_code(blocks, index, start).map(|code| lines_of(&code))
}

fn lines_of(code: &[&Stmt]) -> usize {
    let fused = matches!(
        code,
        [
            ..,
            Stmt {
                kind: StmtKind::Call(_),
                ..
            },
            Stmt {
                kind: StmtKind::Ret { .. },
                ..
            }
        ]
    );
    code.len() - usize::from(fused)
}

/// The labels that the end of one case of a switch goes on to at the start of another: they
/// can follow each other.
fn case_starts(nodes: &[Node], found: &mut Vec<u64>) {
    fn ends_at(body: &[Node], targets: &mut Vec<u64>) {
        match body {
            [
                ..,
                Node::Stmt(Stmt {
                    kind: StmtKind::Br { target },
                    ..
                }),
            ] => targets.push(*target),
            [.., Node::If { then, els, .. }] => {
                ends_at(then, targets);
                ends_at(els, targets);
            }
            [.., Node::If { then, els, .. }, Node::Break { .. }] if els.is_empty() => {
                ends_at(then, targets);
            }
            _ => {}
        }
    }
    for node in nodes {
        if let Node::Switch { arms, default, .. } = node {
            let bodies = || arms.iter().map(|(_, body)| body).chain(default);
            let mut targets = Vec::new();
            for body in bodies() {
                ends_at(body, &mut targets);
            }
            found.extend(bodies().filter_map(|body| match body.first() {
                Some(Node::Label(label)) if targets.contains(label) => Some(*label),
                _ => None,
            }));
        }
        for body in node.bodies() {
            case_starts(body, found);
        }
    }
}

/// Replaces the jumps to a label by the code there when that repeats few lines and leaves no
/// jump to the label.
pub(super) fn inline_tails(nodes: &mut Vec<Node>) {
    let mut jumps = node::jumps(nodes);
    let mut starts = Vec::new();
    case_starts(nodes, &mut starts);
    jumps.retain(|target, count| *count > 1 || !starts.contains(target));
    if jumps.is_empty() {
        return;
    }
    let mut flow = Flow::default();
    flow.add(nodes, After::Elsewhere, After::Elsewhere, After::Elsewhere);
    let tails: FxHashMap<u64, Vec<Tail>> = jumps
        .keys()
        .map(|target| (*target, flow.tails(*target, node::REPEATED_LINES + 1)))
        .filter(|(_, tails)| !tails.is_empty())
        .collect();
    let mut chosen: FxHashMap<u64, Vec<Option<usize>>> = FxHashMap::default();
    visit_jumps(nodes, &mut |target, _, next, enclosing| {
        let choice = tails.get(&target).and_then(|tails| {
            tails.iter().position(|tail| match tail.onward {
                None => true,
                Some(onward) => !matches!(jump(onward, next, enclosing, None), Some(Node::Stmt(_))),
            })
        });
        chosen.entry(target).or_default().push(choice);
        None
    });
    chosen.retain(|target, choices| {
        let added: Option<usize> = choices
            .iter()
            .map(|choice| {
                choice.map(|tail| node::lines(&tails[target][tail].nodes).saturating_sub(1))
            })
            .sum();
        // A branch on flags keeps its jump, and with it the label.
        jumps.get(target) == Some(&choices.len())
            && added.is_some_and(|added| repeats_well(added, choices.len()))
    });
    if chosen.is_empty() {
        return;
    }
    visit_jumps(nodes, &mut |target, at, next, enclosing| {
        chosen.get(&target)?;
        tails[&target].iter().find_map(|tail| {
            let end = match tail.onward {
                None => None,
                Some(onward) => match jump(onward, next, enclosing, at) {
                    Some(Node::Stmt(_)) => return None,
                    end => end,
                },
            };
            Some(tail.nodes.iter().cloned().chain(end).collect())
        })
    });
}

fn label_before(nodes: &[Node], position: usize) -> Option<u64> {
    match nodes.get(position.checked_sub(1)?) {
        Some(Node::Label(label)) => Some(*label),
        _ => None,
    }
}

type Replacement<'a> = dyn FnMut(u64, Option<u64>, &Next, &[Enclosing]) -> Option<Vec<Node>> + 'a;

/// Asks `replace` for the code to put in place of each jump, given where the code around it
/// leads.
fn visit_jumps(nodes: &mut Vec<Node>, replace: &mut Replacement<'_>) {
    fn visit(
        nodes: &mut Vec<Node>,
        next: &Next,
        enclosing: &mut Vec<Enclosing>,
        replace: &mut Replacement<'_>,
    ) {
        let mut position = 0;
        while position < nodes.len() {
            let after = next_after_node(nodes, position, next);
            let header = label_before(nodes, position);
            match &mut nodes[position] {
                Node::Stmt(Stmt {
                    at,
                    kind: StmtKind::Br { target },
                }) => {
                    if let Some(code) = replace(*target, *at, &after, enclosing) {
                        let length = code.len();
                        nodes.splice(position..=position, code);
                        position += length;
                        continue;
                    }
                }
                node @ Node::If { .. } => {
                    for body in node.bodies_mut() {
                        visit(body, &after, enclosing, replace);
                    }
                }
                node @ (Node::Forever { .. } | Node::While { .. } | Node::DoWhile { .. }) => {
                    // The end of a `do` body goes to its test, not to its start.
                    let repeat = header.filter(|_| !matches!(node, Node::DoWhile { .. }));
                    enclosing.push(Enclosing::Loop {
                        header: repeat,
                        follow: after,
                    });
                    let next = Next {
                        labels: Vec::new(),
                        repeat,
                    };
                    for body in node.bodies_mut() {
                        visit(body, &next, enclosing, replace);
                    }
                    enclosing.pop();
                }
                node @ Node::Switch { .. } => {
                    enclosing.push(Enclosing::Switch { follow: after });
                    for body in node.bodies_mut() {
                        visit(body, &Next::default(), enclosing, replace);
                    }
                    enclosing.pop();
                }
                _ => {}
            }
            position += 1;
        }
    }
    visit(nodes, &Next::default(), &mut Vec::new(), replace);
}

#[cfg(test)]
mod tests;
