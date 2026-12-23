//! The structured form of a function and the walks over it that the passes and
//! the printer share.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::{Cond, Expr, Stmt, StmtKind};

#[derive(Debug, Clone, PartialEq, Hash)]
pub enum Node {
    Stmt(Stmt),
    Label(u64),
    If {
        at: Option<u64>,
        cond: Cond,
        width: u8,
        lhs: Expr,
        rhs: Expr,
        then: Vec<Node>,
        els: Vec<Node>,
    },
    DoWhile {
        at: Option<u64>,
        cond: Cond,
        width: u8,
        lhs: Expr,
        rhs: Expr,
        body: Vec<Node>,
    },
    /// `for (;;)`: a loop whose only exits are `break`, `return` or `goto`.
    Forever {
        body: Vec<Node>,
    },
    Break {
        at: Option<u64>,
    },
    Continue {
        at: Option<u64>,
    },
    /// A dispatch with the case bodies inlined.
    Switch {
        at: Option<u64>,
        width: u8,
        index: Expr,
        arms: Vec<(Vec<i64>, Vec<Node>)>,
        default: Option<Vec<Node>>,
    },
    While {
        at: Option<u64>,
        prefix: Vec<Node>,
        cond: Cond,
        width: u8,
        lhs: Expr,
        rhs: Expr,
        body: Vec<Node>,
    },
}

type Arms = [(Vec<i64>, Vec<Node>)];

impl Node {
    pub(crate) fn origin(&self) -> Option<u64> {
        match self {
            Self::Stmt(stmt) => stmt.origin(),
            Self::If { at, .. }
            | Self::While { at, .. }
            | Self::DoWhile { at, .. }
            | Self::Switch { at, .. }
            | Self::Break { at }
            | Self::Continue { at } => *at,
            Self::Label(_) | Self::Forever { .. } => None,
        }
    }

    fn set_origin(&mut self, address: Option<u64>) {
        match self {
            Self::Stmt(stmt) => stmt.set_origin(address),
            Self::If { at, .. }
            | Self::While { at, .. }
            | Self::DoWhile { at, .. }
            | Self::Switch { at, .. }
            | Self::Break { at }
            | Self::Continue { at } => *at = address,
            Self::Label(_) | Self::Forever { .. } => {}
        }
    }

    /// The sequences the node holds, in the order they are printed.
    pub fn bodies(&self) -> impl Iterator<Item = &Vec<Node>> {
        let (bodies, arms, default): (_, &Arms, _) = match self {
            Self::If { then, els, .. } => ([Some(then), Some(els)], &[], None),
            Self::DoWhile { body, .. } | Self::Forever { body } => ([Some(body), None], &[], None),
            Self::While { prefix, body, .. } => ([Some(prefix), Some(body)], &[], None),
            Self::Switch { arms, default, .. } => ([None, None], arms, default.as_ref()),
            Self::Stmt(_) | Self::Label(_) | Self::Break { .. } | Self::Continue { .. } => {
                ([None, None], &[], None)
            }
        };
        bodies
            .into_iter()
            .flatten()
            .chain(arms.iter().map(|(_, body)| body))
            .chain(default)
    }

    pub fn bodies_mut(&mut self) -> impl Iterator<Item = &mut Vec<Node>> {
        let (bodies, arms, default): (_, &mut Arms, _) = match self {
            Self::If { then, els, .. } => ([Some(then), Some(els)], &mut [], None),
            Self::DoWhile { body, .. } | Self::Forever { body } => {
                ([Some(body), None], &mut [], None)
            }
            Self::While { prefix, body, .. } => ([Some(prefix), Some(body)], &mut [], None),
            Self::Switch { arms, default, .. } => ([None, None], arms, default.as_mut()),
            Self::Stmt(_) | Self::Label(_) | Self::Break { .. } | Self::Continue { .. } => {
                ([None, None], &mut [], None)
            }
        };
        bodies
            .into_iter()
            .flatten()
            .chain(arms.iter_mut().map(|(_, body)| body))
            .chain(default)
    }

    /// The expressions the node itself evaluates, those of its bodies left out.
    pub fn operands(&self) -> impl Iterator<Item = &Expr> {
        let (stmt, own) = match self {
            Self::Stmt(stmt) => (Some(stmt), [None, None]),
            Self::If { lhs, rhs, .. }
            | Self::While { lhs, rhs, .. }
            | Self::DoWhile { lhs, rhs, .. } => (None, [Some(lhs), Some(rhs)]),
            Self::Switch { index, .. } => (None, [Some(index), None]),
            Self::Label(_) | Self::Break { .. } | Self::Continue { .. } | Self::Forever { .. } => {
                (None, [None, None])
            }
        };
        stmt.into_iter()
            .flat_map(Stmt::operands)
            .chain(own.into_iter().flatten())
    }

    pub fn operands_mut(&mut self) -> impl Iterator<Item = &mut Expr> {
        let (stmt, own) = match self {
            Self::Stmt(stmt) => (Some(stmt), [None, None]),
            Self::If { lhs, rhs, .. }
            | Self::While { lhs, rhs, .. }
            | Self::DoWhile { lhs, rhs, .. } => (None, [Some(lhs), Some(rhs)]),
            Self::Switch { index, .. } => (None, [Some(index), None]),
            Self::Label(_) | Self::Break { .. } | Self::Continue { .. } | Self::Forever { .. } => {
                (None, [None, None])
            }
        };
        stmt.into_iter()
            .flat_map(Stmt::operands_mut)
            .chain(own.into_iter().flatten())
    }
}

/// Visits every node, each before those it holds.
pub fn for_each<'a>(nodes: &'a [Node], visit: &mut impl FnMut(&'a Node)) {
    for node in nodes {
        visit(node);
        for body in node.bodies() {
            for_each(body, visit);
        }
    }
}

/// Visits every node, each before those it holds.
pub fn for_each_mut(nodes: &mut [Node], visit: &mut impl FnMut(&mut Node)) {
    for node in nodes {
        visit(node);
        for body in node.bodies_mut() {
            for_each_mut(body, visit);
        }
    }
}

/// Visits every sequence, each after those its nodes hold.
pub fn for_each_sequence(nodes: &mut Vec<Node>, visit: &mut impl FnMut(&mut Vec<Node>)) {
    for node in nodes.iter_mut() {
        for body in node.bodies_mut() {
            for_each_sequence(body, visit);
        }
    }
    visit(nodes);
}

/// Whether `holds` is true of a node or of one it holds.
pub fn any(nodes: &[Node], holds: &impl Fn(&Node) -> bool) -> bool {
    nodes
        .iter()
        .any(|node| holds(node) || node.bodies().any(|body| any(body, holds)))
}

pub(super) fn has_label(nodes: &[Node]) -> bool {
    any(nodes, &|node| matches!(node, Node::Label(_)))
}

/// How many jumps go to each address.
pub(super) fn jumps(nodes: &[Node]) -> FxHashMap<u64, usize> {
    let mut jumps = FxHashMap::default();
    for_each(nodes, &mut |node| {
        if let Node::Stmt(stmt) = node {
            for target in stmt.targets() {
                *jumps.entry(*target).or_default() += 1;
            }
        }
    });
    jumps
}

/// How often each register is read.
pub(in crate::render) fn read_counts(nodes: &[Node]) -> FxHashMap<u16, usize> {
    let mut counts = FxHashMap::default();
    for_each(nodes, &mut |node| {
        let mut read = |register| *counts.entry(register).or_default() += 1;
        for operand in node.operands() {
            vlk_ir::ir::visit::for_each_expr_read(operand, &mut read);
        }
        if let Node::Stmt(stmt) = node {
            for (_, source) in stmt.preserved_output_sources() {
                read(source);
            }
        }
    });
    counts
}

pub(super) fn writes(nodes: &[Node]) -> FxHashSet<u16> {
    let mut written = FxHashSet::default();
    for_each(nodes, &mut |node| {
        if let Node::Stmt(stmt) = node {
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                written.insert(register);
            });
        }
    });
    written
}

pub(super) fn size(nodes: &[Node]) -> usize {
    let mut size = 0;
    for_each(nodes, &mut |_| size += 1);
    size
}

/// Whether a `break` leaves the loop or switch `nodes` stand in, rather than a nested one.
pub(in crate::render) fn breaks_out(nodes: &[Node]) -> bool {
    nodes.iter().any(|node| match node {
        Node::Break { .. } => true,
        Node::If { then, els, .. } => breaks_out(then) || breaks_out(els),
        _ => false,
    })
}

/// Whether a `continue` goes on with the loop `nodes` stand in, rather than with a nested one.
pub(in crate::render) fn continues_out(nodes: &[Node]) -> bool {
    nodes.iter().any(|node| match node {
        Node::Continue { .. } => true,
        Node::If { .. } | Node::Switch { .. } => node.bodies().any(|body| continues_out(body)),
        _ => false,
    })
}

/// Whether control never runs off the end of `nodes`.
pub(in crate::render) fn ends(nodes: &[Node]) -> bool {
    match nodes.last() {
        Some(Node::Stmt(stmt)) => matches!(
            &stmt.kind,
            StmtKind::Ret { .. }
                | StmtKind::Br { .. }
                | StmtKind::BrIndirect { .. }
                | StmtKind::Switch { .. }
                | StmtKind::Trap(_)
                | StmtKind::ExceptionReturn
        ),
        Some(Node::Break { .. } | Node::Continue { .. }) => true,
        Some(Node::Forever { body }) => !breaks_out(body),
        Some(Node::If { then, els, .. }) => ends(then) && ends(els),
        Some(node @ Node::Switch { .. }) => node.bodies().all(|body| leaves(body)),
        _ => false,
    }
}

/// Whether control never runs off the end of `nodes`, nor leaves by a `break` what they
/// stand in.
pub(super) fn leaves(nodes: &[Node]) -> bool {
    ends(nodes) && !breaks_out(nodes)
}

/// Keeps the origins two equal sequences agree on, now that one stands for both.
pub(super) fn merge_origins(nodes: &mut [Node], other: &[Node]) {
    for (node, other) in nodes.iter_mut().zip(other) {
        if node.origin() != other.origin() {
            node.set_origin(None);
        }
        for (body, other) in node.bodies_mut().zip(other.bodies()) {
            merge_origins(body, other);
        }
    }
}

/// How many repeated lines read better than one more jump.
pub(super) const REPEATED_LINES: usize = 8;

/// Whether `lines` more read better than `jumps` more.
pub(super) fn repeats_well(lines: usize, jumps: usize) -> bool {
    lines <= REPEATED_LINES.saturating_mul(jumps)
}

/// How many lines the nodes print as. A return of what the call before it gave prints with
/// the call.
pub(super) fn lines(nodes: &[Node]) -> usize {
    let fused = matches!(
        nodes,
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
    let lines: usize = nodes
        .iter()
        .map(|node| {
            let bodies: usize = node.bodies().map(|body| lines(body)).sum();
            match node {
                Node::Label(_) => 0,
                Node::If { els, .. } if !els.is_empty() => bodies + 3,
                Node::If { .. }
                | Node::While { .. }
                | Node::DoWhile { .. }
                | Node::Forever { .. } => bodies + 2,
                Node::Switch { arms, .. } => bodies + arms.len() + 2,
                Node::Stmt(_) | Node::Break { .. } | Node::Continue { .. } => 1,
            }
        })
        .sum();
    lines - usize::from(fused)
}

/// How deep code may nest: a C compiler has to take 127 levels of blocks.
pub(super) const NESTING: usize = 100;

/// How many levels of blocks the nodes hold.
pub(super) fn height(nodes: &[Node]) -> usize {
    nodes
        .iter()
        .flat_map(Node::bodies)
        .map(|body| 1 + height(body))
        .max()
        .unwrap_or(0)
}
