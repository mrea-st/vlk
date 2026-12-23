use rustc_hash::FxHashMap;
use std::collections::{BTreeMap, BTreeSet};

use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::{CType, CallKind, Structure};

use super::structures::{Accesses, FrameSlots, Layout, Strides, element_name, holds_pointer};

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
enum Node {
    Register(usize, u16),
    Return(usize),
    Global(u64),
    Address(u64),
    Computed(usize, usize),
    Field(usize, u16, u64),
    /// A frame slot that holds pointers other than one register's value.
    Slot(usize, i64),
    SlotField(usize, i64, u64),
}

/// A pointer in a register plus a constant: the register and the constant. An address
/// computed at 32 bits is read without the wrap, which no object reaches.
fn field_address(value: &Expr, bits: u8) -> Option<(u16, u64)> {
    match vlk_ir::ir::visit::unmasked(value, bits.into()) {
        Expr::Reg { index, width } if holds_pointer(*width, bits) => Some((*index, 0)),
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Add,
            lhs,
            rhs,
            ..
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, width }, Expr::Const(offset, _))
            | (Expr::Const(offset, _), Expr::Reg { index, width })
                if holds_pointer(*width, bits) && *offset < 1 << 31 =>
            {
                Some((*index, *offset))
            }
            _ => None,
        },
        _ => None,
    }
}

/// A pointer a frame slot holds plus a constant: the slot and the constant.
fn slot_field(frame: &FrameSlots, value: &Expr) -> Option<(i64, u64)> {
    match value {
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Add,
            lhs,
            rhs,
            ..
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (pointer, Expr::Const(offset, _)) | (Expr::Const(offset, _), pointer)
                if *offset < 1 << 31 =>
            {
                frame.loaded(pointer).map(|slot| (slot, *offset))
            }
            _ => None,
        },
        pointer => frame.loaded(pointer).map(|slot| (slot, 0)),
    }
}

fn immutable(value: &Expr, bits: u8, stable: &dyn Fn(u16) -> bool) -> bool {
    match value {
        Expr::Reg { index, width } => holds_pointer(*width, bits) && stable(*index),
        Expr::Const(..) => true,
        Expr::Bin { lhs, rhs, .. } => immutable(lhs, bits, stable) && immutable(rhs, bits, stable),
        _ => false,
    }
}

struct Components {
    nodes: BTreeMap<Node, Vec<Node>>,
}

impl Node {
    /// The node `self` names in the function at `i` among the shared ones, for one
    /// found in that function on its own.
    fn of(self, i: usize) -> Node {
        match self {
            Node::Register(_, register) => Node::Register(i, register),
            Node::Return(_) => Node::Return(i),
            Node::Computed(_, value) => Node::Computed(i, value),
            Node::Field(_, register, offset) => Node::Field(i, register, offset),
            Node::Slot(_, slot) => Node::Slot(i, slot),
            Node::SlotField(_, slot, offset) => Node::SlotField(i, slot, offset),
            data => data,
        }
    }

    fn function(self) -> Option<usize> {
        match self {
            Node::Register(i, _)
            | Node::Return(i)
            | Node::Computed(i, _)
            | Node::Field(i, _, _)
            | Node::Slot(i, _)
            | Node::SlotField(i, _, _) => Some(i),
            Node::Global(_) | Node::Address(_) => None,
        }
    }
}

/// An edge of the pointer flow as one function shows it. A call's edges reach the
/// callee only where the callee is among the functions that share layouts.
enum Edge {
    Flow(Node, Node),
    /// An argument for the parameter in a register of the callee at an address.
    Argument(Node, u64, u16),
    /// A register taking the pointer the callee at an address returns.
    Result(Node, u64),
    /// A tail call returning what the callee at an address returns.
    Tail(u64),
}

/// A layout a function already recovered for one of its pointers.
struct Seed {
    name: String,
    size: Option<u64>,
    layout: Option<Layout>,
}

/// What a node's own accesses show: its element size, its evidence for no element
/// size, and what gives its evidence for any element size.
struct Facts {
    size: Option<u64>,
    anywhere: Evidence,
    strides: Option<Strides>,
}

/// What one function contributes to the structures shared along the pointer flow,
/// read from its IR alone, so that the IR need not be kept while the layouts of many
/// functions are unified.
pub struct Summary {
    addr: u64,
    pointer: u8,
    edges: Vec<Edge>,
    seeds: BTreeMap<Node, Seed>,
    facts: BTreeMap<Node, Facts>,
    /// The parameters a call's pointer arguments can reach.
    pointer_params: BTreeSet<u16>,
    returns_pointer: bool,
    /// The tags its definitions name and those of the structures it declares.
    definitions: Vec<String>,
    structures: Vec<(String, Option<u64>, Option<Layout>)>,
    /// What it shows of the fields of its structures that may hold pointers, by the
    /// tags it gave them.
    fields: super::variables::FieldPointers,
}

impl Summary {
    /// The summary of `ir`, whose nodes name it as function 0.
    pub fn of(ir: &FunctionIr, data_ranges: &[(u64, u64)]) -> Self {
        let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
        let bits = pointer * 8;
        let mut writes: FxHashMap<u16, usize> = FxHashMap::default();
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            // Call clobbers describe machine registers, while the IR's
            // live results have explicit destinations of their own.
            let defined = match &stmt.kind {
                StmtKind::Call(Call { outputs, .. }) => {
                    let mut defined: Vec<u16> =
                        outputs.iter().map(|output| output.dest.index).collect();
                    defined.sort_unstable();
                    defined.dedup();
                    defined
                }
                _ => vlk_ir::ir::visit::statement_writes(stmt),
            };
            for register in defined {
                *writes.entry(register).or_insert(0) += 1;
            }
        }
        let stable = |register: u16| {
            let count = writes.get(&register).copied().unwrap_or(0);
            if ir.params.iter().any(|param| param.index == register) {
                count == 0
            } else {
                count == 1 && register >= vlk_ir::ir::TEMP_BASE
            }
        };
        let data_address = |address: u64| {
            data_ranges
                .iter()
                .any(|(start, size)| address >= *start && address - start < *size)
        };
        let mut copies = Vec::new();
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            if let StmtKind::Assign {
                dest,
                value: Expr::Reg { index, width },
                ..
            } = &stmt.kind
                && holds_pointer(dest.width, bits)
                && holds_pointer(*width, bits)
                && stable(dest.index)
                && stable(*index)
            {
                copies.push((Node::Register(0, dest.index), Node::Register(0, *index)));
            }
        }
        let mut bases = BTreeMap::new();
        for (root, aliases) in group_nodes(&copies).nodes {
            for alias in aliases {
                bases.insert(alias, root);
            }
        }
        // At -O0 a pointer passes through the frame slot holding it.
        let frame = FrameSlots::of(ir);
        let slot_node = |slot: i64| match frame.held.get(&slot) {
            Some(register) => stable(*register).then_some(Node::Register(0, *register)),
            None => Some(Node::Slot(0, slot)),
        };
        let field = |address: &Expr| {
            let (register, offset) = match field_address(address, bits) {
                Some(found) => found,
                None => {
                    let Some((slot, offset)) = slot_field(&frame, address) else {
                        return None;
                    };
                    match slot_node(slot) {
                        Some(Node::Register(_, register)) => (register, offset),
                        Some(_) => return Some(Node::SlotField(0, slot, offset)),
                        None => return None,
                    }
                }
            };
            if !stable(register) {
                return None;
            }
            let base = Node::Register(0, register);
            let Node::Register(_, register) = bases.get(&base).copied().unwrap_or(base) else {
                return None;
            };
            Some(Node::Field(0, register, offset))
        };
        let mut computed: FxHashMap<&Expr, usize> = FxHashMap::default();
        for value in ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .flat_map(Stmt::operands)
        {
            if matches!(value, Expr::Bin { .. }) && immutable(value, bits, &stable) {
                let next = computed.len();
                computed.entry(value).or_insert(next);
            }
        }
        let node = |value: &Expr| match value {
            Expr::Reg { index, width } if holds_pointer(*width, bits) && stable(*index) => {
                Some(Node::Register(0, *index))
            }
            Expr::Load { .. } if frame.loaded(value).is_some() => {
                frame.loaded(value).and_then(slot_node)
            }
            Expr::Load { addr, width, .. } if *width == pointer => match addr.as_ref() {
                Expr::Const(address, _) if data_address(*address) => Some(Node::Global(*address)),
                other => field(other),
            },
            Expr::Const(address, _) if data_address(*address) => Some(Node::Address(*address)),
            Expr::Bin { .. } => computed.get(value).map(|index| Node::Computed(0, *index)),
            _ => None,
        };
        let mut edges = Vec::new();
        let mut seeds = BTreeMap::new();
        let mut named = FxHashMap::default();
        let mut seed = |own: Node, name: &str, edges: &mut Vec<Edge>| {
            let Some(layout) = ir.structures.iter().find(|layout| layout.name == name) else {
                return;
            };
            if let Some(previous) = named.insert(name.to_owned(), own) {
                edges.push(Edge::Flow(previous, own));
            }
            seeds.insert(
                own,
                Seed {
                    name: layout.name.clone(),
                    size: layout.size,
                    layout: Layout::of(layout, &ir.structures),
                },
            );
        };
        for (register, ty) in ir
            .params
            .iter()
            .map(|param| (param.index, &param.ty))
            .chain(ir.value_types.iter().map(|(register, ty)| (*register, ty)))
        {
            if stable(register)
                && let Some(name) = ty.pointee_struct()
            {
                seed(Node::Register(0, register), name, &mut edges);
            }
        }
        for (slot, ty) in &ir.slot_types {
            if frame.stored.contains_key(slot)
                && !frame.held.contains_key(slot)
                && let Some(name) = ty.pointee_struct()
            {
                seed(Node::Slot(0, *slot), name, &mut edges);
            }
        }
        let returns_pointer = ir.ret_type.is_pointer();
        let returns_node = returns_pointer
            && ir.blocks.iter().flat_map(|block| &block.stmts).all(
                |stmt| !matches!(&stmt.kind, StmtKind::Ret { value, .. } if node(value).is_none()),
            );
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            match &stmt.kind {
                StmtKind::Store { addr, value, .. }
                    if frame
                        .places
                        .get(addr)
                        .is_some_and(|slot| !frame.held.contains_key(slot)) =>
                {
                    if let Some(from) = node(value) {
                        edges.push(Edge::Flow(Node::Slot(0, frame.places[addr]), from));
                    }
                }
                StmtKind::Assign { dest, value, .. }
                    if holds_pointer(dest.width, bits) && stable(dest.index) =>
                {
                    if let Some(from) = node(value) {
                        edges.push(Edge::Flow(Node::Register(0, dest.index), from));
                    }
                }
                StmtKind::Ret { value, .. } if returns_node => {
                    if let Some(from) = node(value) {
                        edges.push(Edge::Flow(Node::Return(0), from));
                    }
                }
                StmtKind::Store {
                    addr: Expr::Const(address, _),
                    value,
                    width,
                    ..
                } if *width == pointer && data_address(*address) => {
                    if let Some(from) = node(value) {
                        edges.push(Edge::Flow(Node::Global(*address), from));
                    }
                }
                StmtKind::Store {
                    addr, value, width, ..
                } if *width == pointer => {
                    if let Some(field) = field(addr)
                        && let Some(from) = node(value)
                    {
                        edges.push(Edge::Flow(field, from));
                    }
                }
                StmtKind::Call(Call {
                    kind: kind @ (CallKind::Invoke | CallKind::Tail),
                    target: Some(target),
                    through: None,
                    args: Some(args),
                    outputs,
                    convention,
                    ..
                }) => {
                    for (arg, register) in args.iter().zip(convention.arguments()) {
                        if let Some(from) = node(arg) {
                            edges.push(Edge::Argument(from, *target, *register));
                        }
                    }
                    for output in outputs {
                        if Some(&output.register) == convention.results().first()
                            && holds_pointer(output.dest.width, bits)
                            && stable(output.dest.index)
                        {
                            edges.push(Edge::Result(Node::Register(0, output.dest.index), *target));
                        }
                    }
                    if *kind == CallKind::Tail && returns_pointer {
                        edges.push(Edge::Tail(*target));
                    }
                }
                _ => {}
            }
        }
        let pointer_params: BTreeSet<u16> = ir
            .params
            .iter()
            .filter(|param| stable(param.index) && param.ty.is_pointer())
            .map(|param| param.index)
            .collect();
        let mut asked: BTreeSet<Node> = pointer_params
            .iter()
            .map(|register| Node::Register(0, *register))
            .collect();
        for edge in &edges {
            match edge {
                Edge::Flow(a, b) => asked.extend([*a, *b]),
                Edge::Argument(from, _, _) => {
                    asked.insert(*from);
                }
                Edge::Result(dest, _) => {
                    asked.insert(*dest);
                }
                Edge::Tail(_) => {}
            }
        }
        asked.retain(|node| {
            matches!(node, Node::Register(..) | Node::Slot(..)) && !seeds.contains_key(node)
        });
        let facts = if asked.is_empty() {
            BTreeMap::new()
        } else {
            let accesses = Accesses::of(ir, frame);
            asked
                .into_iter()
                .map(|node| (node, node_facts(ir, &accesses, node)))
                .collect()
        };
        Summary {
            addr: ir.addr,
            pointer,
            edges,
            seeds,
            facts,
            pointer_params,
            returns_pointer,
            definitions: ir
                .definitions
                .iter()
                .filter_map(|definition| definition.name.split_whitespace().next_back())
                .map(str::to_owned)
                .collect(),
            fields: field_pointers(ir),
            structures: ir
                .structures
                .iter()
                .map(|known| {
                    (
                        known.name.clone(),
                        known.size,
                        Layout::of(known, &ir.structures),
                    )
                })
                .collect(),
        }
    }
}

fn node_facts(ir: &FunctionIr, accesses: &Accesses, node: Node) -> Facts {
    let found = |layout: Option<Layout>| match layout {
        Some(layout) => Evidence::Layout {
            accessed: !layout.is_empty(),
            layout,
        },
        None => Evidence::Fixed,
    };
    match node {
        Node::Register(_, register) => {
            let strides = accesses.strides_of(ir, register);
            let size = strides.as_ref().and_then(Strides::size);
            let given = ir
                .params
                .iter()
                .find(|param| param.index == register)
                .map(|param| &param.ty)
                .or_else(|| ir.value_types.get(&register));
            if given.is_some_and(|ty| matches!(ty, CType::Pointer(target) if matches!(target.as_ref(), CType::Named(_))))
            {
                return Facts {
                    size,
                    anywhere: Evidence::Fixed,
                    strides: None,
                };
            }
            Facts {
                size,
                anywhere: found(accesses.layout_at_least(register, 0)),
                strides,
            }
        }
        Node::Slot(_, slot) => Facts {
            size: None,
            anywhere: if ir.slot_types.contains_key(&slot) {
                Evidence::Fixed
            } else {
                found(accesses.slot_layout(slot, 0))
            },
            strides: None,
        },
        _ => Facts {
            size: None,
            anywhere: Evidence::Nothing,
            strides: None,
        },
    }
}

/// The pointer flow of a set of functions: which nodes hold the same pointers, and
/// the layouts the functions already recovered for some of them.
struct Flow<'s> {
    /// The edges within one function, or through a shared static address.
    edges: Vec<(Node, Node)>,
    /// The edges from a caller to its callee's parameter or result, the callee's last.
    calls: Vec<(Node, Node)>,
    /// The edges from an argument to the callee's parameter.
    arguments: BTreeSet<(Node, Node)>,
    seeds: BTreeMap<Node, &'s Seed>,
}

fn flow<'s>(summaries: &[&'s Summary]) -> Flow<'s> {
    let positions: FxHashMap<u64, usize> = summaries
        .iter()
        .enumerate()
        .map(|(i, summary)| (summary.addr, i))
        .collect();
    let mut flow = Flow {
        edges: Vec::new(),
        calls: Vec::new(),
        arguments: BTreeSet::new(),
        seeds: BTreeMap::new(),
    };
    for (i, summary) in summaries.iter().enumerate() {
        for (node, seed) in &summary.seeds {
            flow.seeds.insert(node.of(i), seed);
        }
        for edge in &summary.edges {
            match edge {
                Edge::Flow(a, b) => flow.edges.push((a.of(i), b.of(i))),
                Edge::Argument(from, target, register) => {
                    if let Some(&callee) = positions.get(target)
                        && summaries[callee].pointer_params.contains(register)
                    {
                        let edge = (from.of(i), Node::Register(callee, *register));
                        flow.calls.push(edge);
                        flow.arguments.insert(edge);
                    }
                }
                Edge::Result(dest, target) => {
                    if let Some(&callee) = positions.get(target)
                        && summaries[callee].returns_pointer
                    {
                        flow.calls.push((dest.of(i), Node::Return(callee)));
                    }
                }
                Edge::Tail(target) => {
                    if let Some(&callee) = positions.get(target)
                        && summaries[callee].returns_pointer
                    {
                        flow.calls.push((Node::Return(i), Node::Return(callee)));
                    }
                }
            }
        }
    }
    flow
}

/// The node that stands for the set `node` is in, bringing those on the way closer to it.
fn root_of(roots: &mut BTreeMap<Node, Node>, mut node: Node) -> Node {
    while let Some(&parent) = roots.get(&node).filter(|parent| **parent != node) {
        let above = roots.get(&parent).copied().unwrap_or(parent);
        roots.insert(node, above);
        node = above;
    }
    node
}

fn group_nodes(edges: &[(Node, Node)]) -> Components {
    let mut roots: BTreeMap<Node, Node> = edges
        .iter()
        .flat_map(|(a, b)| [(*a, *a), (*b, *b)])
        .collect();
    for (a, b) in edges {
        let (a, b) = (root_of(&mut roots, *a), root_of(&mut roots, *b));
        roots.insert(a.max(b), a.min(b));
    }
    let mut components: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
    for node in roots.keys().copied().collect::<Vec<_>>() {
        let root = root_of(&mut roots, node);
        components.entry(root).or_default().push(node);
    }
    Components { nodes: components }
}

/// What a node's own accesses show of the structure it points at.
#[derive(Clone)]
enum Evidence {
    /// Nothing: the node only passes the pointer on.
    Nothing,
    Layout {
        layout: Layout,
        /// Whether the function reads through the node itself.
        accessed: bool,
    },
    /// A type of its own the node keeps, or accesses no layout explains.
    Fixed,
}

/// A set of nodes found to hold pointers to one structure, with their evidence
/// together.
#[derive(Clone)]
struct Class {
    nodes: Vec<Node>,
    layout: Layout,
    size: Option<u64>,
    seeded: bool,
    accessed: usize,
    /// Whether the evidence of the nodes agrees with the element size, so that
    /// the layout holds all of it. A node alone may have evidence of no layout.
    agrees: bool,
}

struct Unifier<'a, 's> {
    pointer: u8,
    seeds: &'a BTreeMap<Node, &'s Seed>,
    summaries: &'a [&'s Summary],
    /// The evidence of each node for an array element size.
    evidence: BTreeMap<(Node, Option<u64>), Evidence>,
    root: BTreeMap<Node, Node>,
    classes: BTreeMap<Node, Class>,
}

impl Unifier<'_, '_> {
    fn find(&mut self, node: Node) -> Node {
        root_of(&mut self.root, node)
    }

    fn facts(&self, node: Node) -> Option<&Facts> {
        let i = node.function()?;
        self.summaries[i].facts.get(&node.of(0))
    }

    /// The element size the node's own accesses or recovered layout show.
    fn size_of(&self, node: Node) -> Option<u64> {
        match self.seeds.get(&node) {
            Some(seed) => seed.size,
            None => self.facts(node).and_then(|facts| facts.size),
        }
    }

    fn evidence(&mut self, node: Node, size: Option<u64>) -> Evidence {
        if let Some(known) = self.evidence.get(&(node, size)) {
            return known.clone();
        }
        let found = self.evidence_anew(node, size);
        self.evidence.insert((node, size), found.clone());
        found
    }

    fn evidence_anew(&self, node: Node, size: Option<u64>) -> Evidence {
        if let Some(seed) = self.seeds.get(&node) {
            return match &seed.layout {
                Some(layout) if seed.size == size => Evidence::Layout {
                    layout: layout.clone(),
                    accessed: true,
                },
                _ => Evidence::Fixed,
            };
        }
        let Some(facts) = self.facts(node) else {
            return Evidence::Nothing;
        };
        match (size, &facts.anywhere) {
            (_, Evidence::Nothing) => Evidence::Nothing,
            (None, anywhere) => anywhere.clone(),
            (Some(_), Evidence::Fixed) if facts.strides.is_none() => Evidence::Fixed,
            (Some(size), _) => match facts
                .strides
                .as_ref()
                .and_then(|strides| strides.with_size(size))
            {
                Some(fields) => {
                    let layout = Layout::scalars(fields);
                    Evidence::Layout {
                        accessed: !layout.is_empty(),
                        layout,
                    }
                }
                None => Evidence::Fixed,
            },
        }
    }

    /// The class of no nodes yet, with an element size.
    fn empty(size: Option<u64>) -> Class {
        Class {
            nodes: Vec::new(),
            layout: Layout::default(),
            size,
            seeded: false,
            accessed: 0,
            agrees: true,
        }
    }

    /// `class` with `nodes` added, or None where their evidence conflicts.
    fn extended(&mut self, mut class: Class, nodes: &[Node]) -> Option<Class> {
        let size = class.size;
        for &node in nodes {
            match self.evidence(node, size) {
                Evidence::Nothing => {}
                Evidence::Fixed => return None,
                Evidence::Layout { layout, accessed } => {
                    class.layout = class.layout.merged(&layout, size, self.pointer)?;
                    class.seeded |= self.seeds.contains_key(&node);
                    class.accessed += usize::from(accessed);
                }
            }
        }
        class.nodes.extend(nodes);
        Some(class)
    }

    fn start(&mut self, node: Node) {
        if self.root.contains_key(&node) {
            return;
        }
        self.root.insert(node, node);
        let class = self.alone(node);
        self.classes.insert(node, class);
    }

    /// The class of `node` by itself.
    fn alone(&mut self, node: Node) -> Class {
        let size = self.size_of(node);
        self.extended(Self::empty(size), &[node])
            .unwrap_or_else(|| Class {
                nodes: vec![node],
                agrees: false,
                ..Self::empty(size)
            })
    }
    /// Joins the classes of `a` and `b` when their evidence agrees. Where `a` is an
    /// argument for the parameter `b`, a parameter read only at offset 0 may take the
    /// first member of the structure the argument points at, rather than the structure.
    fn join(&mut self, a: Node, b: Node, argument: bool) -> bool {
        self.start(a);
        self.start(b);
        let (a, b) = (self.find(a), self.find(b));
        if a == b {
            return false;
        }
        let (Some(first), Some(second)) = (self.classes.remove(&a), self.classes.remove(&b)) else {
            return false;
        };
        let Some(class) = self.merged(&first, &second, argument) else {
            self.classes.insert(a, first);
            self.classes.insert(b, second);
            return false;
        };
        let (keep, gone) = (a.min(b), a.max(b));
        self.root.insert(gone, keep);
        self.classes.insert(keep, class);
        true
    }

    /// The class of the nodes of `first` and `second` together, or None where their
    /// evidence conflicts.
    fn merged(&mut self, first: &Class, second: &Class, argument: bool) -> Option<Class> {
        if argument
            && second.layout.first_member_only()
            && (first.layout.fields.iter().any(|(offset, _)| *offset != 0)
                || !first.layout.arrays.is_empty())
        {
            return None;
        }
        // A recovered layout's element size is its own; a stride shows only a
        // multiple of the size.
        let size = match (first.seeded, second.seeded) {
            (true, true) if first.size != second.size => return None,
            (true, _) => first.size,
            (false, true) => second.size,
            (false, false) => match (first.size, second.size) {
                (Some(one), Some(other)) if one != other => return None,
                (one, other) => one.or(other),
            },
        };
        // The nodes add their evidence in order, so with the same element size
        // the second class goes on from what the first already found.
        if first.size == size {
            return first
                .agrees
                .then(|| self.extended(first.clone(), &second.nodes))
                .flatten();
        }
        let class = self.extended(Self::empty(size), &first.nodes)?;
        self.extended(class, &second.nodes)
    }

    /// Whether a node of `class` shows anything of what it points at.
    fn evidenced(&mut self, class: &Class) -> bool {
        class
            .nodes
            .iter()
            .any(|node| !matches!(self.evidence(*node, class.size), Evidence::Nothing))
    }

    /// The class `node` had in `state`, a copy of the unifier's roots and classes.
    fn class_in(
        &mut self,
        state: &(BTreeMap<Node, Node>, BTreeMap<Node, Class>),
        node: Node,
    ) -> Class {
        let mut at = node;
        while let Some(parent) = state.0.get(&at).filter(|parent| **parent != at) {
            at = *parent;
        }
        match state.1.get(&at) {
            Some(class) => class.clone(),
            None => self.alone(node),
        }
    }
}

/// Unifies the nodes along the edges, in order, wherever the evidence of both sides
/// agrees, and then the fields of each class reached through several of its pointers.
fn unify(flow: &Flow<'_>, summaries: &[&Summary]) -> Vec<Class> {
    let mut unifier = Unifier {
        pointer: summaries.first().map_or(8, |summary| summary.pointer),
        seeds: &flow.seeds,
        summaries,
        evidence: BTreeMap::new(),
        root: BTreeMap::new(),
        classes: BTreeMap::new(),
    };
    for node in flow.seeds.keys() {
        unifier.start(*node);
    }
    for (a, b) in &flow.edges {
        unifier.join(*a, *b, false);
    }
    // A parameter or result that the callers' types meet at, where they conflict among
    // themselves while the callee's own code shows nothing they conflict with, is
    // generic, as an allocator's result is: it takes none of them.
    let within = (unifier.root.clone(), unifier.classes.clone());
    let mut generic: BTreeSet<Node> = BTreeSet::new();
    loop {
        let mut found = Vec::new();
        for (a, b) in flow.calls.iter().filter(|(_, b)| !generic.contains(b)) {
            let argument = flow.arguments.contains(&(*a, *b));
            let joined = unifier.join(*a, *b, argument);
            if joined || unifier.find(*a) == unifier.find(*b) {
                continue;
            }
            let (caller, callee) = (unifier.class_in(&within, *a), unifier.class_in(&within, *b));
            if !unifier.evidenced(&callee) || unifier.merged(&caller, &callee, argument).is_some() {
                found.push(*b);
            }
        }
        if found.is_empty() {
            break;
        }
        generic.extend(found);
        unifier.root = within.0.clone();
        unifier.classes = within.1.clone();
    }
    loop {
        // The same field of one structure holds the same pointers.
        let mut fields: BTreeMap<(Node, u64), Vec<Node>> = BTreeMap::new();
        for node in unifier.root.keys().copied().collect::<Vec<_>>() {
            let (base, offset) = match node {
                Node::Field(i, register, offset) => (Node::Register(i, register), offset),
                Node::SlotField(i, slot, offset) => (Node::Slot(i, slot), offset),
                _ => continue,
            };
            if unifier.root.contains_key(&base) {
                let class = unifier.find(base);
                fields.entry((class, offset)).or_default().push(node);
            }
        }
        let mut joined = false;
        for nodes in fields.values() {
            for pair in nodes.windows(2) {
                joined |= unifier.join(pair[0], pair[1], false);
            }
        }
        if !joined {
            break;
        }
    }
    unifier.classes.into_values().collect()
}

/// The size and layout of a structure a function declares under some tag.
type Declared<'s> = (Option<u64>, Option<&'s Layout>);

/// A structure shared along the pointer flow, with the nodes that point at it, each
/// with the tag of the layout its function recovered for it, if any.
#[derive(serde::Serialize, serde::Deserialize)]
struct Shared {
    name: String,
    declared: Structure,
    inner: Vec<Structure>,
    ty: CType,
    nodes: Vec<(Node, Option<String>)>,
}

impl Shared {
    fn named(
        name: &str,
        layout: &Layout,
        size: Option<u64>,
        nodes: Vec<(Node, Option<String>)>,
    ) -> Self {
        let (declared, inner) = layout.declare(name, size, Vec::new());
        Self {
            ty: CType::pointer_to(CType::Named(format!("struct {name}"))),
            name: name.to_owned(),
            declared,
            inner,
            nodes,
        }
    }
}

/// The structures a set of functions share along the pointer flow between them.
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Sharing {
    addresses: Vec<u64>,
    shared: Vec<Shared>,
    /// The structures each function takes part in, by its position.
    by_function: BTreeMap<usize, Vec<usize>>,
}

impl Sharing {
    /// Unifies the layouts of `summaries` along the pointer flow between them: in the
    /// order of their addresses, so that the result depends on the set alone.
    pub fn of(summaries: &[&Summary]) -> Self {
        let mut summaries = summaries.to_vec();
        summaries.sort_by_key(|summary| summary.addr);
        summaries.dedup_by_key(|summary| summary.addr);
        let flow = flow(&summaries);
        let classes = unify(&flow, &summaries);
        let pointer = summaries.first().map_or(8, |summary| summary.pointer);
        let mut defined: BTreeSet<&str> = BTreeSet::new();
        let mut declared: BTreeMap<&str, Vec<Declared<'_>>> = BTreeMap::new();
        for summary in &summaries {
            defined.extend(summary.definitions.iter().map(String::as_str));
            for (name, size, layout) in &summary.structures {
                declared
                    .entry(name.as_str())
                    .or_default()
                    .push((*size, layout.as_ref()));
            }
        }
        let mut layouts: Vec<(Layout, Option<u64>)> = Vec::new();
        let mut shared: Vec<Shared> = Vec::new();
        let mut by_function: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for class in classes {
            if (!class.seeded
                && class
                    .nodes
                    .iter()
                    .filter(|node| matches!(node, Node::Register(..) | Node::Slot(..)))
                    .count()
                    < 2)
                || class.layout.members(pointer) < 2
                || (!class.seeded && class.accessed < 2)
            {
                continue;
            }
            let at = shared.len();
            let functions: BTreeSet<usize> = class
                .nodes
                .iter()
                .filter_map(|node| node.function())
                .collect();
            for i in functions {
                by_function.entry(i).or_default().push(at);
            }
            let nodes = (class.nodes.into_iter())
                .map(|node| (node, flow.seeds.get(&node).map(|seed| seed.name.clone())))
                .collect();
            shared.push(Shared::named("", &class.layout, class.size, nodes));
            layouts.push((class.layout, class.size));
        }
        let declare = |shared: &mut [Shared], name: &dyn Fn(usize) -> String| {
            for (at, (one, (layout, size))) in shared.iter_mut().zip(&layouts).enumerate() {
                *one = Shared::named(&name(at), layout, *size, std::mem::take(&mut one.nodes));
            }
            settle_fields(shared, &summaries, pointer);
        };
        // Structures have one name only where they are declared alike, down to what their
        // fields point to: each round takes those apart that the names of the round
        // before, in the types of their fields, still tell from one another.
        let mut groups = vec![0; shared.len()];
        let mut count = 0;
        loop {
            declare(&mut shared, &|at| format!("?{}", groups[at]));
            let mut known: BTreeMap<String, usize> = BTreeMap::new();
            groups = (shared.iter().zip(&groups))
                .map(|(one, group)| {
                    let next = known.len();
                    let declared = format!("{group} {:?} {:?}", one.declared, one.inner);
                    *known.entry(declared).or_insert(next)
                })
                .collect();
            if known.len() == count {
                break;
            }
            count = known.len();
        }
        let mut names: Vec<String> = Vec::new();
        let mut serial = 1;
        for (group, (layout, size)) in groups.iter().zip(&layouts) {
            if *group < names.len() {
                continue;
            }
            names.push(loop {
                let name = format!("S{serial}");
                serial += 1;
                let conflicts = defined.contains(name.as_str())
                    || declared.get(name.as_str()).is_some_and(|known| {
                        known.iter().any(|(known_size, known)| {
                            known_size != size
                                || !known.is_some_and(|known| known.declares_as(layout))
                        })
                    })
                    || layout.arrays.iter().any(|array| {
                        declared.contains_key(element_name(&name, array.offset).as_str())
                    });
                if !conflicts {
                    break name;
                }
            });
        }
        declare(&mut shared, &|at| names[groups[at]].clone());
        Sharing {
            addresses: summaries.iter().map(|summary| summary.addr).collect(),
            shared,
            by_function,
        }
    }

    /// Gives `ir`, one of the functions summarized, the structures it shares.
    pub fn apply(&self, ir: &mut FunctionIr) {
        let Ok(i) = self.addresses.binary_search(&ir.addr) else {
            return;
        };
        let shared = self.by_function.get(&i).into_iter().flatten();
        for shared in shared.filter_map(|&at| self.shared.get(at)) {
            let nodes = shared
                .nodes
                .iter()
                .filter(|(node, _)| node.function() == Some(i));
            share_one(ir, shared, nodes);
        }
    }
}

/// What `ir` shows of the fields of its structures that may hold pointers, read as
/// it prints: with its parameters' saved copies read as the parameters, so the
/// values unoptimized code keeps in the frame have their types.
fn field_pointers(ir: &FunctionIr) -> super::variables::FieldPointers {
    let mut folded = ir.clone();
    crate::passes::dce::drop_self_copies(&mut folded);
    crate::passes::parameters::fold_saved_parameters(&mut folded);
    let types = super::variables::variable_types(
        &folded,
        &super::widths::registers_read_narrow(&folded),
        folded.held_result(),
        super::variables::MixedAccess::Untyped,
    );
    super::variables::field_pointers(&folded, &types)
}

/// The tags of a shared structure and of the elements of its arrays, each with the
/// tag a function that recovered the structure as `seed` gave it.
fn tags<'s>(shared: &'s Shared, seed: &str) -> Vec<(&'s str, String)> {
    let mut tags = vec![(shared.name.as_str(), seed.to_owned())];
    for element in &shared.inner {
        if let Some(offset) = shared.declared.fields.iter().find_map(|(offset, ty)| {
            matches!(ty, CType::Array(inner) if **inner == CType::Named(format!("struct {}", element.name)))
                .then_some(*offset)
        }) {
            tags.push((element.name.as_str(), element_name(seed, offset)));
        }
    }
    tags
}

/// Gives the fields of each shared structure that may hold pointers the types all
/// the functions sharing it show, with their own tags for the shared structures
/// read as the shared ones.
fn settle_fields(shared: &mut [Shared], summaries: &[&Summary], pointer: u8) {
    let mut renamed: BTreeMap<(usize, String), String> = BTreeMap::new();
    for one in shared.iter() {
        for (node, seed) in &one.nodes {
            if let (Some(i), Some(seed)) = (node.function(), seed) {
                for (tag, own) in tags(one, seed) {
                    renamed.insert((i, own), tag.to_owned());
                }
            }
        }
    }
    let read = |i: usize, ty: &CType| match ty.pointee_struct() {
        Some(own) => match renamed.get(&(i, own.to_owned())) {
            Some(tag) => CType::pointer_to(CType::Named(format!("struct {tag}"))),
            None => ty.clone(),
        },
        None => ty.clone(),
    };
    for one in shared.iter_mut() {
        let mut sources: BTreeMap<String, Vec<(usize, String)>> = BTreeMap::new();
        for (node, seed) in &one.nodes {
            if let (Some(i), Some(seed)) = (node.function(), seed) {
                for (tag, own) in tags(one, seed) {
                    sources.entry(tag.to_owned()).or_default().push((i, own));
                }
            }
        }
        let seen = |tag: &str, offset: u64| {
            let mut seen: Option<Vec<CType>> = None;
            for (i, own) in sources.get(tag).into_iter().flatten() {
                match summaries[*i].fields.get(&(own.clone(), offset)) {
                    Some(None) => return None,
                    Some(Some(types)) => seen
                        .get_or_insert_with(Vec::new)
                        .extend(types.iter().map(|ty| read(*i, ty))),
                    None => {}
                }
            }
            seen
        };
        let name = one.name.clone();
        super::variables::settle_pointer_fields(&mut one.declared, pointer, |offset| {
            seen(&name, offset)
        });
        for element in &mut one.inner {
            let tag = element.name.clone();
            super::variables::settle_pointer_fields(element, pointer, |offset| seen(&tag, offset));
        }
    }
}

/// Gives everything in `ir` typed as a pointer to a structure `of` accepts the type `ty`.
pub(super) fn point_to(ir: &mut FunctionIr, of: impl Fn(&str) -> bool, ty: &CType) {
    for current in ir
        .params
        .iter_mut()
        .map(|param| &mut param.ty)
        .chain(ir.stack_params.iter_mut().map(|param| &mut param.ty))
        .chain(ir.value_types.values_mut())
        .chain(ir.slot_types.values_mut())
        .chain(std::iter::once(&mut ir.ret_type))
    {
        if current.pointee_struct().is_some_and(&of) {
            *current = ty.clone();
        }
    }
}

/// Gives the nodes of `ir` the structure `shared`, in place of the layouts they were
/// recovered with.
fn share_one<'n>(
    ir: &mut FunctionIr,
    shared: &Shared,
    mut nodes: impl Iterator<Item = &'n (Node, Option<String>)> + Clone,
) {
    let Shared {
        name,
        declared,
        inner,
        ty,
        ..
    } = shared;
    let mut old: BTreeSet<String> = BTreeSet::new();
    for (node, seed) in nodes.clone() {
        match *node {
            Node::Register(_, register) => {
                old.extend(seed.clone());
                if let Some(param) = ir.params.iter_mut().find(|param| param.index == register) {
                    if param.ty.is_pointer() {
                        param.ty = ty.clone();
                    }
                } else if ir.value_types.get(&register).is_some_and(CType::is_pointer)
                    || ir.pointer_values.contains(&register)
                {
                    ir.value_types.insert(register, ty.clone());
                }
            }
            Node::Return(_) if ir.ret_type.is_pointer() => ir.ret_type = ty.clone(),
            Node::Slot(_, slot) => {
                old.extend(seed.clone());
                ir.slot_types.insert(slot, ty.clone());
            }
            _ => {}
        }
    }
    ir.shared_structures.insert(name.clone());
    ir.shared_structures
        .extend(inner.iter().map(|element| element.name.clone()));
    let declare = |ir: &mut FunctionIr, elements: Vec<u16>| {
        ir.structures.extend(inner.iter().cloned());
        ir.structures.push(Structure {
            elements,
            ..declared.clone()
        });
    };
    if !old.is_empty() {
        let mut elements = Vec::new();
        // The elements of the arrays of a replaced layout go with it.
        let inner_old: BTreeSet<String> = ir
            .structures
            .iter()
            .filter(|layout| old.contains(&layout.name))
            .flat_map(|layout| {
                layout
                    .fields
                    .iter()
                    .filter(|(_, ty)| {
                        matches!(ty, CType::Array(element) if matches!(element.as_ref(), CType::Named(_)))
                    })
                    .map(|(offset, _)| element_name(&layout.name, *offset))
            })
            .collect();
        ir.structures.retain(|layout| {
            if old.contains(&layout.name) {
                elements.extend(&layout.elements);
                false
            } else {
                !inner_old.contains(&layout.name)
            }
        });
        // Return types and aliases can name the same local definition.
        point_to(ir, |name| old.contains(name), ty);
        elements.sort_unstable();
        elements.dedup();
        if let Some(known) = ir.structures.iter_mut().find(|layout| layout.name == *name) {
            known.fields.clone_from(&declared.fields);
            known.elements.extend(elements);
            known.elements.sort_unstable();
            known.elements.dedup();
        } else {
            declare(ir, elements);
        }
    }
    // Functions with only a partial access still need the shared declaration.
    if nodes.any(|(node, _)| matches!(node, Node::Register(..) | Node::Return(..) | Node::Slot(..)))
        && (ir.params.iter().any(|param| param.ty == *ty)
            || ir.stack_params.iter().any(|param| param.ty == *ty)
            || ir.ret_type == *ty
            || ir.value_types.values().any(|current| current == ty)
            || ir.slot_types.values().any(|current| current == ty))
        && !ir.structures.iter().any(|layout| layout.name == *name)
    {
        declare(ir, Vec::new());
    }
}
