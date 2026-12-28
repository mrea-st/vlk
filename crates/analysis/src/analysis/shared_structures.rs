use rustc_hash::FxHashMap;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::{CType, CallKind, Structure};

use super::structures::{Accesses, Copies, Layout, Settings, Strides, constant_of, element_name};
use crate::types::declared_pointers::{FrameSlots, holds_pointer};

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
enum Node {
    Register(usize, RegisterIndex),
    Return(usize),
    Global(u64),
    Address(u64),
    Computed(usize, usize),
    Field(usize, RegisterIndex, u64),
    /// A frame slot that holds pointers other than one register's value.
    Slot(usize, i64),
    SlotField(usize, i64, u64),
}

/// What `value` adds a constant to, and the constant. An address computed at 32 bits is
/// read without the wrap, which no object reaches.
fn field_address(value: &Expr, pointer: u8) -> Option<(&Expr, u64)> {
    let mut terms = Vec::new();
    vlk_ir::ir::visit::address_terms(value, false, pointer, &mut terms);
    let offset = constant_of(&terms);
    let mut others = terms
        .iter()
        .filter(|(term, _)| !matches!(term, Expr::Const(..)));
    let (base, _) = others.next()?;
    (others.next().is_none() && offset < 1 << 31).then_some((*base, offset))
}

fn immutable(value: &Expr, bits: u8, stable: &dyn Fn(RegisterIndex) -> bool) -> bool {
    match value {
        Expr::Reg { index, width } => holds_pointer(*width, bits) && stable(*index),
        Expr::Const(..) => true,
        Expr::Bin { lhs, rhs, .. } => immutable(lhs, bits, stable) && immutable(rhs, bits, stable),
        _ => false,
    }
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
#[derive(serde::Serialize, serde::Deserialize)]
enum Edge {
    Flow(Node, Node),
    /// An argument for the parameter in a register of the callee at an address.
    Argument(Node, u64, RegisterIndex),
    /// A register taking the pointer the callee at an address returns.
    Result(Node, u64),
    /// A tail call returning what the callee at an address returns.
    Tail(u64),
}

/// A layout a function already recovered for one of its pointers.
#[derive(serde::Serialize, serde::Deserialize)]
struct Seed {
    name: String,
    size: Option<u64>,
    layout: Option<Layout>,
}

/// What a node's own accesses show: its element size, its evidence for no element
/// size, and what gives its evidence for any element size.
#[derive(serde::Serialize, serde::Deserialize)]
struct Facts {
    size: Option<u64>,
    anywhere: Evidence,
    strides: Option<Strides>,
}

/// What one function contributes to the structures shared along the pointer flow,
/// read from its IR alone, so that the IR need not be kept while the layouts of many
/// functions are unified.
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Summary {
    addr: u64,
    pointer: u8,
    edges: Box<[Edge]>,
    seeds: Box<[(Node, Seed)]>,
    /// What its nodes show, in their order.
    facts: Box<[(Node, Facts)]>,
    /// The parameters a call's pointer arguments can reach.
    pointer_params: BTreeSet<RegisterIndex>,
    returns_pointer: bool,
    /// The tags its definitions name and those of the structures it declares.
    definitions: Vec<String>,
    structures: Vec<(String, Option<u64>, Option<Layout>)>,
    /// What it shows of the fields of its structures that may hold pointers, by the
    /// tags it gave them.
    fields: crate::types::variables::FieldPointers,
    /// The data it names and the functions it calls, each with the most bytes it reads or
    /// writes there at once.
    named: Box<[(u64, u8)]>,
}

impl Summary {
    /// The summary of `ir`, whose nodes name it as function 0. What it returns has a type of
    /// its own at each call where it `returns_any` pointer.
    pub fn of(ir: &FunctionIr, data_ranges: &[(u64, u64)], returns_any: bool) -> Self {
        let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
        let bits = pointer * 8;
        let settings = Settings::of(ir);
        let stable = |register: RegisterIndex| settings.single(register);
        let data_address = |address: u64| {
            data_ranges
                .iter()
                .any(|(start, size)| address >= *start && address - start < *size)
        };
        // At -O0 a pointer passes through the frame slot holding it.
        let frame = FrameSlots::of(ir);
        let copies = Copies::of(ir, &frame);
        let slot_node = |slot: i64| match frame.held.get(&slot) {
            Some(register) => stable(*register).then_some(Node::Register(0, *register)),
            None => Some(Node::Slot(0, slot)),
        };
        let field = |address: &Expr| {
            let (base, offset) = field_address(address, pointer)?;
            let register = match base {
                Expr::Reg { index, width } if holds_pointer(*width, bits) => *index,
                _ => match slot_node(frame.loaded(base)?)? {
                    Node::Register(_, register) => register,
                    Node::Slot(_, slot) => return Some(Node::SlotField(0, slot, offset)),
                    _ => return None,
                },
            };
            if !stable(register) {
                return None;
            }
            Some(Node::Field(0, copies.copied_from(register, stable), offset))
        };
        let mut computed: FxHashMap<&Expr, usize> = FxHashMap::default();
        for value in ir
            .code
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
        let named = named(ir, data_ranges, &data_address);
        let mut edges = Vec::new();
        let mut seeds = BTreeMap::new();
        let mut seeded = FxHashMap::default();
        let mut seed = |own: Node, name: &str, edges: &mut Vec<Edge>| {
            let Some(layout) = ir
                .types
                .structures
                .iter()
                .find(|layout| layout.name == name)
            else {
                return;
            };
            if let Some(previous) = seeded.insert(name.to_owned(), own) {
                edges.push(Edge::Flow(previous, own));
            }
            seeds.insert(
                own,
                Seed {
                    name: layout.name.clone(),
                    size: layout.size,
                    layout: Layout::of(layout, &ir.types.structures),
                },
            );
        };
        for (register, ty) in ir
            .declaration
            .params
            .iter()
            .map(|param| (param.index, &param.ty))
            .chain(
                ir.types
                    .value_types
                    .iter()
                    .map(|(register, ty)| (*register, ty)),
            )
        {
            if stable(register)
                && let Some(name) = ty.pointee_struct()
            {
                seed(Node::Register(0, register), name, &mut edges);
            }
        }
        for (slot, ty) in &ir.types.slot_types {
            if frame.stored.contains_key(slot)
                && !frame.held.contains_key(slot)
                && let Some(name) = ty.pointee_struct()
            {
                seed(Node::Slot(0, *slot), name, &mut edges);
            }
        }
        let returns_pointer = ir.declaration.ret_type.is_pointer() && !returns_any;
        let returns_node = returns_pointer
            && ir.code.blocks.iter().flat_map(|block| &block.stmts).all(
                |stmt| !matches!(&stmt.kind, StmtKind::Ret { value, .. } if node(value).is_none()),
            );
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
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
                StmtKind::Call(call)
                    if let Call {
                        kind: kind @ (CallKind::Invoke | CallKind::Tail),
                        target: Some(target),
                        through: None,
                        args: Some(args),
                        outputs,
                        convention,
                        ..
                    } = &**call =>
                {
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
        let pointer_params: BTreeSet<RegisterIndex> = ir
            .declaration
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
            Box::default()
        } else {
            let accesses = Accesses::with(ir, frame, copies, settings);
            asked
                .into_iter()
                .map(|node| (node, node_facts(ir, &accesses, node)))
                .collect()
        };
        // They are read by the tags of the seeds alone.
        let fields = if seeds.is_empty() {
            FxHashMap::default()
        } else {
            field_pointers(ir)
        };
        Summary {
            named,
            addr: ir.addr,
            pointer,
            edges: edges.into(),
            seeds: seeds.into_iter().collect(),
            facts,
            pointer_params,
            returns_pointer,
            definitions: ir
                .types
                .definitions
                .iter()
                .filter_map(|definition| definition.name.split_whitespace().next_back())
                .map(str::to_owned)
                .collect(),
            fields,
            structures: ir
                .types
                .structures
                .iter()
                .map(|known| {
                    (
                        known.name.clone(),
                        known.size,
                        Layout::of(known, &ir.types.structures),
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
                .declaration
                .params
                .iter()
                .find(|param| param.index == register)
                .map(|param| &param.ty)
                .or_else(|| ir.types.value_types.get(&register));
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
            anywhere: if ir.types.slot_types.contains_key(&slot) {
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
    /// Every node in it, ascending. The rest names one by its position here.
    nodes: Vec<Node>,
    /// The edges within one function, or through a shared static address.
    edges: Vec<(usize, usize)>,
    /// The edges from a caller to its callee's parameter or result, the callee's last,
    /// with whether they pass an argument.
    calls: Vec<(usize, usize, bool)>,
    seeds: Vec<Option<&'s Seed>>,
}

fn flow<'s>(summaries: &[&'s Summary]) -> Flow<'s> {
    let positions: FxHashMap<u64, usize> = summaries
        .iter()
        .enumerate()
        .map(|(i, summary)| (summary.addr, i))
        .collect();
    let mut edges = Vec::new();
    let mut calls = Vec::new();
    let mut seeds = Vec::new();
    for (i, summary) in summaries.iter().enumerate() {
        seeds.extend((summary.seeds.iter()).map(|(node, seed)| (node.of(i), seed)));
        for edge in &summary.edges {
            match edge {
                Edge::Flow(a, b) => edges.push((a.of(i), b.of(i))),
                Edge::Argument(from, target, register) => {
                    if let Some(&callee) = positions.get(target)
                        && summaries[callee].pointer_params.contains(register)
                    {
                        calls.push((from.of(i), Node::Register(callee, *register), true));
                    }
                }
                Edge::Result(dest, target) => {
                    if let Some(&callee) = positions.get(target)
                        && summaries[callee].returns_pointer
                    {
                        calls.push((dest.of(i), Node::Return(callee), false));
                    }
                }
                Edge::Tail(target) => {
                    if let Some(&callee) = positions.get(target)
                        && summaries[callee].returns_pointer
                    {
                        calls.push((Node::Return(i), Node::Return(callee), false));
                    }
                }
            }
        }
    }
    let mut nodes: Vec<Node> = (edges.iter().flat_map(|(a, b)| [*a, *b]))
        .chain(calls.iter().flat_map(|(a, b, _)| [*a, *b]))
        .chain(seeds.iter().map(|(node, _)| *node))
        .collect();
    nodes.sort_unstable();
    nodes.dedup();
    let at = |node: Node| nodes.binary_search(&node).expect("a node listed before");
    let mut seeded = vec![None; nodes.len()];
    for (node, seed) in seeds {
        seeded[at(node)] = Some(seed);
    }
    Flow {
        edges: edges.into_iter().map(|(a, b)| (at(a), at(b))).collect(),
        calls: (calls.into_iter())
            .map(|(a, b, argument)| (at(a), at(b), argument))
            .collect(),
        seeds: seeded,
        nodes,
    }
}

/// What a node's own accesses show of the structure it points at.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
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
    nodes: Vec<usize>,
    layout: Layout,
    size: Option<u64>,
    seeded: bool,
    accessed: usize,
    /// Whether the evidence of the nodes agrees with the element size, so that
    /// the layout holds all of it. A node alone may have evidence of no layout.
    agrees: bool,
}

/// What the evidence of some nodes shows together for an element size.
struct Shown<'c> {
    size: Option<u64>,
    layout: Cow<'c, Layout>,
    seeded: bool,
    accessed: usize,
}

impl Shown<'_> {
    fn nothing(size: Option<u64>) -> Self {
        Self {
            size,
            layout: Cow::Owned(Layout::default()),
            seeded: false,
            accessed: 0,
        }
    }
}

/// Which set each node is in, and the sets.
#[derive(Clone)]
struct Classes {
    /// A node nearer to the one that stands for its set; that one names itself.
    root: Vec<usize>,
    /// By the node that stands for the set, once it is started.
    of: Vec<Option<Rc<Class>>>,
}

impl Classes {
    /// The node that stands for the set `node` is in.
    fn root(&self, mut node: usize) -> usize {
        while self.root[node] != node {
            node = self.root[node];
        }
        node
    }

    /// [`Self::root`], bringing the nodes on the way closer to it.
    fn find(&mut self, mut node: usize) -> usize {
        while self.root[node] != node {
            self.root[node] = self.root[self.root[node]];
            node = self.root[node];
        }
        node
    }

    fn started(&self, node: usize) -> bool {
        self.root[node] != node || self.of[node].is_some()
    }
}

struct Unifier<'a, 's> {
    pointer: u8,
    flow: &'a Flow<'s>,
    summaries: &'a [&'s Summary],
    /// The evidence of each node for the array element sizes asked about, where its
    /// facts do not hold it as it is.
    evidence: Vec<Vec<(Option<u64>, Evidence)>>,
    classes: Classes,
}

impl<'s> Unifier<'_, 's> {
    fn facts(&self, node: usize) -> Option<&'s Facts> {
        let node = self.flow.nodes[node];
        let facts = &self.summaries[node.function()?].facts;
        let at = facts.binary_search_by_key(&node.of(0), |(node, _)| *node);
        at.ok().map(|at| &facts[at].1)
    }

    /// The element size the node's own accesses or recovered layout show.
    fn size_of(&self, node: usize) -> Option<u64> {
        match self.flow.seeds[node] {
            Some(seed) => seed.size,
            None => self.facts(node).and_then(|facts| facts.size),
        }
    }

    fn evidence(&mut self, node: usize, size: Option<u64>) -> &Evidence {
        if size.is_none() && self.flow.seeds[node].is_none() {
            let facts = self.facts(node);
            return facts.map_or(&Evidence::Nothing, |facts| &facts.anywhere);
        }
        let known = self.evidence[node].iter().position(|(of, _)| *of == size);
        let at = known.unwrap_or_else(|| {
            let found = self.evidence_anew(node, size);
            self.evidence[node].push((size, found));
            self.evidence[node].len() - 1
        });
        &self.evidence[node][at].1
    }

    fn evidence_anew(&self, node: usize, size: Option<u64>) -> Evidence {
        if let Some(seed) = self.flow.seeds[node] {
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

    /// `shown` with what `nodes` show, or None where their evidence conflicts.
    fn extended<'c>(&mut self, mut shown: Shown<'c>, nodes: &[usize]) -> Option<Shown<'c>> {
        let (size, pointer) = (shown.size, self.pointer);
        for &node in nodes {
            let seeded = self.flow.seeds[node].is_some();
            match self.evidence(node, size) {
                Evidence::Nothing => {}
                Evidence::Fixed => return None,
                Evidence::Layout { layout, accessed } => {
                    if !shown.layout.includes(layout, pointer) {
                        shown.layout = Cow::Owned(shown.layout.merged(layout, size, pointer)?);
                    }
                    shown.seeded |= seeded;
                    shown.accessed += usize::from(*accessed);
                }
            }
        }
        Some(shown)
    }

    fn start(&mut self, node: usize) {
        if !self.classes.started(node) {
            self.classes.of[node] = Some(Rc::new(self.alone(node)));
        }
    }

    /// The class of `node` by itself.
    fn alone(&mut self, node: usize) -> Class {
        let size = self.size_of(node);
        let shown = self.extended(Shown::nothing(size), &[node]);
        let agrees = shown.is_some();
        let shown = shown.unwrap_or_else(|| Shown::nothing(size));
        Class {
            nodes: vec![node],
            layout: shown.layout.into_owned(),
            size,
            seeded: shown.seeded,
            accessed: shown.accessed,
            agrees,
        }
    }

    /// Joins the classes of `a` and `b` when their evidence agrees. Where `a` is an
    /// argument for the parameter `b`, a parameter read only at offset 0 may take the
    /// first member of the structure the argument points at, rather than the structure.
    fn join(&mut self, a: usize, b: usize, argument: bool) -> bool {
        self.start(a);
        self.start(b);
        let (a, b) = (self.classes.find(a), self.classes.find(b));
        if a == b {
            return false;
        }
        let (Some(first), Some(second)) = (self.classes.of[a].take(), self.classes.of[b].take())
        else {
            return false;
        };
        let Some(shown) = self.merged(&first, &second, argument) else {
            self.classes.of[a] = Some(first);
            self.classes.of[b] = Some(second);
            return false;
        };
        let (size, seeded, accessed) = (shown.size, shown.seeded, shown.accessed);
        let layout = match shown.layout {
            Cow::Owned(layout) => Some(layout),
            Cow::Borrowed(_) => None,
        };
        let mut first = Rc::unwrap_or_clone(first);
        first.layout = layout.unwrap_or(first.layout);
        first.nodes.extend(&second.nodes);
        let (keep, gone) = (a.min(b), a.max(b));
        self.classes.root[gone] = keep;
        self.classes.of[keep] = Some(Rc::new(Class {
            size,
            seeded,
            accessed,
            agrees: true,
            ..first
        }));
        true
    }

    /// What the nodes of `first` and `second` show together, or None where their evidence
    /// conflicts.
    fn merged<'c>(
        &mut self,
        first: &'c Class,
        second: &Class,
        argument: bool,
    ) -> Option<Shown<'c>> {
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
        let shown = if first.size == size {
            first.agrees.then_some(Shown {
                size,
                layout: Cow::Borrowed(&first.layout),
                seeded: first.seeded,
                accessed: first.accessed,
            })
        } else {
            self.extended(Shown::nothing(size), &first.nodes)
        };
        self.extended(shown?, &second.nodes)
    }

    /// Whether a node of `class` shows anything of what it points at.
    fn evidenced(&mut self, class: &Class) -> bool {
        class
            .nodes
            .iter()
            .any(|node| !matches!(self.evidence(*node, class.size), Evidence::Nothing))
    }

    /// The class `node` had in `state`, a copy of the classes.
    fn class_in<'c>(&mut self, state: &'c Classes, node: usize) -> Cow<'c, Class> {
        match &state.of[state.root(node)] {
            Some(class) => Cow::Borrowed(class),
            None => Cow::Owned(self.alone(node)),
        }
    }
}

/// Unifies the nodes along the edges, in order, wherever the evidence of both sides
/// agrees, and then the fields of each class reached through several of its pointers.
fn unify(flow: &Flow<'_>, summaries: &[&Summary]) -> Vec<Class> {
    let count = flow.nodes.len();
    let mut unifier = Unifier {
        pointer: summaries.first().map_or(8, |summary| summary.pointer),
        flow,
        summaries,
        evidence: vec![Vec::new(); count],
        classes: Classes {
            root: (0..count).collect(),
            of: vec![None; count],
        },
    };
    for node in (0..count).filter(|node| flow.seeds[*node].is_some()) {
        unifier.start(node);
    }
    for (a, b) in &flow.edges {
        unifier.join(*a, *b, false);
    }
    // A parameter or result that the callers' types meet at, where they conflict among
    // themselves while the callee's own code shows nothing they conflict with, is
    // generic, as an allocator's result is: it takes none of them.
    let within = unifier.classes.clone();
    let mut generic = vec![false; count];
    loop {
        let mut found = Vec::new();
        for &(a, b, argument) in flow.calls.iter().filter(|(_, b, _)| !generic[*b]) {
            let joined = unifier.join(a, b, argument);
            if joined || unifier.classes.find(a) == unifier.classes.find(b) {
                continue;
            }
            let (caller, callee) = (unifier.class_in(&within, a), unifier.class_in(&within, b));
            if !unifier.evidenced(&callee) || unifier.merged(&caller, &callee, argument).is_some() {
                found.push(b);
            }
        }
        if found.is_empty() {
            break;
        }
        for node in found {
            generic[node] = true;
        }
        unifier.classes.clone_from(&within);
    }
    loop {
        // The same field of one structure holds the same pointers.
        let mut fields: BTreeMap<(usize, u64), Vec<usize>> = BTreeMap::new();
        for node in 0..count {
            let (base, offset) = match flow.nodes[node] {
                Node::Field(i, register, offset) => (Node::Register(i, register), offset),
                Node::SlotField(i, slot, offset) => (Node::Slot(i, slot), offset),
                _ => continue,
            };
            if unifier.classes.started(node)
                && let Ok(base) = flow.nodes.binary_search(&base)
                && unifier.classes.started(base)
            {
                let class = unifier.classes.find(base);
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
    drop(within);
    let classes = unifier.classes.of.into_iter().flatten();
    classes.map(Rc::unwrap_or_clone).collect()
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
    /// What the functions name, by address: with how many bytes there and by which of them.
    named: Vec<(u64, u8, u32)>,
}

/// The most bytes read or written at once.
const WIDEST: u64 = 64;

/// The first of `ranges`, which are in order, that begins after `address`, where that is
/// less than a page away.
pub fn data_after(ranges: &[(u64, u64)], address: u64) -> Option<u64> {
    let next = ranges.partition_point(|(start, _)| *start <= address);
    let (start, _) = ranges.get(next)?;
    (start - address < 0x1000).then_some(*start)
}

fn named(
    ir: &FunctionIr,
    data_ranges: &[(u64, u64)],
    is_data: &impl Fn(u64) -> bool,
) -> Box<[(u64, u8)]> {
    fn visit(expr: &Expr, name: &mut impl FnMut(u64, u8)) {
        if let Expr::Load { addr, width, .. } = expr
            && let Some(address) = addr.place()
        {
            name(address, *width);
        }
        if let Some(address) = expr.place() {
            name(address, 1);
        }
        for child in vlk_ir::ir::visit::children(expr) {
            visit(child, name);
        }
    }
    let mut named: BTreeMap<u64, u8> = BTreeMap::new();
    let mut add = |address: u64, bytes: u8| {
        let most = named.entry(address).or_default();
        *most = bytes.max(*most);
    };
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let Some(target) = stmt.call().and_then(|call| call.target) {
            add(target, 1);
        }
        let mut data = |address, bytes| {
            if is_data(address) {
                add(address, bytes);
            }
            // Written as the distance from there.
            if let Some(start) = data_after(data_ranges, address) {
                add(start, 1);
            }
        };
        if let StmtKind::Store { addr, width, .. } = &stmt.kind
            && let Some(address) = addr.place()
        {
            data(address, *width);
        }
        for operand in stmt.operands() {
            visit(operand, &mut data);
        }
    }
    named.into_iter().collect()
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
                    .filter(|node| {
                        matches!(flow.nodes[**node], Node::Register(..) | Node::Slot(..))
                    })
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
                .filter_map(|node| flow.nodes[*node].function())
                .collect();
            for i in functions {
                by_function.entry(i).or_default().push(at);
            }
            let nodes = (class.nodes.into_iter())
                .map(|node| {
                    let seed = flow.seeds[node].map(|seed| seed.name.clone());
                    (flow.nodes[node], seed)
                })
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
        let mut named: Vec<(u64, u8, u32)> = (summaries.iter().zip(0..))
            .flat_map(|(summary, function)| {
                let own = summary.named.iter();
                own.map(move |(address, bytes)| (*address, *bytes, function))
            })
            .collect();
        named.sort_unstable();
        Sharing {
            addresses: summaries.iter().map(|summary| summary.addr).collect(),
            shared,
            by_function,
            named,
        }
    }

    /// The functions that call what is in `range`, or name data there.
    pub fn naming(&self, range: std::ops::Range<u64>) -> impl Iterator<Item = u64> {
        let first = range.start.saturating_sub(WIDEST);
        let first = self.named.partition_point(|(address, ..)| *address < first);
        self.named[first..]
            .iter()
            .take_while(move |(address, ..)| *address < range.end)
            .filter(move |(address, bytes, _)| address + u64::from(*bytes) > range.start)
            .map(|(.., function)| self.addresses[*function as usize])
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
fn field_pointers(ir: &FunctionIr) -> crate::types::variables::FieldPointers {
    let mut folded = ir.clone();
    crate::passes::dce::drop_self_copies(&mut folded);
    crate::passes::parameters::fold_saved_parameters(&mut folded);
    let types = crate::types::variables::variable_types(
        &folded,
        &crate::types::widths::registers_read_narrow(&folded),
        folded.held_result(),
        crate::types::variables::MixedAccess::Untyped,
    );
    crate::types::variables::field_pointers(&folded, &types)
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
        crate::types::variables::settle_pointer_fields(&mut one.declared, pointer, |offset| {
            seen(&name, offset)
        });
        for element in &mut one.inner {
            let tag = element.name.clone();
            crate::types::variables::settle_pointer_fields(element, pointer, |offset| {
                seen(&tag, offset)
            });
        }
    }
}

/// Gives everything in `ir` typed as a pointer to a structure `of` accepts the type `ty`.
pub(super) fn point_to(ir: &mut FunctionIr, of: impl Fn(&str) -> bool, ty: &CType) {
    for current in ir
        .declaration
        .params
        .iter_mut()
        .map(|param| &mut param.ty)
        .chain(
            ir.declaration
                .stack_params
                .iter_mut()
                .map(|param| &mut param.ty),
        )
        .chain(ir.types.value_types.values_mut())
        .chain(ir.types.slot_types.values_mut())
        .chain(std::iter::once(&mut ir.declaration.ret_type))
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
                if let Some(param) = ir
                    .declaration
                    .params
                    .iter_mut()
                    .find(|param| param.index == register)
                {
                    if param.ty.is_pointer() {
                        param.ty = ty.clone();
                    }
                } else if ir
                    .types
                    .value_types
                    .get(&register)
                    .is_some_and(CType::is_pointer)
                    || ir.types.pointer_values.contains(&register)
                {
                    ir.types.value_types.insert(register, ty.clone());
                }
            }
            Node::Return(_) if ir.declaration.ret_type.is_pointer() => {
                ir.declaration.ret_type = ty.clone()
            }
            Node::Slot(_, slot) => {
                old.extend(seed.clone());
                ir.types.slot_types.insert(slot, ty.clone());
            }
            _ => {}
        }
    }
    ir.types.shared_structures.insert(name.clone());
    ir.types
        .shared_structures
        .extend(inner.iter().map(|element| element.name.clone()));
    let declare = |ir: &mut FunctionIr, elements: Vec<RegisterIndex>| {
        ir.types.structures.extend(inner.iter().cloned());
        ir.types.structures.push(Structure {
            elements,
            ..declared.clone()
        });
    };
    if !old.is_empty() {
        let mut elements = Vec::new();
        // The elements of the arrays of a replaced layout go with it.
        let inner_old: BTreeSet<String> = ir
            .types.structures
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
        ir.types.structures.retain(|layout| {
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
        if let Some(known) = ir
            .types
            .structures
            .iter_mut()
            .find(|layout| layout.name == *name)
        {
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
        && (ir.declaration.params.iter().any(|param| param.ty == *ty)
            || ir
                .declaration
                .stack_params
                .iter()
                .any(|param| param.ty == *ty)
            || ir.declaration.ret_type == *ty
            || ir.types.value_types.values().any(|current| current == ty)
            || ir.types.slot_types.values().any(|current| current == ty))
        && !ir
            .types
            .structures
            .iter()
            .any(|layout| layout.name == *name)
    {
        declare(ir, Vec::new());
    }
}
