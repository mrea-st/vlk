use rustc_hash::FxHashMap;
use std::collections::{BTreeMap, BTreeSet};

use vlk_ir::ir::{Expr, FunctionIr, Stmt};
use vlk_types::types::{CType, CallKind, Structure};

use super::structures::{FrameSlots, Layout, element_name};

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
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

fn field_address(value: &Expr) -> Option<(u16, u64)> {
    match value {
        Expr::Reg { index, width: 64 } => Some((*index, 0)),
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Add,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, width: 64 }, Expr::Const(offset))
            | (Expr::Const(offset), Expr::Reg { index, width: 64 })
                if *offset < 1 << 31 =>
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
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (pointer, Expr::Const(offset)) | (Expr::Const(offset), pointer)
                if *offset < 1 << 31 =>
            {
                frame.loaded(pointer).map(|slot| (slot, *offset))
            }
            _ => None,
        },
        pointer => frame.loaded(pointer).map(|slot| (slot, 0)),
    }
}

fn structure_name(ty: &CType) -> Option<&str> {
    match ty {
        CType::Pointer(target) => match target.as_ref() {
            CType::Named(name) => name.strip_prefix("struct "),
            _ => None,
        },
        _ => None,
    }
}

fn immutable(value: &Expr, stable: &dyn Fn(u16) -> bool) -> bool {
    match value {
        Expr::Reg { index, width: 64 } => stable(*index),
        Expr::Const(_) => true,
        Expr::Bin { lhs, rhs, .. } => immutable(lhs, stable) && immutable(rhs, stable),
        _ => false,
    }
}

struct Components {
    nodes: BTreeMap<Node, Vec<Node>>,
}

/// The pointer flow of a set of functions: which nodes hold the same pointers, and
/// the layouts the functions already recovered for some of them.
struct Flow {
    edges: Vec<(Node, Node)>,
    /// The edges from an argument to the callee's parameter.
    arguments: BTreeSet<(Node, Node)>,
    seeds: BTreeMap<Node, Structure>,
}

/// The facts of each function a layout is asked of, gathered once, from the frame slots
/// already found.
struct FactsCache {
    frames: Vec<Option<FrameSlots>>,
    facts: FxHashMap<usize, super::structures::Facts>,
}

impl FactsCache {
    fn get(&mut self, i: usize, ir: &FunctionIr) -> &super::structures::Facts {
        let frames = &mut self.frames;
        self.facts.entry(i).or_insert_with(|| {
            let frame = frames[i].take().unwrap_or_else(|| FrameSlots::of(ir));
            super::structures::Facts::of(ir, frame)
        })
    }
}

fn components(
    functions: &[&mut FunctionIr],
    data_ranges: &[(u64, u64)],
) -> (Flow, Vec<FrameSlots>) {
    let addresses: FxHashMap<_, _> = functions
        .iter()
        .enumerate()
        .map(|(i, ir)| (ir.addr, i))
        .collect();
    let writes: Vec<FxHashMap<u16, usize>> = functions
        .iter()
        .map(|ir| {
            let mut writes = FxHashMap::default();
            for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
                // Call clobbers describe machine registers, while the IR's
                // live results have explicit destinations of their own.
                let defined = match stmt {
                    Stmt::Call { outputs, .. } => {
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
            writes
        })
        .collect();
    let stable = |i: usize, register: u16| {
        let count = writes[i].get(&register).copied().unwrap_or(0);
        if functions[i]
            .params
            .iter()
            .any(|param| param.index == register)
        {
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
    for (i, ir) in functions.iter().enumerate() {
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            if let Stmt::Assign {
                dest,
                value: Expr::Reg { index, width: 64 },
                ..
            } = stmt
                && dest.width == 64
                && stable(i, dest.index)
                && stable(i, *index)
            {
                copies.push((Node::Register(i, dest.index), Node::Register(i, *index)));
            }
        }
    }
    let mut bases = BTreeMap::new();
    for (root, aliases) in group_nodes(&copies).nodes {
        for alias in aliases {
            bases.insert(alias, root);
        }
    }
    // At -O0 a pointer passes through the frame slot holding it.
    let frames: Vec<FrameSlots> = functions.iter().map(|ir| FrameSlots::of(ir)).collect();
    let slot_node = |i: usize, slot: i64| match frames[i].held.get(&slot) {
        Some(register) => stable(i, *register).then_some(Node::Register(i, *register)),
        None => Some(Node::Slot(i, slot)),
    };
    let field = |i: usize, address: &Expr| {
        let (register, offset) = match field_address(address) {
            Some(found) => found,
            None => {
                let Some((slot, offset)) = slot_field(&frames[i], address) else {
                    return None;
                };
                match slot_node(i, slot) {
                    Some(Node::Register(_, register)) => (register, offset),
                    Some(_) => return Some(Node::SlotField(i, slot, offset)),
                    None => return None,
                }
            }
        };
        if !stable(i, register) {
            return None;
        }
        let base = Node::Register(i, register);
        let Node::Register(_, register) = bases.get(&base).copied().unwrap_or(base) else {
            return None;
        };
        Some(Node::Field(i, register, offset))
    };
    let computed: Vec<FxHashMap<&Expr, usize>> = functions
        .iter()
        .enumerate()
        .map(|(i, ir)| {
            let mut values = FxHashMap::default();
            for value in ir
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .flat_map(Stmt::operands)
            {
                if matches!(value, Expr::Bin { .. })
                    && immutable(value, &|register| stable(i, register))
                {
                    let next = values.len();
                    values.entry(value).or_insert(next);
                }
            }
            values
        })
        .collect();
    let node = |i: usize, value: &Expr| match value {
        Expr::Reg { index, width: 64 } if stable(i, *index) => Some(Node::Register(i, *index)),
        Expr::Load { .. } if frames[i].loaded(value).is_some() => {
            frames[i].loaded(value).and_then(|slot| slot_node(i, slot))
        }
        Expr::Load { addr, width: 8, .. } => match addr.as_ref() {
            Expr::Const(address) if data_address(*address) => Some(Node::Global(*address)),
            other => field(i, other),
        },
        Expr::Const(address) if data_address(*address) => Some(Node::Address(*address)),
        Expr::Bin { .. } => computed[i]
            .get(value)
            .map(|index| Node::Computed(i, *index)),
        _ => None,
    };
    let mut edges = Vec::new();
    let mut arguments = BTreeSet::new();
    let mut seeds = BTreeMap::new();
    for (i, ir) in functions.iter().enumerate() {
        let mut named = FxHashMap::default();
        for (register, ty) in ir
            .params
            .iter()
            .map(|param| (param.index, &param.ty))
            .chain(ir.value_types.iter().map(|(register, ty)| (*register, ty)))
        {
            if stable(i, register)
                && let Some(name) = structure_name(ty)
                && let Some(layout) = ir.structures.iter().find(|layout| layout.name == name)
            {
                let own = Node::Register(i, register);
                if let Some(previous) = named.insert(name, own) {
                    edges.push((previous, own));
                }
                seeds.insert(own, layout.clone());
            }
        }
        for (slot, ty) in &ir.slot_types {
            if frames[i].stored.contains_key(slot)
                && !frames[i].held.contains_key(slot)
                && let Some(name) = structure_name(ty)
                && let Some(layout) = ir.structures.iter().find(|layout| layout.name == name)
            {
                let own = Node::Slot(i, *slot);
                if let Some(previous) = named.insert(name, own) {
                    edges.push((previous, own));
                }
                seeds.insert(own, layout.clone());
            }
        }
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            match stmt {
                Stmt::Store { addr, value, .. }
                    if frames[i]
                        .places
                        .get(addr)
                        .is_some_and(|slot| !frames[i].held.contains_key(slot)) =>
                {
                    if let Some(from) = node(i, value) {
                        edges.push((Node::Slot(i, frames[i].places[addr]), from));
                    }
                }
                Stmt::Assign { dest, value, .. } if dest.width == 64 && stable(i, dest.index) => {
                    if let Some(from) = node(i, value) {
                        edges.push((Node::Register(i, dest.index), from));
                    }
                }
                Stmt::Ret { value, .. }
                    if ir.ret_type.is_pointer()
                        && ir.blocks.iter().flat_map(|block| &block.stmts).all(
                            |stmt| match stmt {
                                Stmt::Ret { value, .. } => node(i, value).is_some(),
                                _ => true,
                            },
                        ) =>
                {
                    if let Some(from) = node(i, value) {
                        edges.push((Node::Return(i), from));
                    }
                }
                Stmt::Store {
                    addr: Expr::Const(address),
                    value,
                    width: 8,
                    ..
                } if data_address(*address) => {
                    if let Some(from) = node(i, value) {
                        edges.push((Node::Global(*address), from));
                    }
                }
                Stmt::Store {
                    addr,
                    value,
                    width: 8,
                    ..
                } => {
                    if let Some(field) = field(i, addr)
                        && let Some(from) = node(i, value)
                    {
                        edges.push((field, from));
                    }
                }
                Stmt::Call {
                    kind: CallKind::Invoke | CallKind::Tail,
                    target: Some(target),
                    through: None,
                    args: Some(args),
                    outputs,
                    convention,
                    ..
                } => {
                    let Some(&callee) = addresses.get(target) else {
                        continue;
                    };
                    for (arg, register) in args.iter().zip(convention.arguments()) {
                        let Some(param) = functions[callee]
                            .params
                            .iter()
                            .find(|param| param.index == *register)
                        else {
                            continue;
                        };
                        if stable(callee, param.index)
                            && param.ty.is_pointer()
                            && let Some(from) = node(i, arg)
                        {
                            let to = Node::Register(callee, param.index);
                            edges.push((from, to));
                            arguments.insert((from, to));
                        }
                    }
                    for output in outputs {
                        if functions[callee].ret_type.is_pointer()
                            && Some(&output.register) == convention.results().first()
                            && output.dest.width == 64
                            && stable(i, output.dest.index)
                        {
                            edges
                                .push((Node::Register(i, output.dest.index), Node::Return(callee)));
                        }
                    }
                    if matches!(
                        stmt,
                        Stmt::Call {
                            kind: CallKind::Tail,
                            ..
                        }
                    ) && ir.ret_type.is_pointer()
                        && functions[callee].ret_type.is_pointer()
                    {
                        edges.push((Node::Return(i), Node::Return(callee)));
                    }
                }
                _ => {}
            }
        }
    }
    (
        Flow {
            edges,
            arguments,
            seeds,
        },
        frames,
    )
}

fn group_nodes(edges: &[(Node, Node)]) -> Components {
    let mut groups: BTreeMap<Node, Node> = edges
        .iter()
        .flat_map(|(a, b)| [(*a, *a), (*b, *b)])
        .collect();
    // Propagate the lowest node to a fixed point, including recursive calls.
    loop {
        let mut changed = false;
        for (a, b) in edges {
            let root = groups[a].min(groups[b]);
            for node in [a, b] {
                if groups[node] != root {
                    groups.insert(*node, root);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    let mut components: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
    for (node, root) in groups {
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
struct Class {
    nodes: Vec<Node>,
    layout: Layout,
    size: Option<u64>,
    seeded: bool,
    accessed: usize,
}

struct Unifier<'a, 'f> {
    pointer: u8,
    seeds: &'a BTreeMap<Node, Structure>,
    functions: &'a [&'f mut FunctionIr],
    facts: FactsCache,
    /// The evidence of each node for an array element size.
    evidence: BTreeMap<(Node, Option<u64>), Evidence>,
    sizes: BTreeMap<Node, Option<u64>>,
    root: BTreeMap<Node, Node>,
    classes: BTreeMap<Node, Class>,
}

impl Unifier<'_, '_> {
    fn find(&self, node: Node) -> Node {
        let mut node = node;
        while let Some(parent) = self.root.get(&node).filter(|parent| **parent != node) {
            node = *parent;
        }
        node
    }

    /// The element size the node's own accesses or recovered layout show.
    fn size_of(&mut self, node: Node) -> Option<u64> {
        if let Some(size) = self.sizes.get(&node) {
            return *size;
        }
        let size = match (self.seeds.get(&node), node) {
            (Some(seed), _) => seed.size,
            (None, Node::Register(i, register)) => {
                let facts = self.facts.get(i, self.functions[i]);
                super::structures::array_size(self.functions[i], register, &facts.touches)
            }
            _ => None,
        };
        self.sizes.insert(node, size);
        size
    }

    fn evidence(&mut self, node: Node, size: Option<u64>) -> Evidence {
        if let Some(known) = self.evidence.get(&(node, size)) {
            return known.clone();
        }
        let found = self.evidence_anew(node, size);
        self.evidence.insert((node, size), found.clone());
        found
    }

    fn evidence_anew(&mut self, node: Node, size: Option<u64>) -> Evidence {
        if let Some(seed) = self.seeds.get(&node) {
            let (Node::Register(i, _) | Node::Slot(i, _)) = node else {
                return Evidence::Fixed;
            };
            return match Layout::of(seed, &self.functions[i].structures) {
                Some(layout) if seed.size == size => Evidence::Layout {
                    layout,
                    accessed: true,
                },
                _ => Evidence::Fixed,
            };
        }
        let local = match node {
            Node::Register(i, register) => {
                let ir = &*self.functions[i];
                let given = ir
                    .params
                    .iter()
                    .find(|param| param.index == register)
                    .map(|param| &param.ty)
                    .or_else(|| ir.value_types.get(&register));
                if given.is_some_and(|ty| matches!(ty, CType::Pointer(target) if matches!(target.as_ref(), CType::Named(_))))
                {
                    return Evidence::Fixed;
                }
                let facts = self.facts.get(i, ir);
                match size {
                    Some(size) => {
                        super::structures::layout_with_size(ir, register, &facts.touches, size)
                            .map(Layout::scalars)
                    }
                    None => facts.layout_at_least(register, 0),
                }
            }
            Node::Slot(i, slot) => {
                if self.functions[i].slot_types.contains_key(&slot) {
                    return Evidence::Fixed;
                }
                let facts = self.facts.get(i, self.functions[i]);
                match size {
                    Some(_) => None,
                    None => facts.slot_layout(slot),
                }
            }
            _ => return Evidence::Nothing,
        };
        match local {
            Some(layout) => Evidence::Layout {
                accessed: !layout.is_empty(),
                layout,
            },
            None => Evidence::Fixed,
        }
    }

    /// The class of `nodes` with an element size, or None where their evidence conflicts.
    fn class(&mut self, nodes: Vec<Node>, size: Option<u64>) -> Option<Class> {
        let mut class = Class {
            nodes,
            layout: Layout::default(),
            size,
            seeded: false,
            accessed: 0,
        };
        for node in class.nodes.clone() {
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
        Some(class)
    }

    fn start(&mut self, node: Node) {
        if self.root.contains_key(&node) {
            return;
        }
        self.root.insert(node, node);
        let size = self.size_of(node);
        let class = self.class(vec![node], size).unwrap_or(Class {
            nodes: vec![node],
            layout: Layout::default(),
            size,
            seeded: false,
            accessed: 0,
        });
        self.classes.insert(node, class);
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
        let (first, second) = (&self.classes[&a], &self.classes[&b]);
        if argument
            && second.layout.first_member_only()
            && (first.layout.fields.iter().any(|(offset, _)| *offset != 0)
                || !first.layout.arrays.is_empty())
        {
            return false;
        }
        // A recovered layout's element size is its own; a stride shows only a
        // multiple of the size.
        let size = match (first.seeded, second.seeded) {
            (true, true) if first.size != second.size => return false,
            (true, _) => first.size,
            (false, true) => second.size,
            (false, false) => match (first.size, second.size) {
                (Some(one), Some(other)) if one != other => return false,
                (one, other) => one.or(other),
            },
        };
        let nodes: Vec<Node> = first.nodes.iter().chain(&second.nodes).copied().collect();
        let Some(class) = self.class(nodes, size) else {
            return false;
        };
        let (keep, gone) = (a.min(b), a.max(b));
        self.root.insert(gone, keep);
        self.classes.remove(&gone);
        self.classes.insert(keep, class);
        true
    }
}

/// Unifies the nodes along the edges, in order, wherever the evidence of both sides
/// agrees, and then the fields of each class reached through several of its pointers.
fn unify(flow: &Flow, functions: &[&mut FunctionIr], facts: FactsCache) -> Vec<Class> {
    let mut unifier = Unifier {
        pointer: functions
            .first()
            .map_or(8, |ir| vlk_arch::arch::pointer_bytes(ir.isa)),
        seeds: &flow.seeds,
        functions,
        facts,
        evidence: BTreeMap::new(),
        sizes: BTreeMap::new(),
        root: BTreeMap::new(),
        classes: BTreeMap::new(),
    };
    for node in flow.seeds.keys() {
        unifier.start(*node);
    }
    for (a, b) in &flow.edges {
        unifier.join(*a, *b, flow.arguments.contains(&(*a, *b)));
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

/// Shares the layouts of whole pointer values whose register has a single definition
/// along the pointer flow between the functions. Nodes whose evidence conflicts stay
/// apart, each keeping its own layout.
pub fn share(functions: &mut [&mut FunctionIr], data_ranges: &[(u64, u64)]) {
    functions.sort_by_key(|ir| ir.addr);
    let (flow, frames) = components(functions, data_ranges);
    let facts = FactsCache {
        frames: frames.into_iter().map(Some).collect(),
        facts: FxHashMap::default(),
    };
    let classes = unify(&flow, functions, facts);
    let pointer = functions
        .first()
        .map_or(8, |ir| vlk_arch::arch::pointer_bytes(ir.isa));
    let seeds = flow.seeds;
    let mut names: Vec<(String, Layout, Option<u64>)> = Vec::new();
    let mut serial = 1;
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
        let (layout, size, nodes) = (class.layout, class.size, class.nodes);
        let name = if let Some((known, _, _)) = names
            .iter()
            .find(|(_, known, known_size)| known.declares_as(&layout) && *known_size == size)
        {
            known.clone()
        } else {
            let name = loop {
                let name = format!("S{serial}");
                serial += 1;
                let conflicts = functions.iter().any(|ir| {
                    ir.definitions.iter().any(|definition| {
                        definition.name.split_whitespace().next_back() == Some(name.as_str())
                    }) || ir.structures.iter().any(|known| {
                        (known.name == name
                            && (known.size != size
                                || !Layout::of(known, &ir.structures)
                                    .is_some_and(|known| known.declares_as(&layout))))
                            || layout
                                .arrays
                                .iter()
                                .any(|array| known.name == element_name(&name, array.offset))
                    })
                });
                if !conflicts {
                    break name;
                }
            };
            names.push((name.clone(), layout.clone(), size));
            name
        };
        let (declared, inner) = layout.declare(&name, size, Vec::new());
        let ty = CType::pointer_to(CType::Named(format!("struct {name}")));
        let mut replacements: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
        for node in &nodes {
            match *node {
                Node::Register(i, register) => {
                    if let Some(layout) = seeds.get(node) {
                        replacements
                            .entry(i)
                            .or_default()
                            .insert(layout.name.clone());
                    }
                    let ir = &mut functions[i];
                    if let Some(param) = ir.params.iter_mut().find(|param| param.index == register)
                    {
                        if param.ty.is_pointer() {
                            param.ty = ty.clone();
                        }
                    } else if ir.value_types.get(&register).is_some_and(CType::is_pointer)
                        || ir.pointer_values.contains(&register)
                    {
                        ir.value_types.insert(register, ty.clone());
                    }
                }
                Node::Return(i) if functions[i].ret_type.is_pointer() => {
                    functions[i].ret_type = ty.clone()
                }
                Node::Slot(i, slot) => {
                    if let Some(layout) = seeds.get(node) {
                        replacements
                            .entry(i)
                            .or_default()
                            .insert(layout.name.clone());
                    }
                    functions[i].slot_types.insert(slot, ty.clone());
                }
                _ => {}
            }
        }
        let declare = |ir: &mut FunctionIr, elements: Vec<u16>| {
            ir.structures.extend(inner.iter().cloned());
            ir.structures.push(Structure {
                elements,
                ..declared.clone()
            });
        };
        for (i, old) in replacements {
            let ir = &mut functions[i];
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
            for current in ir
                .params
                .iter_mut()
                .map(|param| &mut param.ty)
                .chain(ir.value_types.values_mut())
                .chain(ir.slot_types.values_mut())
                .chain(std::iter::once(&mut ir.ret_type))
            {
                if structure_name(current).is_some_and(|name| old.contains(name)) {
                    *current = ty.clone();
                }
            }
            elements.sort_unstable();
            elements.dedup();
            if let Some(known) = ir.structures.iter_mut().find(|layout| layout.name == name) {
                known.elements.extend(elements);
                known.elements.sort_unstable();
                known.elements.dedup();
            } else {
                declare(ir, elements);
            }
        }
        // Functions with only a partial access still need the shared declaration.
        for node in &nodes {
            let (Node::Register(i, _) | Node::Return(i) | Node::Slot(i, _)) = *node else {
                continue;
            };
            let ir = &mut functions[i];
            if (ir.params.iter().any(|param| param.ty == ty)
                || ir.ret_type == ty
                || ir.value_types.values().any(|current| *current == ty)
                || ir.slot_types.values().any(|current| *current == ty))
                && !ir.structures.iter().any(|layout| layout.name == name)
            {
                declare(ir, Vec::new());
            }
        }
    }
}
