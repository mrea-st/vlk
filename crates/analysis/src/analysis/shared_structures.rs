use rustc_hash::{FxHashMap, FxHashSet};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::Arc;
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::cfg::Cfg;
use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::{
    CType, CallKind, Origin, Structure, is_recovered_tag, split_element, vacant,
};

use super::data_accesses::{DataAccesses, Own, accessed};
use super::refs::Reference;
use super::structures::{
    Accesses, Copies, Layout, Settings, Strides, constant_of, element_name, positions,
};
use crate::types::declared_pointers::{FrameSlots, holds_pointer};
use crate::types::variables::{Held, held};

mod data;
#[cfg(test)]
mod tests;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
enum Node {
    Register(u32, RegisterIndex),
    Return(u32),
    Global(u64),
    Address(u64),
    Computed(u32, u32),
    Field(u32, RegisterIndex, u64),
    /// A frame slot that holds pointers other than one register's value.
    Slot(u32, i64),
    SlotField(u32, i64, u64),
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
        let i = i as u32;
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

    /// Whether it is what memory at an offset from a pointer holds.
    fn is_field(self) -> bool {
        matches!(self, Node::Field(..) | Node::SlotField(..))
    }

    fn function(self) -> Option<usize> {
        match self {
            Node::Register(i, _)
            | Node::Return(i)
            | Node::Computed(i, _)
            | Node::Field(i, _, _)
            | Node::Slot(i, _)
            | Node::SlotField(i, _, _) => Some(i as usize),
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

impl Seed {
    /// Whether the code may only test bits of one of its fields.
    fn may_be_tested(&self) -> bool {
        self.size.is_none()
            && (self.layout.iter().flat_map(|layout| &layout.fields))
                .any(|(_, ty)| matches!(ty, CType::Int { bytes: 1, .. }))
    }
}

/// Notes in the layouts of `seeds` the bytes of which the code only tests bits, through
/// whatever holds a pointer to the structure.
fn note_tested(ir: &FunctionIr, accesses: &Accesses, seeds: &mut BTreeMap<Node, Seed>) {
    let mut found: FxHashMap<String, Vec<u64>> = FxHashMap::default();
    for seed in seeds.values_mut().filter(|seed| seed.may_be_tested()) {
        let tested = found.entry(seed.name.clone()).or_insert_with(|| {
            let points = |ty: &CType| ty.pointee_struct() == Some(seed.name.as_str());
            let params = ir.declaration.params.iter();
            let registers = params
                .map(|param| (param.index, &param.ty))
                .chain(ir.types.value_types.iter().map(|(index, ty)| (*index, ty)))
                .filter_map(|(index, ty)| points(ty).then_some(index))
                .collect();
            let slots: Vec<i64> = (ir.types.slot_types.iter())
                .filter_map(|(slot, ty)| points(ty).then_some(*slot))
                .collect();
            accesses.tested_through(registers, &slots)
        });
        seed.layout = seed
            .layout
            .take()
            .map(|layout| layout.with_tested(tested.clone()));
    }
}

/// What a node's own accesses show: its element size, its evidence for no element
/// size, and what gives its evidence for any element size.
#[derive(serde::Serialize, serde::Deserialize)]
struct Facts {
    size: Option<u64>,
    anywhere: Evidence,
    strides: Option<Box<Strides>>,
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
    /// The parameters a call's pointer arguments can reach, each with its position.
    pointer_params: Box<[(RegisterIndex, usize)]>,
    returns_pointer: bool,
    /// The tags its definitions name that a recovered structure may have.
    definitions: Vec<String>,
    /// Whether the debug information defines types for it.
    is_declared: bool,
    /// Those of the structures it recovers, without those of the elements of their arrays.
    structures: Vec<String>,
    /// What it shows of the fields of its structures that may hold pointers, by the
    /// tags it gave them.
    fields: crate::types::variables::FieldPointers,
    /// The data it names and the functions it calls, each with the most bytes it reads or
    /// writes there at once.
    named: Box<[(u64, u8)]>,
    /// Where it reads data as text.
    texts: Box<[u64]>,
    data: Own,
}

impl Summary {
    /// The position of its parameter in `register` that a pointer argument can reach.
    fn parameter(&self, register: RegisterIndex) -> Option<usize> {
        let mut params = self.pointer_params.iter();
        Some(params.find(|(held, _)| *held == register)?.1)
    }

    /// The summary of `ir`, whose nodes name it as function 0. What it returns has a type of
    /// its own at each call where it `returns_any` pointer. The text it reads is in its
    /// `references`.
    pub fn of(
        ir: &FunctionIr,
        data_ranges: &[(u64, u64)],
        references: &[Reference],
        returns_any: bool,
        given: &dyn Fn(&Stmt) -> Vec<(usize, u64)>,
    ) -> Self {
        let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
        let bits = pointer * 8;
        let settings = Settings::of(ir);
        let data_address = |address: u64| {
            data_ranges
                .iter()
                .any(|(start, size)| address >= *start && address - start < *size)
        };
        // At -O0 a pointer passes through the frame slot holding it.
        let frame = FrameSlots::of(ir);
        let copies = Copies::of(ir, &frame);
        let chosen = chosen(ir, &settings, &frame, &data_address);
        let stable = |register| settings.single(register) || chosen.registers.contains(&register);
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
        // An element of data is one wherever its index comes from.
        let in_data = |value: &Expr| {
            let mut terms = Vec::new();
            vlk_ir::ir::visit::address_terms(value, false, pointer, &mut terms);
            let mut terms = terms.into_iter();
            terms.any(|(term, _)| matches!(term, Expr::Const(at, _) if data_address(*at)))
        };
        let mut computed: FxHashMap<&Expr, u32> = FxHashMap::default();
        for value in ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .flat_map(Stmt::operands)
        {
            if matches!(value, Expr::Bin { .. })
                && (immutable(value, bits, &|register| settings.single(register)) || in_data(value))
            {
                let next = computed.len() as u32;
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
        let data = if named.iter().any(|(address, _)| data_address(*address)) {
            Own::of(ir, data_ranges, &data_address, &computed, given)
        } else {
            Own::default()
        };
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
        let stmts = (ir.code.blocks.iter().enumerate())
            .flat_map(|(block, code)| code.stmts.iter().enumerate().map(move |at| (block, at)));
        for (block, (position, stmt)) in stmts {
            let read = |register| !chosen.unread.contains(&(register, block, position));
            // Null is a pointer to nothing: where it goes tells no type.
            let null = |value: &Expr| matches!(value, Expr::Reg { index, .. } if chosen.is_null(*index, block, position));
            let node = |value: &Expr| node(value).filter(|_| !null(value));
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
                    if holds_pointer(dest.width, bits)
                        && stable(dest.index)
                        && read(dest.index) =>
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
                            && read(output.dest.index)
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
        let params = ir.declaration.params.iter().zip(positions(ir));
        let pointer_params: Box<[(RegisterIndex, usize)]> = params
            .filter(|(param, _)| stable(param.index) && param.ty.is_pointer())
            .map(|(param, position)| (param.index, position))
            .collect();
        let mut asked: BTreeSet<Node> = pointer_params
            .iter()
            .map(|(register, _)| Node::Register(0, *register))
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
        let facts = if asked.is_empty() && !seeds.values().any(Seed::may_be_tested) {
            Box::default()
        } else {
            let accesses = Accesses::with(ir, frame, copies, settings);
            note_tested(ir, &accesses, &mut seeds);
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
            texts: (references.iter())
                .filter(|read| read.text.is_some() && read.pointer.is_none())
                .map(|read| read.addr)
                .collect(),
            data,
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
                .filter(|tag| is_recovered_tag(tag))
                .map(str::to_owned)
                .collect(),
            is_declared: !ir.types.definitions.is_empty(),
            fields,
            structures: (ir.types.structures.iter())
                .map(|known| &known.name)
                .filter(|tag| split_element(tag).1.is_empty())
                .cloned()
                .collect(),
        }
    }
}

/// The variables that are set more than once, to one of several pointers each time: their type is
/// that of all of them, as with a slot of the frame. What memory holds is none of them: code that
/// walks along a list starts at its head, which is no element. A register used again for another
/// value is none of them either. What a call clobbers is the machine's: it sets no variable.
#[derive(Default)]
struct Chosen {
    registers: FxHashSet<RegisterIndex>,
    /// Where one is set to what nothing reads, by block and position: that is of any type.
    unread: FxHashSet<(RegisterIndex, usize, usize)>,
    /// What those that are set to null hold.
    nulls: BTreeMap<RegisterIndex, Values>,
}

impl Chosen {
    /// Whether `register` holds null wherever the statement at `position` of `block` runs.
    fn is_null(&self, register: RegisterIndex, block: usize, position: usize) -> bool {
        (self.nulls.get(&register))
            .is_some_and(|values| values.is_null(values.leaving(block, position)))
    }
}

fn chosen(
    ir: &FunctionIr,
    settings: &Settings,
    frame: &FrameSlots,
    is_data: &dyn Fn(u64) -> bool,
) -> Chosen {
    let bits = vlk_arch::arch::pointer_bits(ir.isa);
    let mut copied: FxHashMap<RegisterIndex, Vec<RegisterIndex>> = FxHashMap::default();
    let mut others: FxHashSet<RegisterIndex> = FxHashSet::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let set = match &stmt.kind {
            StmtKind::Assign { dest, value } if holds_pointer(dest.width, bits) => match value {
                Expr::Reg { index, width } if holds_pointer(*width, bits) => {
                    Some((dest.index, Some(*index)))
                }
                Expr::Const(value, _) if *value == 0 || is_data(*value) => Some((dest.index, None)),
                _ => frame.loaded(value).map(|_| (dest.index, None)),
            },
            StmtKind::Call(call) => (call.outputs.iter())
                .find(|output| Some(&output.register) == call.convention.results().first())
                .filter(|output| holds_pointer(output.dest.width, bits))
                .map(|output| (output.dest.index, None)),
            _ => None,
        };
        vlk_ir::ir::visit::for_each_named_write(stmt, |register| {
            if set.is_none_or(|(dest, _)| dest != register) {
                others.insert(register);
            }
        });
        if let Some((dest, source)) = set
            && !settings.single(dest)
            && settings.is_variable(dest)
        {
            copied.entry(dest).or_default().extend(source);
        }
    }
    copied.retain(|register, _| !others.contains(register));
    if copied.is_empty() {
        return Chosen::default();
    }
    let mut unread = FxHashSet::default();
    let mut nulls = BTreeMap::new();
    let cfg = Cfg::of(ir);
    for (register, mut values) in values(ir, frame, &copied) {
        let given = (ir.declaration.params.iter()).any(|param| param.index == register);
        values.follow(&cfg, given);
        if values.are_one(given) {
            unread.extend(values.unread().map(|(block, at)| (register, block, at)));
            if !values.nulls.is_empty() {
                nulls.insert(register, values);
            }
        } else {
            copied.remove(&register);
        }
    }
    loop {
        let known: FxHashSet<RegisterIndex> = copied.keys().copied().collect();
        let holds = |source: &RegisterIndex| settings.single(*source) || known.contains(source);
        copied.retain(|_, sources| sources.iter().all(holds));
        if copied.len() == known.len() {
            return Chosen {
                registers: known,
                unread,
                nulls,
            };
        }
    }
}

/// What a register holds at some place.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Value {
    /// What the function is given in it.
    Given,
    /// What the statement at a position of a block sets it to.
    Set(usize, usize),
    /// What it holds where a block begins.
    Entering(usize),
    /// What a slot of the frame, another register or an address is.
    Slot(i64),
    Register(RegisterIndex),
    Address(u64),
}

/// The values of one register, joined where they are the same or meet at a read.
#[derive(Default)]
struct Values {
    /// A value nearer to the one that stands for its set, for each that does not itself.
    joined: FxHashMap<Value, Value>,
    /// The positions in each block that set it, in order.
    sets: BTreeMap<usize, Vec<usize>>,
    nulls: FxHashSet<Value>,
    read: FxHashSet<Value>,
    /// The blocks it is read from the beginning of whose predecessors are not looked at yet.
    open: Vec<usize>,
}

/// The values of `registers`, each followed within its block.
fn values<T>(
    ir: &FunctionIr,
    frame: &FrameSlots,
    registers: &FxHashMap<RegisterIndex, T>,
) -> BTreeMap<RegisterIndex, Values> {
    let mut values: BTreeMap<RegisterIndex, Values> = BTreeMap::new();
    for (block, code) in ir.code.blocks.iter().enumerate() {
        for (at, stmt) in code.stmts.iter().enumerate() {
            vlk_ir::ir::visit::for_each_read(stmt, |register| {
                if registers.contains_key(&register) {
                    let values = values.entry(register).or_default();
                    values.reads(values.leaving(block, usize::MAX));
                }
            });
            if let StmtKind::Store { addr, value, .. } = &stmt.kind
                && let Expr::Reg { index, .. } = value
                && let Some(slot) = frame.places.get(addr)
                && let Some(values) = values.get_mut(index)
            {
                values.join(values.leaving(block, usize::MAX), Value::Slot(*slot));
            }
            vlk_ir::ir::visit::for_each_named_write(stmt, |register| {
                if registers.contains_key(&register) {
                    let sets = &mut values.entry(register).or_default().sets;
                    sets.entry(block).or_default().push(at);
                }
            });
            if let StmtKind::Assign { dest, value } = &stmt.kind
                && let Some(values) = values.get_mut(&dest.index)
            {
                let set = Value::Set(block, at);
                match value {
                    Expr::Reg { index, .. } => values.join(set, Value::Register(*index)),
                    Expr::Const(0, _) => {
                        values.nulls.insert(set);
                    }
                    Expr::Const(address, _) => values.join(set, Value::Address(*address)),
                    _ => {
                        if let Some(slot) = frame.loaded(value) {
                            values.join(set, Value::Slot(slot));
                        }
                    }
                }
            }
        }
    }
    values
}

impl Values {
    fn root(&self, mut value: Value) -> Value {
        while let Some(next) = self.joined.get(&value) {
            value = *next;
        }
        value
    }

    fn join(&mut self, value: Value, with: Value) {
        let (value, with) = (self.root(value), self.root(with));
        if value != with {
            self.joined.insert(value, with);
        }
    }

    fn reads(&mut self, value: Value) {
        if self.read.insert(value)
            && let Value::Entering(block) = value
        {
            self.open.push(block);
        }
    }

    /// What it holds in `block` before the statement at `position`.
    fn leaving(&self, block: usize, position: usize) -> Value {
        let sets = self.sets.get(&block).map_or(&[][..], Vec::as_slice);
        let before = sets.partition_point(|set| *set < position);
        match sets[..before].last() {
            Some(set) => Value::Set(block, *set),
            None => Value::Entering(block),
        }
    }

    /// Follows what is read back to where it is set.
    fn follow(&mut self, cfg: &Cfg, given: bool) {
        while let Some(block) = self.open.pop() {
            if block == 0 && given {
                self.join(Value::Given, Value::Entering(block));
            }
            for &from in &cfg.predecessors[block] {
                let branch = cfg.branches(from).contains(&block).then_some(usize::MAX);
                let calls = cfg.unwinds[from].iter().filter(|call| call.pad == block);
                for position in branch.into_iter().chain(calls.map(|call| call.position)) {
                    let value = self.leaving(from, position);
                    self.join(value, Value::Entering(block));
                    self.reads(value);
                }
            }
        }
    }

    fn sets(&self) -> impl Iterator<Item = (usize, usize)> {
        (self.sets.iter()).flat_map(|(block, sets)| sets.iter().map(|at| (*block, *at)))
    }

    fn unread(&self) -> impl Iterator<Item = (usize, usize)> {
        self.sets()
            .filter(|(block, at)| !self.read.contains(&Value::Set(*block, *at)))
    }

    /// Whether all it is set to that is read, and what is `given` in it, is one, null apart.
    fn are_one(&self, given: bool) -> bool {
        let mut values = (self.sets())
            .map(|(block, at)| Value::Set(block, at))
            .filter(|set| self.read.contains(set) && !self.nulls.contains(set))
            .chain(given.then_some(Value::Given))
            .map(|value| self.root(value));
        let first = values.next();
        values.all(|value| Some(value) == first)
    }

    /// Whether `value`, which is read, is null and meets nothing else.
    fn is_null(&self, value: Value) -> bool {
        let root = self.root(value);
        let holds = |value: Value| self.root(value) == root;
        self.nulls.iter().any(|null| holds(*null))
            && !holds(Value::Given)
            && (self.sets())
                .map(|(block, at)| Value::Set(block, at))
                .all(|set| self.nulls.contains(&set) || !holds(set))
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
            let strides = accesses.strides_of(ir, register).map(Box::new);
            let size = strides.as_ref().and_then(|strides| strides.size());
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
    /// Each field with what its function loads from it and stores to it.
    held: BTreeMap<usize, Vec<usize>>,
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
    // The nodes an edge of the function at `i` joins, where the callee it reaches shares
    // layouts.
    let joined = |i: usize, edge: &Edge| {
        let callee = |target: &u64| positions.get(target).copied();
        let returning =
            |target: &u64| callee(target).filter(|callee| summaries[*callee].returns_pointer);
        Some(match edge {
            Edge::Flow(a, b) => (a.of(i), b.of(i)),
            Edge::Argument(from, target, register) => {
                let callee = callee(target)?;
                summaries[callee].parameter(*register)?;
                (from.of(i), Node::Register(0, *register).of(callee))
            }
            Edge::Result(dest, target) => (dest.of(i), Node::Return(0).of(returning(target)?)),
            Edge::Tail(target) => (
                Node::Return(0).of(i),
                Node::Return(0).of(returning(target)?),
            ),
        })
    };
    let mut nodes = Vec::new();
    let mut own = Vec::new();
    for (i, summary) in summaries.iter().enumerate() {
        own.extend(summary.seeds.iter().map(|(node, _)| node.of(i)));
        let edges = summary.edges.iter().filter_map(|edge| joined(i, edge));
        own.extend(edges.flat_map(|(a, b)| [a, b]));
        own.sort_unstable();
        own.dedup();
        nodes.append(&mut own);
    }
    nodes.sort_unstable();
    nodes.dedup();
    nodes.shrink_to_fit();
    let at = |node: Node| nodes.binary_search(&node).expect("a node listed before");
    let mut edges = Vec::new();
    let mut calls = Vec::new();
    let mut seeds = vec![None; nodes.len()];
    for (i, summary) in summaries.iter().enumerate() {
        for (node, seed) in &summary.seeds {
            seeds[at(node.of(i))] = Some(seed);
        }
        for edge in &summary.edges {
            let Some((a, b)) = joined(i, edge) else {
                continue;
            };
            let (a, b) = (at(a), at(b));
            match edge {
                Edge::Flow(..) => edges.push((a, b)),
                _ => calls.push((a, b, matches!(edge, Edge::Argument(..)))),
            }
        }
    }
    let mut held: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for &(a, b) in &edges {
        for (field, value) in [(a, b), (b, a)] {
            if nodes[field].is_field() {
                held.entry(field).or_insert_with(|| vec![field]).push(value);
            }
        }
    }
    Flow {
        edges,
        held,
        calls,
        seeds,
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
    /// Those whose evidence the layout was made from; that of the others was in it.
    telling: Rc<[usize]>,
    layout: Rc<Layout>,
    size: Option<u64>,
    seeded: bool,
    accessed: usize,
    /// Whether the evidence of the nodes agrees with the element size, so that
    /// the layout holds all of it. A node alone may have evidence of no layout.
    agrees: bool,
    /// Whether a function reads only the start of it through a parameter, which may as well
    /// point at the first member of anything.
    start_only: bool,
}

/// What the evidence of some nodes shows together for an element size.
struct Shown {
    size: Option<u64>,
    telling: Rc<[usize]>,
    layout: Rc<Layout>,
    seeded: bool,
    accessed: usize,
}

impl Class {
    /// One that no pointer leads to.
    fn of(layout: Layout, size: Option<u64>) -> Self {
        Self {
            nodes: Vec::new(),
            telling: Rc::default(),
            layout: Rc::new(layout),
            size,
            seeded: false,
            accessed: 0,
            agrees: true,
            start_only: false,
        }
    }

    /// Whether one of them is known only as the start of something and the other as more.
    fn apart(&self, other: &Class) -> bool {
        let more = |class: &Class| {
            !class.layout.arrays.is_empty()
                || class.layout.fields.iter().any(|(offset, _)| *offset != 0)
        };
        self.start_only && more(other) || other.start_only && more(self)
    }

    fn shown(&self) -> Shown {
        Shown {
            size: self.size,
            telling: Rc::clone(&self.telling),
            layout: Rc::clone(&self.layout),
            seeded: self.seeded,
            accessed: self.accessed,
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
    /// What most nodes show, shared between their classes.
    empty: (Rc<[usize]>, Rc<Layout>),
}

/// What the accesses through `node` show.
fn facts<'s>(node: Node, summaries: &[&'s Summary]) -> Option<&'s Facts> {
    let facts = &summaries[node.function()?].facts;
    let at = facts.binary_search_by_key(&node.of(0), |(node, _)| *node);
    at.ok().map(|at| &facts[at].1)
}

impl<'s> Unifier<'_, 's> {
    fn facts(&self, node: usize) -> Option<&'s Facts> {
        facts(self.flow.nodes[node], self.summaries)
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
    fn extended(&mut self, mut shown: Shown, nodes: &[usize]) -> Option<Shown> {
        let (size, pointer) = (shown.size, self.pointer);
        for &node in nodes {
            let seeded = self.flow.seeds[node].is_some();
            match self.evidence(node, size) {
                Evidence::Nothing => {}
                Evidence::Fixed => return None,
                Evidence::Layout { layout, accessed } => {
                    if !shown.layout.includes(layout, pointer) {
                        shown.layout = Rc::new(shown.layout.merged(layout, size, pointer)?);
                        shown.telling = shown.telling.iter().copied().chain([node]).collect();
                    }
                    shown.seeded |= seeded;
                    shown.accessed += usize::from(*accessed);
                }
            }
        }
        Some(shown)
    }

    fn nothing(&self, size: Option<u64>) -> Shown {
        let (telling, layout) = self.empty.clone();
        Shown {
            size,
            telling,
            layout,
            seeded: false,
            accessed: 0,
        }
    }

    fn start(&mut self, node: usize) {
        if !self.classes.started(node) {
            self.classes.of[node] = Some(Rc::new(self.alone(node)));
        }
    }

    /// The class of `node` by itself.
    fn alone(&mut self, node: usize) -> Class {
        let size = self.size_of(node);
        let shown = self.extended(self.nothing(size), &[node]);
        let agrees = shown.is_some();
        let shown = shown.unwrap_or_else(|| self.nothing(size));
        Class {
            nodes: vec![node],
            telling: shown.telling,
            layout: shown.layout,
            size,
            seeded: shown.seeded,
            accessed: shown.accessed,
            agrees,
            start_only: false,
        }
    }

    /// Joins the classes of `a` and `b` when their evidence agrees.
    fn join(&mut self, a: usize, b: usize) -> bool {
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
        let Some(shown) = self.merged(&first, &second) else {
            self.classes.of[a] = Some(first);
            self.classes.of[b] = Some(second);
            return false;
        };
        let start_only = first.start_only || second.start_only;
        let mut nodes = match Rc::try_unwrap(first) {
            Ok(first) => first.nodes,
            Err(first) => first.nodes.clone(),
        };
        nodes.extend(&second.nodes);
        let (keep, gone) = (a.min(b), a.max(b));
        self.classes.root[gone] = keep;
        self.classes.of[keep] = Some(Rc::new(Class {
            nodes,
            telling: shown.telling,
            layout: shown.layout,
            size: shown.size,
            seeded: shown.seeded,
            accessed: shown.accessed,
            agrees: true,
            start_only,
        }));
        true
    }

    /// What the nodes of `first` and `second` show together, or None where their evidence
    /// conflicts.
    fn merged(&mut self, first: &Class, second: &Class) -> Option<Shown> {
        if first.apart(second) {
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
            first.agrees.then(|| first.shown())
        } else {
            self.extended(self.nothing(size), &first.nodes)
        }?;
        if second.size != size || !second.agrees {
            return self.extended(shown, &second.nodes);
        }
        // What was in the evidence before a node of the second class is so with that of the
        // first as well.
        let (seeded, accessed) = (shown.seeded, shown.accessed);
        let together = if shown.layout.is_empty() {
            second.shown()
        } else {
            self.extended(shown, &second.telling)?
        };
        Some(Shown {
            seeded: seeded || second.seeded,
            accessed: accessed + second.accessed,
            ..together
        })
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

    /// Finds the parameters through which only the start of what they point at is read, by
    /// their function or by those it passes them on to. Returns whether each node is in the
    /// class of one.
    fn start_only(&mut self) -> Vec<bool> {
        let calls = &self.flow.calls;
        let mut start = vec![false; self.flow.nodes.len()];
        let mut read = start.clone();
        for &(_, callee, argument) in calls {
            self.start(callee);
            let of = self.classes.find(callee);
            if argument && let Some(class) = &self.classes.of[of] {
                read[of] = class.layout.first_member_only();
                start[of] = class.agrees && (read[of] || class.layout.is_empty());
            }
        }
        let roots: Vec<(usize, usize, bool)> = (calls.iter())
            .map(|&(a, b, argument)| (self.classes.find(a), self.classes.find(b), argument))
            .collect();
        for &(_, callee, argument) in &roots {
            start[callee] &= argument;
        }
        loop {
            let mut changed = false;
            for &(caller, callee, _) in &roots {
                if start[caller] && !start[callee] {
                    start[caller] = false;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        loop {
            let mut changed = false;
            for &(caller, callee, _) in &roots {
                if start[caller] && read[callee] && !read[caller] {
                    read[caller] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for (class, (start, read)) in self.classes.of.iter_mut().zip(start.iter_mut().zip(read)) {
            *start &= read;
            if *start && let Some(class) = class {
                Rc::make_mut(class).start_only = true;
            }
        }
        (0..start.len())
            .map(|node| start[self.classes.find(node)])
            .collect()
    }

    /// Unifies arguments with parameters and results with what they are kept in. A parameter
    /// or result that the callers' types meet at, where they conflict among themselves while
    /// the callee's own code shows nothing they conflict with, is generic, as an allocator's
    /// result is: it takes none of them.
    fn join_calls(&mut self, calls: &[(usize, usize)]) {
        let within = self.classes.clone();
        let mut generic: FxHashSet<usize> = FxHashSet::default();
        loop {
            let mut found = Vec::new();
            for &(a, b) in calls.iter().filter(|(_, b)| !generic.contains(b)) {
                if self.join(a, b) {
                    continue;
                }
                let (first, second) = (self.classes.find(a), self.classes.find(b));
                let of = &self.classes.of;
                if first == second
                    || matches!((&of[first], &of[second]), (Some(a), Some(b)) if a.apart(b))
                {
                    continue;
                }
                let (caller, callee) = (self.class_in(&within, a), self.class_in(&within, b));
                if !self.evidenced(&callee) || self.merged(&caller, &callee).is_some() {
                    found.push(b);
                }
            }
            if found.is_empty() {
                return;
            }
            generic.extend(found);
            self.classes.clone_from(&within);
        }
    }

    /// Whether the classes the nodes `roots` stand for agree all together.
    fn agree(&mut self, roots: &[usize]) -> bool {
        let classes = roots
            .iter()
            .filter_map(|root| self.classes.of[*root].clone());
        let mut classes = classes.collect::<Vec<_>>().into_iter();
        let Some(mut all) = classes.next() else {
            return true;
        };
        while let Some(class) = classes.next() {
            let Some(shown) = self.merged(&all, &class) else {
                return false;
            };
            if classes.len() > 0 {
                all = Rc::new(Class {
                    nodes: [&all.nodes[..], &class.nodes].concat(),
                    telling: shown.telling,
                    layout: shown.layout,
                    size: shown.size,
                    seeded: shown.seeded,
                    accessed: shown.accessed,
                    agrees: true,
                    start_only: false,
                });
            }
        }
        true
    }

    /// Joins the classes of what one field holds. Where they conflict it holds pointers to
    /// anything, as a buffer of them does, and joins none.
    fn join_held(&mut self, nodes: &[usize]) -> bool {
        for node in nodes {
            self.start(*node);
        }
        let mut held: Vec<usize> = nodes.iter().map(|node| self.classes.find(*node)).collect();
        held.sort_unstable();
        held.dedup();
        let of = &self.classes.of;
        held.sort_by_key(|root| of[*root].as_ref().is_some_and(|class| class.start_only));
        let whole = held
            .partition_point(|root| !(of[*root].as_ref()).is_some_and(|class| class.start_only));
        if !self.agree(&held[..whole]) {
            return false;
        }
        let mut joined = false;
        for root in &held[1..] {
            joined |= self.join(held[0], *root);
        }
        joined
    }

    /// The same field of one structure holds the same pointers.
    fn join_fields(&mut self) {
        loop {
            let mut fields: BTreeMap<(usize, u64), Vec<usize>> = BTreeMap::new();
            for (node, of) in self.flow.nodes.iter().enumerate() {
                let (base, offset) = match *of {
                    Node::Field(i, register, offset) => (Node::Register(i, register), offset),
                    Node::SlotField(i, slot, offset) => (Node::Slot(i, slot), offset),
                    _ => continue,
                };
                if let Ok(base) = self.flow.nodes.binary_search(&base)
                    && self.classes.started(base)
                {
                    let class = self.classes.find(base);
                    let held = self.flow.held.get(&node);
                    let held = held.map_or(std::slice::from_ref(&node), Vec::as_slice);
                    fields.entry((class, offset)).or_default().extend(held);
                }
            }
            let mut joined = false;
            for nodes in fields.values() {
                joined |= self.join_held(nodes);
            }
            if !joined {
                return;
            }
        }
    }
}

/// Unifies the nodes along the edges, in order, wherever the evidence of both sides
/// agrees, and then the fields of each class reached through several of its pointers.
/// What only the start is read of joins last, when what it may be is known.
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
        empty: Default::default(),
    };
    for node in (0..count).filter(|node| flow.seeds[*node].is_some()) {
        unifier.start(node);
    }
    for (a, b) in &flow.edges {
        if !flow.nodes[*a].is_field() && !flow.nodes[*b].is_field() {
            unifier.join(*a, *b);
        }
    }
    for nodes in flow.held.values() {
        unifier.join_held(nodes);
    }
    let start_only = unifier.start_only();
    for last in [false, true] {
        let calls: Vec<(usize, usize)> = (flow.calls.iter())
            .filter(|(_, callee, _)| start_only[*callee] == last)
            .map(|(caller, callee, _)| (*caller, *callee))
            .collect();
        unifier.join_calls(&calls);
        unifier.join_fields();
    }
    let classes = unifier.classes.of.into_iter().flatten();
    classes.map(Rc::unwrap_or_clone).collect()
}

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

    /// The functions that recovered a layout for it, each with its tag there.
    fn seeds(&self) -> impl Iterator<Item = (usize, &str)> {
        (self.nodes.iter()).filter_map(|(node, seed)| Some((node.function()?, seed.as_deref()?)))
    }

    /// It and the elements of its arrays that are structures.
    fn structures(&self) -> impl Iterator<Item = &Structure> {
        std::iter::once(&self.declared).chain(&self.inner)
    }

    /// Has `ir` declare it, with the registers that point to its elements.
    fn declare(&self, ir: &mut FunctionIr, elements: Vec<RegisterIndex>) {
        let names = self.structures().map(|structure| structure.name.clone());
        ir.types.shared_structures.extend(names);
        ir.types.structures.extend(self.inner.iter().cloned());
        ir.types.structures.push(Structure {
            elements,
            ..self.declared.clone()
        });
    }

    /// What each of [`Self::structures`] is.
    fn parts(&self) -> impl Iterator<Item = Part> {
        let elements = self
            .declared
            .fields
            .iter()
            .filter_map(|(offset, ty)| match ty {
                CType::Array(element) => {
                    matches!(**element, CType::Named(_)).then_some(Some(*offset))
                }
                _ => None,
            });
        std::iter::once(None).chain(elements)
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
    data: Arc<DataAccesses>,
    /// The tags of those that a function has for itself.
    unshared: Vec<String>,
    /// The tags of structures that the debug information declares under such names as the
    /// recovered ones have.
    defined: BTreeSet<String>,
    /// The functions it defines types for, in order.
    declared: Vec<u64>,
    /// The data that are structures, in order: the address, the type, how many bytes are known
    /// of each and which of the shared ones it is.
    objects: Vec<(u64, CType, u64, usize)>,
    /// Those each function names, by its position.
    named_objects: BTreeMap<usize, BTreeSet<usize>>,
    /// The extents of data each function names a place in, by its position.
    named_extents: BTreeMap<usize, BTreeSet<usize>>,
    /// Where each datum starts of which more is known than that it is filled.
    starts: Vec<u64>,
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
    fn visit(expr: &Expr, access: &mut impl FnMut(&Expr, u8), place: &mut impl FnMut(u64)) {
        if let Expr::Load { addr, width, .. } = expr {
            access(addr, *width);
        }
        if let Some(address) = expr.place() {
            place(address);
        }
        for child in vlk_ir::ir::visit::children(expr) {
            visit(child, access, place);
        }
    }
    let mut named: BTreeMap<u64, u8> = BTreeMap::new();
    let mut accesses: Vec<(u64, u8)> = Vec::new();
    let mut access = |addr: &Expr, bytes: u8| {
        let address = accessed(addr).filter(|address| is_data(*address));
        accesses.extend(address.map(|address| (address, bytes)));
    };
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let Some(target) = stmt.call().and_then(|call| call.target) {
            named.insert(target, 1);
        }
        let mut place = |address| {
            if is_data(address) {
                named.insert(address, 1);
            }
            // Written as the distance from there.
            if let Some(start) = data_after(data_ranges, address) {
                named.insert(start, 1);
            }
        };
        if let StmtKind::Store { addr, width, .. } = &stmt.kind {
            access(addr, *width);
        }
        for operand in stmt.operands() {
            visit(operand, &mut access, &mut place);
        }
    }
    for (address, bytes) in accesses {
        let most = named.entry(address).or_default();
        *most = bytes.max(*most);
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
        let mut classes = unify(&flow, &summaries);
        let pointer = summaries.first().map_or(8, |summary| summary.pointer);
        let own = summaries
            .iter()
            .map(|summary| (summary.addr, &summary.data));
        let mut accesses = DataAccesses::of(pointer, own);
        let (data, starts) = data::structured(&mut classes, &flow, &summaries, &mut accesses);
        let structured: BTreeSet<usize> = data.iter().map(|datum| datum.class).collect();
        let mut places: FxHashMap<usize, usize> = FxHashMap::default();
        let definitions = summaries.iter().flat_map(|summary| &summary.definitions);
        let defined: BTreeSet<String> = definitions.cloned().collect();
        let mut layouts: Vec<(Rc<Layout>, Option<u64>)> = Vec::new();
        let mut shared: Vec<Shared> = Vec::new();
        let mut by_function: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (number, class) in classes.into_iter().enumerate() {
            let is_data = structured.contains(&number);
            if is_data {
                places.insert(number, shared.len());
            } else if (!class.seeded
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
        let pointers = field_pointers_of(&shared, &summaries);
        let mut starting: BTreeMap<usize, u64> = BTreeMap::new();
        for datum in &data {
            let start = starting.entry(places[&datum.class]).or_insert(datum.start);
            *start = datum.start.min(*start);
        }
        let names = tags(&shared, &summaries, &starting, &defined);
        let name = |at: usize| names[at].as_str();
        for (at, (one, (layout, size))) in shared.iter_mut().zip(&layouts).enumerate() {
            *one = Shared::named(name(at), layout, *size, std::mem::take(&mut one.nodes));
            for field in &pointers[at] {
                let seen = field.seen.iter().map(|seen| match *seen {
                    FieldType::Own(ty) => ty.clone(),
                    FieldType::Shared(at, part) => {
                        CType::pointer_to(CType::Named(format!("struct {}", tag(name(at), part))))
                    }
                });
                let ty = match held(seen, vlk_prototypes::prototypes::void_pointer) {
                    Held::Nothing => continue,
                    Held::Any => CType::pointer_to(CType::Void),
                    Held::To(ty) => ty,
                };
                let mut structures = std::iter::once(&mut one.declared).chain(&mut one.inner);
                let structure = structures
                    .nth(field.of)
                    .expect("a structure it was found in");
                structure.fields[field.at].1 = ty;
            }
        }
        let replaced: FxHashSet<&str> = (shared.iter())
            .flat_map(|one| one.nodes.iter().filter_map(|(_, own)| own.as_deref()))
            .collect();
        let own = summaries.iter().flat_map(|summary| &summary.structures);
        let unshared = own.filter(|own| !replaced.contains(own.as_str()));
        let unshared = unshared.cloned().collect();
        let declared = summaries.iter().filter(|summary| summary.is_declared);
        let mut declared: Vec<u64> = declared.map(|summary| summary.addr).collect();
        declared.sort_unstable();
        let mut named: Vec<(u64, u8, u32)> = (summaries.iter().zip(0..))
            .flat_map(|(summary, function)| {
                let own = summary.named.iter();
                own.map(move |(address, bytes)| (*address, *bytes, function))
            })
            .collect();
        named.sort_unstable();
        let objects: Vec<(u64, CType, u64, usize)> = (data.iter())
            .map(|datum| {
                let at = places[&datum.class];
                (datum.start, datum.ty(name(at)), datum.size, at)
            })
            .collect();
        let mut named_objects: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        for (address, bytes, function) in &named {
            let end = address.saturating_add(u64::from(*bytes).max(1));
            let first = objects.partition_point(|(start, _, size, _)| start + size <= *address);
            let there = (first..).zip(&objects[first..]);
            for (at, _) in there.take_while(|(_, (start, ..))| *start < end) {
                let named = named_objects.entry(*function as usize).or_default();
                named.insert(at);
            }
        }
        accesses.objects = (objects.iter())
            .map(|(start, _, size, _)| (*start, *size))
            .collect();
        accesses.reach(summaries.iter().map(|summary| &summary.data), &starts);
        let mut named_extents: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        for (address, _, function) in &named {
            let after = accesses
                .extents
                .partition_point(|(start, _)| start <= address);
            if let Some(at) = after.checked_sub(1)
                && *address < accesses.extents[at].1
            {
                named_extents
                    .entry(*function as usize)
                    .or_default()
                    .insert(at);
            }
        }
        Sharing {
            data: accesses.into(),
            unshared,
            defined,
            declared,
            objects,
            named_objects,
            named_extents,
            starts,
            addresses: summaries.iter().map(|summary| summary.addr).collect(),
            shared,
            by_function,
            named,
        }
    }

    /// What the functions do with data at known addresses.
    pub fn data(&self) -> &Arc<DataAccesses> {
        &self.data
    }

    /// The structure that is at `address`, or that the data there or the address itself
    /// point to, and those of the elements of its arrays.
    pub fn at(&self, address: u64) -> Option<impl Iterator<Item = &Structure>> {
        let first = (self.objects).partition_point(|(start, _, size, _)| start + size <= address);
        let object = self.objects.get(first);
        let object = object.filter(|(start, ..)| *start <= address);
        let shown = |one: &&Shared| {
            let mut nodes = one.nodes.iter();
            nodes.any(|(node, _)| [Node::Global(address), Node::Address(address)].contains(node))
        };
        let named = Origin::Data(address).tag();
        let named = self.shared.iter().find(|one| one.name == named);
        let one = named
            .or_else(|| object.map(|(.., at)| &self.shared[*at]))
            .or_else(|| self.shared.iter().find(shown))?;
        Some(one.structures())
    }

    /// The tag of each recovered structure, with the functions that have a pointer to it or
    /// name it.
    pub fn users(&self) -> impl Iterator<Item = (&str, Vec<u64>)> {
        let mut named = vec![BTreeSet::new(); self.shared.len()];
        for (function, objects) in &self.named_objects {
            for object in objects {
                named[self.objects[*object].3].insert(*function);
            }
        }
        let shared = self.shared.iter().zip(named).map(|(one, mut users)| {
            users.extend(one.nodes.iter().filter_map(|(node, _)| match node {
                Node::Register(..) | Node::Return(_) | Node::Slot(..) => node.function(),
                _ => None,
            }));
            let users = users.into_iter().map(|i| self.addresses[i]);
            (one.name.as_str(), users.collect())
        });
        shared.chain(self.unshared.iter().map(|tag| {
            let function = Origin::read(tag).map(|(origin, _)| origin.address());
            (tag.as_str(), Vec::from_iter(function))
        }))
    }

    /// Whether the debug information defines types for the function at `address`.
    pub fn is_declared(&self, address: u64) -> bool {
        self.declared.binary_search(&address).is_ok()
    }

    /// Whether the debug information declares a structure as `tag`, which has the form of
    /// those of recovered ones.
    pub fn is_defined(&self, tag: &str) -> bool {
        self.defined.contains(tag)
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
        self.data.read_in_part(ir);
        let shared = self.by_function.get(&i).into_iter().flatten();
        for shared in shared.filter_map(|&at| self.shared.get(at)) {
            let nodes = shared
                .nodes
                .iter()
                .filter(|(node, _)| node.function() == Some(i));
            share_one(ir, shared, nodes);
        }
        for &at in self.named_objects.get(&i).into_iter().flatten() {
            let (start, ty, size, structure) = &self.objects[at];
            let known = ir.types.debug_globals.iter();
            let is_known = known
                .clone()
                .any(|(known, _, bytes)| *known < start + size && *start < known + bytes);
            if is_known {
                continue;
            }
            let shared = &self.shared[*structure];
            if !(ir.types.structures.iter()).any(|known| known.name == shared.name) {
                shared.declare(ir, Vec::new());
            }
            ir.types.data.push((*start, ty.clone(), *size));
        }
        let stored = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        let stored = stored.filter_map(|stmt| match &stmt.kind {
            StmtKind::Store { addr, .. } => accessed(addr),
            _ => None,
        });
        let starts = stored.filter(|address| self.starts.binary_search(address).is_ok());
        ir.types.data_starts = starts.collect();
        let extents = self.named_extents.get(&i).into_iter().flatten();
        ir.types.data_extents = Some(extents.map(|&at| self.data.extents[at]).collect());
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

/// A structure or, with the offset of one of its arrays, the element of that.
type Part = Option<u64>;

/// The tag of `part` of the structure `name`.
fn tag(name: &str, part: Part) -> String {
    match part {
        None => name.to_owned(),
        Some(offset) => element_name(name, offset),
    }
}

/// The type of a field.
#[derive(Clone, Copy)]
enum FieldType<'s> {
    /// One that a function shows.
    Own(&'s CType),
    /// A pointer to a structure that functions share.
    Shared(usize, Part),
}

/// What all the functions that share a structure show together of a field that may hold
/// pointers.
struct SeenField<'s> {
    /// The structure or element, in the order of [`Shared::structures`], and the place of
    /// the field in it.
    of: usize,
    at: usize,
    seen: Vec<FieldType<'s>>,
}

/// What the functions of `summaries` show of the fields of each shared structure that may
/// hold pointers, with their own tags for the shared structures read as the shared ones.
fn field_pointers_of<'s>(shared: &[Shared], summaries: &[&'s Summary]) -> Vec<Vec<SeenField<'s>>> {
    let mut renamed: FxHashMap<(usize, String), (usize, Part)> = FxHashMap::default();
    for (at, one) in shared.iter().enumerate() {
        for (i, seed) in one.seeds() {
            for part in one.parts() {
                renamed.insert((i, tag(seed, part)), (at, part));
            }
        }
    }
    let read = |i: usize, ty: &'s CType| {
        let known = ty
            .pointee_struct()
            .and_then(|own| renamed.get(&(i, own.to_owned())));
        known.map_or(FieldType::Own(ty), |(at, part)| {
            FieldType::Shared(*at, *part)
        })
    };
    let of_one = |one: &Shared| {
        let pointer = summaries[0].pointer;
        let mut found = Vec::new();
        for (of, (part, structure)) in one.parts().zip(one.structures()).enumerate() {
            let mut sources: Vec<(usize, (String, u64))> = one
                .seeds()
                .map(|(i, seed)| (i, (tag(seed, part), 0)))
                .collect();
            for at in crate::types::variables::pointer_wide_fields(structure, pointer) {
                let mut seen = Vec::new();
                let pointers = sources.iter_mut().all(|(i, key)| {
                    key.1 = structure.fields[at].0;
                    match summaries[*i].fields.get(key) {
                        Some(None) => return false,
                        Some(Some(types)) => seen.extend(types.iter().map(|ty| read(*i, ty))),
                        None => {}
                    }
                    true
                });
                if pointers && !seen.is_empty() {
                    found.push(SeenField { of, at, seen });
                }
            }
        }
        found
    };
    shared.iter().map(of_one).collect()
}

/// The tags of `shared`: each that of the first place where its functions show it, else of
/// what data show it, among which `starts` has where some of them start. One that neither
/// gives a place is a further variable of the first function with one for it.
fn tags(
    shared: &[Shared],
    summaries: &[&Summary],
    starts: &BTreeMap<usize, u64>,
    defined: &BTreeSet<String>,
) -> Vec<String> {
    let mut variables: BTreeMap<usize, usize> = BTreeMap::new();
    let mut taken: BTreeSet<String> = BTreeSet::new();
    let mut tags = Vec::new();
    for (at, one) in shared.iter().enumerate() {
        let shown = |(node, own): &(Node, Option<String>)| {
            let summary = node.function().map(|i| summaries[i]);
            let shown = match (*node, summary) {
                (Node::Register(_, register), Some(summary)) => (summary.parameter(register))
                    .map(|position| Origin::Parameter(summary.addr, position)),
                (Node::Return(_), Some(summary)) => Some(Origin::Result(summary.addr)),
                (Node::Global(address) | Node::Address(address), _) => Some(Origin::Data(address)),
                _ => None,
            };
            let own = own.as_deref().and_then(Origin::read);
            own.map(|(origin, _)| origin).into_iter().chain(shown).min()
        };
        let start = starts.get(&at).map(|start| Origin::Data(*start));
        let first = one.nodes.iter().filter_map(shown).chain(start).min();
        let origin = first.unwrap_or_else(|| {
            let functions = one.nodes.iter().filter_map(|(node, _)| node.function());
            let i = functions.min().expect("a function points to it");
            let number = variables.entry(i).or_insert_with(|| {
                let own = summaries[i].structures.iter();
                let numbers = own.filter_map(|own| match Origin::read(own)?.0 {
                    Origin::Variable(_, number) => Some(number),
                    _ => None,
                });
                numbers.max().unwrap_or_default()
            });
            *number += 1;
            Origin::Variable(summaries[i].addr, *number)
        });
        let tag = vacant(&origin.tag(), |tag| {
            taken.contains(tag)
                || one
                    .parts()
                    .any(|part| defined.contains(&self::tag(tag, part)))
        });
        taken.insert(tag.clone());
        tags.push(tag);
    }
    tags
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
            shared.declare(ir, elements);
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
        shared.declare(ir, Vec::new());
    }
}
