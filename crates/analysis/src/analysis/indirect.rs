//! Indirect calls whose callee the binary fixes, and virtual calls marked with their
//! table slot and candidates.

use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::visit::Writes;
use vlk_ir::ir::{BinOp, Block, Call, Expr, Select, Stmt, StmtKind, Table, Via, cfg};
use vlk_loader::loader::Image;
use vlk_program::program::{Program, Summary};
use vlk_types::types::{AbiLocation, CType, Convention, Passing, Registers};

use super::sorted::Sorted;
use crate::lift::Summaries;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Base {
    Entry(RegisterIndex),
    Join(u32, RegisterIndex),
    Def(u32, u32, u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Value {
    Unknown,
    Const(u64, Option<(u64, u64)>),
    Sym(Base, u64),
    Import(u64),
}

impl Value {
    fn key(self) -> Value {
        match self {
            Value::Const(value, _) => Value::Const(value, None),
            other => other,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Rest {
    Entry,
    Join(u32),
    Unknown,
}

impl Rest {
    fn reg(self, index: RegisterIndex) -> Value {
        match self {
            Rest::Entry => Value::Sym(Base::Entry(index), 0),
            Rest::Join(block) => Value::Sym(Base::Join(block, index), 0),
            Rest::Unknown => Value::Unknown,
        }
    }
}

/// The machine registers that ways into a block brought different values in, by the block,
/// each register once.
#[derive(Debug, Clone, Default, PartialEq)]
struct Joined(Vec<(u32, Registers)>);

impl Joined {
    fn all(&self) -> Registers {
        let each = self.0.iter().map(|(_, registers)| *registers);
        each.fold(Registers::default(), Registers::union)
    }

    fn at(&self, block: u32) -> Registers {
        let found = self.0.iter().find(|(at, _)| *at == block);
        found.map_or_else(Registers::default, |(_, registers)| *registers)
    }

    fn block_of(&self, index: RegisterIndex) -> Option<u32> {
        let mut each = self.0.iter();
        let found = each.find(|(_, registers)| registers.contains(index));
        found.map(|(block, _)| *block)
    }

    fn insert(&mut self, block: u32, registers: Registers) {
        if registers.is_empty() {
            return;
        }
        match self.0.binary_search_by_key(&block, |(at, _)| *at) {
            Ok(at) => self.0[at].1 = self.0[at].1.union(registers),
            Err(at) => self.0.insert(at, (block, registers)),
        }
    }

    fn remove(&mut self, registers: Registers) {
        self.0.retain_mut(|(_, held)| {
            *held = held.difference(registers);
            !held.is_empty()
        });
    }
}

#[derive(Debug, Clone)]
struct State {
    /// The machine registers of which nothing is known.
    unknown: Registers,
    joined: Joined,
    /// The other registers of which `rest` does not tell.
    regs: Sorted<RegisterIndex, Value>,
    rest: Rest,
    memory: Sorted<(Value, u8), Value>,
    /// Whether a value no longer known as one may be an address in the frame.
    exposed: bool,
}

impl State {
    fn new(rest: Rest, exposed: bool) -> Self {
        State {
            unknown: Registers::default(),
            joined: Joined::default(),
            regs: Sorted::default(),
            rest,
            memory: Sorted::default(),
            exposed,
        }
    }

    fn entry() -> Self {
        Self::new(Rest::Entry, false)
    }

    /// Before code that anything may have run ahead of.
    fn unknown(rest: Rest) -> Self {
        Self::new(rest, true)
    }

    fn reg(&self, index: RegisterIndex) -> Value {
        if self.unknown.contains(index) {
            return Value::Unknown;
        }
        if let Some(block) = self.joined.block_of(index) {
            return Rest::Join(block).reg(index);
        }
        let listed = self.regs.get(index);
        listed.unwrap_or_else(|| self.rest.reg(index))
    }

    fn set(&mut self, index: RegisterIndex, value: Value) {
        let register = Registers::from_iter([index]);
        self.unknown = self.unknown.difference(register);
        self.joined.remove(register);
        match value {
            Value::Unknown if index < Registers::LIMIT => {
                self.regs.remove(index);
                self.unknown.insert(index);
            }
            Value::Sym(Base::Join(block, of), 0) if of == index && index < Registers::LIMIT => {
                self.regs.remove(index);
                self.joined.insert(block, register);
            }
            _ => {
                self.regs.insert(index, value);
            }
        }
    }

    fn forget_written(&mut self, writes: &Writes) {
        self.unknown = self.unknown.union(writes.machine);
        self.joined.remove(writes.machine);
        self.regs.retain(|index, _| !writes.machine.contains(index));
        for index in writes.others() {
            self.regs.insert(index, Value::Unknown);
        }
    }

    /// Keeps what `other` knows alike at the entry of `block`, and tells whether that
    /// changed anything.
    fn join(&mut self, other: &State, block: u32, on_stack: impl Fn(Value) -> bool) -> bool {
        let rest = match (self.rest, other.rest) {
            (a, b) if a == b && a != Rest::Unknown => a,
            _ => Rest::Join(block),
        };
        let mut found = Self::new(rest, self.exposed || other.exposed);
        // Two registers without a value of their own differ but where one block joined both.
        let plain = |state: &State| state.unknown.union(state.joined.all());
        let both = plain(self).intersection(plain(other));
        let mut apart = both;
        for (from, registers) in &self.joined.0 {
            let alike = registers.intersection(other.joined.at(*from));
            apart = apart.difference(alike);
            found.joined.insert(*from, alike);
        }
        found.joined.insert(block, apart);
        let single = plain(self).union(plain(other)).difference(both);
        let single = single.iter().map(|index| (index, None, None));
        for (index, one, other_one) in single.chain(self.regs.beside(&other.regs)) {
            let values = (
                one.unwrap_or_else(|| self.reg(index)),
                other_one.unwrap_or_else(|| other.reg(index)),
            );
            found.exposed |= values.0 != values.1 && (on_stack(values.0) || on_stack(values.1));
            let value = match values {
                (Value::Const(a, from_a), Value::Const(b, from_b)) if a == b => {
                    Value::Const(a, if from_a == from_b { from_a } else { None })
                }
                (a, b) if a == b && a != Value::Unknown => a,
                _ => Rest::Join(block).reg(index),
            };
            if value != rest.reg(index) {
                found.set(index, value);
            }
        }
        if let Rest::Join(of) = rest {
            found.joined.remove(found.joined.at(of));
        }
        let forgotten = self.memory.agree(&other.memory);
        found.memory = std::mem::take(&mut self.memory);
        let changed = forgotten
            || (found.rest, found.exposed) != (self.rest, self.exposed)
            || found.joined != self.joined
            || !self.unknown.is_empty()
            || found.regs != self.regs;
        *self = found;
        changed
    }
}

enum Decision {
    /// A call to a known function, and the table and offset it was read
    /// from, if any.
    Direct(u64, Option<(u64, u64)>),
    Import(u64),
    Slot(Via),
}

struct Tracker<'a> {
    program: &'a Program,
    sp: RegisterIndex,
    loads: std::cell::RefCell<FxHashMap<Base, Value>>,
    constructors: bool,
    returns: Option<std::cell::RefCell<FxHashMap<u64, Option<u64>>>>,
}

impl Tracker<'_> {
    fn pointer_value(&self, value: Value) -> Value {
        if vlk_arch::arch::pointer_bytes(self.program.image().isa) != 4 {
            return value;
        }
        match value {
            Value::Const(value, from) => Value::Const(u64::from(value as u32), from),
            Value::Sym(base, offset) => Value::Sym(base, u64::from(offset as u32)),
            other => other,
        }
    }

    fn returned(&self, target: u64, convention: Convention) -> Option<u64> {
        let returns = self.returns.as_ref()?;
        if crate::lift::convention_of(self.program, target) != convention {
            return None;
        }
        if let Some(known) = returns.borrow().get(&target) {
            return *known;
        }
        let found = returned_by(self.program, target);
        returns.borrow_mut().insert(target, found);
        found
    }

    /// Whether a value is the address of a C++ virtual table, which the
    /// object model lets no call or store through another pointer change
    /// once the object holds it. A table only guessed to be one may be a
    /// structure of functions, which any code may replace by another.
    fn durable(&self, value: &Value) -> bool {
        matches!(value, Value::Const(table, _)
            if named_vtables(self.program).contains(table))
    }

    fn on_stack(&self, value: Value) -> bool {
        matches!(value, Value::Sym(Base::Entry(index), _) if index == self.sp)
    }

    /// Whether `expr` computes with an address in the frame, other than to load from it.
    fn names_frame(&self, state: &State, expr: &Expr) -> bool {
        match expr {
            Expr::Reg { index, .. } => self.on_stack(state.reg(*index)),
            Expr::Load { .. } => false,
            Expr::Select(select) => {
                self.names_frame(state, &select.then) || self.names_frame(state, &select.els)
            }
            other => vlk_ir::ir::visit::children(other)
                .into_iter()
                .any(|child| self.names_frame(state, child)),
        }
    }

    /// Whether `stmt` leaves an address in the frame where [`State`] no longer knows it
    /// for one: in memory, with other code, or in a value computed in some other way than
    /// by adding a constant.
    fn exposes(&self, state: &State, stmt: &Stmt, assigned: Option<Value>) -> bool {
        match &stmt.kind {
            StmtKind::Assign { value, .. } => {
                assigned.is_some_and(|assigned| !self.on_stack(assigned))
                    && self.names_frame(state, value)
            }
            StmtKind::Store { value, .. } => self.names_frame(state, value),
            StmtKind::Call(call) => {
                let Call {
                    args, convention, ..
                } = &**call;
                match args {
                    Some(args) => args.iter().any(|arg| self.names_frame(state, arg)),
                    None => convention
                        .arguments()
                        .iter()
                        .any(|register| self.on_stack(state.reg(*register))),
                }
            }
            StmtKind::Machine { .. } => stmt
                .operands()
                .into_iter()
                .skip(usize::from(stmt.plain_machine_memory().is_some()))
                .any(|value| self.names_frame(state, value)),
            StmtKind::Unsupported { .. } => true,
            _ => false,
        }
    }

    /// Whether the `width` bytes at `addr` may be among those stored at `stored`, where an
    /// address in the frame may be in values of unknown origin when `exposed`.
    fn may_alias(
        &self,
        (stored, stored_width): (Value, u8),
        (addr, width): (Value, u8),
        exposed: bool,
    ) -> bool {
        let bits = u32::from(vlk_arch::arch::pointer_bits(self.program.image().isa));
        let overlap = |stored: u64, addr: u64| {
            !vlk_ir::ir::memory::apart(bits, (stored, stored_width), (addr, width))
        };
        match (stored, addr) {
            (Value::Sym(a, x), Value::Sym(b, y)) if a == b => overlap(x, y),
            (Value::Const(x, _), Value::Const(y, _)) => overlap(x, y),
            (_, Value::Unknown) => true,
            // The frame is the function's own: no pointer it was given
            // reaches it.
            (a, b) if self.on_stack(a) == self.on_stack(b) => true,
            (a, b) => {
                let own = if self.on_stack(a) { b } else { a };
                exposed && matches!(own, Value::Sym(Base::Join(..) | Base::Def(..), _))
            }
        }
    }

    fn narrow(&self, value: Value, width: u8) -> Value {
        match (value, width) {
            (value, 64) => value,
            (Value::Const(value, _), width) => {
                Value::Const(value & vlk_ir::ir::semantics::mask(u32::from(width)), None)
            }
            (value @ Value::Sym(..), 32)
                if vlk_arch::arch::pointer_bytes(self.program.image().isa) == 4 =>
            {
                self.pointer_value(value)
            }
            _ => Value::Unknown,
        }
    }

    fn eval(&self, state: &State, expr: &Expr, site: (u32, u32), loads: &mut u32) -> Value {
        match expr {
            Expr::Reg { index, width } => self.narrow(state.reg(*index), *width),
            Expr::Const(value, _) => Value::Const(*value, None),
            Expr::Bin {
                op,
                width,
                lhs,
                rhs,
                ..
            } => {
                let a = self.eval(state, lhs, site, loads);
                let b = self.eval(state, rhs, site, loads);
                match (op, a, b) {
                    (BinOp::Add, Value::Sym(base, offset), Value::Const(value, _))
                    | (BinOp::Add, Value::Const(value, _), Value::Sym(base, offset)) => {
                        Value::Sym(base, offset.wrapping_add(value))
                    }
                    (BinOp::Sub, Value::Sym(base, offset), Value::Const(value, _)) => {
                        Value::Sym(base, offset.wrapping_sub(value))
                    }
                    (BinOp::And, value, Value::Const(0xffff_ffff, _))
                    | (BinOp::And, Value::Const(0xffff_ffff, _), value)
                        if vlk_arch::arch::pointer_bytes(self.program.image().isa) == 4 =>
                    {
                        self.pointer_value(value)
                    }
                    (_, Value::Const(a, _), Value::Const(b, _)) => {
                        match Expr::op(*op, *width, Expr::number(a), Expr::number(b)) {
                            Expr::Const(value, _) => Value::Const(value, None),
                            _ => Value::Unknown,
                        }
                    }
                    _ => Value::Unknown,
                }
            }
            Expr::Select(select) => {
                let Select {
                    cond,
                    width,
                    lhs,
                    rhs,
                    then,
                    els,
                    ..
                } = &**select;
                match (
                    self.eval(state, lhs, site, loads),
                    self.eval(state, rhs, site, loads),
                ) {
                    (Value::Const(a, _), Value::Const(b, _)) => {
                        let bits = u32::from(*width);
                        let value = if vlk_ir::ir::semantics::holds(*cond, a, b, bits) {
                            then
                        } else {
                            els
                        };
                        self.eval(state, value, site, loads)
                    }
                    _ => Value::Unknown,
                }
            }
            Expr::Load { addr, width, .. } => {
                let (table, offset) = match addr.as_ref() {
                    Expr::Bin {
                        op: BinOp::Add,
                        lhs,
                        rhs,
                        ..
                    } if let Expr::Const(offset, _) = rhs.as_ref() => {
                        (self.eval(state, lhs, site, loads), *offset)
                    }
                    other => (self.eval(state, other, site, loads), 0),
                };
                let addr = self.pointer_value(match table {
                    Value::Const(table, _) => Value::Const(table.wrapping_add(offset), None),
                    Value::Sym(base, at) => Value::Sym(base, at.wrapping_add(offset)),
                    Value::Unknown | Value::Import(_) => Value::Unknown,
                });
                let name = Base::Def(site.0, site.1, *loads);
                *loads += 1;
                self.loads.borrow_mut().insert(name, addr);
                if *width == vlk_arch::arch::pointer_bytes(self.program.image().isa) {
                    if let Value::Const(slot, _) = addr
                        && self.program.image().imports.contains_key(&slot)
                        && self
                            .program
                            .image()
                            .import_addends
                            .get(&slot)
                            .is_none_or(|addend| *addend == 0)
                    {
                        return Value::Import(slot);
                    }
                    if let Some(value) = state.memory.get((addr.key(), *width)) {
                        return value;
                    }
                    if let (Value::Const(at, _), Value::Const(table, _)) = (addr, table)
                        && let Some(word) = read_only_word(self.program.image(), at)
                    {
                        return Value::Const(word, Some((table, offset)));
                    }
                }
                Value::Sym(name, 0)
            }
            _ => Value::Unknown,
        }
    }

    /// Whether an object holds a table of functions that the one at `target` leaves there,
    /// as it writes to its own frame alone.
    fn keeps_tables(&self, state: &State, target: u64) -> bool {
        let image = self.program.image();
        let table = |(_, value)| match value {
            Value::Const(table, _) => is_code(image, read_only_word(image, table)),
            _ => false,
        };
        state.memory.iter().any(table)
            && super::results::body(self.program, target).is_some_and(|blocks| {
                super::constant_spills::writes_only_frame(self.program, target, &blocks)
            })
    }

    fn forget(&self, state: &mut State, addr: Option<(Value, u8)>) {
        let exposed = state.exposed;
        state
            .memory
            .retain(|(stored, stored_width), value| match addr {
                Some((addr, width)) => {
                    let same_object = match (stored, addr) {
                        (Value::Sym(a, _), Value::Sym(b, _)) => a == b,
                        (Value::Const(..), Value::Const(..)) => true,
                        _ => false,
                    };
                    !self.may_alias((stored, stored_width), (addr, width), exposed)
                        || (!same_object && self.durable(&value))
                }
                None => !self.on_stack(stored) && self.durable(&value),
            });
    }

    fn step(&self, state: &mut State, stmt: &Stmt, site: (u32, u32)) {
        let mut loads = 0;
        if !matches!(&stmt.kind, StmtKind::Assign { .. }) {
            state.exposed |= self.exposes(state, stmt, None);
        }
        match &stmt.kind {
            StmtKind::Machine {
                instruction,
                outputs,
                ..
            } => {
                if instruction.orders_memory()
                    || !matches!(
                        vlk_ir::ir::memory::may_write(stmt),
                        vlk_ir::ir::memory::MayWrite::Nothing
                    )
                {
                    state.memory.clear();
                }
                for output in outputs {
                    state.set(output.index, Value::Unknown);
                }
            }
            StmtKind::Assign { dest, value, .. } => {
                let value = self.narrow(self.eval(state, value, site, &mut loads), dest.width);
                let bits = vlk_arch::arch::register_bits(self.program.image().isa, dest.index);
                let value = if bits == 32 {
                    self.pointer_value(value)
                } else {
                    value
                };
                state.exposed |= self.exposes(state, stmt, Some(value));
                state.set(dest.index, value);
            }
            StmtKind::Store {
                addr, value, width, ..
            } => {
                let addr = self.pointer_value(self.eval(state, addr, site, &mut loads));
                let value = self.eval(state, value, site, &mut loads);
                let value = if *width == 4 {
                    self.pointer_value(value)
                } else {
                    value
                };
                self.forget(state, Some((addr, *width)));
                if addr != Value::Unknown && value != Value::Unknown {
                    state.memory.insert((addr.key(), *width), value);
                }
            }
            StmtKind::Call(call) => {
                let Call {
                    target,
                    through,
                    convention,
                    ..
                } = &**call;
                let image = self.program.image();
                let reached = target.or_else(|| {
                    match self.eval(state, through.as_ref()?, site, &mut loads) {
                        Value::Const(target, _) => Some(image.code_address(target)),
                        _ => None,
                    }
                });
                let first = convention
                    .arguments()
                    .first()
                    .map(|register| state.reg(*register));
                let physical = stmt.call_clobbers();
                let primary = convention.results().first();
                let returned = target.and_then(|target| {
                    stmt.primary_call_output()
                        .filter(|output| {
                            output.dest.width == 64 && physical.contains(output.register)
                        })
                        .and_then(|_| self.returned(target, *convention))
                });
                let outputs: Vec<_> = stmt
                    .call_outputs()
                    .iter()
                    .map(|output| {
                        let value = if !physical.contains(output.register) {
                            state.reg(output.register)
                        } else if Some(&output.register) == primary
                            && output.dest.width == 64
                            && let Some(value) = returned
                        {
                            Value::Const(value, None)
                        } else {
                            Value::Sym(Base::Def(site.0, site.1, u32::MAX - output.register), 0)
                        };
                        let value = match (value, output.dest.width) {
                            (value, 64) => value,
                            (Value::Const(value, _), width) => Value::Const(
                                value & vlk_ir::ir::semantics::mask(u32::from(width)),
                                None,
                            ),
                            _ => Value::Unknown,
                        };
                        (output.dest.index, value)
                    })
                    .collect();
                if !reached.is_some_and(|target| self.keeps_tables(state, target)) {
                    self.forget(state, None);
                }
                state.forget_written(&vlk_ir::ir::visit::statement_writes(stmt));
                for (register, value) in outputs {
                    state.set(register, value);
                }
                if self.constructors
                    && let (Some(target), Some(object)) = (target, first)
                    && object != Value::Unknown
                    && let Some(table) = installed_table(self.program, *target)
                {
                    let width = vlk_arch::arch::pointer_bytes(self.program.image().isa);
                    state
                        .memory
                        .insert((object.key(), width), Value::Const(table, None));
                }
            }
            StmtKind::Unsupported { writes, .. } => {
                self.forget(state, None);
                match writes {
                    Some(writes) => {
                        for register in writes {
                            state.set(*register, Value::Unknown);
                        }
                    }
                    None => {
                        state.unknown = Registers::default();
                        state.joined = Joined::default();
                        state.regs.clear();
                        state.rest = Rest::Unknown;
                    }
                }
            }
            _ => {}
        }
    }

    fn solve(&self, blocks: &[Block], pads: &cfg::LandingPads) -> Vec<Option<State>> {
        self.solve_on(blocks, &cfg::Cfg::new(blocks, pads), &mut &*self)
    }

    /// [`Self::solve`] for the blocks that hold a statement that is `asked` about and those
    /// before them. Of the others the result tells nothing.
    fn solve_before(&self, blocks: &[Block], asked: impl Fn(&Stmt) -> bool) -> Vec<Option<State>> {
        let graph = cfg::Cfg::normal(blocks);
        let mut needed = vec![false; graph.len()];
        // Any block may follow a switch with cases its table does not show.
        let ends = |block: &Block| cfg::has_unknown_cases(block) || block.stmts.iter().any(&asked);
        let mut pending: Vec<usize> = (0..blocks.len())
            .filter(|block| ends(&blocks[*block]))
            .collect();
        while let Some(block) = pending.pop() {
            if !std::mem::replace(&mut needed[block], true) {
                pending.extend(&graph.predecessors[block]);
            }
        }
        let mut analysis = Needed {
            tracker: self,
            blocks: needed,
        };
        self.solve_on(blocks, &graph, &mut analysis)
    }

    /// A block only an exception or an unresolved jump reaches starts knowing
    /// nothing.
    fn solve_on<A: cfg::Forward<State = State>>(
        &self,
        blocks: &[Block],
        graph: &cfg::Cfg,
        analysis: &mut A,
    ) -> Vec<Option<State>> {
        let mut reached = graph.reached().to_vec();
        let mut starts = Vec::new();
        if !blocks.is_empty() {
            starts.push((0, State::entry()));
        }
        for block in (1..blocks.len()).rev() {
            if !std::mem::replace(&mut reached[block], true) {
                starts.push((block, State::unknown(Rest::Join(block as u32))));
                let mut pending = graph.successors[block].to_vec();
                while let Some(next) = pending.pop() {
                    if !std::mem::replace(&mut reached[next], true) {
                        pending.extend(&graph.successors[next]);
                    }
                }
            }
        }
        cfg::forward(analysis, blocks, graph, starts)
    }
}

/// The tracker on some of the blocks of a function.
struct Needed<'a> {
    tracker: &'a Tracker<'a>,
    blocks: Vec<bool>,
}

impl cfg::Forward for Needed<'_> {
    type State = State;

    fn step(&mut self, state: &mut State, at: cfg::Place, stmt: &Stmt) {
        if self.blocks[at.block] {
            cfg::Forward::step(&mut &*self.tracker, state, at, stmt);
        }
    }

    fn join(&self, known: &mut State, other: &State, block: usize) -> bool {
        self.blocks[block] && cfg::Forward::join(&self.tracker, known, other, block)
    }
}

impl Tracker<'_> {
    /// Gives `see` each statement that is `asked` about, its place, and what is known before
    /// it where `entries` holds as the blocks are entered.
    fn visit(
        &self,
        blocks: &[Block],
        entries: Vec<Option<State>>,
        asked: impl Fn(&Stmt) -> bool,
        mut see: impl FnMut((u32, u32), &State, &Stmt),
    ) {
        for (index, (block, state)) in blocks.iter().zip(entries).enumerate() {
            let last = block.stmts.iter().rposition(&asked);
            let (Some(last), Some(mut state)) = (last, state) else {
                continue;
            };
            for (position, stmt) in block.stmts[..=last].iter().enumerate() {
                let site = (index as u32, position as u32);
                if asked(stmt) {
                    see(site, &state, stmt);
                }
                self.step(&mut state, stmt, site);
            }
        }
    }
}

impl cfg::Forward for &Tracker<'_> {
    type State = State;

    fn step(&mut self, state: &mut State, at: cfg::Place, stmt: &Stmt) {
        Tracker::step(self, state, stmt, (at.block as u32, at.position as u32));
    }

    fn join(&self, known: &mut State, other: &State, block: usize) -> bool {
        known.join(other, block as u32, |value| self.on_stack(value))
    }
}

/// Constant indirect destinations proved from statements in the same block.
/// Unknown entry values prevent assumptions about unresolved incoming edges.
pub(crate) fn constant_branch_targets(blocks: &[Block], program: &Program) -> FxHashMap<u64, u64> {
    let image = program.image();
    let tracker = Tracker {
        program,
        sp: vlk_arch::arch::stack_pointer(image.isa),
        loads: Default::default(),
        constructors: false,
        returns: None,
    };
    let mut targets = FxHashMap::default();
    let jumps = |block: &Block| {
        let last = block.stmts.last();
        last.is_some_and(|stmt| matches!(stmt.kind, StmtKind::BrIndirect { .. }))
    };
    for (index, block) in blocks.iter().enumerate().filter(|(_, block)| jumps(block)) {
        let mut state = State::unknown(Rest::Unknown);
        for (position, stmt) in block.stmts.iter().enumerate() {
            let site = (index as u32, position as u32);
            if let StmtKind::BrIndirect { target, .. } = &stmt.kind
                && let Value::Const(target, _) = tracker.eval(&state, target, site, &mut 0)
            {
                targets.insert(block.start, target);
            }
            tracker.step(&mut state, stmt, site);
        }
    }
    targets
}

fn read_only_word(image: &Image, addr: u64) -> Option<u64> {
    let section = image.section_at(addr)?;
    if !section.read_only {
        return crate::lift::constant_data::constant(image, addr, pointer_bytes(image) as u8);
    }
    match image.read_pointer(addr) {
        Some(vlk_loader::loader::Pointer::Address(address)) => Some(address),
        _ => None,
    }
}

/// The size of the words of the virtual, interface and trait-object tables.
fn pointer_bytes(image: &Image) -> u64 {
    u64::from(vlk_arch::arch::pointer_bytes(image.isa))
}

fn is_code(image: &Image, word: Option<u64>) -> bool {
    word.is_some_and(|word| image.functions.contains_key(&word))
}

/// The address points of the C++ virtual tables that symbols or type
/// information name.
fn named_vtables(program: &Program) -> &BTreeSet<u64> {
    let image = program.image();
    program.facts().virtual_tables.named.get_or_init(|| {
        let w = pointer_bytes(image);
        let mut found: BTreeSet<u64> = image
            .data_symbols
            .iter()
            .filter(|(_, name)| name.trim_start_matches('_').starts_with("ZTV"))
            .filter_map(|(addr, _)| addr.checked_add(2 * w))
            .filter(|point| read_only_word(image, *point).is_some())
            .collect();
        for class in image.classes() {
            for table in &class.vtables {
                found.insert(table.address);
            }
        }
        found
    })
}

/// The address points of the C++ virtual tables: those named, else where
/// code takes the address of words of code after the offset to the
/// object's top and the type information.
fn vtables(program: &Program) -> &BTreeSet<u64> {
    let image = program.image();
    program.facts().virtual_tables.points.get_or_init(|| {
        let w = pointer_bytes(image);
        let mut found = named_vtables(program).clone();
        if found.is_empty() && !image.go {
            let addressed = program
                .facts()
                .addressed
                .get_or_init(|| super::jump_table::referenced_addresses(image));
            found.extend(addressed.iter().copied().filter(|point| {
                let word = |offset: u64| read_only_word(image, point.wrapping_sub(offset));
                let shift = 64 - 8 * w;
                is_code(image, read_only_word(image, *point))
                    && word(2 * w).is_some_and(|top| {
                        (-0x1_0000..=0).contains(&(((top << shift) as i64) >> shift))
                    })
                    && word(w).is_some_and(|info| {
                        info == 0 || image.section_at(info).is_some_and(|s| !s.executable)
                    })
            }));
        }
        found
    })
}

/// The functions slot `slot` holds in the C++ tables long enough to have
/// it, the smallest first.
fn slot_functions(program: &Program, slot: u64) -> std::sync::Arc<[u64]> {
    program
        .facts()
        .virtual_tables
        .slots
        .get_or(slot, || find_slot_functions(program, slot).into())
}

/// The address points of [`vtables`], each with the end of the functions and null words
/// that follow it.
fn table_extents(program: &Program) -> &[(u64, u64)] {
    let image = program.image();
    program.facts().virtual_tables.extents.get_or_init(|| {
        let w = pointer_bytes(image);
        // Tables that overlap end together, unless their words do not line up.
        let mut ends = vec![0; w as usize];
        let extents = vtables(program).iter().map(|&point| {
            let end = &mut ends[(point % w) as usize];
            if *end <= point {
                *end = point;
                while read_only_word(image, *end)
                    .is_some_and(|word| word == 0 || image.functions.contains_key(&word))
                {
                    *end += w;
                }
            }
            (point, *end)
        });
        extents.collect()
    })
}

fn find_slot_functions(program: &Program, slot: u64) -> Vec<u64> {
    let image = program.image();
    let w = pointer_bytes(image);
    let mut found: Vec<u64> = table_extents(program)
        .iter()
        .map(|(point, end)| (point + w * slot, *end))
        .filter(|(at, end)| at < end)
        .filter_map(|(at, _)| read_only_word(image, at))
        .filter(|word| image.functions.contains_key(word))
        .collect();
    found.sort_unstable();
    found.dedup();
    found.sort_by_key(|function| {
        image.functions[function]
            .size
            .unwrap_or(super::UNKNOWN_SIZE)
    });
    found
}

const MAX_CANDIDATES: usize = 4;

/// What the call read its target from. `go` is whether the calling code is
/// Go, whose function values and interface tables only Go code calls
/// through.
fn via(program: &Program, from: Option<(u64, u64)>, go: bool) -> Via {
    let image = program.image();
    let make = |table, slot| Via {
        table,
        slot,
        candidates: Vec::new(),
        class: None,
    };
    let Some((table, offset)) = from else {
        return make(Table::Register, 0);
    };
    let word = |at: u64| read_only_word(image, table.wrapping_add(at));
    let data = |word: Option<u64>| {
        word.is_some_and(|word| image.section_at(word).is_some_and(|s| !s.executable))
    };
    let w = pointer_bytes(image);
    if vtables(program).contains(&table) && offset % w == 0 {
        return make(Table::Vtable, offset / w);
    }
    // Go's interface table and Rust's trait-object table start with three words:
    // the interface and type, then the hash; the drop function, size and alignment.
    let method = offset >= 3 * w && offset % w == 0;
    if go {
        if offset == 0 {
            return make(Table::FuncValue, 0);
        }
        if method && data(word(0)) && data(word(w)) {
            return make(Table::Itab, (offset - 3 * w) / w);
        }
    } else if method
        && word(0).is_some_and(|drop| drop == 0 || image.functions.contains_key(&drop))
        && word(w).is_some_and(|size| size < 1 << 32 && !image.functions.contains_key(&size))
        && word(2 * w).is_some_and(|align| align.is_power_of_two() && align <= 1 << 16)
    {
        return make(Table::TraitObject, (offset - 3 * w) / w);
    }
    make(Table::Pointer, table.wrapping_add(offset))
}

fn installed_table(program: &Program, addr: u64) -> Option<u64> {
    program
        .facts()
        .installs
        .get_or(addr, || find_installed_table(program, addr))
}

/// Constructors are short; longer functions are not looked into.
const MAX_ANALYZED_FUNCTION_SIZE: u64 = 512;

fn find_installed_table(program: &Program, addr: u64) -> Option<u64> {
    let image = program.image();
    let function = image.functions.get(&addr)?;
    let size = function
        .size
        .filter(|size| *size <= MAX_ANALYZED_FUNCTION_SIZE)?;
    let unknown = |_| Summary::default();
    let blocks = crate::analysis::lifts::lift_shared(program, addr, size, &unknown).ok()?;
    let value = crate::lift::convention_of(program, addr)
        .arguments()
        .first()?;
    let first = *value;
    let tracker = Tracker {
        program,
        sp: vlk_arch::arch::stack_pointer(image.isa),
        loads: Default::default(),
        constructors: false,
        returns: None,
    };
    let entry = tracker.solve(&blocks, &[]);
    let mut table = None;
    for (index, block) in blocks.iter().enumerate() {
        let Some(mut state) = entry[index].clone() else {
            continue;
        };
        for (position, stmt) in block.stmts.iter().enumerate() {
            if let StmtKind::Ret { .. } = &stmt.kind {
                let left = state.memory.get((
                    Value::Sym(Base::Entry(first), 0),
                    vlk_arch::arch::pointer_bytes(image.isa),
                ));
                match (left, table) {
                    (Some(Value::Const(left, _)), None) if vtables(program).contains(&left) => {
                        table = Some(left)
                    }
                    (Some(Value::Const(left, _)), Some(table)) if left == table => {}
                    _ => return None,
                }
            }
            tracker.step(&mut state, stmt, (index as u32, position as u32));
        }
    }
    table
}

fn returned_by(program: &Program, addr: u64) -> Option<u64> {
    let image = program.image();
    let function = image.functions.get(&addr)?;
    if function.size_estimated {
        return None;
    }
    let size = function
        .size
        .filter(|size| *size != 0 && *size <= MAX_ANALYZED_FUNCTION_SIZE)?;
    let end = addr.checked_add(size)?;
    let convention = crate::lift::convention_of(program, addr);
    if !matches!(
        convention,
        Convention::SysV
            | Convention::Win64
            | Convention::Aapcs64
            | Convention::AppleArm64
            | Convention::WindowsArm64
            | Convention::Lp64
            | Convention::N64
            | Convention::GoAmd64
            | Convention::GoArm64
    ) {
        return None;
    }
    let value = convention.results().first()?;
    let primary = *value;
    let blocks =
        crate::analysis::lifts::lift_shared(program, addr, size, &|_| Default::default()).ok()?;
    returned_from(program, addr, end, primary, &blocks)
}

fn returned_from(
    program: &Program,
    addr: u64,
    end: u64,
    primary: RegisterIndex,
    blocks: &[Block],
) -> Option<u64> {
    let image = program.image();
    let first = blocks.first()?;
    if first.start != addr
        || !closed_normal_flow(blocks, Edges::Forward)
        || blocks.iter().any(|block| {
            block.start < addr
                || block.start >= end
                || block.stmts.iter().any(|stmt| {
                    matches!(
                        &stmt.kind,
                        StmtKind::Call(_)
                            | StmtKind::Store { .. }
                            | StmtKind::Machine { .. }
                            | StmtKind::Unsupported { .. }
                    )
                })
        })
    {
        return None;
    }
    let tracker = Tracker {
        program,
        sp: vlk_arch::arch::stack_pointer(image.isa),
        loads: Default::default(),
        constructors: false,
        returns: None,
    };
    let entry = tracker.solve(blocks, &[]);
    let mut returned = None;
    for (index, block) in blocks.iter().enumerate() {
        let mut state = entry[index].clone()?;
        for (position, stmt) in block.stmts.iter().enumerate() {
            if matches!(&stmt.kind, StmtKind::Ret { .. }) {
                match (state.reg(primary), returned) {
                    (Value::Const(value, _), None)
                        if image.functions.contains_key(&value)
                            || image
                                .section_at(value)
                                .is_some_and(|section| section.read_only) =>
                    {
                        returned = Some(value);
                    }
                    (Value::Const(value, _), Some(known)) if value == known => {}
                    _ => return None,
                }
            }
            tracker.step(&mut state, stmt, (index as u32, position as u32));
        }
    }
    returned
}

#[derive(PartialEq)]
pub(super) enum Edges {
    Forward,
    Any,
}

/// Whether every way through `blocks`, which ascend, stays in them until it returns or
/// traps, by no more than `edges`.
pub(super) fn closed_normal_flow(blocks: &[Block], edges: Edges) -> bool {
    !blocks.is_empty()
        && blocks.is_sorted_by(|one, next| one.start < next.start)
        && blocks.iter().enumerate().all(|(index, block)| {
            let runs_on = index + 1 < blocks.len();
            let Some((last, prefix)) = block.stmts.split_last() else {
                return runs_on;
            };
            if prefix.iter().any(|stmt| {
                matches!(
                    &stmt.kind,
                    StmtKind::Brif { .. }
                        | StmtKind::BrifFlags { .. }
                        | StmtKind::Br { .. }
                        | StmtKind::BrIndirect { .. }
                        | StmtKind::Switch { .. }
                        | StmtKind::Ret { .. }
                        | StmtKind::Trap(_)
                        | StmtKind::ExceptionReturn
                )
            }) {
                return false;
            }
            let known = |target| {
                blocks
                    .binary_search_by_key(&target, |block| block.start)
                    .is_ok_and(|next| edges == Edges::Any || next > index)
            };
            match &last.kind {
                StmtKind::Ret { .. } | StmtKind::Trap(_) | StmtKind::ExceptionReturn => true,
                StmtKind::Br { target, .. } => known(*target),
                StmtKind::Brif { target, .. } | StmtKind::BrifFlags { target, .. } => {
                    known(*target) && runs_on
                }
                StmtKind::Switch {
                    cases,
                    default: Some(default),
                    ..
                } => known(*default) && cases.iter().all(|(_, target)| known(*target)),
                StmtKind::Assign { .. }
                | StmtKind::Store { .. }
                | StmtKind::Call(_)
                | StmtKind::Machine { .. }
                | StmtKind::Unsupported { .. } => runs_on,
                _ => false,
            }
        })
}

/// Finds where the calls in `blocks` through registers and memory go, and completes those by
/// what `summaries` tells of the functions they reach.
pub(crate) fn resolve(
    blocks: &mut [Block],
    pads: &[(u64, Vec<(u64, u64)>)],
    program: &Program,
    summaries: Summaries<'_>,
) {
    let image = program.image();
    let indirect = |stmt: &Stmt| {
        matches!(stmt.call(), Some(Call { target: None, through: Some(through), convention, .. })
            if !convention.is_system_call()
                && vlk_prototypes::prototypes::import_name(image, through).is_none())
    };
    if !blocks.iter().flat_map(|block| &block.stmts).any(indirect) {
        return;
    }
    let tracker = Tracker {
        program,
        sp: vlk_arch::arch::stack_pointer(image.isa),
        loads: Default::default(),
        constructors: !vtables(program).is_empty(),
        returns: (pads.is_empty() && closed_normal_flow(blocks, Edges::Any)).then(Default::default),
    };
    let types = if image.classes().is_empty() {
        None
    } else {
        blocks.first().and_then(|block| {
            vlk_loader::loader::dwarf::virtual_calls::function_types(image, block.start)
        })
    };
    let entries = tracker.solve(blocks, pads);
    let mut decisions = Vec::new();
    tracker.visit(blocks, entries, indirect, |site, state, stmt| {
        if let Some(through) = stmt.call().and_then(|call| call.through.as_ref())
            && let Some(decision) =
                decide(&tracker, state, through, site, types.as_deref(), summaries)
        {
            decisions.push((site.0 as usize, site.1 as usize, decision));
        }
    });
    let go = blocks
        .first()
        .is_some_and(|block| image.go_code(block.start));
    for (index, position, decision) in decisions.into_iter().rev() {
        let stmts = &mut blocks[index].stmts;
        let Some(Call {
            kind,
            through: Some(through),
            convention,
            args,
            floats_named,
            ..
        }) = stmts[position].call()
        else {
            continue;
        };
        let (kind, convention) = (*kind, *convention);
        let through = through.clone();
        let at = stmts[position].at;
        // The arguments the lifter placed are the call's, whichever
        // function it reaches.
        let placed = args.clone().map(|args| (args, *floats_named));
        let keep_placed = |call: &mut Stmt| {
            if let (
                Some((placed, named)),
                Some(Call {
                    args, floats_named, ..
                }),
            ) = (&placed, call.call_mut())
            {
                *args = Some(placed.clone());
                *floats_named = *named;
            }
        };
        match decision {
            Decision::Direct(target, found) => {
                let mut call = crate::lift::call(kind, program, summaries, Some(target), target);
                keep_placed(&mut call);
                call.at = at;
                if let Some(Call {
                    via,
                    result_address_known,
                    ..
                }) = call.call_mut()
                {
                    *via = Some(Box::new(self::via(program, found, go)));
                    *result_address_known = convention.indirect_result().is_some()
                        && !summaries(target).indirect_result;
                }
                stmts[position] = call;
                // A tail call's results go to this function's caller.
                if kind == vlk_types::types::CallKind::Invoke {
                    let results = crate::lift::stored_stack_results(program, summaries, target);
                    stmts.splice(position + 1..position + 1, results);
                    if summaries(target).noreturn {
                        stmts.truncate(position + 1);
                        stmts.push(Stmt::trap());
                    }
                }
                remove_call_target_assignments(stmts, position, &through);
            }
            Decision::Import(slot) => {
                let imported = Expr::Load {
                    addr: Box::new(Expr::address(slot)),
                    width: vlk_arch::arch::pointer_bytes(image.isa),
                    signed: false,
                };
                let mut call = crate::lift::call_through_as(kind, image, imported, convention);
                keep_placed(&mut call);
                call.at = at;
                stmts[position] = call;
                remove_call_target_assignments(stmts, position, &through);
            }
            Decision::Slot(found) => {
                // A variable may come to hold a function that takes more than its first.
                let arity = (found.table != Table::Variable)
                    .then_some(&found.candidates)
                    .and_then(|candidates| common_arity(program, summaries, candidates));
                if let Some(Call {
                    via,
                    args,
                    convention,
                    ..
                }) = stmts[position].call_mut()
                {
                    if args.is_none() && arity.is_some() {
                        *args = crate::lift::arguments(kind, *convention, image.isa, arity, 0);
                    }
                    *via = Some(Box::new(found));
                }
            }
        }
    }
    if let Some(start) = blocks.first().map(|block| block.start) {
        let convention = crate::lift::convention_of(program, start);
        crate::lift::count_further_arguments(program, summaries, convention, blocks);
    }
}

/// Gives `found` what is known of where each statement of `blocks` goes for which `through`
/// has an expression, by its block and position.
fn trace(
    program: &Program,
    blocks: &[Block],
    through: fn(&Stmt) -> Option<&Expr>,
    mut found: impl FnMut((usize, usize), &Tracker<'_>, Value),
) {
    if !blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| through(stmt).is_some())
    {
        return;
    }
    let tracker = Tracker {
        program,
        sp: vlk_arch::arch::stack_pointer(program.image().isa),
        loads: Default::default(),
        constructors: false,
        returns: None,
    };
    let asked = |stmt: &Stmt| through(stmt).is_some();
    let entries = tracker.solve_before(blocks, asked);
    tracker.visit(blocks, entries, asked, |site, state, stmt| {
        if let Some(through) = through(stmt) {
            let value = tracker.eval(state, through, site, &mut 0);
            found((site.0 as usize, site.1 as usize), &tracker, value);
        }
    });
}

/// Where the calls through registers in `blocks` go that reach a known function or an
/// import, named by its slot, by the block and the position of the call.
pub(super) fn register_calls(
    program: &Program,
    blocks: &[Block],
) -> FxHashMap<(usize, usize), u64> {
    let image = program.image();
    fn through_register(stmt: &Stmt) -> Option<&Expr> {
        match &stmt.kind {
            StmtKind::Call(call)
                if let Call {
                    target: None,
                    through: Some(through),
                    ..
                } = &**call =>
            {
                matches!(vlk_ir::ir::visit::untruncated(through), Expr::Reg { .. })
                    .then_some(through)
            }
            _ => None,
        }
    }
    let mut targets = FxHashMap::default();
    trace(program, blocks, through_register, |at, _, value| {
        let target = match value {
            Value::Import(slot) => Some(slot),
            Value::Const(target, _) => Some(image.code_address(target))
                .filter(|target| image.functions.contains_key(target)),
            _ => None,
        };
        targets.extend(target.map(|target| (at, target)));
    });
    targets
}

/// Where a function finds the pointer it calls through: the loads that lead there, the last
/// first, from an address or a value it was given.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Pointer {
    from: Value,
    offsets: Vec<u64>,
}

impl Pointer {
    /// The variable that holds it.
    pub(super) fn variable(&self) -> Option<u64> {
        match (self.from, self.offsets.as_slice()) {
            (Value::Const(address, _), [0]) => Some(address),
            _ => None,
        }
    }

    /// The register the function was given what leads to it in.
    pub(super) fn parameter(&self) -> Option<RegisterIndex> {
        match self.from {
            Value::Sym(Base::Entry(register), _) => Some(register),
            _ => None,
        }
    }
}

/// Where each call in `blocks` through a pointer finds it, by its block and position.
pub(super) fn pointers(program: &Program, blocks: &[Block]) -> FxHashMap<(usize, usize), Pointer> {
    /// More loads than this lead to no structure two calls would share.
    const LONGEST: usize = 8;
    fn through(stmt: &Stmt) -> Option<&Expr> {
        stmt.call()
            .filter(|call| call.target.is_none())?
            .through
            .as_ref()
    }
    let mut found = FxHashMap::default();
    trace(program, blocks, through, |at, tracker, mut value| {
        let loads = tracker.loads.borrow();
        let mut offsets = Vec::new();
        while let Value::Sym(base, offset) = value
            && offsets.len() < LONGEST
        {
            offsets.push(offset);
            let Some(from) = loads.get(&base) else {
                value = Value::Sym(base, 0);
                break;
            };
            value = *from;
        }
        if !offsets.is_empty() && !matches!(value, Value::Unknown | Value::Import(_)) {
            let from = value.key();
            found.insert(at, Pointer { from, offsets });
        }
    });
    found
}

/// The variable the value `name` was loaded from and the function it holds as the program
/// starts.
fn held_first(tracker: &Tracker<'_>, name: Base) -> Option<(u64, u64)> {
    let image = tracker.program.image();
    let Some(Value::Const(slot, _)) = tracker.loads.borrow().get(&name).copied() else {
        return None;
    };
    let Some(vlk_loader::loader::Pointer::Address(first)) = image.read_pointer(slot) else {
        return None;
    };
    let first = image.code_address(first);
    image
        .functions
        .contains_key(&first)
        .then_some((slot, first))
}

/// Where a call goes that names neither its target nor an argument.
fn unnamed(stmt: &Stmt) -> Option<&Expr> {
    match &stmt.kind {
        StmtKind::Call(call)
            if let Call {
                target: None,
                through: Some(through),
                args: None,
                convention,
                ..
            } = &**call
                && !convention.arguments().is_empty() =>
        {
            Some(through)
        }
        _ => None,
    }
}

/// Whether [`taken_by_first`] may tell of `stmt`.
pub(super) fn calls_unnamed(stmt: &Stmt) -> bool {
    unnamed(stmt).is_some()
}

/// The functions that the variables hold first through which calls in `blocks` go that name
/// no argument.
pub(super) fn held_first_by_called(program: &Program, blocks: &[Block]) -> Vec<u64> {
    let mut found = Vec::new();
    trace(program, blocks, unnamed, |_, tracker, value| {
        if let Value::Sym(name, 0) = value {
            found.extend(held_first(tracker, name).map(|(_, first)| first));
        }
    });
    found
}

/// How many arguments the function takes that a variable holds first, for each call in
/// `blocks` through one that names none, by its block and position.
pub(super) fn taken_by_first(
    program: &Program,
    summaries: Summaries<'_>,
    blocks: &[Block],
) -> FxHashMap<(usize, usize), usize> {
    let mut found = FxHashMap::default();
    trace(program, blocks, unnamed, |at, tracker, value| {
        if let Value::Sym(name, 0) = value
            && let Some((_, first)) = held_first(tracker, name)
            && let Some(count) = common_arity(program, summaries, &[first])
            && count != 0
        {
            found.insert(at, count);
        }
    });
    found
}

fn common_arity(program: &Program, summaries: Summaries<'_>, candidates: &[u64]) -> Option<usize> {
    let mut arity = None;
    for candidate in candidates {
        let arguments = summaries(*candidate).arguments?;
        let registers = crate::lift::convention_of(program, *candidate).arguments();
        let found = arguments.count_in(registers);
        if arguments.further.is_some()
            || arguments.values.len() != found
            || arity.is_some_and(|known| known != found)
        {
            return None;
        }
        arity = Some(found);
    }
    arity
}

/// Drops the assignments that only computed the address of a call now direct, when
/// nothing else reads them. A call that does not name its arguments reads every argument
/// register, but the one that held its target is no argument.
fn remove_call_target_assignments(stmts: &mut Vec<Stmt>, mut position: usize, through: &Expr) {
    let reads = |expr: &Expr| {
        let mut registers = FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(expr, &mut registers);
        registers
    };
    let unnamed = matches!(stmts[position].call(), Some(Call { args: None, .. }));
    let target = match vlk_ir::ir::visit::untruncated(through) {
        Expr::Reg { index, .. } if unnamed => Some(*index),
        _ => None,
    };
    // Each register with the statement that read it, before which its value was assigned: one
    // the function restores in between is assigned again after it.
    let mut pending: Vec<(RegisterIndex, usize)> = reads(through)
        .into_iter()
        .map(|register| (register, position))
        .collect();
    while let Some((register, reader)) = pending.pop() {
        let writes = |stmt: &Stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register);
        let Some(at) = stmts[..reader].iter().rposition(writes) else {
            continue;
        };
        let StmtKind::Assign { value, .. } = &stmts[at].kind else {
            continue;
        };
        let read = (at + 1..stmts.len()).find_map(|later| {
            let stmt = &stmts[later];
            let read = (later != position || target != Some(register))
                && vlk_ir::ir::visit::statement_reads_register(stmt, register);
            (read || writes(stmt)).then_some(read)
        });
        let returns = matches!(
            stmts.last().map(|stmt| &stmt.kind),
            Some(StmtKind::Ret { .. } | StmtKind::Trap(_) | StmtKind::ExceptionReturn)
        );
        if read.unwrap_or(!returns) {
            continue;
        }
        let further = reads(value);
        stmts.remove(at);
        position -= 1;
        for (_, reader) in &mut pending {
            *reader -= usize::from(*reader > at);
        }
        pending.extend(further.into_iter().map(|register| (register, at)));
    }
}

/// The type of the parameter `types` declares and its convention passes in `register`.
fn declared_in(
    types: &vlk_loader::loader::dwarf::FunctionTypes,
    register: RegisterIndex,
) -> Option<&CType> {
    let places = crate::conventions::declared::places(types, types.abi.ok()?).ok()?;
    let position = places.arguments.iter().position(|value| {
        matches!(&value.passing, Passing::Direct(pieces)
            if matches!(pieces.as_slice(), [piece]
                if piece.location == AbiLocation::Register(register)))
    })?;
    types.params.get(position)?.1.as_ref()
}

fn decide(
    tracker: &Tracker<'_>,
    state: &State,
    through: &Expr,
    site: (u32, u32),
    types: Option<&vlk_loader::loader::dwarf::FunctionTypes>,
    summaries: Summaries<'_>,
) -> Option<Decision> {
    let program = tracker.program;
    let image = program.image();
    let mut loads = 0;
    match tracker.eval(state, through, site, &mut loads) {
        Value::Const(target, from) if image.functions.contains_key(&image.code_address(target)) => {
            Some(Decision::Direct(image.code_address(target), from))
        }
        Value::Import(slot) => Some(Decision::Import(slot)),
        Value::Sym(name, 0) if let Some((slot, first)) = held_first(tracker, name) => {
            Some(Decision::Slot(Via {
                table: Table::Variable,
                slot,
                candidates: vec![first],
                class: None,
            }))
        }
        Value::Sym(name @ Base::Def(..), 0) if !vtables(program).is_empty() => {
            let loaded = tracker.loads.borrow();
            let Some(Value::Sym(table @ Base::Def(..), offset)) = loaded.get(&name).copied() else {
                return None;
            };
            let w = pointer_bytes(image);
            if offset % w != 0 || !matches!(loaded.get(&table), Some(Value::Sym(_, 0))) {
                return None;
            }
            let slot = offset / w;
            let functions = slot_functions(program, slot);
            let mut candidates: Vec<u64>;
            let mut class = None;
            // The handler a pure virtual slot holds does not return.
            let returns = |candidate: &u64| !summaries(*candidate).noreturn;
            if let Some(Value::Sym(Base::Entry(register), 0)) = loaded.get(&table)
                && let Some(types) = types
                && let Some(ty) = declared_in(types, *register)
                && let Some(name) = ty.pointee_struct()
                && image.classes().index(name).is_some()
            {
                class = Some(name.to_owned());
                let targets = image.classes().virtual_targets(name, slot);
                candidates = functions
                    .iter()
                    .copied()
                    .filter(|candidate| targets.contains(candidate))
                    .collect();
                candidates.sort_unstable();
                candidates.retain(returns);
            } else {
                // A call with more candidates than that names none, so the
                // rest need not be summarized once one too many returns.
                // Which ones return does not depend on the order they are
                // asked in: those summarized already go first, then the
                // smallest, whose summaries tend to reach the fewest functions.
                let mut unknown = Vec::new();
                let known = functions.iter().copied().filter(|candidate| {
                    let known = program.facts().summaries.contains(*candidate);
                    if !known {
                        unknown.push(*candidate);
                    }
                    known
                });
                candidates = known.filter(returns).take(MAX_CANDIDATES + 1).collect();
                let left = MAX_CANDIDATES + 1 - candidates.len();
                candidates.extend(unknown.into_iter().filter(returns).take(left));
                if candidates.len() > MAX_CANDIDATES {
                    candidates.clear();
                }
                candidates.sort_unstable();
            }
            Some(Decision::Slot(Via {
                table: Table::Vtable,
                slot,
                candidates,
                class,
            }))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests;
