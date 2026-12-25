//! A value passed in memory, through a pointer in a register or in the
//! caller's stack arguments, is read and written through a variable that
//! holds its address, set as the function's first statements.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::memory::address;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_types::types::Extension;

#[derive(Clone, Copy)]
pub enum Source {
    Register(RegisterIndex),
    Stack(i64),
    /// The address is in the stack slot there.
    StackAddress(i64),
}

pub struct Object {
    /// Where in the named C object this memory starts: a value split
    /// between registers and the stack has only its tail here.
    pub offset: u64,
    pub size: u64,
    pub source: Source,
    pub output: bool,
    pub defined_bits: Vec<(u64, u64)>,
    /// How the caller fills the rest of the word a narrower value on the
    /// stack is passed in.
    pub extension: Option<Extension>,
}

/// The variable that holds an object's address.
#[derive(Clone)]
pub struct Binding {
    pub register: RegisterIndex,
    pub offset: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Origin {
    /// `offset` bytes into object `index`. On a 32-bit target `wrap` is the
    /// offset at which the address was last cut to 32 bits: the address is
    /// then the object's start plus `wrap` modulo 2^32, plus the rest.
    Object {
        index: usize,
        offset: i64,
        wrap: Option<i64>,
    },
    Stack(i64),
    Unknown,
}

impl Origin {
    /// The origin of the address cut to 32 bits.
    fn truncated(self) -> Self {
        match self {
            Self::Object {
                index,
                offset,
                wrap,
            } if wrap.is_some_and(|wrap| wrap != offset) || (wrap.is_none() && offset != 0) => {
                Self::Object {
                    index,
                    offset,
                    wrap: Some(offset),
                }
            }
            origin => origin,
        }
    }
}

/// The origin of each register's value, and of each address the function
/// keeps in a slot of its own frame, by the slot's offset. On a 32-bit
/// target an address is the same with its upper bits cleared.
#[derive(Clone, PartialEq, Eq)]
struct State {
    origins: BTreeMap<RegisterIndex, Origin>,
    slots: BTreeMap<i64, Origin>,
    narrow: bool,
}

impl State {
    fn pointer_bytes(&self) -> u8 {
        if self.narrow { 4 } else { 8 }
    }

    /// Forgets the slots a store of `width` bytes at `offset` overlaps.
    fn overwrite(&mut self, offset: i64, width: u8) {
        let bytes = i64::from(self.pointer_bytes());
        self.slots
            .retain(|slot, _| *slot + bytes <= offset || offset + i64::from(width) <= *slot);
    }

    /// The slot a load of `width` bytes at `addr` reads whole.
    fn slot(&self, addr: &Expr, width: u8) -> Option<Origin> {
        match origin(addr, self) {
            Some(Origin::Stack(offset)) if width == self.pointer_bytes() => {
                self.slots.get(&offset).copied()
            }
            _ => None,
        }
    }

    /// Whether a load of `width` bytes at `addr` reads part of a slot.
    fn reads_part_of_slot(&self, addr: &Expr, width: u8) -> bool {
        let Some(Origin::Stack(offset)) = origin(addr, self) else {
            return false;
        };
        let bytes = i64::from(self.pointer_bytes());
        self.slots
            .keys()
            .any(|slot| *slot < offset + i64::from(width) && offset < *slot + bytes)
    }
}

impl std::ops::Deref for State {
    type Target = BTreeMap<RegisterIndex, Origin>;

    fn deref(&self) -> &Self::Target {
        &self.origins
    }
}

impl std::ops::DerefMut for State {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.origins
    }
}

pub fn prepare(ir: &mut FunctionIr, objects: &[Object]) -> Option<Vec<Binding>> {
    if objects.is_empty() {
        return Some(Vec::new());
    }
    let (bindings, spilled) = crate::observer::checked("passes::abi_objects::prepare", ir, |ir| {
        prepare_inner(ir, objects)
    })?;
    if spilled {
        super::frame::drop_dead_frame_stores(ir);
    }
    Some(bindings)
}

/// The bindings, and whether an address is kept in the frame.
fn prepare_inner(ir: &mut FunctionIr, objects: &[Object]) -> Option<(Vec<Binding>, bool)> {
    if ir.code.blocks.is_empty() || !ir.code.landing_pads.is_empty() {
        return None;
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let mut entry = State {
        origins: BTreeMap::new(),
        slots: BTreeMap::new(),
        narrow: vlk_arch::arch::pointer_bytes(ir.isa) == 4,
    };
    entry.insert(sp, Origin::Stack(0));
    for (index, object) in objects.iter().enumerate() {
        if object.size == 0 || object.size > i64::MAX as u64 {
            return None;
        }
        if let Source::Register(register) = object.source
            && (register == sp
                || entry
                    .insert(
                        register,
                        Origin::Object {
                            index,
                            offset: 0,
                            wrap: None,
                        },
                    )
                    .is_some())
        {
            return None;
        }
        if let Source::StackAddress(slot) = object.source {
            let start = Origin::Object {
                index,
                offset: 0,
                wrap: None,
            };
            if entry.slots.insert(slot, start).is_some() {
                return None;
            }
        }
        if let Source::Stack(offset) = object.source {
            let Some(end) = offset.checked_add(object.size as i64) else {
                return None;
            };
            if objects[..index].iter().any(|other| match other.source {
                Source::Stack(start) => {
                    start < end && offset < start.saturating_add(other.size as i64)
                }
                Source::Register(_) | Source::StackAddress(_) => false,
            }) {
                return None;
            }
        }
    }
    for (variable, register) in &ir.code.variable_registers {
        if entry.contains_key(register) && !entry.contains_key(variable) {
            entry.insert(*variable, Origin::Unknown);
        }
    }
    let Some(entries) = block_entries(ir, &entry) else {
        return None;
    };
    narrow_loads(ir, objects, &entries, &entry);
    let Some(_) = validate_object_initialization(ir, objects, &entries, &entry) else {
        return None;
    };
    let mut variables = ir.unused_variables();
    let bindings: Vec<Binding> = objects
        .iter()
        .map(|object| {
            Some(Binding {
                register: variables.next()?,
                offset: object.offset,
            })
        })
        .collect::<Option<_>>()?;
    let mut rewritten = Vec::new();
    let mut spilled = false;
    for (index, block) in ir.code.blocks.iter().enumerate() {
        let mut state = entries[index].clone().unwrap_or_else(|| entry.clone());
        let mut stmts = Vec::new();
        for original in &block.stmts {
            let mut stmt = original.clone();
            match rewrite_statement(&mut stmt, &state, sp, objects, &bindings)? {
                Rewritten::Kept => stmts.push(stmt),
                Rewritten::Spill => {
                    spilled = true;
                    stmts.push(stmt);
                }
                Rewritten::Gone => {}
            }
            transfer(original, &mut state);
        }
        rewritten.push(stmts);
    }
    for (block, stmts) in ir.code.blocks.iter_mut().zip(rewritten) {
        block.stmts = stmts;
    }
    let pointer = vlk_arch::arch::pointer_bits(ir.isa);
    let entry_stmts = bindings.iter().zip(objects).map(|(binding, object)| {
        Stmt::assign(
            RegRef {
                index: binding.register,
                width: 64,
            },
            match object.source {
                Source::Register(register) => Expr::reg(register, pointer),
                Source::Stack(offset) => address(sp, offset),
                Source::StackAddress(slot) => Expr::Load {
                    addr: Box::new(address(sp, slot)),
                    width: pointer / 8,
                    signed: false,
                },
            },
        )
    });
    ir.code.blocks[0].stmts.splice(0..0, entry_stmts);
    Some((bindings, spilled))
}

/// Reads a narrow value from its own bytes where the body reads the whole
/// word the caller extended it to.
fn narrow_loads(ir: &mut FunctionIr, objects: &[Object], entries: &[Option<State>], entry: &State) {
    fn narrow(expr: &mut Expr, state: &State, words: &[(i64, i64, u8, bool)]) {
        if let Expr::Load {
            addr,
            width: width @ 8,
            signed,
        } = expr
            && let Some(Origin::Stack(at)) = origin(addr, state)
            && let Some(&(_, start, size, extended)) = words.iter().find(|word| word.0 == at)
        {
            if start != at {
                let below = std::mem::replace(addr.as_mut(), Expr::number(0));
                **addr = Expr::bin(BinOp::Add, below, Expr::number((start - at) as u64));
            }
            *width = size;
            *signed = extended;
            return;
        }
        for child in vlk_ir::ir::visit::children_mut(expr) {
            narrow(child, state, words);
        }
    }
    let words: Vec<_> = objects
        .iter()
        .filter_map(|object| {
            let (extension, Source::Stack(start)) = (object.extension?, object.source) else {
                return None;
            };
            Some((
                start.div_euclid(8) * 8,
                start,
                object.size as u8,
                extension.signed,
            ))
        })
        .collect();
    if words.is_empty() {
        return;
    }
    for (index, block) in ir.code.blocks.iter_mut().enumerate() {
        let mut state = entries[index].clone().unwrap_or_else(|| entry.clone());
        for stmt in &mut block.stmts {
            for value in stmt.operands_mut() {
                narrow(value, &state, &words);
            }
            transfer(stmt, &mut state);
        }
    }
}

fn block_entries(ir: &FunctionIr, entry: &State) -> Option<Vec<Option<State>>> {
    let successors = vlk_ir::ir::cfg::Cfg::of(ir).successors;
    let mut entries = vec![None; ir.code.blocks.len()];
    entries[0] = Some(entry.clone());
    let mut pending = VecDeque::from([0]);
    while let Some(index) = pending.pop_front() {
        let Some(mut state) = entries[index].clone() else {
            return None;
        };
        for stmt in &ir.code.blocks[index].stmts {
            if matches!(
                &stmt.kind,
                StmtKind::Unsupported { .. } | StmtKind::BrIndirect { .. }
            ) {
                return None;
            }
            transfer(stmt, &mut state);
        }
        for &successor in &successors[index] {
            let changed = match &mut entries[successor] {
                None => {
                    entries[successor] = Some(state.clone());
                    true
                }
                Some(existing) => {
                    let keys: BTreeSet<RegisterIndex> =
                        existing.keys().chain(state.keys()).copied().collect();
                    let mut changed = false;
                    for key in keys {
                        if existing.get(&key) != state.get(&key)
                            && existing.get(&key) != Some(&Origin::Unknown)
                        {
                            existing.insert(key, Origin::Unknown);
                            changed = true;
                        }
                    }
                    let slots: BTreeSet<i64> = existing
                        .slots
                        .keys()
                        .chain(state.slots.keys())
                        .copied()
                        .collect();
                    for slot in slots {
                        if existing.slots.get(&slot) != state.slots.get(&slot)
                            && existing.slots.get(&slot) != Some(&Origin::Unknown)
                        {
                            existing.slots.insert(slot, Origin::Unknown);
                            changed = true;
                        }
                    }
                    changed
                }
            };
            if changed && !pending.contains(&successor) {
                pending.push_back(successor);
            }
        }
    }
    Some(entries)
}

fn transfer(stmt: &Stmt, state: &mut State) {
    if let StmtKind::Call(_) = &stmt.kind {
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            state.remove(&register);
        });
        state.slots.clear();
        return;
    }
    if let StmtKind::Store {
        addr, value, width, ..
    } = &stmt.kind
    {
        match origin(addr, state) {
            Some(Origin::Stack(offset)) => {
                state.overwrite(offset, *width);
                if let Some(address) = origin(value, state)
                    && *width == state.pointer_bytes()
                    && offset
                        .checked_add(i64::from(*width))
                        .is_some_and(|end| end <= 0)
                {
                    let address = if state.narrow {
                        address.truncated()
                    } else {
                        address
                    };
                    state.slots.insert(offset, address);
                }
            }
            Some(Origin::Object { .. }) => {}
            // Memory elsewhere may be the frame where its address got out.
            _ => state.slots.clear(),
        }
        return;
    }
    if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
        let value = if dest.width == 64 {
            origin(value, state)
        } else if state.narrow && dest.width == 32 {
            origin(value, state).map(Origin::truncated)
        } else if vlk_ir::ir::visit::reads_any(value, |register| state.contains_key(&register)) {
            Some(Origin::Unknown)
        } else {
            None
        };
        match value {
            Some(value) => {
                state.insert(dest.index, value);
            }
            None => {
                state.remove(&dest.index);
            }
        }
    }
}

fn origin(expr: &Expr, state: &State) -> Option<Origin> {
    match expr {
        Expr::Reg { index, width: 64 } => state.get(index).copied(),
        Expr::Reg { index, width: 32 } if state.narrow => {
            state.get(index).copied().map(Origin::truncated)
        }
        Expr::Load { addr, width, .. } => state.slot(addr, *width),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if state.narrow && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => {
            origin(lhs, state).map(Origin::truncated)
        }
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (value, Expr::Const(offset, _)) | (Expr::Const(offset, _), value) => {
                let Some(base_origin) = origin(value, state) else {
                    return None;
                };
                offset_origin(base_origin, *offset as i64)
            }
            _ => None,
        },
        Expr::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
            ..
        } => match rhs.as_ref() {
            Expr::Const(offset, _) => {
                let Some(left_origin) = origin(lhs, state) else {
                    return None;
                };
                let Some(negated) = (*offset as i64).checked_neg() else {
                    return None;
                };
                offset_origin(left_origin, negated)
            }
            _ => None,
        },
        _ => None,
    }
}

fn offset_origin(value: Origin, offset: i64) -> Option<Origin> {
    Some(match value {
        Origin::Object {
            index,
            offset: base,
            wrap,
        } => Origin::Object {
            index,
            offset: base.checked_add(offset)?,
            wrap,
        },
        Origin::Stack(base) => {
            let Some(sum) = base.checked_add(offset) else {
                return None;
            };
            Origin::Stack(sum)
        }
        Origin::Unknown => Origin::Unknown,
    })
}

enum Rewritten {
    Kept,
    /// It stores an address to the frame.
    Spill,
    /// It copies an address, which each use now names.
    Gone,
}

fn rewrite_statement(
    stmt: &mut Stmt,
    state: &State,
    sp: RegisterIndex,
    objects: &[Object],
    bindings: &[Binding],
) -> Option<Rewritten> {
    match &mut stmt.kind {
        StmtKind::Assign { dest, value, .. } => {
            if let Some(address) = origin(value, state) {
                if !(dest.width == 64 || (state.narrow && dest.width == 32))
                    || address == Origin::Unknown
                {
                    return None;
                }
                if dest.index == sp {
                    return matches!(address, Origin::Stack(_)).then_some(Rewritten::Kept);
                }
                return Some(Rewritten::Gone);
            }
            let Some(_) = rewrite_value(value, state, sp, objects, bindings) else {
                return None;
            };
        }
        StmtKind::Store {
            addr, value, width, ..
        } => {
            if let Some(Origin::Stack(offset)) = origin(addr, state)
                && let Some(kept) = origin(value, state)
            {
                if *width != state.pointer_bytes()
                    || offset
                        .checked_add(i64::from(*width))
                        .is_none_or(|end| end > 0)
                {
                    return None;
                }
                *value = match kept {
                    Origin::Object { index, offset, .. } => {
                        address(bindings[index].register, offset)
                    }
                    Origin::Stack(offset) => address(sp, from_stack_pointer(offset, state, sp)?),
                    Origin::Unknown => return None,
                };
                rewrite_address(addr, *width, state, sp, objects, bindings)?;
                return Some(Rewritten::Spill);
            }
            let Some(_) = rewrite_address(addr, *width, state, sp, objects, bindings) else {
                return None;
            };
            let Some(_) = rewrite_value(value, state, sp, objects, bindings) else {
                return None;
            };
        }
        StmtKind::Ret { value, .. } => {
            if let Some(Origin::Object {
                index,
                offset: 0,
                wrap: None,
            }) = origin(value, state)
                && objects[index].output
            {
                *value = Expr::reg(bindings[index].register, 64);
            } else {
                let Some(_) = rewrite_value(value, state, sp, objects, bindings) else {
                    return None;
                };
            }
        }
        // A call may take the address of the frame or of an object.
        StmtKind::Call(Call {
            args: Some(args),
            through,
            ..
        }) => {
            for value in args.iter_mut().chain(through.as_mut()) {
                let Some(_) = rewrite_argument(value, state, sp, objects, bindings) else {
                    return None;
                };
            }
        }
        // One whose arguments are unknown may read any register.
        StmtKind::Call(Call { args: None, .. }) if state.keys().all(|register| *register == sp) => {
        }
        StmtKind::Call(_) | StmtKind::Unsupported { .. } | StmtKind::BrIndirect { .. } => {
            return None;
        }
        _ => {
            for value in stmt.operands_mut() {
                let Some(_) = rewrite_value(value, state, sp, objects, bindings) else {
                    return None;
                };
            }
        }
    }
    Some(Rewritten::Kept)
}

/// How far the byte `offset` bytes from where the stack pointer was on entry is from where
/// it is now.
fn from_stack_pointer(offset: i64, state: &State, sp: RegisterIndex) -> Option<i64> {
    match state.get(&sp) {
        Some(Origin::Stack(moved)) => offset.checked_sub(*moved),
        _ => None,
    }
}

fn rewrite_argument(
    expr: &mut Expr,
    state: &State,
    sp: RegisterIndex,
    objects: &[Object],
    bindings: &[Binding],
) -> Option<()> {
    if let Some(Origin::Stack(offset)) = origin(expr, state)
        && offset < 0
    {
        *expr = address(sp, from_stack_pointer(offset, state, sp)?);
        return Some(());
    }
    if let Some(Origin::Object {
        index,
        offset,
        wrap: None,
    }) = origin(expr, state)
    {
        *expr = address(bindings[index].register, offset);
        return Some(());
    }
    rewrite_value(expr, state, sp, objects, bindings)
}

fn rewrite_value(
    expr: &mut Expr,
    state: &State,
    sp: RegisterIndex,
    objects: &[Object],
    bindings: &[Binding],
) -> Option<()> {
    if let Expr::Load { addr, width, .. } = expr {
        if state.slot(addr, *width).is_some() || state.reads_part_of_slot(addr, *width) {
            return None;
        }
        return rewrite_address(addr, *width, state, sp, objects, bindings);
    }
    if let Expr::Reg { index, .. } = expr
        && state.contains_key(index)
    {
        return None;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        let Some(_) = rewrite_value(child, state, sp, objects, bindings) else {
            return None;
        };
    }
    Some(())
}

fn rewrite_address(
    expr: &mut Expr,
    width: u8,
    state: &State,
    sp: RegisterIndex,
    objects: &[Object],
    bindings: &[Binding],
) -> Option<()> {
    if let Some((index, offset)) = match object_access(expr, width, state, objects) {
        Some(value) => value,
        None => return None,
    } {
        let register = bindings[index].register;
        let offset = offset as i64;
        *expr = match origin(expr, state) {
            Some(Origin::Object {
                wrap: Some(wrap), ..
            }) => {
                let cut = Expr::bin(
                    BinOp::And,
                    address(register, wrap),
                    Expr::number(0xffff_ffff),
                );
                match offset - wrap {
                    0 => cut,
                    rest => Expr::bin(BinOp::Add, cut, Expr::number(rest as u64)),
                }
            }
            _ => address(register, offset),
        };
        return Some(());
    }
    match origin(expr, state) {
        Some(Origin::Stack(offset)) => {
            *expr = address(sp, from_stack_pointer(offset, state, sp)?);
            Some(())
        }
        None => rewrite_value(expr, state, sp, objects, bindings),
        _ => None,
    }
}

type WrittenBitRanges = Vec<Vec<(u64, u64)>>;

fn validate_object_initialization(
    ir: &FunctionIr,
    objects: &[Object],
    origins: &[Option<State>],
    entry: &State,
) -> Option<()> {
    for object in objects {
        let Some(bits) = object.size.checked_mul(8) else {
            return None;
        };
        let mut end = 0;
        for &(offset, count) in &object.defined_bits {
            if count == 0 || offset < end {
                return None;
            }
            end = match offset.checked_add(count) {
                Some(value) => value,
                None => return None,
            };
            if end > bits {
                return None;
            }
        }
    }
    let empty = vec![Vec::new(); objects.len()];
    let successors = vlk_ir::ir::cfg::Cfg::of(ir).successors;
    let mut entries: Vec<Option<WrittenBitRanges>> = vec![None; ir.code.blocks.len()];
    entries[0] = Some(empty.clone());
    let mut pending = VecDeque::from([0]);
    while let Some(index) = pending.pop_front() {
        let Some(mut written) = entries[index].clone() else {
            return None;
        };
        let Some(mut state) = origins[index].clone() else {
            return None;
        };
        for stmt in &ir.code.blocks[index].stmts {
            let Some(_) = record_store(stmt, &state, objects, &mut written) else {
                return None;
            };
            transfer(stmt, &mut state);
        }
        for &successor in &successors[index] {
            let next = match &entries[successor] {
                None => written.clone(),
                Some(previous) => previous
                    .iter()
                    .zip(&written)
                    .map(|(left, right)| intersection(left, right))
                    .collect(),
            };
            if entries[successor].as_ref() != Some(&next) {
                entries[successor] = Some(next);
                if !pending.contains(&successor) {
                    pending.push_back(successor);
                }
            }
        }
    }
    for (index, block) in ir.code.blocks.iter().enumerate() {
        let mut state = origins[index].clone().unwrap_or_else(|| entry.clone());
        let mut written = entries[index].clone().unwrap_or_else(|| empty.clone());
        for stmt in &block.stmts {
            for value in stmt.operands() {
                let Some(_) = initialized_loads(value, &state, objects, &written) else {
                    return None;
                };
            }
            if matches!(&stmt.kind, StmtKind::Ret { .. }) {
                for (index, object) in objects
                    .iter()
                    .enumerate()
                    .filter(|(_, object)| object.output)
                {
                    if object
                        .defined_bits
                        .iter()
                        .any(|&(offset, count)| !covered(&written[index], offset, count))
                    {
                        return None;
                    }
                }
            }
            let Some(_) = record_store(stmt, &state, objects, &mut written) else {
                return None;
            };
            transfer(stmt, &mut state);
        }
    }
    Some(())
}

fn initialized_loads(
    expr: &Expr,
    state: &State,
    objects: &[Object],
    written: &WrittenBitRanges,
) -> Option<()> {
    if let Expr::Load { addr, width, .. } = expr
        && let Some((index, offset)) = (match object_access(addr, *width, state, objects) {
            Some(value) => value,
            None => return None,
        })
    {
        let Some(offset) = offset.checked_mul(8) else {
            return None;
        };
        let count = u64::from(*width) * 8;
        let object = &objects[index];
        // A caller's object has its padding too, which a copy by words reads.
        let held = if object.output {
            covered(&written[index], offset, count)
        } else {
            covered(&[(0, object.size * 8)], offset, count)
        };
        if !held {
            return None;
        }
    }
    for child in vlk_ir::ir::visit::children(expr) {
        let Some(_) = initialized_loads(child, state, objects, written) else {
            return None;
        };
    }
    Some(())
}

fn record_store(
    stmt: &Stmt,
    state: &State,
    objects: &[Object],
    written: &mut WrittenBitRanges,
) -> Option<()> {
    // A callee fills the output whose address it is given.
    if let StmtKind::Call(Call {
        args: Some(args), ..
    }) = &stmt.kind
    {
        for value in args {
            if let Some(Origin::Object { index, .. }) = origin(value, state)
                && objects[index].output
            {
                written[index] = vec![(0, objects[index].size * 8)];
            }
        }
    }
    if let StmtKind::Store { addr, width, .. } = &stmt.kind
        && let Some((index, offset)) = (match object_access(addr, *width, state, objects) {
            Some(value) => value,
            None => return None,
        })
        && objects[index].output
    {
        let Some(start) = offset.checked_mul(8) else {
            return None;
        };
        let Some(end) = start.checked_add(u64::from(*width) * 8) else {
            return None;
        };
        let ranges = &mut written[index];
        ranges.push((start, end - start));
        vlk_types::types::abi::merge_ranges(ranges);
    }
    Some(())
}

fn covered(ranges: &[(u64, u64)], offset: u64, count: u64) -> bool {
    let Some(end) = offset.checked_add(count) else {
        return false;
    };
    let mut reached = offset;
    for &(start, count) in ranges {
        if start > reached {
            break;
        }
        reached = reached.max(start.saturating_add(count));
        if reached >= end {
            return true;
        }
    }
    false
}

fn intersection(left: &[(u64, u64)], right: &[(u64, u64)]) -> Vec<(u64, u64)> {
    let mut common = Vec::new();
    for &(a, length_a) in left {
        for &(b, length_b) in right {
            let start = a.max(b);
            let end = (a + length_a).min(b + length_b);
            if start < end {
                common.push((start, end - start));
            }
        }
    }
    common
}

fn object_access(
    expr: &Expr,
    width: u8,
    state: &State,
    objects: &[Object],
) -> Option<Option<(usize, u64)>> {
    let (index, offset) = match origin(expr, state) {
        Some(Origin::Object { index, offset, .. }) => (index, offset),
        Some(Origin::Stack(offset)) => {
            let Some(end) = offset.checked_add(i64::from(width)) else {
                return None;
            };
            let mut found = None;
            for (index, object) in objects.iter().enumerate() {
                if let Source::Stack(start) = object.source
                    && start < end
                    && offset
                        < (match start.checked_add(object.size as i64) {
                            Some(value) => value,
                            None => return None,
                        })
                {
                    if found.is_some() {
                        return None;
                    }
                    found = Some((
                        index,
                        (match offset.checked_sub(start) {
                            Some(value) => value,
                            None => return None,
                        }),
                    ));
                }
            }
            let Some(found) = found else {
                return Some(None);
            };
            found
        }
        Some(Origin::Unknown) => return None,
        None => return Some(None),
    };
    if !matches!(width, 1 | 2 | 4 | 8)
        || offset < 0
        || (match (offset as u64).checked_add(u64::from(width)) {
            Some(value) => value,
            None => return None,
        }) > objects[index].size
    {
        return None;
    }
    Some(Some((index, offset as u64)))
}

#[cfg(test)]
mod tests;
