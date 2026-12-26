//! Accesses that cross the words of a function's incoming stack arguments
//! read and write one byte array: the arguments' area, addressed from a
//! variable set to its start on entry.

use std::collections::{BTreeSet, VecDeque};
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_arch::arch::STACK_SPAN;
use vlk_ir::ir::cfg::{Cfg, Place};
use vlk_ir::ir::frame::{Frame, Rules, State};
use vlk_ir::ir::memory::address;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_types::types::CType;

/// Where the stack arguments are, from the stack pointer on entry.
#[derive(Clone, Copy)]
struct Area {
    sp: RegisterIndex,
    start: i64,
    limit: i64,
    /// The bytes of a word of the stack.
    word: u8,
}

/// A stack parameter's place in the area.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parameter {
    pub offset: usize,
    pub bytes: u8,
    pub position: usize,
}

impl Parameter {
    fn holds(&self, offset: usize, width: u8) -> bool {
        self.offset <= offset
            && offset + usize::from(width) <= self.offset + usize::from(self.bytes)
    }
}

/// The incoming stack arguments' area as one byte array: the variable set to
/// its start as the function's first statement, its size, the stack
/// parameters in it, and the accesses through it.
#[derive(Clone)]
pub struct Incoming {
    pub register: RegisterIndex,
    pub size: usize,
    pub parameters: Vec<Parameter>,
    pub accesses: BTreeSet<(usize, u8)>,
}

impl Incoming {
    fn address(&self, offset: usize) -> Expr {
        address(self.register, offset as i64)
    }
}

/// Normalize proven frame addresses, adding the arguments' area only for
/// crossing accesses. Where there can be none, a read of two parameters is one of each.
pub fn prepare(ir: &mut FunctionIr) -> Option<Incoming> {
    crate::observer::checked("passes::stack_bytes::prepare", ir, |ir| {
        let prepared = Entry::of(ir).and_then(|entry| prepare_inner(ir, entry));
        if prepared.is_none() {
            read_by_words(ir);
        }
        prepared?
    })
}

/// Joins a value read across two parameters of four bytes from both.
fn read_by_words(ir: &mut FunctionIr) {
    fn split(expr: &mut Expr, state: &State, words: &FxHashSet<i64>, big_endian: bool) {
        if let Expr::Load { addr, width: 8, .. } = expr
            && let Some(offset) = state.stack(addr)
            && words.contains(&offset)
            && words.contains(&(offset + 4))
        {
            let (base, past) = vlk_ir::ir::memory::split_offset(addr);
            let [first, second] = [past, past + 4].map(|past| Expr::Load {
                addr: Box::new(if past == 0 {
                    base.clone()
                } else {
                    Expr::bin(BinOp::Add, base.clone(), Expr::number(past as u64))
                }),
                width: 4,
                signed: false,
            });
            *expr = if big_endian {
                crate::conventions::words::join(second, first)
            } else {
                crate::conventions::words::join(first, second)
            };
            return;
        }
        for child in vlk_ir::ir::visit::children_mut(expr) {
            split(child, state, words, big_endian);
        }
    }
    let words: FxHashSet<i64> = ir
        .declaration
        .stack_params
        .iter()
        .filter(|param| param.size == 4)
        .map(|param| param.offset)
        .collect();
    if words.len() < 2 {
        return;
    }
    let big_endian = ir.big_endian;
    Frame::of(ir).edit(&mut ir.code.blocks, |state, stmt| {
        for operand in stmt.operands_mut() {
            split(operand, state, &words, big_endian);
        }
    });
}

struct IncomingParameters {
    parameters: Vec<Parameter>,
    /// The positions of those that are pointers and those that are floats: neither is
    /// taken into the array where the function only reads and writes it alone.
    pointers: Vec<usize>,
    floats: Vec<usize>,
    bytes: FxHashSet<usize>,
    size: usize,
}

/// The stack parameters starting `start` bytes above the entry stack
/// pointer; `None` unless each is an aligned scalar of one word or of eight
/// bytes inside the stack and no two overlap.
fn incoming_parameters(ir: &FunctionIr, start: i64, word: u8) -> Option<IncomingParameters> {
    let mut parameters = Vec::new();
    let (mut pointers, mut floats) = (Vec::new(), Vec::new());
    let mut held = FxHashSet::default();
    let mut size = 0;
    for param in &ir.declaration.stack_params {
        let bytes = match param.ty {
            CType::Int { bytes, .. } if bytes == word || bytes == 8 => bytes,
            CType::Pointer(_) => {
                pointers.push(param.position);
                word
            }
            _ => {
                let bytes = param.ty.precision()?.bits() / 8;
                if bytes != word && bytes != 8 {
                    return None;
                }
                floats.push(param.position);
                bytes
            }
        };
        if param.size != u64::from(bytes) {
            return None;
        }
        let offset = param.offset.checked_sub(start)?;
        let offset = usize::try_from(offset).ok()?;
        let end = offset.checked_add(bytes.into())?;
        if offset % usize::from(word) != 0
            || end as u64 > STACK_SPAN
            || !(offset..end).all(|byte| held.insert(byte))
        {
            return None;
        }
        parameters.push(Parameter {
            offset,
            bytes,
            position: param.position,
        });
        size = size.max(end);
    }
    Some(IncomingParameters {
        parameters,
        pointers,
        floats,
        bytes: held,
        size,
    })
}

/// What the rewrite starts from.
struct Entry {
    area: Area,
    frame: Frame,
    incoming: IncomingParameters,
    register: RegisterIndex,
}

impl Entry {
    /// `None` where the function has no access to its stack arguments that
    /// can be rewritten.
    fn of(ir: &FunctionIr) -> Option<Self> {
        if ir.code.blocks.is_empty() || !ir.code.landing_pads.is_empty() || ir.declaration.variadic
        {
            return None;
        }
        let start = ir.declaration.convention.stack_arguments()?;
        let limit = start.checked_add_unsigned(STACK_SPAN)?;
        let sp = vlk_arch::arch::stack_pointer(ir.isa);
        let word = vlk_arch::arch::pointer_bytes(ir.isa);
        let incoming = incoming_parameters(ir, start, word)?;
        let variables = ir.code.variable_registers.keys().copied();
        let frame = Frame::following(&ir.code.blocks, &Cfg::of(ir), Rules::of(ir), variables);
        reaches_arguments(ir, &frame, start).then_some(())?;
        Some(Self {
            area: Area {
                sp,
                start,
                limit,
                word,
            },
            frame,
            incoming,
            register: ir.unused_variable()?,
        })
    }
}

/// Whether an access of the function is to its stack arguments, which start
/// at `start`.
fn reaches_arguments(ir: &FunctionIr, frame: &Frame, start: i64) -> bool {
    fn reaches(addr: &Expr, state: &State, start: i64) -> bool {
        state.stack(addr).is_some_and(|offset| offset >= start)
    }
    fn loads(expr: &Expr, state: &State, start: i64) -> bool {
        matches!(expr, Expr::Load { addr, .. } if reaches(addr, state, start))
            || vlk_ir::ir::visit::children(expr)
                .into_iter()
                .any(|child| loads(child, state, start))
    }
    let mut found = false;
    frame.visit(&ir.code.blocks, |state, _, stmt| {
        found |= matches!(&stmt.kind, StmtKind::Store { addr, .. } if reaches(addr, state, start))
            || stmt
                .operands()
                .into_iter()
                .any(|expr| loads(expr, state, start));
    });
    found
}

/// How far from the stack pointer on entry `expr` points: `Some(None)` where
/// that is not known and it may point into the frame, `None` where it does not.
fn origin(expr: &Expr, state: &State) -> Option<Option<i64>> {
    let value = state.value(expr);
    value.may_point().then(|| value.stack())
}

fn prepare_inner(ir: &mut FunctionIr, entry: Entry) -> Option<Option<Incoming>> {
    let Entry {
        area,
        frame,
        incoming:
            IncomingParameters {
                parameters,
                pointers,
                floats,
                bytes,
                size,
            },
        register,
    } = entry;
    let Area {
        sp, start, word, ..
    } = area;
    let mut plan = Incoming {
        register,
        size,
        parameters,
        accesses: BTreeSet::new(),
    };
    let mut crossing = false;
    let mut handed_on = false;
    let mut block_accesses = Vec::new();
    let variable_registers = &ir.code.variable_registers;
    let mut blocks = Vec::new();
    for (block, body) in ir.code.blocks.iter().enumerate() {
        let mut state = frame.entry(block)?.clone();
        let mut rewritten = Vec::new();
        let mut block_facts = Vec::new();
        for (position, original) in body.stmts.iter().enumerate() {
            let mut stmt = original.clone();
            let unnamed: Vec<RegisterIndex> = stmt.unnamed_call_reads().collect();
            let points = |register: &RegisterIndex| state.register(*register).may_point();
            if unnamed.iter().any(points)
                || variable_registers
                    .iter()
                    .any(|(variable, physical)| points(variable) && unnamed.contains(physical))
            {
                return None;
            }
            let mut accesses = Vec::new();
            let remove = if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
                match origin(value, &state) {
                    Some(Some(_)) if dest.width >= word * 8 => true,
                    Some(_) => return None,
                    None if dest.index == sp => return None,
                    None => false,
                }
            } else {
                false
            };
            if !remove {
                match &mut stmt.kind {
                    StmtKind::Store {
                        addr, value, width, ..
                    } => {
                        if state.stack(addr).is_some_and(|offset| offset < start)
                            && let Some(address) = argument_address(value, &state, area, &plan)
                        {
                            *value = address;
                            handed_on = true;
                        } else {
                            rewrite_value(value, &state, area, &mut plan, &mut accesses)?;
                        }
                        if let Some(offset) =
                            rewrite_address(addr, *width, &state, area, &mut plan, &mut accesses)?
                        {
                            accesses.push((offset, *width, true));
                        }
                    }
                    StmtKind::Call(call) if call.args.is_none() => return None,
                    StmtKind::Unsupported { .. } | StmtKind::BrIndirect { .. } => return None,
                    StmtKind::Call(_) => {
                        for value in stmt.operands_mut() {
                            if let Some(address) = argument_address(value, &state, area, &plan) {
                                *value = address;
                                handed_on = true;
                            } else {
                                rewrite_value(value, &state, area, &mut plan, &mut accesses)?;
                            }
                        }
                    }
                    _ => {
                        for value in stmt.operands_mut() {
                            rewrite_value(value, &state, area, &mut plan, &mut accesses)?;
                        }
                    }
                }
                for &(offset, width, _) in &accesses {
                    crossing |= offset % usize::from(word) + usize::from(width) > usize::from(word)
                        && !plan
                            .parameters
                            .iter()
                            .any(|parameter| parameter.holds(offset, width));
                }
                block_facts.extend(accesses);
                rewritten.push(stmt);
            }
            state.step(Place { block, position }, original);
        }
        blocks.push(rewritten);
        block_accesses.push(block_facts);
    }
    if writes_for_caller(&block_accesses, &bytes) {
        return None;
    }
    validate_initialized_reads(ir, &block_accesses, &bytes)?;
    if !crossing {
        if handed_on
            || plan.accesses.is_empty()
            || plan.accesses.iter().any(|&(offset, width)| {
                !plan
                    .parameters
                    .iter()
                    .any(|parameter| parameter.holds(offset, width))
            })
        {
            return None;
        }
        for stmt in blocks.iter_mut().flatten() {
            for value in stmt.operands_mut() {
                restore_frame(value, plan.register, area, &|_| true);
            }
        }
        for (block, stmts) in ir.code.blocks.iter_mut().zip(blocks) {
            block.stmts = stmts;
        }
        return Some(None);
    }
    let accesses = std::mem::take(&mut plan.accesses);
    let overlaps = |parameter: &Parameter, offset: usize, width: u8| {
        offset < parameter.offset + usize::from(parameter.bytes)
            && parameter.offset < offset + usize::from(width)
    };
    let alone = |parameter: &Parameter| {
        // Whoever has the address of one argument may reach the others by it.
        !handed_on
            && accesses.iter().all(|&(offset, width)| {
                parameter.holds(offset, width) || !overlaps(parameter, offset, width)
            })
    };
    let (apart, parameters): (Vec<_>, Vec<_>) =
        plan.parameters.iter().copied().partition(|parameter| {
            (pointers.contains(&parameter.position) || floats.contains(&parameter.position))
                && alone(parameter)
        });
    if parameters
        .iter()
        .any(|parameter| pointers.contains(&parameter.position))
    {
        return None;
    }
    let is_apart = |offset: usize| apart.iter().any(|parameter| overlaps(parameter, offset, 1));
    plan.parameters = parameters;
    plan.accesses = accesses
        .into_iter()
        .filter(|&(offset, _)| !is_apart(offset))
        .collect();
    for stmt in blocks.iter_mut().flatten() {
        for value in stmt.operands_mut() {
            restore_frame(value, plan.register, area, &|offset| {
                usize::try_from(offset).is_ok_and(is_apart)
            });
        }
    }
    for (block, stmts) in ir.code.blocks.iter_mut().zip(blocks) {
        block.stmts = stmts;
    }
    ir.code.blocks[0].stmts.insert(
        0,
        Stmt::assign(
            RegRef {
                index: plan.register,
                width: 64,
            },
            address(sp, start),
        ),
    );
    Some(Some(plan))
}

/// Counts from the stack pointer again what was counted from the array, at the offsets
/// that are `wanted`.
fn restore_frame(
    expr: &mut Expr,
    register: RegisterIndex,
    area: Area,
    wanted: &dyn Fn(i64) -> bool,
) {
    let is_array = |expr: &Expr| matches!(expr, Expr::Reg { index, .. } if *index == register);
    let offset = match &mut *expr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } if is_array(lhs)
            && let Expr::Const(offset, _) = rhs.as_ref() =>
        {
            *offset as i64
        }
        expr if is_array(expr) => 0,
        expr => {
            for child in vlk_ir::ir::visit::children_mut(expr) {
                restore_frame(child, register, area, wanted);
            }
            return;
        }
    };
    if wanted(offset) {
        *expr = address(area.sp, area.start + offset);
    }
}

/// The place in the array of the stack parameter whose address `value` is.
fn argument_address(value: &Expr, state: &State, area: Area, plan: &Incoming) -> Option<Expr> {
    let offset = origin(value, state)??.checked_sub(area.start)?;
    let offset = usize::try_from(offset).ok()?;
    plan.parameters
        .iter()
        .any(|parameter| parameter.holds(offset, 1))
        .then(|| plan.address(offset))
}

fn rewrite_value(
    expr: &mut Expr,
    state: &State,
    area: Area,
    plan: &mut Incoming,
    block_accesses: &mut Vec<(usize, u8, bool)>,
) -> Option<()> {
    if let Expr::Load { addr, width, .. } = expr {
        if let Some(offset) = rewrite_address(addr, *width, state, area, plan, block_accesses)? {
            block_accesses.push((offset, *width, false));
        }
        return Some(());
    }
    if matches!(expr, Expr::Reg { index, .. } if state.register(*index).may_point()) {
        return None;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        rewrite_value(child, state, area, plan, block_accesses)?;
    }
    Some(())
}

fn rewrite_address(
    expr: &mut Expr,
    width: u8,
    state: &State,
    area: Area,
    plan: &mut Incoming,
    block_accesses: &mut Vec<(usize, u8, bool)>,
) -> Option<Option<usize>> {
    match origin(expr, state) {
        Some(Some(offset)) => {
            if !matches!(width, 1 | 2 | 4 | 8) {
                return None;
            }
            let end = offset.checked_add(i64::from(width))?;
            if offset < area.start {
                if end > area.start {
                    return None;
                }
                *expr = address(area.sp, offset);
                return Some(None);
            }
            if end > area.limit {
                return None;
            }
            let offset = offset.checked_sub(area.start)?;
            let offset = usize::try_from(offset).ok()?;
            plan.size = plan.size.max(offset.checked_add(usize::from(width))?);
            plan.accesses.insert((offset, width));
            *expr = plan.address(offset);
            Some(Some(offset))
        }
        Some(None) => None,
        None => {
            // A non-frame address may itself be loaded from the incoming frame.
            rewrite_value(expr, state, area, plan, block_accesses)?;
            Some(None)
        }
    }
}

/// Whether a store reaches only bytes that no parameter holds and the function never
/// reads: they are the caller's, who may look at them.
fn writes_for_caller(
    block_accesses: &[Vec<(usize, u8, bool)>],
    parameters: &FxHashSet<usize>,
) -> bool {
    let mut used = parameters.clone();
    let accesses = || block_accesses.iter().flatten();
    for &(offset, width, _) in accesses().filter(|(_, _, store)| !store) {
        used.extend(offset..offset + usize::from(width));
    }
    accesses().any(|&(offset, width, store)| {
        store && !(offset..offset + usize::from(width)).any(|byte| used.contains(&byte))
    })
}

/// None where a byte outside the `parameters` may be read before it is stored.
fn validate_initialized_reads(
    ir: &FunctionIr,
    block_accesses: &[Vec<(usize, u8, bool)>],
    parameters: &FxHashSet<usize>,
) -> Option<()> {
    let mut numbers: FxHashMap<usize, usize> = FxHashMap::default();
    for &(offset, width, store) in block_accesses.iter().flatten() {
        for byte in offset..offset + usize::from(width) {
            if !store && !parameters.contains(&byte) {
                let next = numbers.len();
                numbers.entry(byte).or_insert(next);
            }
        }
    }
    if numbers.is_empty() {
        return Some(());
    }
    let numbered = |offset: usize, width: u8| {
        (offset..offset + usize::from(width)).filter_map(|byte| numbers.get(&byte).copied())
    };
    // Goes through a block with the bytes stored before it, and tells whether it reads others.
    let through = |block: usize, stored: &mut [u64]| {
        let mut early = false;
        for &(offset, width, store) in &block_accesses[block] {
            for byte in numbered(offset, width) {
                if store {
                    stored[byte / 64] |= 1 << (byte % 64);
                } else {
                    early |= stored[byte / 64] >> (byte % 64) & 1 == 0;
                }
            }
        }
        early
    };
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let successors = &cfg.successors;
    let mut entries: Vec<Option<Vec<u64>>> = vec![None; ir.code.blocks.len()];
    entries[0] = Some(vec![0; numbers.len().div_ceil(64)]);
    let mut pending = VecDeque::from([0]);
    while let Some(block) = pending.pop_front() {
        let mut stored = entries[block].clone()?;
        through(block, &mut stored);
        for &next in &successors[block] {
            let changed = match &mut entries[next] {
                Some(known) => {
                    known
                        .iter_mut()
                        .zip(&stored)
                        .fold(false, |changed, (known, stored)| {
                            let before = *known;
                            *known &= stored;
                            changed | (*known != before)
                        })
                }
                unknown => {
                    *unknown = Some(stored.clone());
                    true
                }
            };
            if changed {
                pending.push_back(next);
            }
        }
    }
    entries
        .into_iter()
        .enumerate()
        .all(|(block, stored)| stored.is_some_and(|mut stored| !through(block, &mut stored)))
        .then_some(())
}

#[cfg(test)]
mod tests;
