//! Accesses that cross the words of a function's incoming stack arguments
//! read and write one byte array: the arguments' area, addressed from a
//! variable set to its start on entry.

use std::collections::{BTreeSet, VecDeque};

use vlk_ir::ir::cfg::Place;
use vlk_ir::ir::frame::{Frame, State};
use vlk_ir::ir::memory::address;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_types::types::CType;

const MAX_FRAME_BYTES: usize = 64 * 8;
type InitializedBytes = [bool; MAX_FRAME_BYTES];

/// Where the stack arguments are, from the stack pointer on entry.
#[derive(Clone, Copy)]
struct Area {
    sp: u16,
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
    pub register: u16,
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
/// crossing accesses.
pub fn prepare(ir: &mut FunctionIr) -> Option<Incoming> {
    super::checked("passes::stack_bytes::prepare", ir, |ir| {
        let entry = Entry::of(ir)?;
        prepare_inner(ir, entry)?
    })
}

struct IncomingParameters {
    parameters: Vec<Parameter>,
    initialized: InitializedBytes,
    size: usize,
}

/// The stack parameters starting `start` bytes above the entry stack
/// pointer; `None` unless each is an aligned integer of one word or of eight
/// bytes inside the frame limit and no two overlap.
fn incoming_parameters(ir: &FunctionIr, start: i64, word: u8) -> Option<IncomingParameters> {
    let mut parameters = Vec::new();
    let mut initialized = [false; MAX_FRAME_BYTES];
    let mut size = 0;
    for param in &ir.stack_params {
        let bytes = match param.ty {
            CType::Int { bytes, .. } if bytes == word || bytes == 8 => bytes,
            _ => return None,
        };
        if param.size != u64::from(bytes) {
            return None;
        }
        let offset = param.offset.checked_sub(start)?;
        let offset = usize::try_from(offset).ok()?;
        let end = offset.checked_add(bytes.into())?;
        if offset % usize::from(word) != 0
            || end > MAX_FRAME_BYTES
            || initialized[offset..end].iter().any(|bit| *bit)
        {
            return None;
        }
        initialized[offset..end].fill(true);
        parameters.push(Parameter {
            offset,
            bytes,
            position: param.position,
        });
        size = size.max(end);
    }
    Some(IncomingParameters {
        parameters,
        initialized,
        size,
    })
}

/// What the rewrite starts from.
struct Entry {
    area: Area,
    frame: Frame,
    incoming: IncomingParameters,
    register: u16,
}

impl Entry {
    /// `None` where the function has no access to its stack arguments that
    /// can be rewritten.
    fn of(ir: &FunctionIr) -> Option<Self> {
        if ir.blocks.is_empty() || !ir.landing_pads.is_empty() || ir.variadic {
            return None;
        }
        let start = ir.convention.stack_arguments()?;
        let limit = start.checked_add(MAX_FRAME_BYTES as i64)?;
        let sp = vlk_arch::arch::stack_pointer(ir.isa);
        let word = vlk_arch::arch::pointer_bytes(ir.isa);
        let incoming = incoming_parameters(ir, start, word)?;
        let frame = Frame::of(ir);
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
    frame.visit(&ir.blocks, |state, _, stmt| {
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
                initialized,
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
    let mut block_accesses = Vec::new();
    let variable_registers = &ir.variable_registers;
    let mut blocks = Vec::new();
    for (block, body) in ir.blocks.iter().enumerate() {
        let mut state = frame.entry(block)?.clone();
        let mut rewritten = Vec::new();
        let mut block_facts = Vec::new();
        for (position, original) in body.stmts.iter().enumerate() {
            let mut stmt = original.clone();
            let unnamed = stmt.unnamed_call_reads();
            let points = |register: &u16| state.register(*register).may_point();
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
                        rewrite_value(value, &state, area, &mut plan, &mut accesses)?;
                        if let Some(offset) =
                            rewrite_address(addr, *width, &state, area, &mut plan, &mut accesses)?
                        {
                            accesses.push((offset, *width, true));
                        }
                    }
                    StmtKind::Call(Call { args: None, .. }) => return None,
                    StmtKind::Unsupported { .. } | StmtKind::BrIndirect { .. } => return None,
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
    if writes_for_caller(&block_accesses, &initialized) {
        return None;
    }
    validate_initialized_reads(ir, &block_accesses, initialized)?;
    if !crossing {
        if plan.accesses.is_empty()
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
                restore_frame(value, plan.register, area);
            }
        }
        for (block, stmts) in ir.blocks.iter_mut().zip(blocks) {
            block.stmts = stmts;
        }
        return Some(None);
    }
    for (block, stmts) in ir.blocks.iter_mut().zip(blocks) {
        block.stmts = stmts;
    }
    ir.blocks[0].stmts.insert(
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

/// Counts from the stack pointer again what was counted from the array.
fn restore_frame(expr: &mut Expr, register: u16, area: Area) {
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
                restore_frame(child, register, area);
            }
            return;
        }
    };
    *expr = address(area.sp, area.start + offset);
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
    parameters: &InitializedBytes,
) -> bool {
    let mut used = *parameters;
    let accesses = || block_accesses.iter().flatten();
    for &(offset, width, _) in accesses().filter(|(_, _, store)| !store) {
        used[offset..offset + usize::from(width)].fill(true);
    }
    accesses().any(|&(offset, width, store)| {
        store && !used[offset..offset + usize::from(width)].contains(&true)
    })
}

fn validate_initialized_reads(
    ir: &FunctionIr,
    block_accesses: &[Vec<(usize, u8, bool)>],
    seeded: InitializedBytes,
) -> Option<()> {
    let mut entries = vec![None; ir.blocks.len()];
    let successors = vlk_ir::ir::cfg::Cfg::of(ir).successors;
    entries[0] = Some(seeded);
    let mut pending = VecDeque::from([0]);
    while let Some(block) = pending.pop_front() {
        let mut written = entries[block]?;
        for &(offset, width, store) in &block_accesses[block] {
            if store {
                written[offset..offset + usize::from(width)].fill(true);
            }
        }
        for &next in &successors[block] {
            let merged = match entries[next] {
                None => written,
                Some(previous) => std::array::from_fn(|byte| previous[byte] && written[byte]),
            };
            if entries[next] != Some(merged) {
                entries[next] = Some(merged);
                pending.push_back(next);
            }
        }
    }
    for (block, accesses) in block_accesses.iter().enumerate() {
        let mut written = entries[block]?;
        for &(offset, width, store) in accesses {
            let bytes = &mut written[offset..offset + usize::from(width)];
            if store {
                bytes.fill(true);
            } else if bytes.iter().any(|bit| !*bit) {
                return None;
            }
        }
    }
    Some(())
}

#[cfg(test)]
mod tests;
