//! Accesses that cross the words of a function's incoming stack arguments
//! read and write one byte array: the arguments' area, addressed from a
//! variable set to its start on entry.

use std::collections::{BTreeSet, VecDeque};

use super::stack_origins::{Origins, address, origin, origins, transfer};
use vlk_ir::ir::{Call, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_types::types::CType;

const MAX_FRAME_BYTES: usize = 64 * 8;
type InitializedBytes = [bool; MAX_FRAME_BYTES];

#[derive(Clone, Copy)]
struct Frame {
    sp: u16,
    start: i64,
    limit: i64,
}

/// The incoming stack arguments' area as one byte array: the variable set to
/// its start as the function's first statement, its size, the offset of
/// each stack parameter in it by the parameter's position, and the
/// accesses through it.
#[derive(Clone)]
pub struct Incoming {
    pub register: u16,
    pub size: usize,
    pub parameters: Vec<(usize, usize)>,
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
    parameters: Vec<(usize, usize)>,
    initialized: InitializedBytes,
    size: usize,
}

/// The stack parameters starting `start` bytes above the entry stack
/// pointer; `None` unless each is an aligned 8-byte integer inside the
/// frame limit and no two overlap.
fn incoming_parameters(ir: &FunctionIr, start: i64) -> Option<IncomingParameters> {
    let mut parameters = Vec::new();
    let mut initialized = [false; MAX_FRAME_BYTES];
    let mut size = 0;
    for param in &ir.stack_params {
        if param.size != 8 || !matches!(param.ty, CType::Int { bytes: 8, .. }) {
            return None;
        }
        let offset = param.offset.checked_sub(start)?;
        let offset = usize::try_from(offset).ok()?;
        let end = offset.checked_add(8)?;
        if offset % 8 != 0
            || end > MAX_FRAME_BYTES
            || initialized[offset..end].iter().any(|bit| *bit)
        {
            return None;
        }
        initialized[offset..end].fill(true);
        parameters.push((offset, param.position));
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
    frame: Frame,
    /// Where registers point in the frame as each block starts.
    origins: Vec<Option<Origins>>,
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
        let incoming = incoming_parameters(ir, start)?;
        let mut entry = Origins::from([(sp, Some(0))]);
        for (&variable, &register) in &ir.variable_registers {
            if register == sp && variable != sp {
                entry.insert(variable, None);
            }
        }
        let origins = origins(ir, &entry)?;
        reaches_arguments(ir, &origins, start).then_some(())?;
        Some(Self {
            frame: Frame { sp, start, limit },
            origins,
            incoming,
            register: ir.unused_variable()?,
        })
    }
}

/// Whether an access of the function is to its stack arguments, which start
/// at `start`.
fn reaches_arguments(ir: &FunctionIr, origins: &[Option<Origins>], start: i64) -> bool {
    fn reaches(addr: &Expr, state: &Origins, start: i64) -> bool {
        matches!(origin(addr, state), Some(Some(offset)) if offset >= start)
    }
    fn loads(expr: &Expr, state: &Origins, start: i64) -> bool {
        matches!(expr, Expr::Load { addr, .. } if reaches(addr, state, start))
            || vlk_ir::ir::visit::children(expr)
                .into_iter()
                .any(|child| loads(child, state, start))
    }
    ir.blocks.iter().zip(origins).any(|(block, entry)| {
        let Some(mut state) = entry.clone() else {
            return false;
        };
        block.stmts.iter().any(|stmt| {
            let found = matches!(&stmt.kind, StmtKind::Store { addr, .. } if reaches(addr, &state, start))
                || stmt
                    .operands()
                    .into_iter()
                    .any(|expr| loads(expr, &state, start));
            transfer(stmt, &mut state);
            found
        })
    })
}

fn prepare_inner(ir: &mut FunctionIr, entry: Entry) -> Option<Option<Incoming>> {
    let Entry {
        frame,
        origins: entries,
        incoming:
            IncomingParameters {
                parameters,
                initialized,
                size,
            },
        register,
    } = entry;
    let Frame { sp, start, .. } = frame;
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
        let mut state = entries[block].clone()?;
        let mut rewritten = Vec::new();
        let mut block_facts = Vec::new();
        for original in &body.stmts {
            let mut stmt = original.clone();
            let unnamed = stmt.unnamed_call_reads();
            if state.keys().any(|register| {
                unnamed.contains(register)
                    || variable_registers
                        .get(register)
                        .is_some_and(|physical| unnamed.contains(physical))
            }) {
                return None;
            }
            let mut accesses = Vec::new();
            let remove = if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
                match origin(value, &state) {
                    Some(Some(_)) if dest.width == 64 => true,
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
                        rewrite_value(value, &state, frame, &mut plan, &mut accesses)?;
                        if let Some(offset) =
                            rewrite_address(addr, *width, &state, frame, &mut plan, &mut accesses)?
                        {
                            accesses.push((offset, *width, true));
                        }
                    }
                    StmtKind::Call(Call { args: None, .. }) => return None,
                    StmtKind::Unsupported { .. } | StmtKind::BrIndirect { .. } => return None,
                    _ => {
                        for value in stmt.operands_mut() {
                            rewrite_value(value, &state, frame, &mut plan, &mut accesses)?;
                        }
                    }
                }
                for &(offset, width, _) in &accesses {
                    crossing |= offset % 8 + usize::from(width) > 8;
                }
                block_facts.extend(accesses);
                rewritten.push(stmt);
            }
            transfer(original, &mut state);
        }
        blocks.push(rewritten);
        block_accesses.push(block_facts);
    }
    validate_initialized_reads(ir, &block_accesses, initialized)?;
    if !crossing {
        if plan.accesses.is_empty()
            || plan.accesses.iter().any(|&(offset, width)| {
                !plan
                    .parameters
                    .iter()
                    .any(|&(start, _)| start <= offset && offset + usize::from(width) <= start + 8)
            })
        {
            return None;
        }
        let root = Origins::from([(plan.register, Some(start))]);
        for stmt in blocks.iter_mut().flatten() {
            for value in stmt.operands_mut() {
                restore_frame(value, &root, sp)?;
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

fn restore_frame(expr: &mut Expr, root: &Origins, sp: u16) -> Option<()> {
    if let Some(offset) = origin(expr, root) {
        *expr = address(sp, offset?);
        return Some(());
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        restore_frame(child, root, sp)?;
    }
    Some(())
}

fn rewrite_value(
    expr: &mut Expr,
    state: &Origins,
    frame: Frame,
    plan: &mut Incoming,
    block_accesses: &mut Vec<(usize, u8, bool)>,
) -> Option<()> {
    if let Expr::Load { addr, width, .. } = expr {
        if let Some(offset) = rewrite_address(addr, *width, state, frame, plan, block_accesses)? {
            block_accesses.push((offset, *width, false));
        }
        return Some(());
    }
    if matches!(expr, Expr::Reg { index, .. } if state.contains_key(index)) {
        return None;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        rewrite_value(child, state, frame, plan, block_accesses)?;
    }
    Some(())
}

fn rewrite_address(
    expr: &mut Expr,
    width: u8,
    state: &Origins,
    frame: Frame,
    plan: &mut Incoming,
    block_accesses: &mut Vec<(usize, u8, bool)>,
) -> Option<Option<usize>> {
    match origin(expr, state) {
        Some(Some(offset)) => {
            if !matches!(width, 1 | 2 | 4 | 8) {
                return None;
            }
            let end = offset.checked_add(i64::from(width))?;
            if offset < frame.start {
                if end > frame.start {
                    return None;
                }
                *expr = address(frame.sp, offset);
                return Some(None);
            }
            if end > frame.limit {
                return None;
            }
            let offset = offset.checked_sub(frame.start)?;
            let offset = usize::try_from(offset).ok()?;
            plan.size = plan.size.max(offset.checked_add(usize::from(width))?);
            plan.accesses.insert((offset, width));
            *expr = plan.address(offset);
            Some(Some(offset))
        }
        Some(None) => None,
        None => {
            // A non-frame address may itself be loaded from the incoming frame.
            rewrite_value(expr, state, frame, plan, block_accesses)?;
            Some(None)
        }
    }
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
