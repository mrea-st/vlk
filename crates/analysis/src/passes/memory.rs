use vlk_arch::arch::stack_pointer;

use vlk_ir::ir::visit::statement_registers;
use vlk_ir::ir::{Expr, FunctionIr, Stmt, StmtKind};

pub use vlk_ir::ir::memory::{
    disjoint, frame_addresses_escape, loads_avoid, memory_ordering_barrier, split_offset,
};

mod forward;
mod promote;
mod writes;

pub use forward::forward_stored_values;
pub use promote::promote_frame_slots;

pub fn fixed_private_frame(ir: &FunctionIr, sp: u16) -> bool {
    fixed_private_frame_blocks(&ir.blocks, sp)
}

pub(crate) fn fixed_private_frame_blocks(blocks: &[vlk_ir::ir::Block], sp: u16) -> bool {
    !frame_addresses_escape(blocks, sp)
        && !blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Machine {
                    instruction: vlk_ir::ir::MachineInstruction::ArmCacheZero
                        | vlk_ir::ir::MachineInstruction::ArmExclusive { .. },
                    ..
                }
            )
        })
        && !blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, sp))
}

pub fn private_address(addr: &Expr, width: u8, sp: u16) -> bool {
    if !full_frame_register(addr, sp) {
        return false;
    }
    crate::passes::frame_slots::frame_slot(addr, 0, sp)
        .and_then(|offset| offset.checked_add(i64::from(width)))
        .is_some_and(|end| end <= 0)
}

fn full_frame_register(expr: &Expr, sp: u16) -> bool {
    match expr {
        Expr::Reg { index, width } if *index == sp => *width == 64,
        _ => vlk_ir::ir::visit::children(expr)
            .into_iter()
            .all(|child| full_frame_register(child, sp)),
    }
}

pub fn spill_range(ir: &FunctionIr) -> Option<(i64, i64)> {
    match ir.convention {
        vlk_types::types::Convention::Win64 => Some((8, 40)),
        // The sixteen bytes the caller keeps for a0 to a3.
        vlk_types::types::Convention::O32 if ir.stack_params.is_empty() => Some((0, 16)),
        _ => ir.stack_spills,
    }
}

/// Whether a complete access lies in storage the ABI gives to the callee.
pub fn private_slot(offset: i64, width: u8, spills: Option<(i64, i64)>) -> bool {
    // A bare address must point inside the storage, rather than past its end.
    let Some(end) = offset.checked_add(i64::from(width.max(1))) else {
        return false;
    };
    if end <= 0 {
        return true;
    }
    spills.is_some_and(|(start, limit)| offset >= start && end <= limit)
}

fn private_loads(value: &Expr, sp: u16) -> bool {
    match value {
        Expr::Load { addr, width, .. } => {
            private_address(addr, *width, sp) && private_loads(addr, sp)
        }
        _ => vlk_ir::ir::visit::children(value)
            .into_iter()
            .all(|child| private_loads(child, sp)),
    }
}

/// Atomics order shared memory even at a disjoint address: only register expressions
/// and loads from an unescaped frame may cross one. Incoming stack arguments remain
/// shared with the caller.
pub(crate) fn crosses_atomic(value: &Expr, sp: u16, private_frame: bool) -> bool {
    !vlk_ir::ir::visit::reads_memory(value) || (private_frame && private_loads(value, sp))
}

/// Whether `value` is the same computed before or after `stmt`, as far as
/// `stmt` orders memory or changes how floats round.
pub(crate) fn crosses_barrier(value: &Expr, stmt: &Stmt, sp: u16, private_frame: bool) -> bool {
    !memory_ordering_barrier(stmt)
        || (crosses_atomic(value, sp, private_frame) && !rounds_otherwise(value, stmt))
}

/// Whether `stmt` may change how the floats in `value` round.
fn rounds_otherwise(value: &Expr, stmt: &Stmt) -> bool {
    matches!(&stmt.kind, StmtKind::Machine { instruction, .. }
        if instruction.uses_float_environment())
        && crate::passes::read_once::floats(value)
}

/// Whether an address in the frame is used as a value: stored, passed, or
/// computed with, rather than only loaded and stored through.
pub fn frame_address_escapes(ir: &FunctionIr, sp: u16) -> bool {
    frame_addresses_escape(&ir.blocks, sp)
}

/// Fuses `t = *p; t = op(t, x); *p = t` into `*p = op(*p, x)` when the
/// temporary is read nowhere else in the block.
pub fn fuse_load_op_store(ir: &mut FunctionIr) {
    crate::passes::checked(
        "passes::memory::fuse_load_op_store",
        ir,
        fuse_load_op_store_unchecked,
    )
}

fn fuse_load_op_store_unchecked(ir: &mut FunctionIr) {
    let live_out = vlk_ir::ir::cfg::live_out(ir);
    let sp = stack_pointer(ir.isa);
    let private_frame = fixed_private_frame(ir, sp);
    for (block, live_out) in ir.blocks.iter_mut().zip(&live_out) {
        fuse_block(block, live_out, sp, private_frame);
    }
}

/// True when something after `from` reads the temporary before redefining
/// it, in this block or, through the block's exit, in a later one.
fn read_later(
    stmts: &[Stmt],
    from: usize,
    dest: u16,
    live_out: &rustc_hash::FxHashSet<u16>,
) -> bool {
    for stmt in &stmts[from..] {
        let (writes, reads) = statement_registers(stmt);
        if reads.contains(&dest) {
            return true;
        }
        if writes.contains(&dest) {
            return false;
        }
    }
    live_out.contains(&dest)
}

fn fuse_block(
    block: &mut vlk_ir::ir::Block,
    live_out: &rustc_hash::FxHashSet<u16>,
    sp: u16,
    private_frame: bool,
) {
    let mut fused = vec![false; block.stmts.len()];
    let mut index = 0;
    while index < block.stmts.len() {
        let Some((op_at, store_at, update)) =
            update_from(&block.stmts, index, live_out, sp, private_frame)
        else {
            index += 1;
            continue;
        };
        store_update(&mut block.stmts[store_at], &update);
        fused[index] = true;
        fused[op_at] = true;
        index = store_at + 1;
    }
    let mut fused = fused.into_iter();
    block.stmts.retain(|_| !fused.next().unwrap_or(false));
}

/// The update of memory that starts with the load at `index`: the statement
/// that computes it, the store that ends it, and what it stores.
fn update_from(
    stmts: &[Stmt],
    index: usize,
    live_out: &rustc_hash::FxHashSet<u16>,
    sp: u16,
    private_frame: bool,
) -> Option<(usize, usize, Expr)> {
    let back = |op_at, dest, address: &Expr, update: Expr| {
        store_back(
            stmts,
            op_at,
            dest,
            address,
            &update,
            live_out,
            (sp, private_frame),
        )
        .map(|store_at| (op_at, store_at, update))
    };
    // The update may already carry its load: `t = op(*p, x); *p = t`.
    if let Some((dest, address, update)) = inline_update(&stmts[index]) {
        return back(index, dest, &address, update);
    }
    let (dest, address, load) = temporary_load(&stmts[index])?;
    let mut sources = rustc_hash::FxHashSet::default();
    vlk_ir::ir::visit::collect_reads(&load, &mut sources);
    if sources.contains(&dest) {
        return None;
    }
    // The next statement to touch the temporary must be the update of it.
    let mut op_at = index + 1;
    loop {
        let stmt = stmts.get(op_at)?;
        if !moves_past(&load, stmt, sp, private_frame) {
            return None;
        }
        let (writes, reads) = statement_registers(stmt);
        if writes.contains(&dest) {
            break;
        }
        if reads.contains(&dest) || fusion_barrier(stmt, &sources) {
            return None;
        }
        op_at += 1;
    }
    let StmtKind::Assign {
        dest: written,
        value,
        ..
    } = &stmts[op_at].kind
    else {
        return None;
    };
    if !updates(value, dest) {
        return None;
    }
    let mut update = super::copies::truncated(value, written.width);
    if !super::copies::substitute_in(&mut update, dest, 64, &load) {
        return None;
    }
    back(op_at, dest, &address, update)
}

/// Whether the machine statement `stmt`, if it is one that orders memory or
/// rounding, lets `value` be computed after it.
fn moves_past(value: &Expr, stmt: &Stmt, sp: u16, private_frame: bool) -> bool {
    !memory_ordering_barrier(stmt)
        || (crosses_barrier(value, stmt, sp, private_frame)
            && vlk_ir::ir::visit::statement_writes(stmt).is_empty())
}

fn temporary_load(stmt: &Stmt) -> Option<(u16, Expr, Expr)> {
    let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
        return None;
    };
    let inner = strip_mask(value);
    let Expr::Load { addr, .. } = inner else {
        return None;
    };
    Some((
        dest.index,
        addr.as_ref().clone(),
        super::copies::truncated(value, dest.width),
    ))
}

/// Whether `value` is an operation on `dest` and something that does not
/// read it.
fn updates(value: &Expr, dest: u16) -> bool {
    let Expr::Bin { lhs, rhs, .. } = strip_mask(value) else {
        return false;
    };
    reads_temporary(lhs, dest) && vlk_ir::ir::visit::count_register(rhs, dest) == 0
}

fn inline_update(stmt: &Stmt) -> Option<(u16, Expr, Expr)> {
    let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
        return None;
    };
    let Expr::Bin { lhs, .. } = strip_mask(value) else {
        return None;
    };
    let read = strip_mask(lhs);
    let Expr::Load { addr, .. } = read else {
        return None;
    };
    Some((
        dest.index,
        addr.as_ref().clone(),
        super::copies::truncated(value, dest.width),
    ))
}

/// The statement storing the temporary back to the address it read,
/// provided nothing observes the temporary in between or after.
fn store_back(
    stmts: &[Stmt],
    op_at: usize,
    dest: u16,
    address: &Expr,
    update: &Expr,
    live_out: &rustc_hash::FxHashSet<u16>,
    (sp, private_frame): (u16, bool),
) -> Option<usize> {
    let mut sources = rustc_hash::FxHashSet::default();
    vlk_ir::ir::visit::collect_reads(update, &mut sources);
    if sources.contains(&dest) {
        return None;
    }
    for (store_at, stmt) in stmts.iter().enumerate().skip(op_at + 1) {
        if !moves_past(update, stmt, sp, private_frame) {
            return None;
        }
        if let StmtKind::Store { addr, value, .. } = &stmt.kind
            && addr == address
            && reads_temporary(value, dest)
        {
            return (!read_later(stmts, store_at + 1, dest, live_out)).then_some(store_at);
        }
        let (writes, reads) = statement_registers(stmt);
        if reads.contains(&dest) || writes.contains(&dest) || fusion_barrier(stmt, &sources) {
            return None;
        }
    }
    None
}

fn fusion_barrier(stmt: &Stmt, sources: &rustc_hash::FxHashSet<u16>) -> bool {
    if sources
        .iter()
        .any(|register| vlk_ir::ir::visit::statement_writes_register(stmt, *register))
    {
        return true;
    }
    match &stmt.kind {
        StmtKind::Assign { value, .. } => vlk_ir::ir::visit::reads_memory(value),
        _ => !memory_ordering_barrier(stmt),
    }
}

/// Puts `update` in place of the temporary `stmt` stores, with the bits the
/// store keeps of it.
fn store_update(stmt: &mut Stmt, update: &Expr) {
    let StmtKind::Store { value, width, .. } = &mut stmt.kind else {
        return;
    };
    let mut kept = u64::MAX;
    let mut inner = &*value;
    while let Expr::Bin { lhs, rhs, .. } = inner
        && let Expr::Const(mask) = rhs.as_ref()
    {
        kept &= mask;
        inner = lhs;
    }
    if let Expr::Reg { width, .. } = inner {
        kept &= vlk_ir::ir::semantics::mask(u32::from(*width));
    }
    let stored = vlk_ir::ir::semantics::mask(u32::from(*width) * 8);
    *value = if kept & stored == stored {
        update.clone()
    } else {
        Expr::bin(vlk_ir::ir::BinOp::And, update.clone(), Expr::Const(kept))
    };
}

fn reads_temporary(value: &Expr, dest: u16) -> bool {
    let Expr::Reg { index, .. } = strip_mask(value) else {
        return false;
    };
    *index == dest
}

/// Peels a `& mask` off the expression when the mask only truncates.
pub(crate) fn strip_mask(expr: &Expr) -> &Expr {
    match expr {
        Expr::Bin {
            op: vlk_ir::ir::BinOp::And,
            lhs,
            rhs,
        } => match rhs.as_ref() {
            Expr::Const(0xff)
            | Expr::Const(0xffff)
            | Expr::Const(0xffff_ffff)
            | Expr::Const(u64::MAX) => strip_mask(lhs),
            _ => expr,
        },
        _ => expr,
    }
}

#[cfg(test)]
mod tests;
