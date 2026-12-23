use crate::passes::frame::reads_outside_frame;
use vlk_ir::ir::cfg::{cyclic_blocks, live_out, opaque};
use vlk_ir::ir::visit::{collect_statement_reads, for_each_write};
use vlk_ir::ir::{FunctionIr, Stmt, StmtKind};

/// Dead-store elimination over the control flow graph: removes a definition
/// that no path reads before overwriting it.
pub fn dce_flow(ir: &mut FunctionIr) {
    crate::passes::checked("passes::dce::dce_flow", ir, dce_flow_unchecked)
}

fn dce_flow_unchecked(ir: &mut FunctionIr) {
    let live_out = live_out(ir);
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    for (index, mut live) in live_out.into_iter().enumerate() {
        if opaque(&ir.blocks[index]) {
            continue;
        }
        let mut keep: Vec<bool> = vec![true; ir.blocks[index].stmts.len()];
        let reversed_statements = ir.blocks[index].stmts.iter().enumerate().rev();
        for (position, stmt) in reversed_statements {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && !live.contains(&dest.index)
                && vlk_ir::ir::visit::count_register(value, dest.index) == 0
                && !reads_outside_frame(value, sp)
            {
                keep[position] = false;
                continue;
            }
            if reads_state_unread(stmt, |register| live.contains(&register)) {
                keep[position] = false;
                continue;
            }
            for_each_write(stmt, |written| {
                live.remove(&written);
            });
            collect_statement_reads(stmt, &mut live);
            // A callee is entered with the stack pointer.
            if matches!(&stmt.kind, StmtKind::Call(_)) {
                live.insert(sp);
            }
        }
        let kept: Vec<Stmt> = ir.blocks[index]
            .stmts
            .drain(..)
            .zip(keep)
            .filter_map(|(stmt, keep)| keep.then_some(stmt))
            .collect();
        ir.blocks[index].stmts = kept;
    }
}

/// Drops the reads of a floating-point status or control register that the passes
/// before left unread.
pub fn drop_unread_state(ir: &mut FunctionIr) {
    let mut stmts = ir.blocks.iter().flat_map(|block| &block.stmts);
    if stmts.any(|stmt| reads_state_unread(stmt, |_| false)) {
        dce(ir);
    }
}

/// Whether `stmt` only reads a floating-point status or control register, which
/// changes nothing, into registers that are not `live`.
fn reads_state_unread(stmt: &Stmt, live: impl Fn(u16) -> bool) -> bool {
    use vlk_ir::ir::MachineInstruction::{ArmFloatStatus, X87Word};
    matches!(
        &stmt.kind,
        StmtKind::Machine {
            instruction: ArmFloatStatus { write: false } | X87Word { .. },
            outputs,
            ..
        } if !outputs.iter().any(|output| live(output.index))
    )
}

/// Per-block dead-store removal: drops an assignment whose destination no
/// other block reads and that is overwritten or never read later in its block.
pub fn dce(ir: &mut FunctionIr) {
    crate::passes::checked("passes::dce::dce", ir, dce_unchecked)
}

/// Drops the assignments to a register that only those assignments read,
/// such as a sticky flag set from its own value, where the convention lets
/// the function leave the register changed and no call or return reads it.
fn drop_self_updates(ir: &mut FunctionIr) {
    let statements = || ir.blocks.iter().flat_map(|block| &block.stmts);
    if statements().any(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. })) {
        return;
    }
    let convention = ir.convention;
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let mut read = rustc_hash::FxHashSet::default();
    for stmt in statements() {
        let reads = vlk_ir::ir::visit::statement_reads(stmt);
        match &stmt.kind {
            StmtKind::Assign { dest, .. } => {
                read.extend(reads.into_iter().filter(|r| *r != dest.index))
            }
            // A callee is entered with the stack pointer.
            StmtKind::Call(_) => {
                read.extend(reads);
                read.insert(sp);
            }
            _ => read.extend(reads),
        }
    }
    let faint = |register: u16| {
        convention.clobbered().contains(&register)
            && !read.contains(&register)
            && !convention.call_reads().any(|other| other == register)
            && !convention.results().contains(&register)
    };
    for block in &mut ir.blocks {
        block.stmts.retain(|stmt| {
            !matches!(&stmt.kind, StmtKind::Assign { dest, value, .. }
                if faint(dest.index) && !reads_outside_frame(value, sp))
        });
    }
}

fn dce_unchecked(ir: &mut FunctionIr) {
    drop_self_updates(ir);
    // A copy of a register into itself, as a restore after a call that
    // left the register alone becomes, does nothing.
    for block in &mut ir.blocks {
        block.stmts.retain(|stmt| {
            !matches!(&stmt.kind, StmtKind::Assign {
                dest,
                value: vlk_ir::ir::Expr::Reg { index, width: 64 },
                ..
            } if dest.width == 64 && *index == dest.index)
        });
    }
    let reads = vlk_ir::ir::def_use::Reads::new(&ir.blocks);
    // A block inside a cycle reads its own live-outs again on the next
    // iteration, so its own reads are live at its boundary too.
    let cyclic = cyclic_blocks(ir);
    // A register live on leaving the block, such as one a tail call through
    // an indirect jump reads, is kept too.
    let live_out = live_out(ir);
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    for (index, block) in ir.blocks.iter_mut().enumerate() {
        if opaque(block) {
            continue;
        }
        let own_live = cyclic.contains(&index);
        let live = &live_out[index];
        let outer = |register: u16| {
            (own_live && reads.in_block(index, register) > 0)
                || live.contains(&register)
                || reads.elsewhere(index, register)
        };
        drop_dead_assignments(block, &outer, live, sp);
    }
}

fn drop_dead_assignments(
    block: &mut vlk_ir::ir::Block,
    outer_reads: &impl Fn(u16) -> bool,
    live_out: &rustc_hash::FxHashSet<u16>,
    sp: u16,
) {
    // The registers a kept later statement reads before one writes them.
    let mut live = rustc_hash::FxHashSet::default();
    let mut written = rustc_hash::FxHashSet::default();
    let mut keep: Vec<bool> = vec![true; block.stmts.len()];
    for (index, stmt) in block.stmts.iter().enumerate().rev() {
        // A read of memory outside the frame may be volatile, so it stays;
        // dead arithmetic, even a division, is removed.
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind
            && !live.contains(&dest.index)
            && !outer_reads(dest.index)
            && !reads_outside_frame(value, sp)
        {
            keep[index] = false;
            continue;
        }
        if reads_state_unread(stmt, |register| {
            live.contains(&register) || !written.contains(&register) && live_out.contains(&register)
        }) {
            keep[index] = false;
            continue;
        }
        for_each_write(stmt, |register| {
            live.remove(&register);
            written.insert(register);
        });
        collect_statement_reads(stmt, &mut live);
        // A callee is entered with the stack pointer.
        if matches!(&stmt.kind, StmtKind::Call(_)) {
            live.insert(sp);
        }
    }
    let kept: Vec<Stmt> = block
        .stmts
        .drain(..)
        .zip(keep)
        .filter_map(|(stmt, keep)| keep.then_some(stmt))
        .collect();
    block.stmts = kept;
}

#[cfg(test)]
mod tests;
