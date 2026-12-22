use crate::passes::frame::reads_outside_frame;
use vlk_ir::ir::cfg::{cyclic_blocks, live_in, live_outs, opaque};
use vlk_ir::ir::visit::statement_registers;
use vlk_ir::ir::{FunctionIr, Stmt};

/// Dead-store elimination over the control flow graph: removes a definition
/// that no path reads before overwriting it.
pub fn dce_flow(ir: &mut FunctionIr) {
    crate::passes::checked("passes::dce::dce_flow", ir, dce_flow_unchecked)
}

fn dce_flow_unchecked(ir: &mut FunctionIr) {
    let live_out = live_outs(ir, &live_in(ir));
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    for (index, mut live) in live_out.into_iter().enumerate() {
        if opaque(&ir.blocks[index]) {
            continue;
        }
        let mut keep: Vec<bool> = vec![true; ir.blocks[index].stmts.len()];
        let reversed_statements = ir.blocks[index].stmts.iter().enumerate().rev();
        for (position, stmt) in reversed_statements {
            let (writes, reads) = statement_registers(stmt);
            let pure = match stmt {
                Stmt::Assign { value, .. } => !reads_outside_frame(value, sp),
                _ => true,
            };
            if let Stmt::Assign { dest, value, .. } = stmt {
                let mut own = rustc_hash::FxHashSet::default();
                vlk_ir::ir::visit::collect_reads(value, &mut own);
                if pure && !live.contains(&dest.index) && !own.contains(&dest.index) {
                    keep[position] = false;
                    continue;
                }
            }
            // Reading the floating-point status register changes nothing.
            if let Stmt::Machine {
                instruction: vlk_ir::ir::MachineInstruction::ArmFloatStatus { write: false },
                outputs,
                ..
            } = stmt
                && outputs.iter().all(|output| !live.contains(&output.index))
            {
                keep[position] = false;
                continue;
            }
            for written in &writes {
                live.remove(written);
            }
            live.extend(reads);
            // A callee is entered with the stack pointer.
            if matches!(stmt, Stmt::Call { .. }) {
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
    if statements().any(|stmt| matches!(stmt, Stmt::Unsupported { .. })) {
        return;
    }
    let convention = ir.convention;
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let mut read = rustc_hash::FxHashSet::default();
    for stmt in statements() {
        let reads = vlk_ir::ir::visit::statement_reads(stmt);
        match stmt {
            Stmt::Assign { dest, .. } => {
                read.extend(reads.into_iter().filter(|r| *r != dest.index))
            }
            // A callee is entered with the stack pointer.
            Stmt::Call { .. } => {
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
            !matches!(stmt, Stmt::Assign { dest, value, .. }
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
            !matches!(stmt, Stmt::Assign {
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
    let live_in = live_in(ir);
    let live_out = live_outs(ir, &live_in);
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
        // A removed statement can strand the one feeding it, so sweep until
        // nothing changes.
        loop {
            let before = block.stmts.len();
            drop_dead_assignments(block, &outer, sp);
            if block.stmts.len() == before {
                break;
            }
        }
    }
}

fn drop_dead_assignments(
    block: &mut vlk_ir::ir::Block,
    outer_reads: &impl Fn(u16) -> bool,
    sp: u16,
) {
    let registers: Vec<_> = block
        .stmts
        .iter()
        .map(|stmt| {
            let (writes, mut reads) = statement_registers(stmt);
            // A callee is entered with the stack pointer.
            if matches!(stmt, Stmt::Call { .. }) {
                reads.insert(sp);
            }
            (writes, reads)
        })
        .collect();
    let mut keep: Vec<bool> = vec![true; block.stmts.len()];
    for (index, stmt) in block.stmts.iter().enumerate() {
        let Stmt::Assign { dest, value, .. } = stmt else {
            continue;
        };
        // A read of memory outside the frame may be volatile, so it stays;
        // dead arithmetic, even a division, is removed.
        if reads_outside_frame(value, sp) {
            continue;
        }
        if outer_reads(dest.index) {
            continue;
        }
        let mut dead = true;
        for (writes, reads) in &registers[index + 1..] {
            if reads.contains(&dest.index) {
                dead = false;
                break;
            }
            if writes.contains(&dest.index) {
                break;
            }
        }
        keep[index] = !dead;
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
