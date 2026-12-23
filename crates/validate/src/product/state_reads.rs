//! Reads of a floating-point status or control register that nothing uses.

use rustc_hash::FxHashSet;
use vlk_ir::ir::MachineInstruction::{ArmFloatStatus, X87Word};
use vlk_ir::ir::visit::{collect_statement_reads, for_each_write};
use vlk_ir::ir::{Block, Stmt, StmtKind};

use super::Application;

/// Whether `stmt` only reads such a register, which changes nothing but its outputs.
fn reads_state(stmt: &Stmt) -> bool {
    matches!(
        &stmt.kind,
        StmtKind::Machine {
            instruction: ArmFloatStatus { write: false } | X87Word { .. },
            ..
        }
    )
}

/// `application` without the reads on either side whose outputs nothing reads, where a
/// block of one side has more of them than the other's: such a read has no effect, so
/// each side does the same without it.
pub(super) fn without_unread(application: &Application) -> Option<Application> {
    let count = |block: &Block| block.stmts.iter().filter(|stmt| reads_state(stmt)).count();
    if application
        .before
        .iter()
        .zip(&application.after)
        .all(|(old, new)| count(old) == count(new))
    {
        return None;
    }
    let mut kept = application.clone();
    let unread = [&application.before, &application.after]
        .map(|blocks| unread(blocks, &application.landing_pads));
    let mut frames = kept.frames.as_mut();
    for (side, (blocks, unread)) in [&mut kept.before, &mut kept.after]
        .into_iter()
        .zip(&unread)
        .enumerate()
    {
        for (index, (block, unread)) in blocks.iter_mut().zip(unread).enumerate() {
            drop_places(&mut block.stmts, unread);
            if let Some(frames) = &mut frames {
                let offsets = if side == 0 {
                    &mut frames.before
                } else {
                    &mut frames.after
                };
                drop_places(&mut offsets[index], unread);
            }
        }
    }
    // Scratch a call passes by is named by where the call stands.
    kept.scratch_reads = std::mem::take(&mut kept.scratch_reads)
        .into_iter()
        .map(|((start, at), scratch)| {
            let dropped = application
                .before
                .iter()
                .position(|block| block.start == start)
                .map_or(0, |index| {
                    unread[0][index].iter().filter(|&&gone| gone < at).count()
                });
            ((start, at - dropped), scratch)
        })
        .collect();
    Some(kept)
}

fn drop_places<T>(items: &mut Vec<T>, places: &[usize]) {
    let mut at = 0;
    items.retain(|_| {
        at += 1;
        !places.contains(&(at - 1))
    });
}

/// Where each block has such a read whose outputs are written again, or the function
/// left, on every path before anything reads them. A block that goes on where the blocks
/// do not say may be followed by a read of any register.
fn unread(blocks: &[Block], landing_pads: &[(u64, Vec<(u64, u64)>)]) -> Vec<Vec<usize>> {
    let successors = vlk_ir::ir::cfg::Cfg::new(blocks, landing_pads).successors;
    let outputs: FxHashSet<u16> = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| reads_state(stmt))
        .flat_map(|stmt| match &stmt.kind {
            StmtKind::Machine { outputs, .. } => outputs.as_slice(),
            _ => &[],
        })
        .map(|output| output.index)
        .collect();
    let mut entering = vec![FxHashSet::default(); blocks.len()];
    // The sets only grow, so this ends.
    loop {
        let mut changed = false;
        let mut found = Vec::new();
        for (index, block) in blocks.iter().enumerate() {
            let mut live: FxHashSet<u16> = if vlk_ir::ir::cfg::opaque(block) {
                outputs.clone()
            } else {
                successors[index]
                    .iter()
                    .flat_map(|&next| entering[next].iter().copied())
                    .collect()
            };
            // A landing pad is entered from the middle of the block, before what
            // follows the call is written.
            let thrown: FxHashSet<u16> = landing_pads
                .iter()
                .filter_map(|(pad, _)| blocks.iter().position(|block| block.start == *pad))
                .filter(|pad| successors[index].contains(pad))
                .flat_map(|pad| entering[pad].iter().copied())
                .collect();
            let mut places = Vec::new();
            for (at, stmt) in block.stmts.iter().enumerate().rev() {
                let mut used = false;
                for_each_write(stmt, |register| used |= live.contains(&register));
                if reads_state(stmt) && !used {
                    places.push(at);
                    continue;
                }
                for_each_write(stmt, |register| {
                    live.remove(&register);
                });
                collect_statement_reads(stmt, &mut live);
                if matches!(&stmt.kind, StmtKind::Call(_)) {
                    live.extend(&thrown);
                }
                if vlk_ir::ir::cfg::opaque(block) {
                    live.extend(&outputs);
                }
            }
            changed |= live != entering[index];
            entering[index] = live;
            found.push(places);
        }
        if !changed {
            return found;
        }
    }
}
