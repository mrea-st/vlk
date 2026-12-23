use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;

use super::FrameAccess;
use crate::passes::frame_slots::{Displacements, displacements, frame_slot};
use vlk_ir::ir::cfg::{self, Cfg, Place};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind};

/// An offset from an escaped frame pointer can cross any inferred slot boundary. One from
/// where the debug information declares an array or structure stays in that.
pub(super) fn offsets_frame_pointer(ir: &FunctionIr, sp: u16, frames: &Displacements) -> bool {
    fn based(expr: &Expr, pointers: &FxHashSet<u16>) -> bool {
        match expr {
            Expr::Reg { index, .. } => pointers.contains(index),
            Expr::Bin {
                op: BinOp::Add | BinOp::Sub,
                lhs,
                rhs,
                ..
            } => based(lhs, pointers) || based(rhs, pointers),
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => based(lhs, pointers),
            _ => false,
        }
    }
    let declared = super::debug::aggregates(ir);
    let cfg = Cfg::of(ir);
    let mut analysis = cfg::analysis(
        |pointers: &mut FxHashSet<u16>, at: Place, stmt| {
            let frame = frames[at.block].get(at.position).copied().flatten();
            let assigned = match &stmt.kind {
                StmtKind::Assign { dest, value, .. } if dest.index != sp => {
                    let slot = frame.and_then(|frame| frame_slot(value, frame, sp));
                    let unbounded = slot.is_some_and(|at| at < 0 && !declared.contains(&at));
                    (based(value, pointers) || unbounded).then_some(dest.index)
                }
                _ => None,
            };
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                pointers.remove(&register);
            });
            pointers.extend(assigned);
        },
        |known, other| {
            let before = known.len();
            known.extend(other);
            known.len() != before
        },
    );
    let start = [(0, FxHashSet::default())];
    let entries = cfg::forward(&mut analysis, &ir.blocks, &cfg, start);
    let mut found = false;
    cfg::visit(&mut analysis, &ir.blocks, &entries, |pointers, at, stmt| {
        found |= cfg.leaves(at.block) && !pointers.is_empty();
        let mut pending = super::frame_operands(stmt);
        while let Some(value) = pending.pop() {
            found |= matches!(
                value,
                Expr::Bin {
                    op: BinOp::Add | BinOp::Sub,
                    ..
                }
            ) && based(value, pointers);
            pending.extend(vlk_ir::ir::visit::children(value));
        }
    });
    found
}

/// A pointer advanced in a loop can also address slots below its initial
/// value. Those slots must share its C object even at different access widths.
pub(super) fn extend(
    ir: &FunctionIr,
    sp: u16,
    frames: &Displacements,
    accesses: &mut Vec<FrameAccess>,
) {
    let mut starts = BTreeMap::new();
    let mut advanced = FxHashSet::default();
    let mut invalid = FxHashSet::default();
    for (block, frame) in ir.blocks.iter().zip(frames) {
        for (stmt, frame) in block.stmts.iter().zip(frame) {
            let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
                invalid.extend(vlk_ir::ir::visit::statement_writes(stmt));
                continue;
            };
            if dest.width != 64 || dest.index == sp {
                invalid.insert(dest.index);
                continue;
            }
            if let Some(slot) = frame.and_then(|frame| frame_slot(value, frame, sp))
                && slot < 0
            {
                if starts
                    .insert(dest.index, slot)
                    .is_some_and(|old| old != slot)
                {
                    invalid.insert(dest.index);
                }
            } else if let Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } = value
                && matches!(lhs.as_ref(), Expr::Reg { index, width: 64 } if *index == dest.index)
                && matches!(rhs.as_ref(), Expr::Const(..))
            {
                advanced.insert(dest.index);
            } else {
                invalid.insert(dest.index);
            }
        }
    }
    starts.retain(|index, _| advanced.contains(index) && !invalid.contains(index));
    if starts.is_empty() {
        return;
    }
    let mut lowest = starts.clone();
    let mut inspect = |addr: &Expr| {
        vlk_ir::ir::visit::for_each_expr_read(addr, &mut |index| {
            if let Some(lowest) = lowest.get_mut(&index)
                && let Some(delta) = frame_slot(addr, 0, index)
                && let Some(slot) = starts[&index].checked_add(delta)
            {
                *lowest = slot.min(*lowest);
            }
        });
    };
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Store { addr, .. } = &stmt.kind {
            inspect(addr);
        }
        let mut pending = super::frame_operands(stmt);
        while let Some(expr) = pending.pop() {
            if let Expr::Load { addr, .. } = expr {
                inspect(addr);
            }
            pending.extend(vlk_ir::ir::visit::children(expr));
        }
    }
    for (index, start) in starts {
        let lowest = lowest[&index];
        if lowest < start {
            for slot in [lowest, start] {
                accesses.push((
                    Some(slot),
                    Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(slot as u64)),
                    0,
                    Some(false),
                ));
            }
        }
    }
}

/// Where the accesses at an index into each slot end, as far as the range of the index is
/// proved, and the slots where it is for every access.
pub(super) fn extents(ir: &FunctionIr, sp: u16) -> (FxHashMap<i64, i64>, FxHashSet<i64>) {
    let mut extents = FxHashMap::default();
    let mut unproved = FxHashSet::default();
    let mut indexed = false;
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Store { addr, .. } = &stmt.kind {
            indexed |= super::offset_local(addr, sp).is_some();
        }
        let mut pending = super::frame_operands(stmt);
        while let Some(value) = pending.pop() {
            if let Expr::Load { addr, .. } = value {
                indexed |= super::offset_local(addr, sp).is_some();
            }
            pending.extend(vlk_ir::ir::visit::children(value));
        }
    }
    if !indexed
        || ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, sp))
    {
        return Default::default();
    }
    let Some(ssa) = crate::ssa::build(ir) else {
        return Default::default();
    };
    let Some(&renamed_sp) = ssa.entry.get(&sp) else {
        return Default::default();
    };
    let ranges = crate::ssa::ranges::Ranges::solve(&ssa);
    let frames = displacements(ir);
    let block_pairs = ir.blocks.iter().zip(&ssa.ir.blocks).enumerate();
    for (index, (block, renamed)) in block_pairs {
        for ((stmt, renamed), frame) in block.stmts.iter().zip(&renamed.stmts).zip(&frames[index]) {
            let Some(frame) = *frame else {
                continue;
            };
            let mut inspect = |addr: &Expr, renamed: &Expr, width: u8| {
                let Some((base, _)) = super::offset_local(addr, sp) else {
                    return;
                };
                let Some(slot) = frame_slot(&base, frame, sp).filter(|slot| *slot < 0) else {
                    return;
                };
                let end = super::offset_local(renamed, renamed_sp).and_then(|(_, terms)| {
                    let high = terms.iter().try_fold(0u64, |high, term| {
                        high.checked_add(ranges.eval(term, index, 32)?.hi)
                    })?;
                    slot.checked_add(i64::try_from(high).ok()?)?
                        .checked_add(i64::from(width))
                        .filter(|end| *end <= 0 && *end > slot)
                });
                if let Some(end) = end {
                    extents
                        .entry(slot)
                        .and_modify(|known: &mut i64| *known = (*known).max(end))
                        .or_insert(end);
                } else {
                    unproved.insert(slot);
                }
            };
            if let (
                Stmt {
                    kind: StmtKind::Store { addr, width, .. },
                    ..
                },
                Stmt {
                    kind: StmtKind::Store { addr: renamed, .. },
                    ..
                },
            ) = (stmt, renamed)
            {
                inspect(addr, renamed, *width);
            }
            let mut pending: Vec<_> = stmt
                .operands()
                .into_iter()
                .zip(renamed.operands())
                .collect();
            while let Some((value, renamed)) = pending.pop() {
                if let (Expr::Load { addr, width, .. }, Expr::Load { addr: renamed, .. }) =
                    (value, renamed)
                {
                    inspect(addr, renamed, *width);
                }
                pending.extend(
                    vlk_ir::ir::visit::children(value)
                        .into_iter()
                        .zip(vlk_ir::ir::visit::children(renamed)),
                );
            }
        }
    }
    let proved = extents
        .keys()
        .copied()
        .filter(|slot| !unproved.contains(slot))
        .collect();
    (extents, proved)
}
