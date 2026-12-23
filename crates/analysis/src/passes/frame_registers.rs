//! Addresses of locals a register carries, rewritten as the stack pointer plus an
//! offset. Unoptimized code may also spill such an address to a frame slot of its own.

mod objects;

use rustc_hash::FxHashSet;

use super::stack_origins::{Origins, origin, origins, transfer};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, StmtKind};
use vlk_types::types::Convention;

/// A variadic function's register save area is left alone: its end names the area, not
/// the slot above it. Only the C conventions are taken: a callee under another may write
/// its results into the caller's frame. Returns the ranges of the frame objects found.
pub fn rebase(ir: &mut FunctionIr) -> Vec<(i64, i64)> {
    if ir.blocks.is_empty()
        || ir.variadic
        || !matches!(
            ir.convention,
            Convention::SysV
                | Convention::Win64
                | Convention::Aapcs64
                | Convention::AppleArm64
                | Convention::Lp64
                | Convention::N64
        )
    {
        return Vec::new();
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    super::checked("passes::frame_registers::unspill", ir, |ir| unspill(ir, sp));
    let Some(entries) = origins(ir, &Origins::from([(sp, Some(0))])) else {
        return Vec::new();
    };
    let objects = objects::ranges(ir, &entries, sp);
    super::checked("passes::frame_registers::rebase", ir, |ir| {
        rebase_addresses(ir, entries, sp);
    });
    super::checked(
        "passes::frame_registers::drop_unread_frame_addresses",
        ir,
        |ir| drop_unread_frame_addresses(ir, sp),
    );
    objects
}

fn rebase_addresses(ir: &mut FunctionIr, entries: Vec<Option<Origins>>, sp: u16) {
    for (block, entry) in ir.blocks.iter_mut().zip(entries) {
        let Some(mut state) = entry else {
            continue;
        };
        for stmt in &mut block.stmts {
            let original = stmt.clone();
            let moves_sp =
                matches!(&mut stmt.kind, StmtKind::Assign { dest, .. } if dest.index == sp);
            if !moves_sp && let Some(Some(frame)) = state.get(&sp).copied() {
                for value in stmt.operands_mut() {
                    rebase_value(value, &state, sp, frame, true);
                }
            }
            transfer(&original, &mut state);
        }
    }
}

/// Drops the assignments of local addresses nothing reads before the
/// variable is set again, once their uses are rewritten: such an address goes
/// nowhere, and kept, it would count as one taken.
fn drop_unread_frame_addresses(ir: &mut FunctionIr, sp: u16) {
    use vlk_ir::ir::cfg::{live_out, opaque};
    if ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. }))
    {
        return;
    }
    let read: FxHashSet<u16> = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(vlk_ir::ir::visit::statement_reads)
        .collect();
    let live_out = live_out(ir);
    for (block, mut live) in ir.blocks.iter_mut().zip(live_out) {
        if opaque(block) {
            continue;
        }
        let mut keep = vec![true; block.stmts.len()];
        for (position, stmt) in block.stmts.iter().enumerate().rev() {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && dest.width == 64
                && base_register(value) == Some(sp)
                && vlk_ir::ir::is_temp(dest.index)
                && !live.contains(&dest.index)
                && !ir
                    .variable_registers
                    .get(&dest.index)
                    .is_some_and(|physical| read.contains(physical))
            {
                keep[position] = false;
                continue;
            }
            let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
            for written in &writes {
                live.remove(written);
            }
            live.extend(reads);
            if matches!(&stmt.kind, StmtKind::Call(_)) {
                live.insert(sp);
            }
        }
        let mut keep = keep.into_iter();
        block.stmts.retain(|_| keep.next().unwrap_or(true));
    }
}

/// Only where the value is used as an address: a whole operand, a load or
/// store address, or the base of a constant offset from one. Elsewhere, as under a
/// mask, the stack pointer could not be named as a local.
fn rebase_value(expr: &mut Expr, state: &Origins, sp: u16, frame: i64, pointer: bool) {
    let stack_pointer_expression = match expr {
        Expr::Reg { index, width: 64 } => *index == sp,
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => matches!(
            (lhs.as_ref(), rhs.as_ref()),
            (Expr::Reg { index, width: 64 }, Expr::Const(_)) if *index == sp
        ),
        _ => false,
    };
    if pointer
        && !stack_pointer_expression
        && base_register(expr).is_some()
        && let Some(Some(offset)) = origin(expr, state)
        && offset < 0
        && let Some(delta) = offset.checked_sub(frame)
    {
        *expr = frame_address(sp, delta);
        return;
    }
    match expr {
        Expr::Load { addr, .. } => rebase_value(addr, state, sp, frame, true),
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            rebase_value(lhs, state, sp, frame, pointer);
            rebase_value(rhs, state, sp, frame, pointer);
        }
        other => {
            for child in vlk_ir::ir::visit::children_mut(other) {
                rebase_value(child, state, sp, frame, false);
            }
        }
    }
}

fn frame_address(sp: u16, delta: i64) -> Expr {
    if delta == 0 {
        Expr::reg(sp, 64)
    } else {
        Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(delta as u64))
    }
}

/// The stores stay, as a callee may read the slot as an argument. Nothing takes the
/// slot's address, and no address of the frame leaves the function, so only a store at
/// an unknown place in the frame could change it.
fn unspill(ir: &mut FunctionIr, sp: u16) {
    let Some(entries) = origins(ir, &Origins::from([(sp, Some(0))])) else {
        return;
    };
    let mut accesses: Vec<(i64, u8, Option<Option<i64>>)> = Vec::new();
    let mut taken: FxHashSet<i64> = FxHashSet::default();
    for (block, entry) in ir.blocks.iter().zip(&entries) {
        let Some(mut state) = entry.clone() else {
            continue;
        };
        for stmt in &block.stmts {
            match &stmt.kind {
                StmtKind::Store {
                    addr, value, width, ..
                } => match origin(addr, &state) {
                    Some(Some(offset)) => {
                        accesses.push((offset, *width, Some(origin(value, &state).flatten())));
                    }
                    Some(None) => return,
                    None => {}
                },
                StmtKind::Unsupported { .. } => return,
                StmtKind::Machine { instruction, .. }
                    if instruction.access() == vlk_ir::ir::MachineAccess::Unknown =>
                {
                    return;
                }
                _ => {}
            }
            for value in stmt.operands() {
                let address =
                    matches!(&stmt.kind, StmtKind::Store { addr, .. } if std::ptr::eq(value, addr));
                frame_uses(
                    value,
                    &state,
                    if address {
                        OperandUse::Address
                    } else {
                        OperandUse::Value
                    },
                    /* pointer */ true,
                    &mut accesses,
                    &mut taken,
                );
            }
            transfer(stmt, &mut state);
        }
    }
    let mut spills: rustc_hash::FxHashMap<i64, i64> = rustc_hash::FxHashMap::default();
    for (offset, width, stored) in &accesses {
        let Some(Some(target)) = stored else {
            continue;
        };
        if *width != 8 || *offset >= 0 || *target >= 0 || taken.contains(offset) {
            continue;
        }
        let has_exclusive_access = accesses.iter().all(|(other, other_width, other_stored)| {
            let overlaps =
                *other < offset + 8 && other.saturating_add(i64::from(*other_width)) > *offset;
            !overlaps
                || (*other == *offset
                    && *other_width == 8
                    && other_stored.is_none_or(|value| value == Some(*target)))
        });
        if has_exclusive_access {
            spills.insert(*offset, *target);
        }
    }
    if spills.is_empty() {
        return;
    }
    let mut unspilled = ir.clone();
    for (block, entry) in unspilled.blocks.iter_mut().zip(entries) {
        let Some(mut state) = entry else {
            continue;
        };
        for stmt in &mut block.stmts {
            let original = stmt.clone();
            if let Some(Some(frame)) = state.get(&sp).copied() {
                for value in stmt.operands_mut() {
                    reload(value, &state, &spills, sp, frame, true);
                }
            }
            transfer(&original, &mut state);
        }
    }
    // Code given an address in the frame may reach any slot from it, the spills too:
    // nothing in the IR bounds the object it points into.
    if !frame_address_escapes(&unspilled, sp, &spills) {
        *ir = unspilled;
    }
}

/// Whether an address in the frame, the reloads of `spills` now among them, leaves the
/// function: passed to a callee, handed to a machine instruction, returned, or stored
/// other than to its own spill slot.
fn frame_address_escapes(
    ir: &FunctionIr,
    sp: u16,
    spills: &rustc_hash::FxHashMap<i64, i64>,
) -> bool {
    fn held(expr: &Expr, state: &Origins) -> bool {
        match expr {
            Expr::Reg { index, .. } => state.contains_key(index),
            Expr::Load { addr, .. } if origin(addr, state).is_some() => false,
            _ => vlk_ir::ir::visit::children(expr)
                .into_iter()
                .any(|child| held(child, state)),
        }
    }
    let Some(entries) = origins(ir, &Origins::from([(sp, Some(0))])) else {
        return true;
    };
    for (block, entry) in ir.blocks.iter().zip(entries) {
        let Some(mut state) = entry else {
            continue;
        };
        for stmt in &block.stmts {
            let escapes = match &stmt.kind {
                StmtKind::Store { addr, value, .. } => {
                    held(value, &state)
                        && !matches!(origin(addr, &state), Some(Some(slot)) if spills.contains_key(&slot))
                }
                StmtKind::Ret { value, .. } => held(value, &state),
                StmtKind::Call(_) | StmtKind::Machine { .. } => {
                    stmt.operands()
                        .into_iter()
                        .any(|operand| held(operand, &state))
                        || stmt
                            .unnamed_call_reads()
                            .into_iter()
                            .chain(
                                stmt.preserved_output_sources()
                                    .into_iter()
                                    .map(|(_, register)| register),
                            )
                            .any(|register| register != sp && state.contains_key(&register))
                }
                _ => false,
            };
            if escapes {
                return true;
            }
            transfer(stmt, &mut state);
        }
    }
    false
}

#[derive(Clone, Copy)]
enum OperandUse {
    Address,
    Value,
}

/// A slot loaded where its value could not be rewritten as an address, as under a mask,
/// counts as taken: it stays as it is.
fn frame_uses(
    expr: &Expr,
    state: &Origins,
    address: OperandUse,
    pointer: bool,
    accesses: &mut Vec<(i64, u8, Option<Option<i64>>)>,
    taken: &mut FxHashSet<i64>,
) {
    let address = matches!(address, OperandUse::Address);
    if let Expr::Load { addr, width, .. } = expr {
        if let Some(Some(offset)) = origin(addr, state) {
            accesses.push((offset, *width, None));
            if !pointer {
                taken.insert(offset);
            }
            return;
        }
        frame_uses(
            addr,
            state,
            OperandUse::Address,
            /* pointer */ true,
            accesses,
            taken,
        );
        return;
    }
    if !address && let Some(Some(offset)) = origin(expr, state) {
        taken.insert(offset);
        return;
    }
    let constant_offset = matches!(expr, Expr::Bin { op: BinOp::Add, lhs, rhs }
        if matches!(lhs.as_ref(), Expr::Const(_)) || matches!(rhs.as_ref(), Expr::Const(_)));
    for child in vlk_ir::ir::visit::children(expr) {
        frame_uses(
            child,
            state,
            OperandUse::Value,
            pointer && constant_offset,
            accesses,
            taken,
        );
    }
}

fn reload(
    expr: &mut Expr,
    state: &Origins,
    spills: &rustc_hash::FxHashMap<i64, i64>,
    sp: u16,
    frame: i64,
    pointer: bool,
) {
    if pointer
        && let Expr::Load { addr, width: 8, .. } = expr
        && let Some(Some(offset)) = origin(addr, state)
        && let Some(target) = spills.get(&offset)
        && let Some(delta) = target.checked_sub(frame)
    {
        *expr = frame_address(sp, delta);
        return;
    }
    let pointer = match expr {
        Expr::Load { .. } => true,
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            pointer
                && (matches!(lhs.as_ref(), Expr::Const(_))
                    || matches!(rhs.as_ref(), Expr::Const(_)))
        }
        _ => false,
    };
    for child in vlk_ir::ir::visit::children_mut(expr) {
        reload(child, state, spills, sp, frame, pointer);
    }
}

fn base_register(expr: &Expr) -> Option<u16> {
    match expr {
        Expr::Reg { index, width: 64 } => Some(*index),
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (value, Expr::Const(_)) | (Expr::Const(_), value) => base_register(value),
            _ => None,
        },
        Expr::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(_)) => base_register(lhs),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
