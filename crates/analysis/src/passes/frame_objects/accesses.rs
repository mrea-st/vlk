use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::frame::{Displacements, frame_slot};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Select, Stmt, StmtKind};

use super::indexed;

/// The operands of `stmt` that may hold frame addresses the C names: none
/// of `va_start` and `va_arg`, whose list and save area `va_list` names, and
/// no list a call takes.
pub fn frame_operands(stmt: &Stmt) -> Vec<&Expr> {
    if vlk_ir::ir::va_list::is_list_access(stmt) {
        Vec::new()
    } else {
        stmt.operands()
            .into_iter()
            .filter(|expr| !vlk_ir::ir::va_list::is_list(expr))
            .collect()
    }
}

/// The address `stmt` itself accesses a scalar at, not by a load in an operand, and the
/// bytes of the scalar.
fn accessed(stmt: &Stmt) -> Option<(&Expr, u8)> {
    if let StmtKind::Store { addr, width, .. } = &stmt.kind {
        return Some((addr, *width));
    }
    let (addr, accessed) = stmt.machine_memory()?;
    (accessed.bytes == accessed.element && accessed.bytes <= 8).then_some((addr, accessed.bytes))
}

/// All memory accesses retain unknown frame origins as evidence against a global name.
pub fn stack_arguments(
    ir: &FunctionIr,
    sp: RegisterIndex,
    frames: &Displacements,
) -> Vec<(Expr, Option<i64>, u8)> {
    fn visit(
        expr: &Expr,
        frame: Option<i64>,
        sp: RegisterIndex,
        out: &mut Vec<(Expr, Option<i64>, u8)>,
    ) {
        if matches!(expr, Expr::Bin { .. })
            || matches!(expr, Expr::Reg { index, .. } if *index == sp)
        {
            out.push((
                expr.clone(),
                frame.and_then(|frame| frame_slot(expr, frame, sp)),
                0,
            ));
        }
        if let Some((base, _)) = offset_local(expr, sp) {
            let slot = frame.and_then(|frame| frame_slot(&base, frame, sp));
            out.push((base, slot, 0));
        }
        if let Expr::Load { addr, width, .. } = expr {
            out.push((
                addr.as_ref().clone(),
                frame.and_then(|frame| frame_slot(addr, frame, sp)),
                *width,
            ));
        }
        for child in vlk_ir::ir::visit::children(expr) {
            visit(child, frame, sp, out);
        }
    }
    let mut out = Vec::new();
    // A jump to an unknown place in the function may find the stack pointer anywhere it
    // ever is.
    let still = frames.iter().flatten().all(|frame| *frame == Some(0));
    let consistent = still || {
        let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
        !(0..ir.code.blocks.len()).any(|block| cfg.leaves(block))
    };
    for (block, frames) in ir.code.blocks.iter().zip(frames) {
        for (stmt, frame) in block.stmts.iter().zip(frames) {
            if let Some((addr, width)) = accessed(stmt) {
                out.push((
                    addr.clone(),
                    frame.and_then(|frame| frame_slot(addr, frame, sp)),
                    width,
                ));
            }
            for value in frame_operands(stmt) {
                visit(value, *frame, sp, &mut out);
            }
        }
    }
    if !consistent {
        for (_, slot, _) in &mut out {
            *slot = None;
        }
    }
    out
}

/// Every local slot a value reads. Only negative slots are locals; a
/// non-negative one is a stack argument and keeps its address.
fn frame_loads(expr: &Expr, frame: i64, sp: RegisterIndex, out: &mut Vec<(Expr, i64, u8, bool)>) {
    match expr {
        Expr::Load {
            addr,
            width,
            signed,
        } => match frame_slot(addr, frame, sp) {
            Some(slot) if slot < 0 => out.push((addr.as_ref().clone(), slot, *width, *signed)),
            Some(_) => {}
            None => frame_loads(addr, frame, sp, out),
        },
        Expr::Bin { lhs, rhs, .. } => {
            frame_loads(lhs, frame, sp, out);
            frame_loads(rhs, frame, sp, out);
        }
        Expr::SignExtend { value, .. } => frame_loads(value, frame, sp, out),
        Expr::Select(select) => {
            let Select {
                lhs,
                rhs,
                then,
                els,
                ..
            } = &**select;
            frame_loads(lhs, frame, sp, out);
            frame_loads(rhs, frame, sp, out);
            frame_loads(then, frame, sp, out);
            frame_loads(els, frame, sp, out);
        }
        Expr::Apply { args, .. } => {
            for arg in args {
                frame_loads(arg, frame, sp, out);
            }
        }
        _ => {}
    }
}

/// A frame access: its slot, when known, the address as written, its width,
/// and for a load whether it extends the value with its sign.
pub type FrameAccess = (Option<i64>, Expr, u8, Option<bool>);

/// A buffer whose address is taken counts as a load of no width extended with zeros.
/// Also the element width read or written at an index into each buffer, when all agree.
pub fn frame_accesses(
    ir: &FunctionIr,
    sp: RegisterIndex,
    frames: &Displacements,
) -> (Vec<FrameAccess>, FxHashMap<i64, Option<u8>>) {
    let mut accesses = Vec::new();
    let mut elements: FxHashMap<i64, Option<u8>> = FxHashMap::default();
    // The bytes above the return address the callee may use as its own.
    let home = match ir.declaration.convention {
        vlk_types::types::Convention::Win64 | vlk_types::types::Convention::O32 => {
            crate::passes::memory::spill_range(ir)
        }
        _ => None,
    };
    for (block, frames) in ir.code.blocks.iter().zip(frames) {
        for (stmt, frame) in block.stmts.iter().zip(frames) {
            let Some(frame) = *frame else {
                continue;
            };
            if matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == sp) {
                continue;
            }
            let accessed = accessed(stmt);
            if let Some((addr, width)) = accessed {
                accesses.push((frame_slot(addr, frame, sp), addr.clone(), width, None));
            }
            if let StmtKind::Assign {
                value:
                    Expr::Load {
                        addr,
                        width,
                        signed,
                    },
                ..
            } = &stmt.kind
                && frame_slot(addr, frame, sp).is_some_and(|slot| slot >= 0)
            {
                accesses.push((
                    frame_slot(addr, frame, sp),
                    addr.as_ref().clone(),
                    *width,
                    Some(*signed),
                ));
            }
            let mut found = Vec::new();
            let mut taken = Vec::new();
            for value in frame_operands(stmt) {
                let (value, access) = match accessed {
                    Some((addr, width)) if std::ptr::eq(value, addr) => {
                        // The address of an access is counted already;
                        // only what it is computed from counts here.
                        if frame_slot(addr, frame, sp).is_some() {
                            continue;
                        }
                        (value, Some(width))
                    }
                    _ => (value, None),
                };
                frame_loads(value, frame, sp, &mut found);
                if matches!(&stmt.kind, StmtKind::Brif { .. }) {
                    comparison_addresses(value, frame, sp, home, &mut taken);
                } else {
                    frame_addresses(value, frame, sp, access, home, &mut taken);
                }
            }
            for (addr, slot, width, signed) in found {
                accesses.push((Some(slot), addr, width, Some(signed)));
            }
            for (addr, slot, buffer, element) in taken {
                if buffer {
                    elements
                        .entry(slot)
                        .and_modify(|seen| {
                            if *seen != element {
                                *seen = None;
                            }
                        })
                        .or_insert(element);
                }
                accesses.push((Some(slot), addr, 0, buffer.then_some(false)));
            }
        }
    }
    indexed::extend(ir, sp, frames, &mut accesses);
    (accesses, elements)
}

/// A sum of the stack pointer, constants and other terms, split into the
/// stack pointer plus the constants and the other terms.
pub fn offset_local(expr: &Expr, sp: RegisterIndex) -> Option<(Expr, Vec<Expr>)> {
    fn terms(expr: &Expr, subtract: bool, out: &mut Vec<Expr>) {
        match expr {
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } => {
                terms(lhs, subtract, out);
                terms(rhs, subtract, out);
            }
            Expr::Bin {
                op: BinOp::Sub,
                lhs,
                rhs,
                ..
            } => {
                terms(lhs, subtract, out);
                terms(rhs, !subtract, out);
            }
            Expr::Const(value, _) if subtract => out.push(Expr::number(value.wrapping_neg())),
            other if subtract => out.push(Expr::bin(BinOp::Sub, Expr::number(0), other.clone())),
            other => out.push(other.clone()),
        }
    }
    fn sums(expr: &Expr, sp: RegisterIndex) -> bool {
        match expr {
            Expr::Bin {
                op: BinOp::Add | BinOp::Sub,
                lhs,
                rhs,
                ..
            } => sums(lhs, sp) || sums(rhs, sp),
            _ => matches!(expr, Expr::Reg { index, width: 64 } if *index == sp),
        }
    }
    if !matches!(expr, Expr::Bin { .. }) || !sums(expr, sp) {
        return None;
    }
    let mut parts = Vec::new();
    terms(expr, false, &mut parts);
    let mut base = None;
    let mut offset = 0u64;
    let mut rest = Vec::new();
    for part in parts {
        match part {
            Expr::Reg { index, width: 64 } if index == sp && base.is_none() => base = Some(part),
            Expr::Const(value, _) => offset = offset.wrapping_add(value),
            other => rest.push(other),
        }
    }
    if rest.is_empty() {
        return None;
    }
    Some((Expr::bin(BinOp::Add, base?, Expr::number(offset)), rest))
}

/// The local slots an expression takes the address of as a value, not to
/// load through, whether each is indexed as a buffer, and the width of the
/// access made at an indexed address when the expression is that address.
fn frame_addresses(
    expr: &Expr,
    frame: i64,
    sp: RegisterIndex,
    access: Option<u8>,
    home: Option<(i64, i64)>,
    out: &mut Vec<(Expr, i64, bool, Option<u8>)>,
) {
    if let Some(slot) = frame_slot(expr, frame, sp) {
        if slot < 0 || home.is_some_and(|(start, end)| (start..end).contains(&slot)) {
            out.push((expr.clone(), slot, false, None));
        }
        return;
    }
    // A local with an offset added, as an index into a buffer: the local
    // starts where the stack pointer and the constants put it.
    if let Some((base, rest)) = offset_local(expr, sp) {
        let slot = frame_slot(&base, frame, sp).unwrap_or(0);
        if slot < 0 {
            out.push((base, slot, true, access));
        }
        for term in rest {
            frame_addresses(&term, frame, sp, None, home, out);
        }
        return;
    }
    match expr {
        Expr::Select(select) => {
            let Select {
                lhs,
                rhs,
                then,
                els,
                ..
            } = &**select;
            comparison_addresses(lhs, frame, sp, home, out);
            comparison_addresses(rhs, frame, sp, home, out);
            frame_addresses(then, frame, sp, None, home, out);
            frame_addresses(els, frame, sp, None, home, out);
        }
        Expr::Load { addr, .. } if frame_slot(addr, frame, sp).is_some() => {}
        Expr::Load { addr, width, .. } => frame_addresses(addr, frame, sp, Some(*width), home, out),
        other => {
            for child in vlk_ir::ir::visit::children(other) {
                frame_addresses(child, frame, sp, None, home, out);
            }
        }
    }
}

// Comparing an address does not establish storage there; loads still do.
fn comparison_addresses(
    expr: &Expr,
    frame: i64,
    sp: RegisterIndex,
    home: Option<(i64, i64)>,
    out: &mut Vec<(Expr, i64, bool, Option<u8>)>,
) {
    if matches!(expr, Expr::Load { .. }) {
        frame_addresses(expr, frame, sp, None, home, out);
        return;
    }
    for child in vlk_ir::ir::visit::children(expr) {
        comparison_addresses(child, frame, sp, home, out);
    }
}
