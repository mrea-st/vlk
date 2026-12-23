mod checked;
mod i386;
pub use checked::checked_frame_slot;
pub(crate) use i386::settle_i386;

use vlk_arch::arch::stack_pointer;

use crate::passes::{copies, frame};
use rustc_hash::FxHashMap;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::{CallKind, EntryAlignment};

/// What a frame displacement is followed with: the stack pointer, what is
/// known of it on entry, and whether addresses are 32 bits wide.
#[derive(Debug, Clone, Copy)]
pub struct Stack {
    pub(crate) sp: u16,
    alignment: Option<EntryAlignment>,
    narrow: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Step {
    /// It moves the stack pointer to this displacement.
    Moves(i64),
    /// It moves the stack pointer by an amount the entry alignment does not
    /// fix, such as a mask finer than what is known.
    Unknown,
    /// It sets the stack pointer from something other than itself.
    Other,
}

impl Stack {
    pub(crate) fn of(ir: &FunctionIr) -> Self {
        Self::at(ir, stack_pointer(ir.isa))
    }

    pub fn at(ir: &FunctionIr, sp: u16) -> Self {
        Self {
            sp,
            alignment: ir.entry_alignment,
            narrow: vlk_arch::arch::pointer_bytes(ir.isa) == 4,
        }
    }

    /// What `sp = value` does at displacement `frame`. Rounding the stack
    /// pointer down to a multiple of 2^k moves it by what the entry
    /// alignment says the multiple is off by, when it says that much.
    pub fn step(self, frame: i64, value: &Expr) -> Step {
        let Expr::Bin { op, lhs, rhs } = value else {
            return Step::Other;
        };
        let (Expr::Reg { index, .. }, Expr::Const(constant)) = (lhs.as_ref(), rhs.as_ref()) else {
            return Step::Other;
        };
        if *index != self.sp {
            return Step::Other;
        }
        match op {
            BinOp::Add => Step::Moves(frame.wrapping_add(*constant as i64)),
            BinOp::Sub => Step::Moves(frame.wrapping_sub(*constant as i64)),
            BinOp::And => {
                // A 32-bit address keeps its value under a mask that clears
                // only the high half.
                let mask = if self.narrow {
                    *constant | 0xffff_ffff_0000_0000
                } else {
                    *constant
                };
                let low = !mask;
                match self.alignment {
                    Some(EntryAlignment { residue, modulus })
                        if low != u64::MAX
                            && (low + 1).is_power_of_two()
                            && modulus.is_multiple_of(low + 1) =>
                    {
                        let off = residue.wrapping_add(frame as u64) & low;
                        Step::Moves(frame.wrapping_sub(off as i64))
                    }
                    _ => Step::Unknown,
                }
            }
            _ => Step::Unknown,
        }
    }
}

/// Rewrites every stack access against the entry frame and drops the
/// adjustments, when the stack pointer is only ever a frame base.
pub fn settle(ir: &mut FunctionIr) {
    crate::passes::checked("passes::frame_slots::settle", ir, settle_unchecked)
}

fn settle_unchecked(ir: &mut FunctionIr) {
    if vlk_arch::arch::pointer_bytes(ir.isa) == 4 {
        settle_i386(ir);
    }
    restore_from_copies_unchecked(ir);
    let frames = block_entry_frame_offsets(ir, stack_pointer(ir.isa));
    if substitute_frame_pointer(ir, &frames) {
        crate::passes::simplify::simplify(ir);
        frame::elide_callee_saves(ir);
    }
    let frames = block_entry_frame_offsets(ir, stack_pointer(ir.isa));
    if !canonical_frame(ir, &frames) {
        return;
    }
    let escapes = address_escapes(ir, &frames);
    rewrite_frame(ir, &frames);
    frame::drop_dead_frame_stores(ir);
    // Code that has a slot's address may read or write it unseen.
    if !escapes {
        copies::inline_local_copies(ir);
    }
    crate::passes::simplify::simplify(ir);
}

/// Sets the stack pointer from a copy of it as a move by the copy's
/// displacement, which a frame displacement follows.
pub fn restore_from_copies(ir: &mut FunctionIr) {
    crate::passes::checked(
        "passes::frame_slots::restore_from_copies",
        ir,
        restore_from_copies_unchecked,
    )
}

fn restore_from_copies_unchecked(ir: &mut FunctionIr) {
    let stack = Stack::of(ir);
    let sp = stack.sp;
    let address = if stack.narrow { 32 } else { 64 };
    // The displacement of `value` from the entry stack pointer, where it is the
    // stack pointer or a copy of it plus a constant.
    fn displacement(
        value: &Expr,
        frame: i64,
        sp: u16,
        address: u8,
        copies: &FxHashMap<u16, i64>,
    ) -> Option<i64> {
        match value {
            Expr::Reg { index, .. } if *index == sp => Some(frame),
            Expr::Reg { index, width } if *width >= address => copies.get(index).copied(),
            Expr::Bin {
                op: op @ (BinOp::Add | BinOp::Sub),
                lhs,
                rhs,
            } => {
                let Expr::Const(constant) = rhs.as_ref() else {
                    return None;
                };
                let base = displacement(lhs, frame, sp, address, copies)?;
                Some(match op {
                    BinOp::Add => base.wrapping_add(*constant as i64),
                    _ => base.wrapping_sub(*constant as i64),
                })
            }
            _ => None,
        }
    }
    loop {
        let frames = block_entry_frame_offsets(ir, sp);
        let mut changed = false;
        for (block, entry) in ir.blocks.iter_mut().zip(frames) {
            let Some(mut frame) = entry.filter(|frame| *frame != i64::MIN) else {
                continue;
            };
            let mut copies: FxHashMap<u16, i64> = FxHashMap::default();
            for stmt in &mut block.stmts {
                if let StmtKind::Assign { dest, value, .. } = &mut stmt.kind
                    && dest.index == sp
                {
                    if stack.step(frame, value) == Step::Other
                        && !matches!(value, Expr::Reg { index, .. } if *index == sp)
                        && let Some(to) = displacement(value, frame, sp, address, &copies)
                    {
                        *value = Expr::Bin {
                            op: BinOp::Add,
                            lhs: Box::new(Expr::reg(sp, 64)),
                            rhs: Box::new(Expr::Const(to.wrapping_sub(frame) as u64)),
                        };
                        changed = true;
                    }
                    match stack.step(frame, value) {
                        Step::Moves(next) => frame = next,
                        Step::Unknown | Step::Other => break,
                    }
                    continue;
                }
                let copied = match &mut stmt.kind {
                    StmtKind::Assign { dest, value, .. } if dest.width >= address => {
                        displacement(value, frame, sp, address, &copies).map(|at| (dest.index, at))
                    }
                    _ => None,
                };
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    copies.remove(&register);
                });
                if let Some((register, at)) = copied {
                    copies.insert(register, at);
                }
            }
        }
        if !changed {
            break;
        }
    }
}

/// Whether a frame slot's address is used as a value, beyond the address of
/// a load or store, so the code may reach the slot through a pointer.
fn address_escapes(ir: &FunctionIr, frames: &[Option<i64>]) -> bool {
    let stack = Stack::of(ir);
    let sp = stack.sp;
    fn escapes(expr: &Expr, frame: i64, sp: u16) -> bool {
        if frame_slot(expr, frame, sp).is_some() {
            return true;
        }
        match expr {
            Expr::Load { addr, .. } if frame_slot(addr, frame, sp).is_some() => false,
            _ => vlk_ir::ir::visit::children(expr)
                .into_iter()
                .any(|child| escapes(child, frame, sp)),
        }
    }
    for (position, block) in ir.blocks.iter().enumerate() {
        let Some(mut frame) = frames[position] else {
            continue;
        };
        for stmt in &block.stmts {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && dest.index == sp
            {
                if let Step::Moves(next) = stack.step(frame, value) {
                    frame = next;
                }
                continue;
            }
            let operands: Vec<&Expr> = match stmt {
                // The address a store writes is no escape; what it stores may be.
                Stmt {
                    kind: StmtKind::Store { addr, value, .. },
                    ..
                } => {
                    if frame_slot(addr, frame, sp).is_some() {
                        vec![value]
                    } else {
                        vec![addr, value]
                    }
                }
                other => other.operands().into_iter().collect(),
            };
            if operands.into_iter().any(|expr| escapes(expr, frame, sp)) {
                return true;
            }
        }
    }
    false
}

/// Rewrites reads of a frame pointer the entry block sets once from the stack pointer
/// as stack addresses. Other writes may only restore the caller's value on the way out.
fn substitute_frame_pointer(ir: &mut FunctionIr, frames: &[Option<i64>]) -> bool {
    let stack = Stack::of(ir);
    let sp = stack.sp;
    let fp = if ir.isa == vlk_base::target::Isa::Arm32
        && ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
            matches!(&stmt.kind, StmtKind::Assign { dest, value, .. } if dest.index == 7 && frame_slot(value, 0, sp).is_some())
        }) {
        7
    } else {
        vlk_arch::arch::frame_pointer(ir.isa)
    };
    // Without a register of its own the frame has no pointer to substitute.
    if fp == sp {
        return false;
    }
    fn adjustment(stmt: &Stmt, fp: u16) -> Option<i64> {
        let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
            return None;
        };
        if dest.index != fp {
            return None;
        }
        let value = match value {
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
            } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) => lhs.as_ref(),
            other => other,
        };
        let Expr::Bin { op, lhs, rhs } = value else {
            return None;
        };
        let (Expr::Reg { index, .. }, Expr::Const(delta)) = (lhs.as_ref(), rhs.as_ref()) else {
            return None;
        };
        if *index != fp {
            return None;
        }
        match op {
            BinOp::Add => Some(*delta as i64),
            BinOp::Sub => (*delta as i64).checked_neg(),
            _ => None,
        }
    }
    // The setup, its block, and the entry-frame offset it gives the frame
    // pointer: in the entry block, or later where the prologue waits past
    // an early return.
    let mut setup = None;
    'find: for (index, block) in ir.blocks.iter().enumerate() {
        let Some(mut frame) = frames[index] else {
            continue;
        };
        for (position, stmt) in block.stmts.iter().enumerate() {
            match &stmt.kind {
                StmtKind::Assign { dest, value, .. } if dest.index == fp => {
                    if let Some(base) = frame_slot(value, frame, sp) {
                        setup = Some((index, position, base));
                        break 'find;
                    }
                }
                StmtKind::Assign { dest, value, .. } if dest.index == sp => {
                    match stack.step(frame, value) {
                        Step::Moves(next) => frame = next,
                        Step::Unknown => continue 'find,
                        Step::Other => {}
                    }
                }
                _ => {}
            }
        }
    }
    let Some((setup_block, setup_position, base)) = setup else {
        return false;
    };
    // The frame pointer means the frame only in blocks the setup dominates. A
    // landing pad holds the frame pointer of the calls that unwind into it, so each
    // call's block leads to its landing pad here.
    let mut successors = vlk_ir::ir::cfg::Cfg::normal(&ir.blocks).successors;
    let starts = vlk_ir::ir::cfg::index(&ir.blocks);
    for (pad, sites) in &ir.landing_pads {
        let Some(&pad) = starts.get(pad) else {
            continue;
        };
        for (site, end) in sites {
            let call_block = ir
                .blocks
                .iter()
                .enumerate()
                .filter(|(_, block)| block.start <= *site)
                .max_by_key(|(_, block)| block.start);
            if let Some((call_block, _)) = call_block {
                successors[call_block].push(pad);
            }
            for (block_index, block) in ir.blocks.iter().enumerate() {
                if block.start > *site && block.start < *end {
                    successors[block_index].push(pad);
                }
            }
        }
    }
    let dominators =
        vlk_ir::ir::cfg::Dominators::new(&successors, &vlk_ir::ir::cfg::predecessors(&successors));
    let dominated = |block: usize| dominators.dominates(setup_block, block);
    // Any other write restores the caller's frame pointer before a return.
    for (index, block) in ir.blocks.iter().enumerate() {
        for (position, stmt) in block.stmts.iter().enumerate() {
            if (index, position) == (setup_block, setup_position)
                || !vlk_ir::ir::visit::statement_writes_register(stmt, fp)
            {
                continue;
            }
            if matches!(
                block.stmts.last(),
                Some(Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                })
            ) && adjustment(stmt, fp).is_some()
            {
                continue;
            }
            let restores = matches!(
                &stmt.kind,
                StmtKind::Assign {
                    value: Expr::Load { .. },
                    ..
                }
            ) || matches!(&stmt.kind, StmtKind::Assign { value: Expr::Bin { op: BinOp::And, lhs, rhs }, .. }
                if vlk_arch::arch::pointer_bytes(ir.isa) == 4
                    && matches!(lhs.as_ref(), Expr::Load { width: 4, signed: false, .. })
                    && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff))
            );
            let restores = restores
                && matches!(
                    block.stmts.last(),
                    Some(Stmt {
                        kind: StmtKind::Ret { .. },
                        ..
                    })
                )
                && block.stmts[position + 1..]
                    .iter()
                    .all(|later| !vlk_ir::ir::visit::statement_reads_register(later, fp));
            if !restores {
                return false;
            }
        }
    }
    if (0..ir.blocks.len()).any(|index| dominated(index) && frames[index].is_none()) {
        return false;
    }
    for (index, block) in ir.blocks.iter().enumerate() {
        let Some(mut frame) = frames[index].filter(|_| dominated(index)) else {
            continue;
        };
        for stmt in &block.stmts {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && dest.index == sp
            {
                match stack.step(frame, value) {
                    Step::Moves(next) => frame = next,
                    Step::Unknown => return false,
                    Step::Other => {}
                }
            }
        }
    }
    for (index, block) in ir.blocks.iter_mut().enumerate() {
        if !dominated(index) {
            continue;
        }
        let Some(mut frame) = frames[index] else {
            return false;
        };
        let mut base = base;
        for (position, stmt) in block.stmts.iter_mut().enumerate() {
            let delta = adjustment(stmt, fp);
            // The save before the setup reads the caller's frame pointer.
            if index != setup_block || position > setup_position {
                let address = Expr::bin(
                    BinOp::Add,
                    Expr::reg(sp, 64),
                    Expr::Const(base.wrapping_sub(frame) as u64),
                );
                vlk_ir::ir::visit::replace_reads(stmt, &[(fp, address)]);
            }
            if let Some(delta) = delta {
                let Some(next) = base.checked_add(delta) else {
                    return false;
                };
                base = next;
            }
            if let StmtKind::Assign { dest, value, .. } = &mut stmt.kind
                && dest.index == sp
                && let Step::Moves(next) = stack.step(frame, value)
            {
                frame = next;
            }
        }
    }
    ir.blocks[setup_block].stmts.remove(setup_position);
    true
}

/// True when every block has a known frame and the stack pointer is used only
/// as a frame-slot address and written only by adjustments.
pub(crate) fn canonical_frame(ir: &FunctionIr, frames: &[Option<i64>]) -> bool {
    let stack = Stack::of(ir);
    let sp = stack.sp;
    for (position, block) in ir.blocks.iter().enumerate() {
        let Some(mut frame) = frames[position] else {
            // Code no path reaches, such as padding, may stay as it is
            // unless it uses the stack pointer.
            let uses_sp = block.stmts.iter().any(|stmt| {
                let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
                writes.contains(&sp) || reads.contains(&sp)
            });
            if uses_sp {
                return false;
            }
            continue;
        };
        for stmt in &block.stmts {
            match &stmt.kind {
                // A store through any other pointer leaves the frame alone.
                StmtKind::Store { addr, value, .. } => {
                    if !uses_stack_pointer_only_in_frame_addresses(addr, frame, sp)
                        || !uses_stack_pointer_only_in_frame_addresses(value, frame, sp)
                    {
                        return false;
                    }
                }
                StmtKind::Assign { dest, value, .. } => {
                    if dest.index == sp {
                        match stack.step(frame, value) {
                            Step::Moves(next) => frame = next,
                            Step::Unknown | Step::Other => return false,
                        }
                        continue;
                    }
                    if !uses_stack_pointer_only_in_frame_addresses(value, frame, sp) {
                        return false;
                    }
                }
                StmtKind::Brif { lhs, rhs, .. } => {
                    if !uses_stack_pointer_only_in_frame_addresses(lhs, frame, sp)
                        || !uses_stack_pointer_only_in_frame_addresses(rhs, frame, sp)
                    {
                        return false;
                    }
                }
                StmtKind::Switch { index, .. } => {
                    if !uses_stack_pointer_only_in_frame_addresses(index, frame, sp) {
                        return false;
                    }
                }
                StmtKind::BrIndirect { target, .. } => {
                    if !uses_stack_pointer_only_in_frame_addresses(target, frame, sp) {
                        return false;
                    }
                }
                StmtKind::Ret { value, .. }
                    if !uses_stack_pointer_only_in_frame_addresses(value, frame, sp) =>
                {
                    return false;
                }
                StmtKind::Machine { inputs, .. }
                    if inputs.iter().any(|expr| {
                        !uses_stack_pointer_only_in_frame_addresses(expr, frame, sp)
                    }) =>
                {
                    return false;
                }
                StmtKind::Call(Call { through, args, .. })
                    if through.iter().chain(args.iter().flatten()).any(|expr| {
                        !uses_stack_pointer_only_in_frame_addresses(expr, frame, sp)
                    }) =>
                {
                    return false;
                }
                _ => {}
            }
        }
    }
    true
}

fn uses_stack_pointer_only_in_frame_addresses(expr: &Expr, frame: i64, sp: u16) -> bool {
    // A slot's address, such as a local array's, settles like its loads.
    if frame_slot(expr, frame, sp).is_some() {
        return true;
    }
    match expr {
        Expr::Reg { index, .. } => *index != sp,
        Expr::Const(_) => true,
        Expr::Bin { lhs, rhs, .. } => {
            uses_stack_pointer_only_in_frame_addresses(lhs, frame, sp)
                && uses_stack_pointer_only_in_frame_addresses(rhs, frame, sp)
        }
        Expr::Load { addr, .. } => match frame_slot(addr, frame, sp) {
            Some(_) => true,
            None => uses_stack_pointer_only_in_frame_addresses(addr, frame, sp),
        },
        Expr::SignExtend { value, .. } => {
            uses_stack_pointer_only_in_frame_addresses(value, frame, sp)
        }
        Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } => {
            uses_stack_pointer_only_in_frame_addresses(lhs, frame, sp)
                && uses_stack_pointer_only_in_frame_addresses(rhs, frame, sp)
                && uses_stack_pointer_only_in_frame_addresses(then, frame, sp)
                && uses_stack_pointer_only_in_frame_addresses(els, frame, sp)
        }
        Expr::Apply { args, .. } => args
            .iter()
            .all(|arg| uses_stack_pointer_only_in_frame_addresses(arg, frame, sp)),
    }
}

/// Rewrites frame-relative addresses against the entry frame and drops the
/// adjustments, so each slot has one address everywhere.
pub(crate) fn rewrite_frame(ir: &mut FunctionIr, frames: &[Option<i64>]) {
    let stack = Stack::of(ir);
    let sp = stack.sp;
    let mut bottom = ir.frame_bottom;
    for (position, block) in ir.blocks.iter_mut().enumerate() {
        let Some(mut frame) = frames[position] else {
            continue;
        };
        for stmt in &mut block.stmts {
            match &mut stmt.kind {
                StmtKind::Store { addr, value, .. } => {
                    rewrite_expr_frame(addr, frame, sp);
                    rewrite_expr_frame(value, frame, sp);
                }
                StmtKind::Assign { dest, value, .. } => {
                    if dest.index == sp {
                        if let Step::Moves(next) = stack.step(frame, value) {
                            frame = next;
                            bottom = bottom.min(frame);
                        }
                        continue;
                    }
                    rewrite_expr_frame(value, frame, sp);
                }
                StmtKind::Brif { lhs, rhs, .. } => {
                    rewrite_expr_frame(lhs, frame, sp);
                    rewrite_expr_frame(rhs, frame, sp);
                }
                StmtKind::Switch { index: value, .. }
                | StmtKind::BrIndirect { target: value, .. }
                | StmtKind::Ret { value, .. } => rewrite_expr_frame(value, frame, sp),
                StmtKind::Machine { inputs, .. } => {
                    for value in inputs {
                        rewrite_expr_frame(value, frame, sp);
                    }
                }
                StmtKind::Call(Call {
                    through,
                    args,
                    pushed_args,
                    stack_depth,
                    ..
                }) => {
                    for value in through.iter_mut().chain(args.iter_mut().flatten()) {
                        rewrite_expr_frame(value, frame, sp);
                    }
                    // The stack pointer no longer moves for the arguments or the frame;
                    // the call keeps how far below the entry it was made.
                    *pushed_args = 0;
                    *stack_depth = stack_depth.wrapping_add_signed(frame.wrapping_neg());
                }
                _ => {}
            }
        }
        block
            .stmts
            .retain(|stmt| !matches!(&stmt.kind, StmtKind::Assign { dest, value, .. } if dest.index == sp && stack.step(0, value) != Step::Other));
    }
    ir.frame_bottom = bottom;
}

fn rewrite_expr_frame(expr: &mut Expr, frame: i64, sp: u16) {
    if !matches!(expr, Expr::Load { .. })
        && let Some(slot) = frame_slot(expr, frame, sp)
    {
        *expr = frame_address(sp, slot);
        return;
    }
    match expr {
        Expr::Load { addr, .. } => {
            if let Some(slot) = frame_slot(addr, frame, sp) {
                **addr = frame_address(sp, slot);
            } else {
                rewrite_expr_frame(addr, frame, sp);
            }
        }
        Expr::Bin { lhs, rhs, .. } => {
            rewrite_expr_frame(lhs, frame, sp);
            rewrite_expr_frame(rhs, frame, sp);
        }
        Expr::SignExtend { value, .. } => rewrite_expr_frame(value, frame, sp),
        Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } => {
            rewrite_expr_frame(lhs, frame, sp);
            rewrite_expr_frame(rhs, frame, sp);
            rewrite_expr_frame(then, frame, sp);
            rewrite_expr_frame(els, frame, sp);
        }
        Expr::Apply { args, .. } => {
            for arg in args {
                rewrite_expr_frame(arg, frame, sp);
            }
        }
        _ => {}
    }
}

fn frame_address(sp: u16, slot: i64) -> Expr {
    Expr::bin(
        BinOp::Add,
        Expr::Reg {
            index: sp,
            width: 64,
        },
        Expr::Const(slot as u64),
    )
}

/// The entry-frame offset of an address that is exactly `sp + k`, given the
/// frame displacement at that point.
pub fn frame_slot(expr: &Expr, frame: i64, sp: u16) -> Option<i64> {
    match expr {
        Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
        } if sp == vlk_arch::arch::aarch64::SP => {
            let (base, mask) = match (lhs.as_ref(), rhs.as_ref()) {
                (base, Expr::Const(mask)) | (Expr::Const(mask), base) if *mask < 16 => {
                    (base, *mask)
                }
                _ => return None,
            };
            // AAPCS64 aligns the entry stack pointer to sixteen bytes.
            frame_slot(base, frame, sp).map(|offset| offset | mask as i64)
        }
        Expr::Reg { index, .. } if *index == sp => Some(frame),
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (base, Expr::Const(delta)) | (Expr::Const(delta), base) => {
                frame_slot(base, frame, sp).and_then(|offset| offset.checked_add(*delta as i64))
            }
            _ => None,
        },
        Expr::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => match rhs.as_ref() {
            Expr::Const(delta) => {
                frame_slot(lhs, frame, sp).and_then(|offset| offset.checked_sub(*delta as i64))
            }
            _ => None,
        },
        _ => None,
    }
}

/// The frame displacement on entry to each block, propagated over the control
/// flow; `None` when unreachable or when paths disagree.
pub fn block_entry_frame_offsets(ir: &FunctionIr, sp: u16) -> Vec<Option<i64>> {
    let stack = Stack::at(ir, sp);
    let index = vlk_ir::ir::cfg::index(&ir.blocks);
    let mut frames: Vec<Option<i64>> = vec![None; ir.blocks.len()];
    if frames.is_empty() {
        return frames;
    }
    frames[0] = Some(0);
    // A landing pad starts in the frame of the calls that unwind into it, each as
    // it is at the call with the arguments pushed for it taken off: a pad joins
    // them as a block joins its paths. A tail call's callee returns to this
    // function's caller, and so unwinds there.
    let mut unwinding: Vec<(usize, usize, usize)> = Vec::new();
    for (block, code) in ir.blocks.iter().enumerate() {
        let end = ir.blocks.get(block + 1).map_or(u64::MAX, |next| next.start);
        for (position, stmt) in code.stmts.iter().enumerate() {
            if !matches!(&stmt.kind, StmtKind::Call(Call { kind, .. }) if *kind != CallKind::Tail)
                && !matches!(&stmt.kind, StmtKind::Unsupported { .. })
            {
                continue;
            }
            for (pad, sites) in &ir.landing_pads {
                let unwinds = sites.iter().any(|&(from, to)| match stmt.origin() {
                    Some(at) => from <= at && at < to,
                    None => from < to && code.start < to && from < end,
                });
                if unwinds && let Some(&pad) = index.get(pad) {
                    unwinding.push((pad, block, position));
                }
            }
        }
    }
    for _ in 0..ir.blocks.len().max(1) * 4 {
        let mut changed = false;
        for &(pad, block, call) in &unwinding {
            let Some(entry) = frames[block] else {
                continue;
            };
            let mut frame = entry;
            for stmt in &ir.blocks[block].stmts[..call] {
                if frame == i64::MIN {
                    break;
                }
                if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                    && dest.index == sp
                {
                    match stack.step(frame, value) {
                        Step::Moves(next) => frame = next,
                        Step::Unknown => frame = i64::MIN,
                        Step::Other => {}
                    }
                }
            }
            if frame != i64::MIN
                && let StmtKind::Call(Call { pushed_args, .. }) = &ir.blocks[block].stmts[call].kind
            {
                frame = frame.wrapping_add_unsigned(*pushed_args);
            }
            match frames[pad] {
                None => {
                    frames[pad] = Some(frame);
                    changed = true;
                }
                Some(existing) if existing != frame && existing != i64::MIN => {
                    frames[pad] = Some(i64::MIN);
                    changed = true;
                }
                Some(_) => {}
            }
        }
        for position in 0..ir.blocks.len() {
            let Some(entry) = frames[position] else {
                continue;
            };
            let block = &ir.blocks[position];
            let mut exit = entry;
            for stmt in &block.stmts {
                if exit == i64::MIN {
                    break;
                }
                if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                    && dest.index == sp
                {
                    match stack.step(exit, value) {
                        Step::Moves(next) => exit = next,
                        Step::Unknown => exit = i64::MIN,
                        Step::Other => {}
                    }
                }
            }
            let mut successors: Vec<usize> = Vec::new();
            match block.stmts.last() {
                Some(Stmt {
                    kind: StmtKind::Brif { target, .. },
                    ..
                })
                | Some(Stmt {
                    kind: StmtKind::BrifFlags { target, .. },
                    ..
                }) => {
                    if let Some(target) = index.get(target) {
                        successors.push(*target);
                    }
                    if position + 1 < ir.blocks.len() {
                        successors.push(position + 1);
                    }
                }
                Some(Stmt {
                    kind: StmtKind::Switch { cases, default, .. },
                    ..
                }) => {
                    for (_, target) in cases {
                        if let Some(target) = index.get(target) {
                            successors.push(*target);
                        }
                    }
                    if let Some(target) = default
                        && let Some(target) = index.get(target)
                    {
                        successors.push(*target);
                    }
                }
                Some(Stmt {
                    kind: StmtKind::Br { target, .. },
                    ..
                }) => {
                    if let Some(target) = index.get(target) {
                        successors.push(*target);
                    }
                }
                Some(Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                })
                | Some(Stmt {
                    kind: StmtKind::BrIndirect { .. },
                    ..
                })
                | Some(
                    Stmt {
                        kind: StmtKind::Trap,
                        ..
                    }
                    | Stmt {
                        kind: StmtKind::ExceptionReturn,
                        ..
                    },
                ) => {}
                _ => {
                    if position + 1 < ir.blocks.len() {
                        successors.push(position + 1);
                    }
                }
            }
            for successor in successors {
                match frames[successor] {
                    None => {
                        frames[successor] = Some(exit);
                        changed = true;
                    }
                    Some(existing) if existing != exit && existing != i64::MIN => {
                        // Paths disagree; `i64::MIN` marks the frame unknown.
                        frames[successor] = Some(i64::MIN);
                        changed = true;
                    }
                    Some(_) => {}
                }
            }
        }
        if !changed {
            break;
        }
    }
    frames
        .into_iter()
        .map(|frame| (frame != Some(i64::MIN)).then_some(frame).flatten())
        .collect()
}

#[cfg(test)]
mod tests;
