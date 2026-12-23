use rustc_hash::FxHashMap;
use vlk_arch::arch::stack_pointer;

use vlk_ir::ir::def_use::{Definitions, Reads};
use vlk_ir::ir::visit::{statement_reads, statement_reads_register, statement_registers};
use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};

/// Removes stores to frame slots that nothing reads. Does nothing when any
/// frame address escapes.
pub fn drop_dead_frame_stores(ir: &mut FunctionIr) {
    crate::passes::checked(
        "passes::frame::drop_dead_frame_stores",
        ir,
        drop_dead_frame_stores_unchecked,
    )
}

fn drop_dead_frame_stores_unchecked(ir: &mut FunctionIr) {
    let sp = stack_pointer(ir.isa);
    let spills = if ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, sp))
    {
        None
    } else {
        crate::passes::memory::spill_range(ir)
    };
    let mut read: Vec<(u64, u8)> = Vec::new();
    let mut escaped = false;
    let mut stores: Vec<(usize, usize, u64, u8)> = Vec::new();
    for (position, block) in ir.blocks.iter().enumerate() {
        for (index, stmt) in block.stmts.iter().enumerate() {
            match &stmt.kind {
                StmtKind::Store {
                    addr, value, width, ..
                } => {
                    if let Some(slot) = frame_slot_of(addr, sp) {
                        if crate::passes::frame_slots::checked_frame_slot(addr, 0, sp).is_some_and(
                            |offset| crate::passes::memory::private_slot(offset, *width, spills),
                        ) {
                            stores.push((position, index, slot, *width));
                        }
                    } else {
                        // The address may be computed from slots it loads.
                        collect_frame_reads(addr, sp, &mut read);
                        if address_uses_frame(addr, sp) {
                            escaped = true;
                        }
                    }
                    collect_frame_reads(value, sp, &mut read);
                    if address_uses_frame(value, sp) {
                        escaped = true;
                    }
                }
                StmtKind::Assign { dest, value, .. } => {
                    collect_frame_reads(value, sp, &mut read);
                    // Adjusting the stack pointer does not make a frame address escape.
                    if dest.index == sp {
                        continue;
                    }
                    if let Expr::Load { addr, .. } = value {
                        if frame_slot_of(addr, sp).is_none() && address_uses_frame(addr, sp) {
                            escaped = true;
                        }
                    } else if address_uses_frame(value, sp) {
                        escaped = true;
                    }
                }
                StmtKind::Ret {
                    value: read_value, ..
                }
                | StmtKind::Switch {
                    index: read_value, ..
                }
                | StmtKind::BrIndirect {
                    target: read_value, ..
                } => {
                    collect_frame_reads(read_value, sp, &mut read);
                    if address_uses_frame(read_value, sp) {
                        escaped = true;
                    }
                }
                StmtKind::Brif { lhs, rhs, .. } => {
                    collect_frame_reads(lhs, sp, &mut read);
                    collect_frame_reads(rhs, sp, &mut read);
                    if address_uses_frame(lhs, sp) || address_uses_frame(rhs, sp) {
                        escaped = true;
                    }
                }
                // A callee whose arguments are known reads its stack ones
                // through the loads among them; any other may read the
                // frame anywhere.
                StmtKind::Call(Call {
                    through,
                    args: Some(args),
                    ..
                }) => {
                    for value in through.iter().chain(args) {
                        collect_frame_reads(value, sp, &mut read);
                        if address_uses_frame(value, sp) {
                            escaped = true;
                        }
                    }
                }
                StmtKind::Machine { inputs, .. } => {
                    for value in inputs {
                        collect_frame_reads(value, sp, &mut read);
                        if address_uses_frame(value, sp) {
                            escaped = true;
                        }
                    }
                }
                StmtKind::Call(_) => escaped = true,
                _ => {}
            }
        }
    }
    // An escaped frame address may be read through elsewhere, e.g. by a callee,
    // so a store is then dead only when overwritten before any such read.
    let overlaps = |slot: u64, width: u8| {
        let (start, end) = (slot as i64, slot as i64 + i64::from(width));
        read.iter().any(|(other, other_width)| {
            let (other_start, other_end) = (*other as i64, *other as i64 + i64::from(*other_width));
            start < other_end && other_start < end
        })
    };
    let dead: rustc_hash::FxHashSet<(usize, usize)> = stores
        .into_iter()
        .filter(|(position, index, slot, width)| {
            (!escaped && !overlaps(*slot, *width))
                || overwritten(
                    &ir.blocks[*position].stmts,
                    *index,
                    *slot,
                    *width,
                    sp,
                    escaped,
                )
        })
        .map(|(position, index, _, _)| (position, index))
        .collect();
    if dead.is_empty() {
        return;
    }
    for (position, block) in ir.blocks.iter_mut().enumerate() {
        let mut index = 0;
        block.stmts.retain(|_| {
            let keep = !dead.contains(&(position, index));
            index += 1;
            keep
        });
    }
}

/// True when later stores in the block cover every byte of the store at
/// `index` before anything reads them. With `escaped`, a load through any address
/// other than a slot may read them.
fn overwritten(stmts: &[Stmt], index: usize, slot: u64, width: u8, sp: u16, escaped: bool) -> bool {
    let start = slot as i64;
    let end = start + i64::from(width);
    let mut covered = vec![false; usize::from(width)];
    for stmt in &stmts[index + 1..] {
        if escaped
            && stmt
                .operands()
                .into_iter()
                .any(|value| loads_through_pointer(value, sp))
        {
            return false;
        }
        let mut read = Vec::new();
        match &stmt.kind {
            StmtKind::Store {
                addr, value, width, ..
            } => {
                collect_frame_reads(addr, sp, &mut read);
                collect_frame_reads(value, sp, &mut read);
                if read.iter().any(|(other, other_width)| {
                    let other = *other as i64;
                    other < end && start < other + i64::from(*other_width)
                }) {
                    return false;
                }
                if let Some(other) = frame_slot_of(addr, sp) {
                    let other = other as i64;
                    for byte in other.max(start)..(other + i64::from(*width)).min(end) {
                        covered[(byte - start) as usize] = true;
                    }
                    if covered.iter().all(|byte| *byte) {
                        return true;
                    }
                }
            }
            StmtKind::Assign { dest, value, .. } => {
                if dest.index == sp {
                    return false;
                }
                collect_frame_reads(value, sp, &mut read);
                if read.iter().any(|(other, other_width)| {
                    let other = *other as i64;
                    other < end && start < other + i64::from(*other_width)
                }) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    false
}

fn loads_through_pointer(expr: &Expr, sp: u16) -> bool {
    match expr {
        Expr::Load { addr, .. } => frame_slot_of(addr, sp).is_none(),
        _ => vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|child| loads_through_pointer(child, sp)),
    }
}

fn frame_slot_of(addr: &Expr, sp: u16) -> Option<u64> {
    match addr {
        Expr::Reg { index, .. } if *index == sp => Some(0),
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Add,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, .. }, Expr::Const(delta)) if *index == sp => Some(*delta),
            (Expr::Const(delta), Expr::Reg { index, .. }) if *index == sp => Some(*delta),
            _ => None,
        },
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Sub,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, .. }, Expr::Const(delta)) if *index == sp => {
                Some(delta.wrapping_neg())
            }
            _ => None,
        },
        _ => None,
    }
}

fn collect_frame_reads(expr: &Expr, sp: u16, read: &mut Vec<(u64, u8)>) {
    match expr {
        Expr::Load { addr, width, .. } => match frame_slot_of(addr, sp) {
            Some(slot) => read.push((slot, *width)),
            None => collect_frame_reads(addr, sp, read),
        },
        Expr::Bin { lhs, rhs, .. } => {
            collect_frame_reads(lhs, sp, read);
            collect_frame_reads(rhs, sp, read);
        }
        Expr::SignExtend { value, .. } => collect_frame_reads(value, sp, read),
        Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } => {
            collect_frame_reads(lhs, sp, read);
            collect_frame_reads(rhs, sp, read);
            collect_frame_reads(then, sp, read);
            collect_frame_reads(els, sp, read);
        }
        Expr::Apply { args, .. } => {
            for arg in args {
                collect_frame_reads(arg, sp, read);
            }
        }
        Expr::Reg { .. } | Expr::Const(_) => {}
    }
}

/// True when the expression computes a stack address other than a plain slot
/// access; such a value may reach a callee.
fn address_uses_frame(expr: &Expr, sp: u16) -> bool {
    match expr {
        Expr::Reg { index, .. } => *index == sp,
        // A load through a slot is a local read; any other load still carries
        // the address it computed.
        Expr::Load { addr, .. } => {
            frame_slot_of(addr, sp).is_none() && address_uses_frame(addr, sp)
        }
        Expr::Bin { lhs, rhs, .. } => address_uses_frame(lhs, sp) || address_uses_frame(rhs, sp),
        Expr::SignExtend { value, .. } => address_uses_frame(value, sp),
        Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } => {
            address_uses_frame(lhs, sp)
                || address_uses_frame(rhs, sp)
                || address_uses_frame(then, sp)
                || address_uses_frame(els, sp)
        }
        Expr::Apply { args, .. } => args.iter().any(|arg| address_uses_frame(arg, sp)),
        Expr::Const(_) => false,
    }
}

/// Removes callee-saved register spills (stored to a slot and reloaded untouched). The
/// frame displacement follows the control flow so save and restores resolve to one slot.
pub fn elide_callee_saves(ir: &mut FunctionIr) {
    crate::passes::checked(
        "passes::frame::elide_callee_saves",
        ir,
        elide_callee_saves_unchecked,
    )
}

fn elide_callee_saves_unchecked(ir: &mut FunctionIr) {
    let sp = stack_pointer(ir.isa);
    let mut accesses: Vec<Access> = Vec::new();
    let frames = crate::passes::frame_slots::block_entry_frame_offsets(ir, sp);
    for (block_index, block) in ir.blocks.iter().enumerate() {
        // A block whose frame the paths into it disagree on names no slot.
        let Some(mut frame) = frames[block_index] else {
            continue;
        };
        for (position, stmt) in block.stmts.iter().enumerate() {
            let mut access = |slot: i64, store: bool, register: Option<u16>| {
                accesses.push(Access {
                    block: block_index,
                    position,
                    slot,
                    store,
                    register,
                });
            };
            // A load of a slot within an expression, as one a branch
            // compares, reads the slot for more than a restore.
            let mut nested = Vec::new();
            let whole = match &stmt.kind {
                StmtKind::Assign {
                    dest,
                    value: Expr::Load { addr, .. },
                    ..
                } => {
                    stack_loads(addr, &mut nested);
                    Some((addr.as_ref(), false, Some(dest.index)))
                }
                StmtKind::Store { addr, value, .. } => {
                    stack_loads(addr, &mut nested);
                    stack_loads(value, &mut nested);
                    let register = match value {
                        Expr::Reg { index, .. } => Some(*index),
                        _ => None,
                    };
                    Some((addr, true, register))
                }
                _ => {
                    for operand in stmt.operands() {
                        stack_loads(operand, &mut nested);
                    }
                    None
                }
            };
            if let Some((addr, store, register)) = whole
                && let Some(slot) = stack_slot(addr, frame, sp)
            {
                access(slot, store, register);
            }
            for addr in nested {
                if let Some(slot) = stack_slot(addr, frame, sp) {
                    access(slot, false, None);
                }
            }
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && dest.index == sp
                && let Some(delta) = stack_delta(value, sp)
            {
                frame = frame.wrapping_add(delta);
            }
        }
    }
    // Each slot must be written once and only read back into the same
    // register, once per return path, with that register untouched between
    // the save and each restore.
    let mut by_slot: FxHashMap<i64, Vec<usize>> = FxHashMap::default();
    for (index, access) in accesses.iter().enumerate() {
        by_slot.entry(access.slot).or_default().push(index);
    }
    let mut drop: rustc_hash::FxHashSet<(usize, usize)> = rustc_hash::FxHashSet::default();
    let mut saved: Vec<i64> = Vec::new();
    let read_through_copy = std::cell::OnceCell::new();
    let index = std::cell::OnceCell::new();
    for list in by_slot.values() {
        let [save, restores @ ..] = list.as_slice() else {
            continue;
        };
        let first = &accesses[*save];
        let Some(register) = first
            .register
            .filter(|register| first.store && *register != sp)
        else {
            continue;
        };
        if restores.is_empty()
            || restores.iter().any(|index| {
                let restore = &accesses[*index];
                restore.store || restore.register != Some(register)
            })
        {
            continue;
        }
        // Nothing else in the function may touch the register, whatever the
        // path: the save and its restores are the register's only uses, apart
        // from a frame pointer setup that nothing reads through.
        let round_trip: Vec<(usize, usize)> = list
            .iter()
            .map(|index| (accesses[*index].block, accesses[*index].position))
            .collect();
        let (reads, definitions) =
            index.get_or_init(|| (Reads::new(&ir.blocks), Definitions::new(&ir.blocks)));
        let round_trip_reads = round_trip
            .iter()
            .filter(|(block, position)| {
                statement_reads_register(&ir.blocks[*block].stmts[*position], register)
            })
            .count();
        let read_elsewhere = reads.count(register) > round_trip_reads;
        let writes: Vec<(usize, usize)> = definitions
            .of(register)
            .iter()
            .copied()
            .filter(|point| !round_trip.contains(point))
            .collect();
        let (register_used_elsewhere, frame_setup) = match writes.as_slice() {
            [] => (read_elsewhere, None),
            [(block, position)] if is_frame_setup(&ir.blocks[*block].stmts[*position], sp) => {
                (read_elsewhere, Some((*block, *position)))
            }
            _ => (true, None),
        };
        if register_used_elsewhere {
            // A callee-saved register the body uses is preserved for the caller only when
            // the entry saves it and each return restores it, unless the body reads the
            // saved value through the frame pointer.
            if callee_saved(ir, register, sp)
                && !*read_through_copy.get_or_init(|| reads_through_stack_pointer_copy(ir, sp))
                && saves_entry_value(ir, first)
                && restores
                    .iter()
                    .all(|index| restores_on_return(ir, &accesses[*index]))
            {
                drop.insert((first.block, first.position));
                saved.push(first.slot);
                for restore in restores.iter().map(|index| &accesses[*index]) {
                    drop.insert((restore.block, restore.position));
                }
            }
            continue;
        }
        drop.insert((first.block, first.position));
        saved.push(first.slot);
        for restore in restores.iter().map(|index| &accesses[*index]) {
            drop.insert((restore.block, restore.position));
        }
        if let Some(position) = frame_setup {
            drop.insert(position);
        }
    }
    for slot in saved {
        if !ir.saved_slots.contains(&slot) {
            ir.saved_slots.push(slot);
        }
    }
    if drop.is_empty() {
        return;
    }
    // A frame that only held the spills can go too.
    let stack_still_used = ir.blocks.iter().enumerate().any(|(block_index, block)| {
        block.stmts.iter().enumerate().any(|(position, stmt)| {
            if drop.contains(&(block_index, position)) {
                return false;
            }
            let (writes, reads) = statement_registers(stmt);
            // A callee is entered with the stack pointer.
            let touched = reads.contains(&sp)
                || writes.contains(&sp)
                || matches!(&stmt.kind, StmtKind::Call(_));
            if !touched {
                return false;
            }
            !matches!(
                &stmt.kind,
                StmtKind::Assign { dest, value, .. } if dest.index == sp && stack_delta(value, sp).is_some()
            )
        })
    });
    if !stack_still_used {
        for (block_index, block) in ir.blocks.iter().enumerate() {
            for (position, stmt) in block.stmts.iter().enumerate() {
                if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                    && dest.index == sp
                    && stack_delta(value, sp).is_some()
                {
                    drop.insert((block_index, position));
                }
            }
        }
    }
    for (block_index, block) in ir.blocks.iter_mut().enumerate() {
        let mut position = 0;
        block.stmts.retain(|_| {
            let keep = !drop.contains(&(block_index, position));
            position += 1;
            keep
        });
    }
}

struct Access {
    block: usize,
    position: usize,
    slot: i64,
    store: bool,
    /// The register stored whole, or loaded whole; none for any other
    /// value stored or for a load within an expression.
    register: Option<u16>,
}

/// The addresses of the loads within `expr`, itself included.
fn stack_loads<'e>(expr: &'e Expr, out: &mut Vec<&'e Expr>) {
    if let Expr::Load { addr, .. } = expr {
        out.push(addr);
    }
    for child in vlk_ir::ir::visit::children(expr) {
        stack_loads(child, out);
    }
}

/// Drops the pushes of a scratch register the entry block makes before
/// writing it, as `push rax` does to align the stack: the register holds no
/// argument there, and no load reads the slot.
pub fn drop_alignment_pushes(ir: &mut FunctionIr) {
    crate::passes::checked(
        "passes::frame::drop_alignment_pushes",
        ir,
        drop_alignment_pushes_unchecked,
    )
}

fn drop_alignment_pushes_unchecked(ir: &mut FunctionIr) {
    use vlk_types::types::Convention;
    if !matches!(ir.convention, Convention::SysV | Convention::Win64) {
        return;
    }
    let sp = stack_pointer(ir.isa);
    let arguments = ir.convention.arguments();
    // A load may read what a register no convention names was given, as the
    // address of the frame around a nested function.
    let loads_from_frame = ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        let mut read = Vec::new();
        for operand in stmt.operands() {
            collect_frame_reads(operand, sp, &mut read);
        }
        !read.is_empty()
    });
    if loads_from_frame {
        return;
    }
    let Some(entry) = ir.blocks.first_mut() else {
        return;
    };
    let mut written = rustc_hash::FxHashSet::default();
    let mut keep = Vec::with_capacity(entry.stmts.len());
    for stmt in entry.stmts.drain(..) {
        let pushed = matches!(&stmt.kind, StmtKind::Store {
                addr,
                value: Expr::Reg { index, width: 64 },
                width: 8,
                ..
            } if frame_slot_of(addr, sp).is_some()
                && *index != sp
                && !arguments.contains(index)
                && ir.convention.clobbered().contains(index)
                && !written.contains(index));
        written.extend(vlk_ir::ir::visit::statement_writes(&stmt));
        if !pushed {
            keep.push(stmt);
        }
    }
    entry.stmts = keep;
}

fn callee_saved(ir: &FunctionIr, reg: u16, sp: u16) -> bool {
    // A function returns through the link register it was entered with
    // under any convention, Go's included, which keeps no other register.
    let link = vlk_arch::arch::link_register(ir.isa) == Some(reg);
    reg != sp && reg < 32 && (link || !ir.convention.clobbered().contains(&reg))
}

/// The save stores the register's value on entry: nothing writes it before
/// the save in its block, nor in any block a path from the entry passes
/// on the way there, as when the prologue waits past an early return.
fn saves_entry_value(ir: &FunctionIr, save: &Access) -> bool {
    let Some(register) = save.register else {
        return false;
    };
    let writes = |stmts: &[Stmt]| {
        stmts
            .iter()
            .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register))
    };
    if writes(&ir.blocks[save.block].stmts[..save.position]) {
        return false;
    }
    if save.block == 0 {
        return true;
    }
    let successors = vlk_ir::ir::cfg::Cfg::normal(&ir.blocks).successors;
    let mut before = rustc_hash::FxHashSet::default();
    let mut work = vec![save.block];
    while let Some(block) = work.pop() {
        for (from, next) in successors.iter().enumerate() {
            if next.contains(&block) && before.insert(from) {
                work.push(from);
            }
        }
    }
    !before.contains(&save.block)
        && before.contains(&0)
        && before.iter().all(|block| !writes(&ir.blocks[*block].stmts))
}

/// The restore is the register's last use on the way out of a return.
fn restores_on_return(ir: &FunctionIr, restore: &Access) -> bool {
    let Some(register) = restore.register else {
        return false;
    };
    let stmts = &ir.blocks[restore.block].stmts;
    let link = vlk_arch::arch::link_register(ir.isa) == Some(register);
    matches!(
        stmts.last(),
        Some(Stmt {
            kind: StmtKind::Ret { .. },
            ..
        })
    ) && stmts[restore.position + 1..].iter().all(|stmt| {
        // A tail call returns to the caller through the link register
        // as the function would.
        if link
            && matches!(
                &stmt.kind,
                StmtKind::Call(Call {
                    kind: vlk_types::types::CallKind::Tail,
                    ..
                })
            )
        {
            return true;
        }
        let (writes, reads) = statement_registers(stmt);
        !writes.contains(&register) && !reads.contains(&register)
    })
}

fn is_frame_setup(stmt: &Stmt, sp: u16) -> bool {
    let StmtKind::Assign { value, .. } = &stmt.kind else {
        return false;
    };
    match value {
        Expr::Reg { index, .. } => *index == sp,
        _ => stack_slot(value, 0, sp).is_some(),
    }
}

/// Removes a prologue that pushes the frame pointer and copies the stack
/// pointer to it, as x86 `push rbp; mov rbp, rsp` does, and the epilogue
/// that pops it, in the same block, when nothing between them reads the
/// frame pointer or the stack pointer.
pub fn elide_frame_pointer(ir: &mut FunctionIr) {
    crate::passes::checked(
        "passes::frame::elide_frame_pointer",
        ir,
        elide_frame_pointer_unchecked,
    )
}

fn elide_frame_pointer_unchecked(ir: &mut FunctionIr) {
    let sp = stack_pointer(ir.isa);
    let word = vlk_arch::arch::pointer_bytes(ir.isa);
    for block in &mut ir.blocks {
        elide_frame_pointer_block(block, sp, word);
    }
}

fn elide_frame_pointer_block(block: &mut vlk_ir::ir::Block, sp: u16, word: u8) {
    let Some((prologue, frame)) = frame_prologue(&block.stmts, sp, word) else {
        return;
    };
    let Some(epilogue) = frame_epilogue(&block.stmts, frame, sp, word) else {
        return;
    };
    for position in prologue.end..epilogue.start {
        let reads = statement_reads(&block.stmts[position]);
        if reads.contains(&frame) || reads.contains(&sp) {
            return;
        }
    }
    // Remove the epilogue first so the prologue's indices stay valid.
    block.stmts.drain(epilogue.start..epilogue.end);
    block.stmts.drain(prologue.start..prologue.end);
}

/// Replaces a register that only ever holds one frame address, such as a
/// copy of the stack pointer kept as a frame base, by that address where the
/// stack pointer never moves: the frame slots read through it are then seen.
pub fn fold_frame_address_registers(ir: &mut FunctionIr) {
    crate::passes::checked(
        "passes::frame::fold_frame_address_registers",
        ir,
        fold_frame_address_registers_unchecked,
    )
}

fn fold_frame_address_registers_unchecked(ir: &mut FunctionIr) {
    let sp = stack_pointer(ir.isa);
    let frame_address = |value: &Expr| match value {
        Expr::Reg { index, width: 64 } => *index == sp,
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Add,
            lhs,
            rhs,
        } => {
            matches!(lhs.as_ref(), Expr::Reg { index, width: 64 } if *index == sp)
                && matches!(rhs.as_ref(), Expr::Const(_))
        }
        _ => false,
    };
    let mut held: std::collections::BTreeMap<u16, Option<Expr>> = Default::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        for register in vlk_ir::ir::visit::statement_writes(stmt) {
            if register == sp {
                return;
            }
            let value = match &stmt.kind {
                StmtKind::Assign { dest, value, .. }
                    if dest.index == register && dest.width == 64 && frame_address(value) =>
                {
                    Some(value.clone())
                }
                _ => None,
            };
            held.entry(register)
                .and_modify(|previous| {
                    if *previous != value {
                        *previous = None;
                    }
                })
                .or_insert(value);
        }
    }
    let Some(entry) = vlk_ir::ir::cfg::live_in(ir).into_iter().next() else {
        return;
    };
    for (register, value) in held {
        let Some(value) = value else {
            continue;
        };
        if entry.contains(&register) {
            continue;
        }
        let dest = vlk_ir::ir::RegRef {
            index: register,
            width: 64,
        };
        let mut blocks = ir.blocks.clone();
        let mut substituted = true;
        for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            if vlk_ir::ir::visit::statement_reads_register(stmt, register) {
                substituted &= crate::passes::copies::substitute(stmt, dest, &value)
                    && !vlk_ir::ir::visit::statement_reads_register(stmt, register);
            }
        }
        if !substituted {
            continue;
        }
        for block in &mut blocks {
            block.stmts.retain(
                |stmt| !matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == register),
            );
        }
        ir.blocks = blocks;
    }
}

/// Addresses every load and store through a register that holds a frame
/// address at a known distance from the stack pointer's entry value as the
/// stack pointer plus a constant, so that passes that read frame slots by
/// the stack pointer see them, and the register is left to dead code
/// elimination where nothing else reads it.
pub fn rebase_frame_accesses(ir: &mut FunctionIr) {
    crate::passes::checked(
        "passes::frame::rebase_frame_accesses",
        ir,
        rebase_frame_accesses_unchecked,
    )
}

fn rebase_frame_accesses_unchecked(ir: &mut FunctionIr) {
    fn rebase(expr: &mut Expr, bases: &vlk_ir::ir::memory::FrameBases, sp: u16) {
        for child in vlk_ir::ir::visit::children_mut(expr) {
            rebase(child, bases, sp);
        }
        if let Expr::Load { addr, .. } = expr {
            rebase_address(addr, bases, sp);
        }
    }
    fn rebase_address(addr: &mut Expr, bases: &vlk_ir::ir::memory::FrameBases, sp: u16) {
        let (base, _) = vlk_ir::ir::memory::split_offset(addr);
        if matches!(base, Expr::Reg { index, .. } if *index == sp) {
            return;
        }
        let (Some(offset), Some(frame)) = (
            vlk_ir::ir::memory::frame_offset(addr, bases),
            bases.get(&sp),
        ) else {
            return;
        };
        let delta = offset.wrapping_sub(*frame);
        *addr = if delta == 0 {
            Expr::reg(sp, 64)
        } else {
            Expr::bin(
                vlk_ir::ir::BinOp::Add,
                Expr::reg(sp, 64),
                Expr::Const(delta as u64),
            )
        };
    }
    let sp = stack_pointer(ir.isa);
    let narrow = vlk_arch::arch::pointer_bytes(ir.isa) == 4;
    let Some(entries) = vlk_ir::ir::memory::frame_addresses(&ir.blocks, sp, narrow) else {
        return;
    };
    for (block, mut state) in ir.blocks.iter_mut().zip(entries) {
        for stmt in &mut block.stmts {
            let bases = state.bases.clone();
            if state.step(stmt, sp).is_none() {
                break;
            }
            if let StmtKind::Store { addr, .. } = &mut stmt.kind {
                rebase_address(addr, &bases, sp);
            }
            for operand in stmt.operands_mut() {
                rebase(operand, &bases, sp);
            }
        }
    }
}

fn stack_slot(expr: &Expr, frame: i64, sp: u16) -> Option<i64> {
    let add = |offset: i64| Some(frame.wrapping_add(offset));
    match expr {
        Expr::Reg { index, .. } if *index == sp => Some(frame),
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Add,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, .. }, Expr::Const(delta)) if *index == sp => add(*delta as i64),
            (Expr::Const(delta), Expr::Reg { index, .. }) if *index == sp => add(*delta as i64),
            _ => None,
        },
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Sub,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, .. }, Expr::Const(delta)) if *index == sp => add(-(*delta as i64)),
            _ => None,
        },
        _ => None,
    }
}

fn stack_delta(value: &Expr, sp: u16) -> Option<i64> {
    let Expr::Bin { op, lhs, rhs } = value else {
        return None;
    };
    if !matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == sp) {
        return None;
    }
    let Expr::Const(delta) = rhs.as_ref() else {
        return None;
    };
    let delta = *delta as i64;
    match op {
        vlk_ir::ir::BinOp::Add => Some(delta),
        vlk_ir::ir::BinOp::Sub => Some(-delta),
        _ => None,
    }
}

/// Matches `sp -= word; *sp = fp; fp = sp`, the push of a pointer-sized
/// frame pointer, at the block's head and returns its range and the frame
/// pointer register.
fn frame_prologue(
    stmts: &[Stmt],
    sp_index: u16,
    word: u8,
) -> Option<(std::ops::Range<usize>, u16)> {
    let Some(first) = stmts.first() else {
        return None;
    };
    let StmtKind::Assign {
        dest: sp, value, ..
    } = &first.kind
    else {
        return None;
    };
    if sp.index != sp_index {
        return None;
    }
    let Some(delta) = stack_delta(value, sp_index) else {
        return None;
    };
    if delta != -i64::from(word) {
        return None;
    }
    let Some(second) = stmts.get(1) else {
        return None;
    };
    let StmtKind::Store {
        addr,
        value: saved,
        width,
        ..
    } = &second.kind
    else {
        return None;
    };
    if *width != word || !matches!(addr, Expr::Reg { index, .. } if *index == sp_index) {
        return None;
    }
    let Expr::Reg { index: frame, .. } = saved else {
        return None;
    };
    let Some(third) = stmts.get(2) else {
        return None;
    };
    let StmtKind::Assign {
        dest: next,
        value: source,
        ..
    } = &third.kind
    else {
        return None;
    };
    if next.index != *frame || !matches!(source, Expr::Reg { index, .. } if *index == sp_index) {
        return None;
    }
    Some((0..3, *frame))
}

/// Matches `fp = *sp; sp += word` at the block's tail, the pop of the same
/// frame pointer register, and returns its range.
fn frame_epilogue(
    stmts: &[Stmt],
    frame: u16,
    sp_index: u16,
    word: u8,
) -> Option<std::ops::Range<usize>> {
    // The pair may sit just before a trailing `Ret`.
    let mut len = stmts.len();
    if matches!(
        stmts.get(len.saturating_sub(1)),
        Some(Stmt {
            kind: StmtKind::Ret { .. },
            ..
        })
    ) {
        len -= 1;
    }
    if len < 2 {
        return None;
    }
    let StmtKind::Assign {
        dest: sp, value, ..
    } = &stmts[len - 1].kind
    else {
        return None;
    };
    if sp.index != sp_index {
        return None;
    }
    let Some(delta) = stack_delta(value, sp_index) else {
        return None;
    };
    if delta != i64::from(word) {
        return None;
    }
    let StmtKind::Assign {
        dest: restored,
        value,
        ..
    } = &stmts[len - 2].kind
    else {
        return None;
    };
    if restored.index != frame {
        return None;
    }
    let Expr::Load { addr, width, .. } = value else {
        return None;
    };
    if *width != word || !matches!(addr.as_ref(), Expr::Reg { index, .. } if *index == sp_index) {
        return None;
    }
    Some(len - 2..len)
}

/// True when the expression loads through an address that does not use the
/// stack pointer `sp`, which may be volatile; stack accesses are ordinary
/// locals.
pub(crate) fn reads_outside_frame(expr: &Expr, sp: u16) -> bool {
    let reads_outside_frame = |expr| reads_outside_frame(expr, sp);
    match expr {
        Expr::Load { addr, .. } => !address_uses_stack(addr, sp) || reads_outside_frame(addr),
        Expr::Bin { lhs, rhs, .. } => reads_outside_frame(lhs) || reads_outside_frame(rhs),
        Expr::SignExtend { value, .. } => reads_outside_frame(value),
        Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } => {
            reads_outside_frame(lhs)
                || reads_outside_frame(rhs)
                || reads_outside_frame(then)
                || reads_outside_frame(els)
        }
        Expr::Apply { args, .. } => args.iter().any(reads_outside_frame),
        _ => false,
    }
}

fn address_uses_stack(expr: &Expr, sp: u16) -> bool {
    match expr {
        Expr::Reg { index, .. } => *index == sp,
        Expr::Bin { lhs, rhs, .. } => address_uses_stack(lhs, sp) || address_uses_stack(rhs, sp),
        Expr::SignExtend { value, .. } => address_uses_stack(value, sp),
        _ => false,
    }
}

/// Whether a register set to the stack pointer is read through as an
/// address: right after a push it addresses the value pushed.
fn reads_through_stack_pointer_copy(ir: &FunctionIr, sp: u16) -> bool {
    let pointers: rustc_hash::FxHashSet<u16> = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, value, .. }
                if dest.index != sp && *value == Expr::reg(sp, 64) =>
            {
                Some(dest.index)
            }
            _ => None,
        })
        .collect();
    fn loads_at(expr: &Expr, pointers: &rustc_hash::FxHashSet<u16>) -> bool {
        match expr {
            Expr::Load { addr, .. } if matches!(addr.as_ref(), Expr::Reg { index, .. } if pointers.contains(index)) => {
                true
            }
            _ => vlk_ir::ir::visit::children(expr)
                .into_iter()
                .any(|child| loads_at(child, pointers)),
        }
    }
    ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| match &stmt.kind {
            StmtKind::Assign { value, .. } | StmtKind::Ret { value, .. } => {
                loads_at(value, &pointers)
            }
            StmtKind::Store { addr, value, .. } => {
                loads_at(addr, &pointers) || loads_at(value, &pointers)
            }
            StmtKind::Brif { lhs, rhs, .. } => loads_at(lhs, &pointers) || loads_at(rhs, &pointers),
            _ => false,
        })
}

#[cfg(test)]
mod tests;
