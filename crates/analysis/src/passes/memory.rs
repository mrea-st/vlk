use vlk_arch::arch::stack_pointer;

use vlk_ir::ir::visit::statement_registers;
use vlk_ir::ir::{Expr, FunctionIr, Stmt};

use vlk_ir::ir::memory::{
    CallReach, FrameBases, argument_words, call_reach, frame_loads, frame_offset, sp_offset,
    statement_frame_bases,
};
pub use vlk_ir::ir::memory::{
    disjoint, frame_addresses_escape, loads_avoid, memory_ordering_barrier, split_offset,
};

mod frame_values;

pub fn promote_frame_slots(ir: &mut FunctionIr) {
    crate::passes::checked(
        "passes::memory::promote_frame_slots",
        ir,
        promote_frame_slots_unchecked,
    )
}

fn promote_frame_slots_unchecked(ir: &mut FunctionIr) {
    frame_values::promote(ir);
}

/// Replaces a load with the value stored to the same address earlier in the
/// block: `*(u32 *)&local_3 = w8; x8 = *(u32 *)&local_3;` leaves `x8 = w8;`.
///
/// # Panics
///
/// Panics if a call has no write definitions after they were computed for the block.
pub fn forward_stored_values(ir: &mut FunctionIr) {
    crate::passes::checked(
        "passes::memory::forward_stored_values",
        ir,
        forward_stored_values_unchecked,
    )
}

fn forward_stored_values_unchecked(ir: &mut FunctionIr) {
    frame_values::forward(ir);
    let sp = stack_pointer(ir.isa);
    // A callee can reach the caller's frame only through an address the
    // code hands out, and the outgoing arguments it may write: Go's callee
    // spills its register arguments to the bottom of the caller's frame.
    let private_frame = !frame_address_escapes(ir, sp);
    let atomic_private_frame = fixed_private_frame(ir, sp);
    let convention = ir.convention;
    let bases = statement_frame_bases(&ir.blocks, sp, &[]);
    let big_endian = ir.big_endian;
    let mut frame_reads = Vec::new();
    for (block, bases) in ir.blocks.iter().zip(bases.iter().flatten()) {
        for (stmt, bases) in block.stmts.iter().zip(bases) {
            for operand in stmt.operands() {
                frame_loads(operand, bases, &mut frame_reads);
            }
        }
    }
    for (index, block) in ir.blocks.iter_mut().enumerate() {
        let mut pending: Vec<(u8, Expr, Expr)> = Vec::new();
        // Registers holding an address the block computed from the stack pointer.
        let mut stack_addresses = rustc_hash::FxHashSet::default();
        for (position, stmt) in block.stmts.iter_mut().enumerate() {
            let frame = bases.as_ref().map(|bases| bases[index][position].as_ref());
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                stack_addresses.remove(&register);
            });
            if let Stmt::Assign { dest, value, .. } = stmt
                && on_stack(value, sp, &stack_addresses)
            {
                stack_addresses.insert(dest.index);
            }
            let call_writes = matches!(stmt, Stmt::Call { .. })
                .then(|| vlk_ir::ir::visit::statement_writes(stmt));
            let reach = call_reach(stmt, convention, |addr| sp_offset(addr, sp));
            match stmt {
                Stmt::Store {
                    addr, value, width, ..
                } => {
                    // A store reads its address and value before it writes.
                    forward_expr(addr, &pending, big_endian);
                    forward_expr(value, &pending, big_endian);
                    // A newer store replaces every older one it may overlap,
                    // and every remembered value that loads what it overwrites.
                    pending.retain(|(stored_width, stored, remembered)| {
                        disjoint(stored, *stored_width, addr, *width, frame)
                            && loads_avoid(remembered, addr, *width, frame)
                    });
                    // A value read from memory outside the frame moves only
                    // into the slot's one reader, which then needs no store,
                    // rather than being read again beside the slot.
                    let reread = frame.is_some_and(|bases| {
                        loads_outside_frame(value, bases)
                            && frame_offset(addr, bases).is_some_and(|start| {
                                let end = start.saturating_add(i64::from(*width));
                                frame_reads
                                    .iter()
                                    .filter(|(read, read_width)| {
                                        *read < end
                                            && start < read.saturating_add(i64::from(*read_width))
                                    })
                                    .count()
                                    > 1
                            })
                    });
                    // An address that loads what the store overwrites names
                    // other bytes afterwards. Memory outside the frame may be
                    // volatile, so a load of it reads it again.
                    let in_frame = on_stack(addr, sp, &stack_addresses)
                        || frame.is_some_and(|bases| frame_offset(addr, bases).is_some());
                    if in_frame
                        && !reread
                        && loads_avoid(value, addr, *width, frame)
                        && loads_avoid(addr, addr, *width, frame)
                    {
                        pending.push((*width, addr.clone(), value.clone()));
                    }
                }
                // A call reads its arguments before it may change memory,
                // which leaves a private frame alone past what the callee
                // may write.
                Stmt::Call { through, args, .. } => {
                    let clobbered = call_writes.as_ref().expect("call definitions");
                    if let Some(through) = through {
                        forward_expr(through, &pending, big_endian);
                    }
                    for value in args.iter_mut().flatten() {
                        forward_expr(value, &pending, big_endian);
                    }
                    let kept = |offset: i64, width: u8| match reach {
                        Some(reach @ CallReach::Stack { .. }) => {
                            reach.keeps(offset, offset.saturating_add(i64::from(width)))
                                == Some(true)
                        }
                        Some(CallReach::Entry) => frame
                            .and_then(|bases| bases.get(&sp))
                            .is_some_and(|depth| offset + depth >= 0),
                        None => false,
                    };
                    // A remembered value that loads memory the call may
                    // change, such as a result an earlier call left on the
                    // stack, no longer describes what the slot holds.
                    pending.retain(|(_, _, stored)| !vlk_ir::ir::visit::reads_memory(stored));
                    pending.retain(|(width, addr, stored)| {
                        let (base, offset) = split_offset(addr);
                        let mut reads = rustc_hash::FxHashSet::default();
                        vlk_ir::ir::visit::collect_reads(stored, &mut reads);
                        private_frame
                            && matches!(base, Expr::Reg { index, .. } if *index == sp)
                            && kept(offset, *width)
                            && !reads.iter().any(|register| clobbered.contains(register))
                    });
                }
                Stmt::Unsupported { .. } => pending.clear(),
                Stmt::Assign { dest, value, .. } => {
                    // Moving the stack pointer by a constant moves every
                    // remembered `sp`-relative address the other way; any
                    // other move leaves them unknown.
                    if dest.index == sp {
                        let Some(delta) = stack_pointer_delta(value, sp).map(|delta| delta as u64)
                        else {
                            pending.clear();
                            continue;
                        };
                        pending = pending
                            .drain(..)
                            .filter_map(|(width, addr, stored)| {
                                let mut reads = rustc_hash::FxHashSet::default();
                                vlk_ir::ir::visit::collect_reads(&stored, &mut reads);
                                if reads.contains(&sp) {
                                    return None;
                                }
                                let (base, offset) = split_offset(&addr);
                                if !matches!(base, Expr::Reg { index, .. } if *index == sp) {
                                    reads.clear();
                                    vlk_ir::ir::visit::collect_reads(&addr, &mut reads);
                                    return (!reads.contains(&sp)).then_some((width, addr, stored));
                                }
                                let moved = (offset as u64).wrapping_sub(delta);
                                let base = base.clone();
                                let addr = if moved == 0 {
                                    base
                                } else {
                                    Expr::bin(vlk_ir::ir::BinOp::Add, base, Expr::Const(moved))
                                };
                                Some((width, addr, stored))
                            })
                            .collect();
                        continue;
                    }
                    forward_expr(value, &pending, big_endian);
                    // A remembered store that reads the register now describes
                    // its old value.
                    pending.retain(|(_, addr, stored)| {
                        let mut reads = rustc_hash::FxHashSet::default();
                        vlk_ir::ir::visit::collect_reads(addr, &mut reads);
                        vlk_ir::ir::visit::collect_reads(stored, &mut reads);
                        !reads.contains(&dest.index)
                    });
                }
                Stmt::Brif { cond, lhs, rhs, .. } => {
                    forward_comparison(*cond, lhs, rhs, &pending, big_endian);
                }
                Stmt::Machine {
                    instruction,
                    inputs,
                    outputs,
                    ..
                } => {
                    if matches!(
                        instruction,
                        vlk_ir::ir::MachineInstruction::ArmSystem { .. }
                            | vlk_ir::ir::MachineInstruction::RiscvCsr { .. }
                            | vlk_ir::ir::MachineInstruction::MipsFloatControl { .. }
                            | vlk_ir::ir::MachineInstruction::ArmFloatStatus { .. }
                            | vlk_ir::ir::MachineInstruction::RiscvRounded { .. }
                            | vlk_ir::ir::MachineInstruction::ArmBarrier { .. }
                            | vlk_ir::ir::MachineInstruction::ArmLoadAcquire { .. }
                            | vlk_ir::ir::MachineInstruction::ArmExclusive { .. }
                            | vlk_ir::ir::MachineInstruction::ArmCacheZero
                    ) {
                        pending.clear();
                    } else if matches!(instruction, vlk_ir::ir::MachineInstruction::Atomic { .. }) {
                        pending.retain(|(width, addr, stored)| {
                            atomic_private_frame
                                && private_address(addr, *width, sp)
                                && private_loads(stored, sp)
                        });
                    }
                    for input in inputs {
                        forward_expr(input, &pending, big_endian);
                    }
                    pending.retain(|(_, addr, stored)| {
                        let mut reads = rustc_hash::FxHashSet::default();
                        vlk_ir::ir::visit::collect_reads(addr, &mut reads);
                        vlk_ir::ir::visit::collect_reads(stored, &mut reads);
                        !outputs.iter().any(|output| reads.contains(&output.index))
                    });
                }
                Stmt::Ret { value, .. } => forward_expr(value, &pending, big_endian),
                _ => {}
            }
        }
    }
}

/// Whether the value loads through an address that is no frame base plus a
/// constant.
/// Whether `addr` is the stack pointer or a register in `stack_addresses`, plus offsets.
fn on_stack(addr: &Expr, sp: u16, stack_addresses: &rustc_hash::FxHashSet<u16>) -> bool {
    match addr {
        Expr::Reg { index, .. } => *index == sp || stack_addresses.contains(index),
        Expr::Bin { lhs, rhs, .. } => {
            on_stack(lhs, sp, stack_addresses) || on_stack(rhs, sp, stack_addresses)
        }
        Expr::SignExtend { value, .. } => on_stack(value, sp, stack_addresses),
        _ => false,
    }
}

fn loads_outside_frame(value: &Expr, bases: &FrameBases) -> bool {
    match value {
        Expr::Load { addr, .. } => {
            frame_offset(addr, bases).is_none() || loads_outside_frame(addr, bases)
        }
        _ => vlk_ir::ir::visit::children(value)
            .into_iter()
            .any(|child| loads_outside_frame(child, bases)),
    }
}

pub fn fixed_private_frame(ir: &FunctionIr, sp: u16) -> bool {
    fixed_private_frame_blocks(&ir.blocks, sp)
}

pub(crate) fn fixed_private_frame_blocks(blocks: &[vlk_ir::ir::Block], sp: u16) -> bool {
    !frame_addresses_escape(blocks, sp)
        && !blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
            matches!(
                stmt,
                Stmt::Machine {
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
    if !frame_values::full_frame_register(addr, sp) {
        return false;
    }
    crate::passes::frame_slots::frame_slot(addr, 0, sp)
        .and_then(|offset| offset.checked_add(i64::from(width)))
        .is_some_and(|end| end <= 0)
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

/// Whether an address in the frame is used as a value: stored, passed, or
/// computed with, rather than only loaded and stored through.
pub fn frame_address_escapes(ir: &FunctionIr, sp: u16) -> bool {
    frame_addresses_escape(&ir.blocks, sp)
}

fn forward_comparison(
    cond: vlk_ir::ir::Cond,
    lhs: &mut Expr,
    rhs: &mut Expr,
    pending: &[(u8, Expr, Expr)],
    big_endian: bool,
) {
    let bits = vlk_ir::ir::semantics::operand_width(lhs, rhs);
    let original = (lhs.clone(), rhs.clone());
    forward_expr(lhs, pending, big_endian);
    forward_expr(rhs, pending, big_endian);
    if !super::copies::comparison_preserved(cond, bits, lhs, rhs) {
        (*lhs, *rhs) = original;
    }
}

/// Replaces loads of remembered stores with the stored values, and loads
/// of bytes inside a wider store with those bytes of its value where
/// [`stored_part`] takes them, or over several narrower ones with their
/// values joined where [`stored_words`] does.
fn forward_expr(expr: &mut Expr, pending: &[(u8, Expr, Expr)], big_endian: bool) {
    match expr {
        Expr::Load {
            addr,
            width,
            signed,
        } => {
            // Stores are keyed by their forwarded addresses.
            forward_expr(addr, pending, big_endian);
            if let Some((_, _, value)) = pending.iter().find(|(stored_width, stored, _)| {
                *stored_width == *width && stored == addr.as_ref()
            }) {
                // The load reads back only the stored bytes, extended its own way.
                *expr = match (*width, *signed) {
                    (8, _) => value.clone(),
                    (width, true) => Expr::SignExtend {
                        value: Box::new(value.clone()),
                        width,
                    },
                    (width, false) => {
                        let bits = width.saturating_mul(8);
                        if vlk_ir::ir::semantics::width(value) == u32::from(bits) {
                            crate::passes::copies::truncated(value, bits)
                        } else {
                            Expr::bin(
                                vlk_ir::ir::BinOp::And,
                                value.clone(),
                                Expr::Const(vlk_ir::ir::semantics::mask(u32::from(bits))),
                            )
                        }
                    }
                };
                return;
            }
            if let Some(copied) = copied_load(addr, *width, *signed, pending) {
                *expr = copied;
                return;
            }
            let order = if big_endian {
                object::Endianness::Big
            } else {
                object::Endianness::Little
            };
            if let Some(value) = stored_part(addr, *width, *signed, pending, order)
                .or_else(|| stored_words(addr, *width, *signed, pending, order))
            {
                *expr = value;
            }
        }
        Expr::Bin { op, lhs, rhs } => {
            // A signed operation reads the sign at its operands' width.
            let signed = matches!(
                op,
                vlk_ir::ir::BinOp::Sar | vlk_ir::ir::BinOp::DivS | vlk_ir::ir::BinOp::ModS
            );
            let bits = vlk_ir::ir::semantics::operand_width(lhs, rhs);
            let original = signed.then(|| (lhs.clone(), rhs.clone()));
            forward_expr(lhs, pending, big_endian);
            forward_expr(rhs, pending, big_endian);
            if let Some(original) = original
                && vlk_ir::ir::semantics::operand_width(lhs, rhs) != bits
            {
                (*lhs, *rhs) = original;
            }
        }
        Expr::SignExtend { value, .. } => forward_expr(value, pending, big_endian),
        Expr::Select {
            cond,
            lhs,
            rhs,
            then,
            els,
        } => {
            forward_comparison(*cond, lhs, rhs, pending, big_endian);
            forward_expr(then, pending, big_endian);
            forward_expr(els, pending, big_endian);
        }
        Expr::Apply { args, .. } => {
            for arg in args {
                forward_expr(arg, pending, big_endian);
            }
        }
        _ => {}
    }
}

/// A load of bytes that stores copied from memory still holding them: the
/// load of those bytes where they came from. Each stored value is a load
/// of the store's width, and the pieces the load covers come from one run
/// of bytes in their order, in either byte order.
fn copied_load(addr: &Expr, width: u8, signed: bool, pending: &[(u8, Expr, Expr)]) -> Option<Expr> {
    let (base, offset) = split_offset(addr);
    let end = offset.checked_add(i64::from(width))?;
    let mut source: Option<(&Expr, i64)> = None;
    let mut at = offset;
    while at < end {
        let (start, stored_width, from) =
            pending.iter().find_map(|(stored_width, stored, value)| {
                let (stored_base, start) = split_offset(stored);
                let Expr::Load {
                    addr: from,
                    width: loaded,
                    ..
                } = value
                else {
                    return None;
                };
                (stored_base == base
                    && loaded == stored_width
                    && start <= at
                    && at < start.saturating_add(i64::from(*stored_width)))
                .then_some((start, *stored_width, from.as_ref()))
            })?;
        let (from_base, from_offset) = split_offset(from);
        // Where the load's first byte lies in the source.
        let origin = from_offset
            .wrapping_add(at.wrapping_sub(start))
            .wrapping_sub(at.wrapping_sub(offset));
        match source {
            None => source = Some((from_base, origin)),
            Some(found) if found == (from_base, origin) => {}
            Some(_) => return None,
        }
        at = start.saturating_add(i64::from(stored_width));
    }
    let (from_base, origin) = source?;
    let from = if origin == 0 {
        from_base.clone()
    } else {
        Expr::bin(
            vlk_ir::ir::BinOp::Add,
            from_base.clone(),
            Expr::Const(origin as u64),
        )
    };
    Some(Expr::Load {
        addr: Box::new(from),
        width,
        signed,
    })
}

/// The bytes a load reads from inside the value of a wider remembered store
/// to the same base. The printed C reads memory in its host's byte order,
/// so on a big-endian target such a load reads them out of the value; on a
/// little-endian one it reads memory as the target does, and only a
/// constant's bytes are taken from it.
fn stored_part(
    addr: &Expr,
    width: u8,
    signed: bool,
    pending: &[(u8, Expr, Expr)],
    order: object::Endianness,
) -> Option<Expr> {
    let big_endian = order == object::Endianness::Big;
    let (base, offset) = split_offset(addr);
    pending.iter().find_map(|(stored_width, stored, value)| {
        let (stored_base, start) = split_offset(stored);
        let within = offset.wrapping_sub(start);
        if !big_endian && !matches!(value, Expr::Const(_)) {
            return None;
        }
        if stored_base != base
            || *stored_width <= width
            || !(0..=i64::from(*stored_width - width)).contains(&within)
        {
            return None;
        }
        let place = if big_endian {
            i64::from(*stored_width - width) - within
        } else {
            within
        };
        let bits = u32::from(width) * 8;
        let part = Expr::bin(
            vlk_ir::ir::BinOp::And,
            Expr::bin(
                vlk_ir::ir::BinOp::Shr,
                value.clone(),
                Expr::Const(place as u64 * 8),
            ),
            Expr::Const(vlk_ir::ir::semantics::mask(bits)),
        );
        Some(if signed {
            Expr::SignExtend {
                value: Box::new(part),
                width,
            }
        } else {
            part
        })
    })
}

/// The value a load reads from several narrower remembered stores to the
/// same base that cover its bytes between them. As for [`stored_part`], only
/// a big-endian target needs it.
fn stored_words(
    addr: &Expr,
    width: u8,
    signed: bool,
    pending: &[(u8, Expr, Expr)],
    order: object::Endianness,
) -> Option<Expr> {
    use vlk_ir::ir::BinOp;
    if order == object::Endianness::Little {
        return None;
    }
    let (base, offset) = split_offset(addr);
    let mut left = width;
    let mut joined: Option<Expr> = None;
    while left > 0 {
        let at = offset.checked_add(i64::from(width - left))?;
        let (stored_width, value) = pending.iter().find_map(|(stored_width, stored, value)| {
            let (stored_base, start) = split_offset(stored);
            (stored_base == base && start == at && *stored_width <= left)
                .then_some((*stored_width, value))
        })?;
        left -= stored_width;
        let bits = u32::from(stored_width) * 8;
        let part = Expr::bin(
            BinOp::And,
            value.clone(),
            Expr::Const(vlk_ir::ir::semantics::mask(bits)),
        );
        let placed = if left == 0 {
            part
        } else {
            Expr::bin(BinOp::Shl, part, Expr::Const(u64::from(left) * 8))
        };
        joined = Some(match joined {
            None => placed,
            Some(above) => Expr::bin(BinOp::Or, placed, above),
        });
    }
    let value = joined?;
    Some(if signed {
        Expr::SignExtend {
            value: Box::new(value),
            width,
        }
    } else {
        value
    })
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
    let mut fused: Vec<usize> = Vec::new();
    let mut index = 0;
    while index < block.stmts.len() {
        if fused.contains(&index) {
            index += 1;
            continue;
        }
        // The update may already carry its load: `t = op(*p, x); *p = t`.
        if let Some((dest, address, update)) = inline_update(&block.stmts[index])
            && let Some(store_at) = store_back(
                &block.stmts,
                index,
                dest,
                &address,
                &update,
                live_out,
                crosses_atomic(&update, sp, private_frame),
            )
        {
            if let Stmt::Store { value, .. } = &mut block.stmts[store_at] {
                *value = update;
            }
            fused.push(index);
            index = store_at + 1;
            continue;
        }
        let Some((dest, address, load)) = temporary_load(&block.stmts[index]) else {
            index += 1;
            continue;
        };
        // The next statement to touch the temporary, within a short window,
        // must be the update that rewrites it.
        let mut op_at = None;
        let mut clean = true;
        let mut sources = rustc_hash::FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(&load, &mut sources);
        if sources.contains(&dest) {
            index += 1;
            continue;
        }
        for probe in index + 1..block.stmts.len().min(index + 8) {
            if memory_ordering_barrier(&block.stmts[probe])
                && (!crosses_atomic(&load, sp, private_frame)
                    || !vlk_ir::ir::visit::statement_writes(&block.stmts[probe]).is_empty())
            {
                clean = false;
                break;
            }
            let (writes, reads) = statement_registers(&block.stmts[probe]);
            if writes.contains(&dest) {
                op_at = Some(probe);
                break;
            }
            if reads.contains(&dest) || fusion_barrier(&block.stmts[probe], &sources) {
                clean = false;
                break;
            }
        }
        let Some(op_at) = op_at else {
            index += 1;
            continue;
        };
        if !clean {
            index += 1;
            continue;
        }
        let Some((_, rhs)) = update_of(&block.stmts[op_at], dest) else {
            index += 1;
            continue;
        };
        let Stmt::Assign {
            dest: written,
            value,
            ..
        } = &block.stmts[op_at]
        else {
            index += 1;
            continue;
        };
        let mut update = super::copies::truncated(value, written.width);
        let mut valid = true;
        super::copies::substitute_register_in_expression(&mut update, dest, 64, &load, &mut valid);
        if !valid {
            index += 1;
            continue;
        }
        vlk_ir::ir::visit::collect_reads(&rhs, &mut sources);
        if sources.contains(&dest) {
            index += 1;
            continue;
        }
        let mut store_at = None;
        let mut blocked = false;
        for probe in op_at + 1..block.stmts.len().min(op_at + 8) {
            if memory_ordering_barrier(&block.stmts[probe])
                && (!crosses_atomic(&load, sp, private_frame)
                    || !crosses_atomic(&rhs, sp, private_frame)
                    || !vlk_ir::ir::visit::statement_writes(&block.stmts[probe]).is_empty())
            {
                blocked = true;
                break;
            }
            let (writes, reads) = statement_registers(&block.stmts[probe]);
            if let Some((addr, value)) = store_pair(&block.stmts[probe])
                && addr == &address
                && reads_temporary(value, dest)
            {
                store_at = Some(probe);
                break;
            }
            if reads.contains(&dest)
                || writes.contains(&dest)
                || fusion_barrier(&block.stmts[probe], &sources)
            {
                blocked = true;
                break;
            }
        }
        let Some(store_at) = store_at else {
            index += 1;
            continue;
        };
        if blocked {
            index += 1;
            continue;
        }
        if read_later(&block.stmts, store_at + 1, dest, live_out) {
            index += 1;
            continue;
        }
        if let Stmt::Store { addr, value, .. } = &mut block.stmts[store_at] {
            *value = update;
            let _ = addr;
        }
        fused.push(index);
        fused.push(op_at);
        index = store_at + 1;
    }
    if fused.is_empty() {
        return;
    }
    let kept: Vec<Stmt> = block
        .stmts
        .drain(..)
        .enumerate()
        .filter_map(|(position, stmt)| (!fused.contains(&position)).then_some(stmt))
        .collect();
    block.stmts = kept;
}

fn temporary_load(stmt: &Stmt) -> Option<(u16, Expr, Expr)> {
    let Stmt::Assign { dest, value, .. } = stmt else {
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

fn update_of(stmt: &Stmt, dest: u16) -> Option<(vlk_ir::ir::BinOp, Expr)> {
    let Stmt::Assign {
        dest: written,
        value,
        ..
    } = stmt
    else {
        return None;
    };
    if written.index != dest {
        return None;
    }
    let Expr::Bin { op, lhs, rhs } = strip_mask(value) else {
        return None;
    };
    let Expr::Reg { index, .. } = strip_mask(lhs) else {
        return None;
    };
    if *index != dest {
        return None;
    }
    Some((*op, rhs.as_ref().clone()))
}

fn inline_update(stmt: &Stmt) -> Option<(u16, Expr, Expr)> {
    let Stmt::Assign { dest, value, .. } = stmt else {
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
    index: usize,
    dest: u16,
    address: &Expr,
    update: &Expr,
    live_out: &rustc_hash::FxHashSet<u16>,
    crosses: bool,
) -> Option<usize> {
    let mut store_at = None;
    let mut sources = rustc_hash::FxHashSet::default();
    vlk_ir::ir::visit::collect_reads(update, &mut sources);
    if sources.contains(&dest) {
        return None;
    }
    let probe_statements = stmts.iter().enumerate().take(index + 8).skip(index + 1);
    for (probe, stmt) in probe_statements {
        if memory_ordering_barrier(stmt)
            && (!crosses || !vlk_ir::ir::visit::statement_writes(stmt).is_empty())
        {
            return None;
        }
        let (writes, reads) = statement_registers(stmt);
        if let Some((addr, value)) = store_pair(stmt)
            && addr == address
            && reads_temporary(value, dest)
        {
            store_at = Some(probe);
            break;
        }
        if reads.contains(&dest) || writes.contains(&dest) || fusion_barrier(stmt, &sources) {
            return None;
        }
    }
    let Some(store_at) = store_at else {
        return None;
    };
    (!read_later(stmts, store_at + 1, dest, live_out)).then_some(store_at)
}

fn fusion_barrier(stmt: &Stmt, sources: &rustc_hash::FxHashSet<u16>) -> bool {
    if sources
        .iter()
        .any(|register| vlk_ir::ir::visit::statement_writes_register(stmt, *register))
    {
        return true;
    }
    match stmt {
        Stmt::Assign { value, .. } => vlk_ir::ir::visit::reads_memory(value),
        _ => !memory_ordering_barrier(stmt),
    }
}

fn store_pair(stmt: &Stmt) -> Option<(&Expr, &Expr)> {
    match stmt {
        Stmt::Store { addr, value, .. } => Some((addr, value)),
        _ => None,
    }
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

/// Reads a frame slot as the variable it holds where the function stores that variable
/// there once and only reads it back (`local_0 = v1; ... f(local_0)` reads `f(v1)`);
/// the slot must be private, touched whole, and read only after the store has run.
pub fn forward_spilled_variables(ir: &mut FunctionIr) {
    crate::passes::checked(
        "passes::memory::forward_spilled_variables",
        ir,
        forward_spilled_variables_unchecked,
    )
}

fn forward_spilled_variables_unchecked(ir: &mut FunctionIr) {
    use rustc_hash::FxHashMap;
    let sp = stack_pointer(ir.isa);
    if frame_address_escapes(ir, sp)
        || ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(stmt, Stmt::Unsupported { .. }))
        || ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
            stmt.operands()
                .into_iter()
                .any(|value| !frame_values::full_frame_register(value, sp))
        })
    {
        return;
    }
    // Slots by their offset from the stack pointer on entry, through the
    // frame each block starts in and the moves of the stack pointer in it.
    let frames = crate::passes::frame_slots::block_entry_frame_offsets(ir, sp);
    let slot = |addr: &Expr, frame: i64| -> Option<i64> {
        if !frame_values::full_frame_register(addr, sp) {
            return None;
        }
        let (base, offset) = split_offset(addr);
        if !matches!(base, Expr::Reg { index, .. } if *index == sp) {
            return None;
        }
        frame.checked_add(offset)
    };
    let mut accesses: FxHashMap<i64, Vec<(usize, usize, u8, bool)>> = FxHashMap::default();
    let mut overlapping: Vec<(i64, u8)> = Vec::new();
    let mut passed: rustc_hash::FxHashSet<i64> = rustc_hash::FxHashSet::default();
    // Each call, with what it may write of the frame and where the stack pointer
    // stands at it from the entry.
    let mut calls: Vec<(usize, usize, Option<CallReach>, i64)> = Vec::new();
    for (block, stmts) in ir.blocks.iter().enumerate() {
        let Some(mut frame) = frames[block] else {
            // A block of unknown frame may touch any slot.
            if stmts
                .stmts
                .iter()
                .any(|stmt| vlk_ir::ir::visit::statement_reads_register(stmt, sp))
            {
                return;
            }
            continue;
        };
        for (position, stmt) in stmts.stmts.iter().enumerate() {
            let mut loads = Vec::new();
            for operand in stmt.operands() {
                collect_loads(operand, &mut loads);
            }
            for (addr, width) in loads {
                if let Some(offset) = slot(addr, frame) {
                    accesses
                        .entry(offset)
                        .or_default()
                        .push((block, position, width, false));
                    overlapping.push((offset, width));
                }
            }
            match stmt {
                Stmt::Store { addr, width, .. } => {
                    if let Some(offset) = slot(addr, frame) {
                        accesses
                            .entry(offset)
                            .or_default()
                            .push((block, position, *width, true));
                        overlapping.push((offset, *width));
                    }
                }
                Stmt::Assign { dest, value, .. } => {
                    if dest.index == sp {
                        match stack_pointer_delta(value, sp) {
                            Some(delta) => frame = frame.wrapping_add(delta),
                            None => return,
                        }
                    }
                }
                Stmt::Call {
                    args, convention, ..
                } => {
                    let reach = call_reach(stmt, ir.convention, |addr| sp_offset(addr, sp));
                    calls.push((block, position, reach, frame));
                    let words = args
                        .iter()
                        .flatten()
                        .skip(convention.register_arguments())
                        .flat_map(argument_words);
                    for (addr, _) in words {
                        if let Some(offset) = slot(addr, frame) {
                            passed.insert(offset);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let definitions = vlk_ir::ir::def_use::Definitions::new(&ir.blocks);
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let dominates = |above: usize, block: usize| cfg.dominators().dominates(above, block);
    let cyclic = vlk_ir::ir::cfg::cyclic_blocks(ir);
    let mut forwarded: Vec<(i64, u8, u16)> = Vec::new();
    let mut dropped: Vec<(usize, usize)> = Vec::new();
    for (offset, uses) in &accesses {
        let stores: Vec<(usize, usize, u8, bool)> =
            uses.iter().copied().filter(|(.., store)| *store).collect();
        let [(store_block, store_at, width, _)] = stores.as_slice() else {
            continue;
        };
        let (store_block, store_at, width) = (*store_block, *store_at, *width);
        if !matches!(width, 4 | 8)
            || !private_slot(*offset, width, spill_range(ir))
            || passed.contains(offset)
            || uses.iter().any(|(.., used, _)| *used != width)
            || overlapping.iter().any(|(other, other_width)| {
                other != offset
                    && *other < offset + i64::from(width)
                    && *offset < other + i64::from(*other_width)
            })
        {
            continue;
        }
        let Stmt::Store {
            value:
                Expr::Reg {
                    index: variable,
                    width: 64,
                },
            ..
        } = &ir.blocks[store_block].stmts[store_at]
        else {
            continue;
        };
        let variable = *variable;
        // The variable holds one value from its definition on: given earlier
        // in the store's block, or in a block that runs once and comes
        // before it on every path.
        let defined_before = match definitions.of(variable) {
            [(block, at)] if *block == store_block => *at < store_at,
            [(block, _)] => !cyclic.contains(block) && dominates(*block, store_block),
            _ => false,
        };
        let read_after = uses
            .iter()
            .filter(|(.., store)| !*store)
            .all(|(block, at, ..)| {
                if *block == store_block {
                    *at > store_at
                } else {
                    dominates(store_block, *block)
                }
            });
        // A call between the store and a read runs after the store: one the
        // store does not come before on every path would leave a read the
        // store does not come before either.
        let overwritten = calls.iter().any(|(block, at, reach, frame)| {
            let start = offset - frame;
            let kept = match reach {
                Some(CallReach::Entry) => *offset >= 0,
                Some(reach) => reach.keeps(start, start + i64::from(width)) == Some(true),
                None => false,
            };
            !kept
                && if *block == store_block {
                    *at > store_at
                } else {
                    dominates(store_block, *block)
                }
        });
        if variable < vlk_ir::ir::VARIABLE_BASE || !defined_before || !read_after || overwritten {
            continue;
        }
        forwarded.push((*offset, width, variable));
        dropped.push((store_block, store_at));
    }
    if forwarded.is_empty() {
        return;
    }
    fn replace(expr: &mut Expr, sp: u16, frame: i64, forwarded: &[(i64, u8, u16)]) {
        if let Expr::Load {
            addr,
            width,
            signed,
        } = expr
        {
            let (base, offset) = split_offset(addr);
            if matches!(base, Expr::Reg { index, .. } if *index == sp)
                && let Some((_, _, variable)) = forwarded.iter().find(|(slot, slot_width, _)| {
                    *slot == frame.wrapping_add(offset) && slot_width == width
                })
            {
                *expr = match (*width, *signed) {
                    (8, _) => Expr::reg(*variable, 64),
                    (_, false) => Expr::reg(*variable, 32),
                    (width, true) => Expr::SignExtend {
                        value: Box::new(Expr::reg(*variable, 32)),
                        width,
                    },
                };
                return;
            }
        }
        for child in vlk_ir::ir::visit::children_mut(expr) {
            replace(child, sp, frame, forwarded);
        }
    }
    for (block, stmts) in ir.blocks.iter_mut().enumerate() {
        let mut position = 0;
        stmts.stmts.retain(|_| {
            position += 1;
            !dropped.contains(&(block, position - 1))
        });
        let Some(mut frame) = frames[block] else {
            continue;
        };
        for stmt in &mut stmts.stmts {
            for operand in stmt.operands_mut() {
                replace(operand, sp, frame, &forwarded);
            }
            if let Stmt::Assign { dest, value, .. } = stmt
                && dest.index == sp
            {
                frame = frame.wrapping_add(stack_pointer_delta(value, sp).unwrap_or(0));
            }
        }
    }
}

fn stack_pointer_delta(value: &Expr, sp: u16) -> Option<i64> {
    let Expr::Bin { op, lhs, rhs } = value else {
        return None;
    };
    if !matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == sp) {
        return None;
    }
    match (op, rhs.as_ref()) {
        (vlk_ir::ir::BinOp::Add, Expr::Const(delta)) => Some(*delta as i64),
        (vlk_ir::ir::BinOp::Sub, Expr::Const(delta)) => Some((*delta as i64).wrapping_neg()),
        _ => None,
    }
}

fn collect_loads<'e>(expr: &'e Expr, out: &mut Vec<(&'e Expr, u8)>) {
    if let Expr::Load { addr, width, .. } = expr {
        out.push((addr, *width));
    }
    for child in vlk_ir::ir::visit::children(expr) {
        collect_loads(child, out);
    }
}

#[cfg(test)]
mod tests;
