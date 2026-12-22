//! Checks without the solver a rewrite that only removes stores and whole-register
//! assignments: no path reads what was removed before writing it again or returning.
//! A store other than to the function's own frame is written over in its block.

use std::collections::BTreeSet;

use vlk_ir::ir::memory::{
    FrameAddresses, FrameBases, frame_loads, frame_offset, split_offset, statement_frame_bases,
};
use vlk_ir::ir::{Block, Expr, Stmt};

use super::Application;

/// What [`dead`] takes on trust of a frame whose addresses escape.
pub(super) const UNADDRESSABLE_SAVES: &str = "callee-save slots are not addressable: no address the function computes from its frame or hands out reaches them";

/// What [`unspecified`] takes on trust of the registers' entry values.
pub(super) const MEANINGLESS_SCRATCH: &str =
    "a scratch register that carries no argument has no meaningful value on entry";

/// The frame bases before each statement, and the frame bytes each statement loads
/// through them.
struct Frame {
    sp: u16,
    bases: Vec<Vec<FrameBases>>,
    loads: Vec<Vec<Vec<(i64, u8)>>>,
    /// Whether other addresses may reach the frame too.
    escaped: bool,
}

impl Frame {
    fn of(
        blocks: &[Block],
        sp: u16,
        entries: Option<&[FrameAddresses]>,
        landing_pads: &[(u64, Vec<(u64, u64)>)],
    ) -> Option<Self> {
        // The frame addresses are followed from the entries into the landing pads only
        // where no address but the bases' reaches the frame.
        let (bases, escaped) = match statement_frame_bases(blocks, sp, landing_pads) {
            Some(bases) => (bases, false),
            None if landing_pads.is_empty() => (escaped_bases(blocks, sp, entries?)?, true),
            None => return None,
        };
        let loads = blocks
            .iter()
            .zip(&bases)
            .map(|(block, bases)| {
                block
                    .stmts
                    .iter()
                    .zip(bases)
                    .map(|(stmt, bases)| {
                        let mut loads = Vec::new();
                        for operand in stmt.operands() {
                            frame_loads(operand, bases, &mut loads);
                        }
                        loads
                    })
                    .collect()
            })
            .collect();
        Some(Self {
            sp,
            bases,
            loads,
            escaped,
        })
    }

    /// The distance from the stack pointer on entry of the byte an address
    /// names at a statement, when the address is in the frame.
    fn slot(&self, addr: &Expr, at: (usize, usize)) -> Option<i64> {
        frame_offset(addr, &self.bases[at.0][at.1])
    }
}

/// The frame bases before each statement where [`FrameAddresses`] follows a 64-bit
/// frame from `entries`.
fn escaped_bases(
    blocks: &[Block],
    sp: u16,
    entries: &[FrameAddresses],
) -> Option<Vec<Vec<FrameBases>>> {
    blocks
        .iter()
        .zip(entries)
        .map(|(block, entry)| {
            if entry.narrow {
                return None;
            }
            let mut state = entry.clone();
            block
                .stmts
                .iter()
                .map(|stmt| {
                    let before = state.bases.clone();
                    state.step(stmt, sp)?;
                    Some(before)
                })
                .collect()
        })
        .collect()
}

/// Whether the store at `at` fills a callee-save slot: it stores a register the caller
/// keeps, with the value it entered with as no path from the entry to the store writes
/// it, to a slot the function reloads that register from.
fn saves(application: &Application, frame: &Frame, at: (usize, usize), sp: u16) -> bool {
    let blocks = &application.before;
    let Stmt::Store {
        addr,
        value: Expr::Reg { index, .. },
        width,
        ..
    } = &blocks[at.0].stmts[at.1]
    else {
        return false;
    };
    let register = *index;
    if register == sp
        || (application.convention.clobbered().contains(&register)
            && link_register(application.convention) != Some(register))
    {
        return false;
    }
    let slot = frame.slot(addr, at);
    let reloaded = blocks.iter().enumerate().any(|(block, contents)| {
        contents.stmts.iter().enumerate().any(|(number, stmt)| {
            matches!(stmt, Stmt::Assign {
                dest,
                value: Expr::Load { addr, width: read, .. },
                ..
            } if dest.index == register
                && read == width
                && slot.is_some()
                && frame.slot(addr, (block, number)) == slot)
        })
    });
    if !reloaded {
        return false;
    }
    let writes = |stmt: &Stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register);
    if blocks[at.0].stmts[..at.1].iter().any(writes) {
        return false;
    }
    let successors = vlk_ir::ir::cfg::block_successors(blocks);
    let predecessors = vlk_ir::ir::cfg::predecessors(&successors);
    let mut before = vec![false; blocks.len()];
    let mut pending = predecessors[at.0].clone();
    while let Some(block) = pending.pop() {
        if !std::mem::replace(&mut before[block], true) {
            pending.extend(&predecessors[block]);
        }
    }
    !before
        .iter()
        .zip(blocks)
        .any(|(&before, block)| before && block.stmts.iter().any(writes))
}

/// Whether the store at `at` keeps nothing: it is to the frame, and stores the value a
/// register enters with that the convention gives no meaning, as a scratch register
/// that takes no argument, and that nothing else reads. The original then runs as the
/// rewrite does from the entry state in which the register enters with the bytes the
/// store overwrites.
fn unspecified(
    application: &Application,
    index: &rustc_hash::FxHashMap<u64, usize>,
    absent: &BTreeSet<(usize, usize)>,
    at: (usize, usize),
    sp: u16,
) -> bool {
    let blocks = &application.before;
    let Stmt::Store {
        addr,
        value: Expr::Reg {
            index: register,
            width: 64,
        },
        width: 8,
        ..
    } = &blocks[at.0].stmts[at.1]
    else {
        return false;
    };
    let convention = application.convention;
    let entered = at.0 == 0
        && vlk_ir::ir::cfg::predecessors(&vlk_ir::ir::cfg::block_successors(blocks))[0].is_empty()
        && !blocks[0].stmts[..at.1].iter().any(|stmt| {
            vlk_ir::ir::visit::statement_writes_register(stmt, *register)
                || vlk_ir::ir::visit::statement_reads(stmt).contains(register)
        });
    entered
        && *register != sp
        && convention.clobbered().contains(register)
        && !convention.arguments().contains(register)
        && link_register(convention) != Some(*register)
        && matches!(vlk_ir::ir::memory::split_offset(addr).0, Expr::Reg { index, .. } if *index == sp)
        && unread(application, index, absent, at, *register).is_ok()
}

/// Whether [`check`] takes [`MEANINGLESS_SCRATCH`] on trust: it removes a store that
/// [`unspecified`] finds keeps nothing.
pub(super) fn assumes_meaningless_scratch(application: &Application) -> bool {
    let Some(removed) = removed(&application.before, &application.after) else {
        return false;
    };
    let index = vlk_ir::ir::cfg::index(&application.before);
    let absent: BTreeSet<(usize, usize)> = removed.iter().copied().collect();
    removed.iter().any(|&at| {
        unspecified(
            application,
            &index,
            &absent,
            at,
            application.stack_entries.0,
        )
    })
}

/// Whether [`check`] takes [`UNADDRESSABLE_SAVES`] on trust: it removes stores from a
/// frame whose addresses escape.
pub(super) fn assumes_unaddressable_saves(application: &Application) -> bool {
    let sp = application.stack_entries.0;
    removed_for_good(application).is_some_and(|removed| {
        removed.iter().any(|(block, position)| {
            matches!(
                application.before[*block].stmts[*position],
                Stmt::Store { .. }
            )
        })
    }) && statement_frame_bases(&application.before, sp, &application.landing_pads).is_none()
        && application.frame_addresses[0].is_some()
}

/// An assignment of any width leaves the register holding nothing but what it wrote.
fn reload(stmt: &Stmt, sp: u16) -> Option<u16> {
    match stmt {
        Stmt::Assign { dest, .. } if dest.index != sp => Some(dest.index),
        _ => None,
    }
}

/// `None` when the rewritten blocks differ from the original in any other way, or in
/// nothing.
fn removed(before: &[Block], after: &[Block]) -> Option<Vec<(usize, usize)>> {
    if before.len() != after.len() {
        return None;
    }
    let mut removed = Vec::new();
    for (index, (old, new)) in before.iter().zip(after).enumerate() {
        if old.start != new.start {
            return None;
        }
        let mut kept = new.stmts.iter().peekable();
        for (position, stmt) in old.stmts.iter().enumerate() {
            if kept.peek() == Some(&stmt) {
                kept.next();
            } else if matches!(stmt, Stmt::Store { .. } | Stmt::Assign { .. }) {
                removed.push((index, position));
            } else {
                return None;
            }
        }
        if kept.next().is_some() {
            return None;
        }
    }
    (!removed.is_empty()).then_some(removed)
}

/// Whether the rest of its block writes over the store at `at`, wherever it is to, before
/// anything may read it: at addresses a constant from its own, with only loads between that
/// are at such addresses too and of other bytes.
fn overwritten(
    application: &Application,
    absent: &BTreeSet<(usize, usize)>,
    at: (usize, usize),
) -> bool {
    let stmts = &application.before[at.0].stmts;
    let Stmt::Store { addr, width, .. } = &stmts[at.1] else {
        return false;
    };
    let (base, start) = split_offset(addr);
    let mut registers = BTreeSet::new();
    crate::smt::validate::registers_read(base, &mut registers);
    if reads_memory(base) {
        return false;
    }
    let addresses = vlk_ir::ir::semantics::mask(application.pointer_bits());
    // The bytes of an access that are the store's, if it is a constant from the store.
    let shared = |addr: &Expr, bytes: u8| -> Option<Vec<usize>> {
        let (other, offset) = split_offset(addr);
        (other == base).then(|| {
            (0..u64::from(bytes))
                .map(|byte| (offset.wrapping_sub(start) as u64).wrapping_add(byte) & addresses)
                .filter(|&past| past < u64::from(*width))
                .map(|past| past as usize)
                .collect()
        })
    };
    fn avoids(expr: &Expr, shared: &dyn Fn(&Expr, u8) -> Option<Vec<usize>>) -> bool {
        let clear = match expr {
            Expr::Load { addr, width, .. } => {
                shared(addr, *width).is_some_and(|bytes| bytes.is_empty())
            }
            _ => true,
        };
        clear
            && vlk_ir::ir::visit::children(expr)
                .into_iter()
                .all(|child| avoids(child, shared))
    }
    let mut left = vec![true; usize::from(*width)];
    for (number, stmt) in stmts.iter().enumerate().skip(at.1 + 1) {
        let kept = !absent.contains(&(at.0, number));
        if kept
            && !stmt
                .operands()
                .into_iter()
                .all(|operand| avoids(operand, &shared))
        {
            return false;
        }
        match stmt {
            Stmt::Store { addr, width, .. } if kept => {
                for byte in shared(addr, *width).unwrap_or_default() {
                    left[byte] = false;
                }
                if !left.contains(&true) {
                    return true;
                }
            }
            Stmt::Store { .. } => {}
            Stmt::Assign { dest, .. } if !registers.contains(&dest.index) => {}
            _ => return false,
        }
    }
    false
}

fn reads_memory(expr: &Expr) -> bool {
    matches!(expr, Expr::Load { .. })
        || vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(reads_memory)
}

/// The statements removed but for the stores [`overwritten`].
fn removed_for_good(application: &Application) -> Option<Vec<(usize, usize)>> {
    let mut removed = removed(&application.before, &application.after)?;
    let absent = removed.iter().copied().collect();
    removed.retain(|&at| !overwritten(application, &absent, at));
    Some(removed)
}

fn overlap(start: i64, width: u8, other: i64, other_width: u8) -> bool {
    start < other + i64::from(other_width) && other < start + i64::from(width)
}

/// The register a function of the convention returns through, where
/// that is a register.
fn link_register(convention: vlk_types::types::Convention) -> Option<u16> {
    use vlk_types::types::Convention;
    match convention {
        Convention::Aapcs32 => Some(14),
        Convention::Aapcs64 | Convention::GoArm64 | Convention::GoAbi0Arm64 => {
            Some(vlk_arch::arch::aarch64::LR)
        }
        Convention::Lp64 | Convention::Ilp32 => Some(vlk_arch::arch::riscv64::RA),
        Convention::O32 | Convention::N64 => Some(vlk_arch::arch::mips32::RA),
        Convention::PowerPc | Convention::Elfv2 => Some(vlk_arch::arch::powerpc::LR),
        _ => None,
    }
}

/// `None` when the application does not only remove stores and assignments, or removes
/// assignments alone.
pub(super) fn check(application: &Application) -> Option<Result<(), &'static str>> {
    let sp = application.stack_entries.0;
    let removed = removed(&application.before, &application.after)?;
    // Removed assignments alone are for the solver: an assignment is not
    // something the two functions are compared at.
    if !removed.iter().any(|(block, position)| {
        matches!(
            application.before[*block].stmts[*position],
            Stmt::Store { .. }
        )
    }) {
        return None;
    }
    Some(dead(application, sp, &removed))
}

/// The places to go on from after the statement at `number` of block
/// `current`: the blocks it may branch to, and whether the block ends
/// with it. An error for a statement the walk does not follow.
fn follow(
    application: &Application,
    (block, stmt): (usize, &Stmt),
    index: &rustc_hash::FxHashMap<u64, usize>,
    pending: &mut Vec<(usize, usize)>,
) -> Result<bool, &'static str> {
    let out = "a removed statement is followed out of the blocks";
    // A call may unwind into a landing pad, which reads what the frame and the
    // registers the unwinding keeps hold there.
    if let Stmt::Call { kind, at, .. } = stmt
        && *kind != vlk_types::types::CallKind::Tail
    {
        for (pad, sites) in &application.landing_pads {
            if vlk_ir::ir::cfg::unwinds_into(&application.before, block, *at, sites) {
                let Some(pad) = index.get(pad) else {
                    return Err(
                        "a removed statement is followed into a landing pad out of the blocks",
                    );
                };
                pending.push((*pad, 0));
            }
        }
    }
    match stmt {
        Stmt::Ret { .. } | Stmt::Trap { .. } | Stmt::ExceptionReturn { .. } => Ok(true),
        Stmt::Br { target, .. } => {
            let Some(next) = target.and_then(|target| index.get(&target)) else {
                return Err(out);
            };
            pending.push((*next, 0));
            Ok(true)
        }
        Stmt::Brif { target, .. } => {
            let Some(next) = index.get(target) else {
                return Err(out);
            };
            pending.push((*next, 0));
            Ok(false)
        }
        Stmt::Switch { cases, default, .. } => {
            for target in cases.iter().map(|(_, target)| target).chain(default) {
                let Some(next) = index.get(target) else {
                    return Err(out);
                };
                pending.push((*next, 0));
            }
            Ok(true)
        }
        Stmt::BrifFlags { .. }
        | Stmt::BrIndirect { .. }
        | Stmt::Machine { .. }
        | Stmt::Unsupported { .. } => {
            Err("a removed statement is followed by one that may read anything")
        }
        Stmt::Assign { .. } | Stmt::Store { .. } | Stmt::Call { .. } => Ok(false),
    }
}

fn dead(
    application: &Application,
    sp: u16,
    removed: &[(usize, usize)],
) -> Result<(), &'static str> {
    let blocks = &application.before;
    let index = vlk_ir::ir::cfg::index(blocks);
    let absent: BTreeSet<(usize, usize)> = removed.iter().copied().collect();
    let removed: Vec<(usize, usize)> = removed
        .iter()
        .copied()
        .filter(|&at| !overwritten(application, &absent, at))
        .collect();
    if removed.is_empty() {
        return Ok(());
    }
    let unspecified: BTreeSet<(usize, usize)> = removed
        .iter()
        .copied()
        .filter(|&at| unspecified(application, &index, &absent, at, sp))
        .collect();
    // Where the frame bases are followed, no address but theirs reaches the frame.
    // Where other addresses do, none reaches a callee-save slot, so only the saves
    // may be removed.
    let unfollowed = "a store was removed from a frame whose addresses are not followed";
    let Some(frame) = Frame::of(
        blocks,
        sp,
        application.frame_addresses[0].as_deref(),
        &application.landing_pads,
    ) else {
        return if unspecified.len() == removed.len() {
            Ok(())
        } else {
            Err(unfollowed)
        };
    };
    if frame.escaped
        && removed.iter().any(|&(block, position)| {
            !unspecified.contains(&(block, position))
                && match &blocks[block].stmts[position] {
                    Stmt::Store { .. } => !saves(application, &frame, (block, position), sp),
                    stmt => reload(stmt, sp).is_none(),
                }
        })
    {
        return Err(unfollowed);
    }
    let moves = |stmt: &Stmt| matches!(stmt, Stmt::Assign { dest, .. } if dest.index == sp);
    if removed
        .iter()
        .any(|(block, position)| moves(&blocks[*block].stmts[*position]))
        && let Err(reason) = unframed(blocks, &frame, &absent)
    {
        return Err(reason);
    }
    for (block, position) in removed {
        // The stack pointer's moves were dealt with together.
        if moves(&blocks[block].stmts[position]) || unspecified.contains(&(block, position)) {
            continue;
        }
        if let Some(register) = reload(&blocks[block].stmts[position], sp) {
            // Only a register the convention keeps for the caller, or the link register,
            // may leave changed without the comparison showing it.
            if application.convention.clobbered().contains(&register)
                && link_register(application.convention) != Some(register)
            {
                return Err("a reload was removed of a register the caller does not keep");
            }
            if let Err(reason) = unread(application, &index, &absent, (block, position), register) {
                return Err(reason);
            }
            continue;
        }
        let Stmt::Store { addr, width, .. } = &blocks[block].stmts[position] else {
            unreachable!("a removed statement is a store or an assignment")
        };
        let Some(start) = frame.slot(addr, (block, position)) else {
            return Err("a store was removed that is not to the frame");
        };
        // Bytes at or past where the stack pointer was on entry are the
        // caller's, which a pointer the function was given may reach, but those the
        // convention gives the function.
        if start + i64::from(*width) > 0 && !super::slots::within(application.spills, start, *width)
        {
            return Err("a removed store is to the caller's frame");
        }
        let mut pending = vec![(block, position + 1)];
        let mut entered = vec![false; blocks.len()];
        while let Some((current, from)) = pending.pop() {
            // A block entered again from its start was followed already.
            if from == 0 && std::mem::replace(&mut entered[current], true) {
                continue;
            }
            let mut ended = false;
            for (number, stmt) in blocks[current].stmts.iter().enumerate().skip(from) {
                if absent.contains(&(current, number)) {
                    continue;
                }
                if frame.loads[current][number]
                    .iter()
                    .any(|(read, read_width)| overlap(start, *width, *read, *read_width))
                {
                    return Err("a removed store is read");
                }
                match stmt {
                    Stmt::Store {
                        addr,
                        width: written,
                        ..
                    } => {
                        if let Some(other) = frame.slot(addr, (current, number))
                            && other <= start
                            && start + i64::from(*width) <= other + i64::from(*written)
                        {
                            ended = true;
                        }
                    }
                    // A callee reads what its arguments name; one whose
                    // arguments are not known may read anything passed on
                    // the stack.
                    Stmt::Call { args: None, .. } => {
                        return Err("a removed store is followed by a call of unknown arguments");
                    }
                    other => match follow(application, (current, other), &index, &mut pending) {
                        Ok(over) => ended = over,
                        Err(reason) => return Err(reason),
                    },
                }
                if ended {
                    break;
                }
            }
            if !ended {
                if current + 1 >= blocks.len() {
                    return Err("a removed store is followed off the end of the blocks");
                }
                pending.push((current + 1, 0));
            }
        }
    }
    Ok(())
}

/// Checks that no path from after `from` reads `register` before it is
/// written again or the function returns, the statements in `absent`
/// left out.
fn unread(
    application: &Application,
    index: &rustc_hash::FxHashMap<u64, usize>,
    absent: &BTreeSet<(usize, usize)>,
    from: (usize, usize),
    register: u16,
) -> Result<(), &'static str> {
    let blocks = &application.before;
    let mut pending = vec![(from.0, from.1 + 1)];
    let mut entered = vec![false; blocks.len()];
    while let Some((current, from)) = pending.pop() {
        if from == 0 && std::mem::replace(&mut entered[current], true) {
            continue;
        }
        let mut ended = false;
        for (number, stmt) in blocks[current].stmts.iter().enumerate().skip(from) {
            if absent.contains(&(current, number)) {
                continue;
            }
            if vlk_ir::ir::visit::statement_reads(stmt).contains(&register) {
                return Err("a register whose reload was removed is read");
            }
            ended = match stmt {
                Stmt::Assign { dest, .. } if dest.index == register => true,
                other => match follow(application, (current, other), index, &mut pending) {
                    Ok(over) => over,
                    Err(reason) => return Err(reason),
                },
            };
            if ended {
                break;
            }
        }
        if !ended {
            if current + 1 >= blocks.len() {
                return Err("a removed reload is followed off the end of the blocks");
            }
            pending.push((current + 1, 0));
        }
    }
    Ok(())
}

/// Every move of the stack pointer is gone, the moves balance at each return, and
/// nothing kept uses the stack pointer or the frame.
fn unframed(
    blocks: &[Block],
    frame: &Frame,
    absent: &BTreeSet<(usize, usize)>,
) -> Result<(), &'static str> {
    for (block, contents) in blocks.iter().enumerate() {
        for (number, stmt) in contents.stmts.iter().enumerate() {
            let at = (block, number);
            if matches!(stmt, Stmt::Ret { .. })
                && frame.bases[block][number].get(&frame.sp) != Some(&0)
            {
                return Err("the stack pointer's moves were removed and do not cancel");
            }
            if absent.contains(&at) {
                continue;
            }
            let (written, read) = vlk_ir::ir::visit::statement_registers(stmt);
            let uses = written.contains(&frame.sp)
                || read.contains(&frame.sp)
                || !frame.loads[block][number].is_empty()
                || matches!(stmt, Stmt::Store { addr, .. } if frame.slot(addr, at).is_some());
            if uses {
                return Err(
                    "the stack pointer's moves were removed from a function that uses its frame",
                );
            }
            // A callee whose arguments are not known may take some from
            // the stack, which it finds from the stack pointer.
            if matches!(stmt, Stmt::Call { args: None, .. }) {
                return Err(
                    "the stack pointer's moves were removed before a call of unknown arguments",
                );
            }
        }
    }
    Ok(())
}
