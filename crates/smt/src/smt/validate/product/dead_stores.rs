//! Checks without the solver a rewrite that only removes stores and whole-register
//! assignments: no path reads what was removed before writing it again or returning.
//! A store other than to the function's own frame is written over in its block.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use vlk_ir::ir::memory::{
    FrameAddresses, FrameBases, NARROW_FRAME, split_offset, statement_frame_bases,
    unwound_frame_addresses,
};
use vlk_ir::ir::{BinOp, Block, Expr, Stmt};

use super::Application;

/// What [`dead`] takes on trust of a frame whose addresses escape.
pub(super) const UNADDRESSABLE_SAVES: &str = "callee-save slots are not addressable: no address the function computes from its frame or hands out reaches them";

/// What [`unpassed`] takes on trust of calls whose arguments are not known.
pub(super) const UNPASSED_SAVES: &str =
    "a callee of unknown arguments takes no saved register as a stack argument";
pub(super) const UNPASSED_GO_FRAME_POINTER: &str =
    "a callee of unknown arguments takes no saved Go frame pointer as a stack argument";
pub(super) const UNPASSED_RETURN_ADDRESS: &str =
    "a callee of unknown arguments takes no saved return address as a stack argument";

const PASSED: &str = "a removed store is followed by a call of unknown arguments";

/// What [`unspecified`] takes on trust of the registers' entry values.
pub(super) const MEANINGLESS_SCRATCH: &str =
    "a scratch register that carries no argument has no meaningful value on entry";

/// The frame bases before each statement, and the frame bytes each statement loads
/// through them.
struct Frame {
    sp: u16,
    states: Vec<Vec<FrameAddresses>>,
    loads: Vec<Vec<Vec<(i64, u8)>>>,
    /// Whether other addresses may reach the frame too.
    escaped: bool,
}

impl Frame {
    /// The frame of the original, or of the rewritten side for 1.
    fn of(application: &Application, side: usize) -> Option<Self> {
        let sp = application.stack_entries.0;
        let blocks = [&application.before, &application.after][side];
        let landing_pads = &application.landing_pads;
        let (states, escaped) = match statement_frame_bases(blocks, sp, landing_pads) {
            Some(bases) => (kept_states(bases), false),
            None if landing_pads.is_empty() => {
                let entries = application.frame_addresses[side].as_deref()?;
                (escaped_states(blocks, sp, entries)?, true)
            }
            None => {
                let narrow = application.narrow_stack.is_some();
                let entries = unwound_frame_addresses(blocks, sp, narrow, landing_pads)?;
                (escaped_states(blocks, sp, &entries)?, true)
            }
        };
        let loads = blocks
            .iter()
            .zip(&states)
            .map(|(block, states)| {
                block
                    .stmts
                    .iter()
                    .zip(states)
                    .map(|(stmt, state)| {
                        let mut loads = Vec::new();
                        for operand in stmt.operands() {
                            loads_of(operand, state, &mut loads);
                        }
                        loads
                    })
                    .collect()
            })
            .collect();
        Some(Self {
            sp,
            states,
            loads,
            escaped,
        })
    }

    /// The distance from the stack pointer on entry of the byte an address
    /// names at a statement, when the address is in the frame.
    fn slot(&self, addr: &Expr, at: (usize, usize)) -> Option<i64> {
        slot(addr, &self.states[at.0][at.1])
    }
}

/// How far past the stack pointer on entry an address points that is in the frame: 32-bit
/// addresses that far apart by a turn of the address space are one.
fn slot(addr: &Expr, state: &FrameAddresses) -> Option<i64> {
    let offset = state.offset(addr)?;
    Some(if state.narrow {
        i64::from(offset as i32)
    } else {
        offset
    })
}

fn loads_of(expr: &Expr, state: &FrameAddresses, loads: &mut Vec<(i64, u8)>) {
    if let Expr::Load { addr, width, .. } = expr
        && let Some(offset) = slot(addr, state)
    {
        loads.push((offset, *width));
    }
    for child in vlk_ir::ir::visit::children(expr) {
        loads_of(child, state, loads);
    }
}

fn kept_states(bases: Vec<Vec<Arc<FrameBases>>>) -> Vec<Vec<FrameAddresses>> {
    let state = |bases| FrameAddresses {
        bases: Arc::unwrap_or_clone(bases),
        others: BTreeSet::new(),
        escaped: false,
        narrow: false,
    };
    bases
        .into_iter()
        .map(|block| block.into_iter().map(state).collect())
        .collect()
}

/// What is held of the frame before each statement where [`FrameAddresses`] follows it
/// from `entries`.
fn escaped_states(
    blocks: &[Block],
    sp: u16,
    entries: &[FrameAddresses],
) -> Option<Vec<Vec<FrameAddresses>>> {
    // Past this distance an address read at 32 bits is not followed.
    let followed = |state: &FrameAddresses| {
        !state.narrow
            || state
                .bases
                .values()
                .all(|offset| offset.unsigned_abs() < NARROW_FRAME.unsigned_abs())
    };
    blocks
        .iter()
        .zip(entries)
        .map(|(block, entry)| {
            let mut state = entry.clone();
            block
                .stmts
                .iter()
                .map(|stmt| {
                    let before = state.clone();
                    state.step(stmt, sp)?;
                    followed(&before).then_some(before)
                })
                .collect()
        })
        .collect()
}

/// The register a statement loads whole from memory, the address and the width, whether or
/// not the bits past those loaded are masked.
fn restored(stmt: &Stmt) -> Option<(u16, &Expr, u8)> {
    let Stmt::Assign { dest, value, .. } = stmt else {
        return None;
    };
    let load = match value {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if matches!((lhs.as_ref(), rhs.as_ref()), (Expr::Load { width, .. }, Expr::Const(kept))
            if !kept & vlk_ir::ir::semantics::mask(8 * u32::from(*width)) == 0) =>
        {
            lhs
        }
        other => other,
    };
    match load {
        Expr::Load { addr, width, .. } => Some((dest.index, addr, *width)),
        _ => None,
    }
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
            restored(stmt).is_some_and(|(restored, addr, read)| {
                restored == register
                    && read == *width
                    && slot.is_some()
                    && frame.slot(addr, (block, number)) == slot
            })
        })
    });
    if !reloaded {
        return false;
    }
    let writes = |stmt: &Stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register);
    if blocks[at.0].stmts[..at.1].iter().any(writes) {
        return false;
    }
    let unwound = vlk_ir::ir::cfg::Cfg::new(blocks, &application.landing_pads).successors;
    let mut successors = vlk_ir::ir::cfg::block_successors(blocks);
    for (normal, all) in successors.iter_mut().zip(unwound) {
        normal.extend(all);
    }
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

/// The blocks of the original without what [`check`] may show removed that the rewritten
/// side has no store for, where the rewrite does more than remove statements: callee saves
/// with their reloads, and stores to the frame that their block writes over or, where no
/// address of the frame escapes, any. None where [`super::slots::separated`] tells the two
/// frames apart, which needs no such step.
#[must_use]
pub fn thinned(application: &Application) -> Option<Vec<Block>> {
    let sp = application.stack_entries.0;
    let blocks = &application.before;
    if stores_stay(blocks, &application.after) || removed(blocks, &application.after).is_some() {
        return None;
    }
    let original = Frame::of(application, 0)?;
    let rewritten = Frame::of(application, 1)?;
    let stored = |frame: &Frame, at, stmt: &Stmt| match stmt {
        Stmt::Store {
            addr,
            value: Expr::Reg { index, .. },
            width,
            ..
        } => Some((*index, frame.slot(addr, at)?, *width)),
        _ => None,
    };
    let kept: BTreeSet<(u16, i64, u8)> = statements(&application.after)
        .filter_map(|(at, stmt)| stored(&rewritten, at, stmt))
        .collect();
    let gone: BTreeSet<(u16, i64, u8)> = statements(blocks)
        .filter_map(|(at, stmt)| {
            let slot = stored(&original, at, stmt)?;
            (!kept.contains(&slot) && saves(application, &original, at, sp)).then_some(slot)
        })
        .collect();
    let mut absent = BTreeSet::new();
    let places = |frame: &Frame, blocks: &[Block]| {
        let mut places: BTreeMap<(u64, i64, u8), Vec<(usize, usize)>> = BTreeMap::new();
        for (at, stmt) in statements(blocks) {
            if let Stmt::Store { addr, width, .. } = stmt
                && let Some(slot) = frame.slot(addr, at)
            {
                let place = (blocks[at.0].start, slot, *width);
                places.entry(place).or_default().push(at);
            }
        }
        places
    };
    let left = places(&rewritten, &application.after);
    for (place, stores) in places(&original, blocks) {
        let mut surplus = stores
            .len()
            .saturating_sub(left.get(&place).map_or(0, Vec::len));
        for overwriting in [true, false] {
            if !overwriting && original.escaped {
                break;
            }
            for &at in &stores {
                if surplus > 0
                    && !absent.contains(&at)
                    && (!overwriting || overwritten(application, &absent, at))
                {
                    absent.insert(at);
                    surplus -= 1;
                }
            }
        }
    }
    if gone.is_empty() && absent.is_empty()
        || !original.escaped && super::slots::separated(application).is_some()
    {
        return None;
    }
    let mut thinned = blocks.clone();
    for (block, contents) in thinned.iter_mut().enumerate() {
        let mut number = 0;
        contents.stmts.retain(|stmt| {
            let at = (block, number);
            number += 1;
            let slot = match restored(stmt) {
                Some((register, addr, width)) => {
                    original.slot(addr, at).map(|slot| (register, slot, width))
                }
                None => stored(&original, at, stmt),
            };
            !absent.contains(&at) && !slot.is_some_and(|slot| gone.contains(&slot))
        });
    }
    Some(thinned)
}

fn statements(blocks: &[Block]) -> impl Iterator<Item = ((usize, usize), &Stmt)> {
    blocks.iter().enumerate().flat_map(|(block, contents)| {
        let stmts = contents.stmts.iter().enumerate();
        stmts.map(move |(number, stmt)| ((block, number), stmt))
    })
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
    removed_for_good(application).is_some_and(|removed| {
        removed.iter().any(|(block, position)| {
            matches!(
                application.before[*block].stmts[*position],
                Stmt::Store { .. }
            )
        })
    }) && Frame::of(application, 0).is_some_and(|frame| frame.escaped)
}

/// What [`check`] takes on trust of the saves it removes that a call of unknown arguments
/// finds in their slots.
pub(super) fn assumed_unpassed(application: &Application) -> BTreeSet<&'static str> {
    walked(application).and_then(Result::ok).unwrap_or_default()
}

/// The register Go keeps its frame pointer in.
fn go_frame_pointer(convention: vlk_types::types::Convention) -> Option<u16> {
    use vlk_types::types::Convention;
    match convention {
        Convention::GoAmd64 | Convention::GoAbi0 => Some(5),
        Convention::GoArm64 | Convention::GoAbi0Arm64 => Some(29),
        _ => None,
    }
}

/// The registers the convention keeps that Swift passes its context, error and self in.
fn context_registers(convention: vlk_types::types::Convention) -> &'static [u16] {
    use vlk_types::types::Convention;
    match convention {
        Convention::SysV | Convention::Win64 => &[12, 13, 14],
        Convention::Aapcs64 => &[20, 21, 22],
        Convention::Aapcs32 => &[8, 10],
        _ => &[],
    }
}

/// What is assumed for the store at `at` to fill a callee-save slot with a value no call may
/// mean to pass, or none where it may: the caller's own in a register the convention keeps
/// and that carries no argument into the function. Nothing else is stored in the slot, and the register is reloaded from it
/// before each return, or tail call, that a path after the store writes it on the way to.
fn unpassed(
    application: &Application,
    frame: &Frame,
    index: &rustc_hash::FxHashMap<u64, usize>,
    at: (usize, usize),
) -> Option<&'static str> {
    use vlk_types::types::Convention;
    let (blocks, convention, sp) = (&application.before, application.convention, frame.sp);
    let Stmt::Store {
        addr,
        value: Expr::Reg {
            index: register, ..
        },
        width,
        ..
    } = &blocks[at.0].stmts[at.1]
    else {
        return None;
    };
    let (register, width) = (*register, *width);
    let start = frame.slot(addr, at)?;
    let carries = matches!(
        convention,
        Convention::GoAmd64 | Convention::GoArm64 | Convention::GoAbi0 | Convention::GoAbi0Arm64
    ) || convention.clobbered().contains(&register)
        || convention.arguments().contains(&register)
        || convention.fixed().contains(&register)
        || context_registers(convention).contains(&register);
    let assumed = if link_register(convention) == Some(register) {
        UNPASSED_RETURN_ADDRESS
    } else if go_frame_pointer(convention) == Some(register) {
        UNPASSED_GO_FRAME_POINTER
    } else if carries {
        return None;
    } else {
        UNPASSED_SAVES
    };
    if !saves(application, frame, at, sp) {
        return None;
    }
    let disturbed = statements(blocks).any(|(other, stmt)| {
        matches!(stmt, Stmt::Store { addr, value, width: written, .. }
            if frame
                .slot(addr, other)
                .is_some_and(|slot| overlap(start, width, slot, *written))
                && !(frame.slot(addr, other) == Some(start)
                    && *written == width
                    && matches!(value, Expr::Reg { index, .. } if *index == register)
                    && saves(application, frame, other, sp)))
    });
    if disturbed {
        return None;
    }
    let mut entered = BTreeSet::new();
    let mut pending = vec![((at.0, at.1 + 1), false)];
    while let Some(((block, from), mut written)) = pending.pop() {
        if from == 0 && !entered.insert((block, written)) {
            continue;
        }
        let mut ended = false;
        for (number, stmt) in blocks[block].stmts.iter().enumerate().skip(from) {
            let returns = matches!(
                stmt,
                Stmt::Ret { .. }
                    | Stmt::Call {
                        kind: vlk_types::types::CallKind::Tail,
                        ..
                    }
            );
            if returns && written {
                return None;
            }
            if vlk_ir::ir::visit::statement_writes_register(stmt, register) {
                written = !restored(stmt).is_some_and(|(_, addr, read)| {
                    read == width && frame.slot(addr, (block, number)) == Some(start)
                });
            }
            let mut next = Vec::new();
            let over = follow(application, (block, stmt), index, &mut next).ok()?;
            pending.extend(next.into_iter().map(|place| (place, written)));
            ended = over;
            if ended {
                break;
            }
        }
        if !ended {
            if block + 1 >= blocks.len() {
                return None;
            }
            pending.push(((block + 1, 0), written));
        }
    }
    Some(assumed)
}

/// What a call of unknown arguments may read of the `width` bytes at `start` of the frame,
/// going by the bytes of stack arguments known of it: nothing, or what it is passed there;
/// none where nothing is known.
fn passed(frame: &Frame, stmt: &Stmt, at: (usize, usize), start: i64, width: u8) -> Option<bool> {
    let Stmt::Call {
        pushed_args,
        stack_depth,
        argument_bytes,
        ..
    } = stmt
    else {
        return None;
    };
    let sp = frame.states[at.0][at.1].bases.get(&frame.sp)?;
    let bottom = sp.checked_sub_unsigned(*stack_depth)?;
    let reaches = |bytes: u64| {
        i64::try_from(bytes)
            .ok()
            .and_then(|bytes| bottom.checked_add(bytes))
            .is_none_or(|limit| start < limit && bottom < start + i64::from(width))
    };
    if *pushed_args != 0 && reaches(*pushed_args) {
        return Some(true);
    }
    // Go's callee finds its arguments past the return address, or the room for one.
    argument_bytes.map(|bytes| reaches(u64::from(bytes) + 8))
}

/// An assignment of any width leaves the register holding nothing but what it wrote.
fn reload(stmt: &Stmt, sp: u16) -> Option<u16> {
    match stmt {
        Stmt::Assign { dest, .. } if dest.index != sp => Some(dest.index),
        _ => None,
    }
}

/// Whether each block still has every store it had, as it was.
fn stores_stay(before: &[Block], after: &[Block]) -> bool {
    let stores = |block: &Block| -> Vec<Stmt> {
        let stores = block.stmts.iter();
        stores
            .filter(|stmt| matches!(stmt, Stmt::Store { .. }))
            .cloned()
            .collect()
    };
    before.len() == after.len()
        && before
            .iter()
            .zip(after)
            .all(|(old, new)| old.start == new.start && stores(old) == stores(new))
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
    walked(application).map(|walked| walked.map(|_| ()))
}

/// As [`check`], with what it assumes by [`unpassed`].
fn walked(application: &Application) -> Option<Result<BTreeSet<&'static str>, &'static str>> {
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

/// The address a machine instruction reads or writes memory at and the most bytes it
/// reaches there, or no address where it reaches no memory; none for one that is not known
/// to stay within so many bytes.
fn machine_access(stmt: &Stmt) -> Option<Option<(&Expr, u8)>> {
    use vlk_ir::ir::MachineInstruction as Machine;
    let Stmt::Machine {
        instruction,
        inputs,
        ..
    } = stmt
    else {
        return None;
    };
    match instruction {
        Machine::Atomic { width, .. }
        | Machine::ArmLoadAcquire { width }
        | Machine::ArmExclusive { width, .. } => {
            // Two values lie side by side.
            Some(Some((inputs.first()?, width.checked_mul(2)?)))
        }
        Machine::ArmCacheZero | Machine::VaStart(_) | Machine::VaArg(_) => None,
        _ => Some(None),
    }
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
        Stmt::Machine { .. } if machine_access(stmt).is_some() => Ok(false),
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
) -> Result<BTreeSet<&'static str>, &'static str> {
    let blocks = &application.before;
    let mut trusted = BTreeSet::new();
    let index = vlk_ir::ir::cfg::index(blocks);
    let absent: BTreeSet<(usize, usize)> = removed.iter().copied().collect();
    let removed: Vec<(usize, usize)> = removed
        .iter()
        .copied()
        .filter(|&at| !overwritten(application, &absent, at))
        .collect();
    if removed.is_empty() {
        return Ok(trusted);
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
    let Some(frame) = Frame::of(application, 0) else {
        return if unspecified.len() == removed.len() {
            Ok(trusted)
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
                // One at an address the frame's do not name reaches no slot, as a load.
                if let Some(Some((addr, reached))) = machine_access(stmt)
                    && let Some(other) = frame.slot(addr, (current, number))
                    && overlap(start, *width, other, reached)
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
                        let assumed = match passed(&frame, stmt, (current, number), start, *width) {
                            Some(false) => None,
                            Some(true) => return Err(PASSED),
                            None => Some(
                                unpassed(application, &frame, &index, (block, position))
                                    .ok_or(PASSED)?,
                            ),
                        };
                        trusted.extend(assumed);
                        match follow(application, (current, stmt), &index, &mut pending) {
                            Ok(over) => ended = over,
                            Err(reason) => return Err(reason),
                        }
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
    Ok(trusted)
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
            // An output narrower than its register keeps the rest of it.
            let kept = matches!(stmt, Stmt::Machine { .. })
                && vlk_ir::ir::visit::statement_writes_register(stmt, register);
            if kept || vlk_ir::ir::visit::statement_reads(stmt).contains(&register) {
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

/// Every move of the stack pointer is gone, and nothing kept uses the stack pointer or the
/// frame. What it holds at a return is not compared, here or by the solver: an earlier pass
/// may have dropped the last move already.
fn unframed(
    blocks: &[Block],
    frame: &Frame,
    absent: &BTreeSet<(usize, usize)>,
) -> Result<(), &'static str> {
    for (block, contents) in blocks.iter().enumerate() {
        for (number, stmt) in contents.stmts.iter().enumerate() {
            let at = (block, number);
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
