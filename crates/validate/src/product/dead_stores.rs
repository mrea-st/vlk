//! Checks without the solver a rewrite that only removes stores and whole-register
//! assignments: no path reads what was removed before writing it again or returning.

use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashMap;
use vlk_ir::ir::memory::{CallReach, NARROW_FRAME, call_reach, sp_offset};
use vlk_ir::ir::{BinOp, Block, Call, Expr, Stmt, StmtKind};

use super::frame::{FrameAddresses, kept_frame, switched_frame, unwound_frame_addresses};
use super::walk::{Graph, Outside, Walk, Way, walk};
use super::{Application, Assumption};

/// Why a removed store that only an address handed out may reach is not let go.
pub(super) const REACHED: &str = "a removed store may be read through an address of the frame";
const PASSED: &str = "a removed store is followed by a call of unknown arguments";

/// The frame bases before each statement, and the frame bytes each statement loads
/// through them.
pub(super) struct Frame {
    sp: RegisterIndex,
    convention: vlk_types::types::Convention,
    states: Vec<Vec<FrameAddresses>>,
    loads: Vec<Vec<Vec<(i64, u8)>>>,
    /// Whether each statement may read bytes of the frame that its loads do not name.
    reached: Vec<Vec<bool>>,
    /// Whether other addresses may reach the frame too.
    pub(super) escaped: bool,
    /// Whether the function takes its stack pointer from elsewhere than the frame.
    switched: bool,
}

impl Frame {
    /// The frame of the original, or of the rewritten side for 1.
    pub(super) fn of(application: &Application, side: usize) -> Option<Self> {
        let sp = application.stack_entries.0;
        let blocks = [&application.before, &application.after][side];
        let landing_pads = &application.landing_pads;
        let mut switched = false;
        let (states, escaped) = match kept_frame(blocks, sp, landing_pads) {
            Some(states) => (states, false),
            None if landing_pads.is_empty() => {
                let states = match application.followed(side) {
                    Some(entries) => escaped_states(blocks, sp, &entries)?,
                    None => {
                        switched = true;
                        let narrow = application.narrow_stack.is_some();
                        let taken = &application.own_return;
                        let states = switched_frame(blocks, sp, narrow, taken)?;
                        states.iter().flatten().all(near).then_some(states)?
                    }
                };
                (states, true)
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
        let reached = blocks
            .iter()
            .zip(&states)
            .map(|(block, states)| {
                let block = block.stmts.iter().zip(states);
                block
                    .map(|(stmt, state)| escaped && reached(stmt, state, sp))
                    .collect()
            })
            .collect();
        Some(Self {
            sp,
            convention: application.convention,
            reached,
            states,
            loads,
            escaped,
            switched,
        })
    }

    /// The distance from the stack pointer on entry of the byte an address
    /// names at a statement, when the address is in the frame.
    pub(super) fn slot(&self, addr: &Expr, at: (usize, usize)) -> Option<i64> {
        slot(addr, &self.states[at.0][at.1])
    }

    /// Whether the `width` bytes at `start` are where a call that names all it passes places
    /// its stack arguments, or below. No object an address was handed out of lies there.
    pub(super) fn passed_on(&self, stmt: &Stmt, at: (usize, usize), start: i64, width: u8) -> bool {
        let named = stmt.call().is_some_and(|call| !call.may_pass_more());
        let reach = named
            .then(|| call_reach(stmt, self.convention, |addr| sp_offset(addr, self.sp)))
            .flatten();
        let (Some(CallReach::Stack { past, kept }), Some(sp)) =
            (reach, self.states[at.0][at.1].bases.get(&self.sp))
        else {
            return false;
        };
        let (from, to) = (start - sp, start - sp + i64::from(width));
        let handed = |operand: &Expr| self.slot(operand, at).is_some_and(|slot| slot < sp + past);
        to <= past && (to <= kept.0 || kept.1 <= from) && !stmt.operands().into_iter().any(handed)
    }
}

/// Whether `stmt` may read bytes of the frame that none of its own loads names: through an
/// address computed from one in the frame, or in code that was handed one.
fn reached(stmt: &Stmt, state: &FrameAddresses, sp: RegisterIndex) -> bool {
    let read = stmt.machine_memory().filter(|(_, accessed)| accessed.reads);
    stmt.operands()
        .into_iter()
        .flat_map(vlk_ir::ir::visit::loads)
        .chain(read.map(|(addr, accessed)| (addr, accessed.bytes)))
        .any(|(addr, _)| state.may_point(addr))
        || stmt.call().is_some() && !state.kept_past(stmt, sp)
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

/// Whether the frame bases are followed: past this distance one read at 32 bits is not.
fn near(state: &FrameAddresses) -> bool {
    !state.narrow
        || state
            .bases
            .values()
            .all(|offset| offset.unsigned_abs() < NARROW_FRAME.unsigned_abs())
}

/// What is held of the frame before each statement where [`FrameAddresses`] follows it
/// from `entries`.
fn escaped_states(
    blocks: &[Block],
    sp: RegisterIndex,
    entries: &[FrameAddresses],
) -> Option<Vec<Vec<FrameAddresses>>> {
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
                    near(&before).then_some(before)
                })
                .collect()
        })
        .collect()
}

/// The register a statement loads whole from memory, the address and the width, whether or
/// not the bits past those loaded are masked.
fn restored(stmt: &Stmt) -> Option<(RegisterIndex, &Expr, u8)> {
    let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
        return None;
    };
    let load = match value {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!((lhs.as_ref(), rhs.as_ref()), (Expr::Load { width, .. }, Expr::Const(kept, _))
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
/// it, to a slot the function loads nothing from but that register. It loads nothing where
/// it leaves the register as it was, or never returns; one Swift or Go gives a meaning on
/// entry may then have been stored for others to read.
fn saves(application: &Application, frame: &Frame, at: (usize, usize), sp: RegisterIndex) -> bool {
    let blocks = &application.before;
    let StmtKind::Store {
        addr,
        value: Expr::Reg { index, .. },
        width,
        ..
    } = &blocks[at.0].stmts[at.1].kind
    else {
        return false;
    };
    let register = *index;
    if register == sp
        || (application.convention.clobbered().contains(register)
            && application.convention.link_register() != Some(register))
    {
        return false;
    }
    let Some(slot) = frame.slot(addr, at) else {
        return false;
    };
    let reloaded = statements(blocks).any(|(at, stmt)| {
        restored(stmt).is_some_and(|(restored, addr, read)| {
            restored == register && read == *width && frame.slot(addr, at) == Some(slot)
        })
    });
    let loaded = || {
        frame
            .loads
            .iter()
            .flatten()
            .flatten()
            .any(|&(read, bytes)| overlap(slot, *width, read, bytes))
    };
    let convention = application.convention;
    let meant = convention.context_registers().contains(&register)
        || convention.goroutine() == Some(register);
    if !reloaded && (meant || loaded()) {
        return false;
    }
    let writes = |stmt: &Stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register);
    if blocks[at.0].stmts[..at.1].iter().any(writes) {
        return false;
    }
    // The normal edges are among those with the landing pads.
    let predecessors = vlk_ir::ir::cfg::Cfg::new(blocks, &application.landing_pads).predecessors;
    let mut before = vec![false; blocks.len()];
    let mut pending = predecessors[at.0].to_vec();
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
/// side has no store for, where that is not all the rewrite does: callee saves with their
/// reloads, and stores to a frame no address of escapes. None where [`super::slots::separated`] tells the two
/// frames apart, which needs no such step.
#[must_use]
pub fn thinned(application: &Application) -> Option<Vec<Block>> {
    let sp = application.stack_entries.0;
    let blocks = &application.before;
    if stores_stay(blocks, &application.after) || matches!(check(application), Some(Ok(_))) {
        return None;
    }
    let original = Frame::of(application, 0)?;
    let rewritten = Frame::of(application, 1)?;
    let stored = |frame: &Frame, at, stmt: &Stmt| match &stmt.kind {
        StmtKind::Store {
            addr,
            value: Expr::Reg { index, .. },
            width,
            ..
        } => Some((*index, frame.slot(addr, at)?, *width)),
        _ => None,
    };
    let kept: BTreeSet<(RegisterIndex, i64, u8)> = statements(&application.after)
        .filter_map(|(at, stmt)| stored(&rewritten, at, stmt))
        .collect();
    let gone: BTreeSet<(RegisterIndex, i64, u8)> = statements(blocks)
        .filter_map(|(at, stmt)| {
            let slot = stored(&original, at, stmt)?;
            (!kept.contains(&slot) && saves(application, &original, at, sp)).then_some(slot)
        })
        .collect();
    let mut absent = BTreeSet::new();
    let places = |frame: &Frame, blocks: &[Block]| {
        let mut places: BTreeMap<(u64, i64, u8), Vec<(usize, usize)>> = BTreeMap::new();
        for (at, stmt) in statements(blocks) {
            if let StmtKind::Store { addr, width, .. } = &stmt.kind
                && let Some(slot) = frame.slot(addr, at)
            {
                let place = (blocks[at.0].start, slot, *width);
                places.entry(place).or_default().push(at);
            }
        }
        places
    };
    let left = places(&rewritten, &application.after);
    if !original.escaped {
        for (place, stores) in places(&original, blocks) {
            let surplus = stores
                .len()
                .saturating_sub(left.get(&place).map_or(0, Vec::len));
            absent.extend(stores.into_iter().take(surplus));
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
    graph: Graph,
    absent: &BTreeSet<(usize, usize)>,
    at: (usize, usize),
    sp: RegisterIndex,
) -> bool {
    let blocks = &application.before;
    let StmtKind::Store {
        addr,
        value: Expr::Reg {
            index: register,
            width: 64,
        },
        width: 8,
        ..
    } = &blocks[at.0].stmts[at.1].kind
    else {
        return false;
    };
    let convention = application.convention;
    let entered = at.0 == 0
        && vlk_ir::ir::cfg::Cfg::normal(blocks).predecessors[0].is_empty()
        && !blocks[0].stmts[..at.1].iter().any(|stmt| {
            vlk_ir::ir::visit::statement_writes_register(stmt, *register)
                || vlk_ir::ir::visit::statement_reads(stmt).contains(register)
        });
    entered
        && *register != sp
        && enters_meaningless(convention, *register)
        && matches!(vlk_ir::ir::memory::split_offset(addr).0, Expr::Reg { index, .. } if *index == sp)
        && unread(graph, absent, at, *register).is_ok()
}

/// Whether the convention gives the value `register` has on entry no meaning: a general
/// register a call may change that carries no argument, nor the address of a result or the
/// one to return to. A float or vector register may carry one, or a part of one.
pub(super) fn enters_meaningless(
    convention: vlk_types::types::Convention,
    register: RegisterIndex,
) -> bool {
    // The conventions that list no float arguments have at most 16 general registers.
    let general = convention
        .float_arguments()
        .first()
        .map_or(16, |&first| first);
    register < general
        && convention.clobbered().contains(register)
        && !convention.arguments().contains(&register)
        && convention.indirect_result() != Some(register)
        && convention.link_register() != Some(register)
}

/// Whether the statements `first` removes keep nothing `after` could tell: those [`check`]
/// shows removed, but for a register taken to enter with what its removed store wrote over
/// that `after` reads.
#[must_use]
pub fn separable(first: &Application, after: &[Block]) -> bool {
    let Some(Ok(trusted)) = check(first) else {
        return false;
    };
    let stored =
        |&(block, position): &(usize, usize)| match first.before[block].stmts[position].kind {
            StmtKind::Store {
                value: Expr::Reg { index, .. },
                ..
            } => Some(index),
            _ => None,
        };
    !trusted.contains(&Assumption::MeaninglessScratch)
        || !removed(&first.before, &first.after)
            .iter()
            .flatten()
            .filter_map(stored)
            .any(|register| {
                statements(after)
                    .any(|(_, stmt)| vlk_ir::ir::visit::statement_reads_register(stmt, register))
            })
}

/// What is assumed for the store at `at` to fill a callee-save slot with a value no call may
/// mean to pass, or none where it may: the caller's own in a register the convention keeps
/// and that carries no argument into the function. Nothing else is stored in the slot, and the register is reloaded from it
/// before each return, or tail call, that a path after the store writes it on the way to; but
/// for the global pointer, which no function takes from its caller, whether or not the code
/// that follows has it again from the slot. A register Swift passes a value in is one where the function reloads it past `call`: a
/// callee may write its stack arguments, so that the slot is none of them.
fn unpassed(
    application: &Application,
    frame: &Frame,
    graph: Graph,
    at: (usize, usize),
    call: (usize, usize),
) -> Option<Assumption> {
    use vlk_types::types::Convention;
    let (blocks, convention, sp) = (&application.before, application.convention, frame.sp);
    let StmtKind::Store {
        addr,
        value: Expr::Reg {
            index: register, ..
        },
        width,
        ..
    } = &blocks[at.0].stmts[at.1].kind
    else {
        return None;
    };
    let (register, width) = (*register, *width);
    let start = frame.slot(addr, at)?;
    let carries = matches!(
        convention,
        Convention::GoAmd64 | Convention::GoArm64 | Convention::GoAbi0 | Convention::GoAbi0Arm64
    ) || convention.clobbered().contains(register)
        || convention.arguments().contains(&register)
        || convention.fixed().contains(&register);
    let assumed = if convention.link_register() == Some(register) {
        Assumption::UnpassedReturnAddress
    } else if convention.go_frame_pointer() == Some(register) {
        Assumption::UnpassedFramePointer
    } else if carries {
        return None;
    } else {
        Assumption::UnpassedSaves
    };
    if !saves(application, frame, at, sp) {
        return None;
    }
    let mut reloaded = Reloaded {
        frame,
        register,
        slot: (start, width),
    };
    if convention.context_registers().contains(&register)
        && !matches!(
            walk(&mut reloaded, graph, (call.0, call.1 + 1), ()),
            Err(true)
        )
    {
        return None;
    }
    let disturbed = statements(blocks).any(|(other, stmt)| {
        matches!(&stmt.kind, StmtKind::Store { addr, value, width: written, .. }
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
    let mut saved = Saved {
        frame,
        register,
        slot: (start, width),
    };
    if convention.kept_global_pointer() != Some(register) {
        walk(&mut saved, graph, (at.0, at.1 + 1), false).ok()?;
    }
    Some(assumed)
}

/// Finds a way to a load of a register from a slot of the frame that was not written over:
/// the walk stops with whether it came to one.
struct Reloaded<'a> {
    frame: &'a Frame,
    register: RegisterIndex,
    slot: (i64, u8),
}

impl Walk for Reloaded<'_> {
    type State = ();
    type Stop = bool;

    fn step(&mut self, (): &mut (), at: (usize, usize), stmt: &Stmt) -> Result<Way, bool> {
        let (start, width) = self.slot;
        if restored(stmt).is_some_and(|(register, addr, read)| {
            register == self.register && read == width && self.frame.slot(addr, at) == Some(start)
        }) {
            return Err(true);
        }
        let written = matches!(&stmt.kind, StmtKind::Store { addr, width: written, .. }
            if self
                .frame
                .slot(addr, at)
                .is_some_and(|slot| overlap(start, width, slot, *written)));
        Ok(if written { Way::Ends } else { Way::On })
    }

    fn join(&self, (): &(), (): &()) -> Result<(), bool> {
        Ok(())
    }
}

/// Whether a register saved in a slot of the frame is reloaded from it before each return. The
/// state is whether some way has written the register since.
struct Saved<'a> {
    frame: &'a Frame,
    register: RegisterIndex,
    slot: (i64, u8),
}

impl Walk for Saved<'_> {
    type State = bool;
    type Stop = ();

    fn step(&mut self, written: &mut bool, at: (usize, usize), stmt: &Stmt) -> Result<Way, ()> {
        let returns = matches!(&stmt.kind, StmtKind::Ret { .. })
            || stmt
                .call()
                .is_some_and(|call| call.kind == vlk_types::types::CallKind::Tail);
        if returns && *written {
            return Err(());
        }
        if vlk_ir::ir::visit::statement_writes_register(stmt, self.register) {
            *written = !restored(stmt).is_some_and(|(_, addr, read)| {
                self.frame.slot(addr, at).map(|start| (start, read)) == Some(self.slot)
            });
        }
        followed(stmt).map_err(|_| ())?;
        Ok(Way::On)
    }

    fn join(&self, known: &bool, other: &bool) -> Result<bool, ()> {
        Ok(*known || *other)
    }

    fn outside(&self, _: Outside) -> Result<(), ()> {
        Err(())
    }
}

/// What a call of unknown arguments may read of the `width` bytes at `start` of the frame,
/// going by where it is made and the bytes of stack arguments known of it: nothing, or what it
/// is passed there; none where nothing is known.
fn passed(frame: &Frame, stmt: &Stmt, at: (usize, usize), start: i64, width: u8) -> Option<bool> {
    let Call {
        pushed_args,
        stack_depth,
        argument_bytes,
        ..
    } = stmt.call()?;
    let sp = frame.states[at.0][at.1].bases.get(&frame.sp)?;
    let bottom = sp.checked_sub_unsigned(*stack_depth)?;
    if start + i64::from(width) <= bottom {
        return Some(false);
    }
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
fn reload(stmt: &Stmt, sp: RegisterIndex) -> Option<RegisterIndex> {
    match &stmt.kind {
        StmtKind::Assign { dest, .. } if dest.index != sp => Some(dest.index),
        _ => None,
    }
}

/// Whether each block still has every store it had, as it was.
fn stores_stay(before: &[Block], after: &[Block]) -> bool {
    let stores = |block: &Block| -> Vec<Stmt> {
        let stores = block.stmts.iter();
        stores
            .filter(|stmt| matches!(&stmt.kind, StmtKind::Store { .. }))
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
            } else if matches!(&stmt.kind, StmtKind::Store { .. } | StmtKind::Assign { .. }) {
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

fn overlap(start: i64, width: u8, other: i64, other_width: u8) -> bool {
    start < other + i64::from(other_width) && other < start + i64::from(width)
}

/// What the proof takes on trust, or why there is none. `None` when the application does not
/// only remove stores and assignments, or removes assignments alone.
pub(super) fn check(
    application: &Application,
) -> Option<Result<BTreeSet<Assumption>, &'static str>> {
    let sp = application.stack_entries.0;
    let removed = removed(&application.before, &application.after)?;
    // Removed assignments alone are for the solver: an assignment is not
    // something the two functions are compared at.
    if !removed.iter().any(|(block, position)| {
        matches!(
            &application.before[*block].stmts[*position].kind,
            StmtKind::Store { .. }
        )
    }) {
        return None;
    }
    Some(dead(application, sp, &removed))
}

/// Refuses a statement past which the walk does not know what is read or where control goes.
fn followed(stmt: &Stmt) -> Result<(), &'static str> {
    if matches!(
        &stmt.kind,
        StmtKind::BrifFlags { .. } | StmtKind::BrIndirect { .. } | StmtKind::Unsupported { .. }
    ) || matches!(&stmt.kind, StmtKind::Machine { .. })
        && stmt.machine_access() == vlk_ir::ir::MachineAccess::Unknown
    {
        return Err("a removed statement is followed by one that may read anything");
    }
    Ok(())
}

/// Why a walk after a removed statement gives up where control leaves the blocks, `end` past
/// the last of them.
fn left(outside: Outside, end: &'static str) -> &'static str {
    match outside {
        Outside::Branch => "a removed statement is followed out of the blocks",
        // A landing pad reads what the frame and the registers the unwinding keeps hold there.
        Outside::Unwinding => {
            "a removed statement is followed into a landing pad out of the blocks"
        }
        Outside::End => end,
    }
}

fn dead(
    application: &Application,
    sp: RegisterIndex,
    removed: &[(usize, usize)],
) -> Result<BTreeSet<Assumption>, &'static str> {
    let blocks = &application.before;
    let mut trusted = BTreeSet::new();
    let evaluated = || {
        removed
            .iter()
            .flat_map(|&(block, position)| blocks[block].stmts[position].operands())
    };
    if evaluated().any(vlk_ir::ir::visit::reads_memory) {
        trusted.insert(Assumption::PlainLoads);
    }
    if application.faulting_division && evaluated().any(crate::may_divide_by_zero) {
        trusted.insert(Assumption::FaultingDivision);
    }
    if statements(blocks).any(|(_, stmt)| matches!(stmt.kind, StmtKind::ExceptionReturn)) {
        trusted.insert(Assumption::ResumedRegisters);
    }
    let index = vlk_ir::ir::cfg::index(blocks);
    let graph = Graph {
        blocks,
        landing_pads: &application.landing_pads,
        index: &index,
    };
    let absent: BTreeSet<(usize, usize)> = removed.iter().copied().collect();
    let unspecified: BTreeSet<(usize, usize)> = removed
        .iter()
        .copied()
        .filter(|&at| unspecified(application, graph, &absent, at, sp))
        .collect();
    if !unspecified.is_empty() {
        trusted.insert(Assumption::MeaninglessScratch);
    }
    // Where other addresses than the frame bases reach the frame, none reaches a
    // callee-save slot.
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
            let stmt = &blocks[block].stmts[position];
            !matches!(stmt.kind, StmtKind::Store { .. }) && reload(stmt, sp).is_none()
        })
    {
        return Err(unfollowed);
    }
    if frame.switched {
        // A return may then be from a stack pointer that points into the frame unseen.
        if application.compared.contains_key(&sp) {
            return Err(unfollowed);
        }
        if !application.own_return.is_empty() {
            trusted.insert(Assumption::OwnReturn);
        }
    }
    let moves =
        |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == sp);
    if removed
        .iter()
        .any(|(block, position)| moves(&blocks[*block].stmts[*position]))
    {
        if application.compared.contains_key(&sp) {
            return Err("the stack pointer's moves were removed though it does not come back");
        }
        unframed(blocks, &frame, &absent)?;
    }
    let mut reached = false;
    for &(block, position) in removed {
        // The stack pointer's moves were dealt with together.
        if moves(&blocks[block].stmts[position]) || unspecified.contains(&(block, position)) {
            continue;
        }
        if let Some(register) = reload(&blocks[block].stmts[position], sp) {
            // Only a register the convention keeps for the caller, or the link register,
            // may leave changed without the comparison showing it.
            if application.convention.clobbered().contains(register)
                && application.convention.link_register() != Some(register)
            {
                return Err("a reload was removed of a register the caller does not keep");
            }
            if application.compared.contains_key(&register) {
                return Err("a reload was removed of a register that does not come back");
            }
            unread(graph, &absent, (block, position), register)?;
            if frame.escaped {
                trusted.insert(Assumption::UnaddressedSaves);
            }
            continue;
        }
        let StmtKind::Store { addr, width, .. } = &blocks[block].stmts[position].kind else {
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
        let addressed = frame.escaped && !saves(application, &frame, (block, position), sp);
        if frame.escaped {
            trusted.insert(if addressed {
                Assumption::UnseenStores
            } else {
                Assumption::UnaddressedSaves
            });
        }
        let mut forgotten = Forgotten {
            application,
            frame: &frame,
            graph,
            absent: &absent,
            slot: (start, *width),
            passed_on: false,
            reached: false,
            unnamed: &mut |call| {
                let assumed = unpassed(application, &frame, graph, (block, position), call);
                trusted.insert(assumed.ok_or(PASSED)?);
                Ok(())
            },
        };
        walk(&mut forgotten, graph, (block, position + 1), addressed)?;
        reached |= forgotten.reached;
        if forgotten.passed_on {
            trusted.insert(Assumption::UnaddressedArguments);
        }
    }
    if reached { Err(REACHED) } else { Ok(trusted) }
}

/// That no way reads a slot of the frame before it is written again or the function returns.
/// The state is whether an address handed out may reach the slot.
struct Forgotten<'a> {
    application: &'a Application,
    frame: &'a Frame,
    graph: Graph<'a>,
    /// The statements left out.
    absent: &'a BTreeSet<(usize, usize)>,
    /// Where the slot starts, and its bytes.
    slot: (i64, u8),
    /// Whether the slot was taken to be of the stack arguments of a call.
    passed_on: bool,
    /// Whether an address handed out may reach the slot while it is still to be read.
    reached: bool,
    /// Whether to go past a call whose arguments are not all known.
    unnamed: &'a mut dyn FnMut((usize, usize)) -> Result<(), &'static str>,
}

impl Forgotten<'_> {
    /// Whether `stmt` only loads a register from the frame that nothing reads.
    fn unused(&self, at: (usize, usize), stmt: &Stmt) -> bool {
        restored(stmt).is_some_and(|(register, addr, _)| {
            register != self.frame.sp
                && self.frame.slot(addr, at).is_some()
                && !self.application.compared.contains_key(&register)
                && unread(self.graph, self.absent, at, register).is_ok()
        })
    }
}

impl Walk for Forgotten<'_> {
    type State = bool;
    type Stop = &'static str;

    fn step(
        &mut self,
        addressed: &mut bool,
        at: (usize, usize),
        stmt: &Stmt,
    ) -> Result<Way, &'static str> {
        if self.absent.contains(&at) {
            return Ok(Way::On);
        }
        let (frame, (start, width)) = (self.frame, self.slot);
        let loaded = frame.loads[at.0][at.1]
            .iter()
            .any(|&(read, bytes)| overlap(start, width, read, bytes));
        // One at an address the frame's do not name reaches no slot, as a load.
        let accessed = stmt.machine_memory().is_some_and(|(addr, accessed)| {
            accessed.reads
                && frame
                    .slot(addr, at)
                    .is_some_and(|slot| overlap(start, width, slot, accessed.bytes))
        });
        if loaded && !self.unused(at, stmt) || accessed {
            return Err("a removed store is read");
        }
        if *addressed && frame.reached[at.0][at.1] {
            if frame.passed_on(stmt, at, start, width) {
                self.passed_on = true;
            } else {
                self.reached = true;
            }
            *addressed = false;
        }
        if let StmtKind::Store {
            addr,
            width: written,
            ..
        } = &stmt.kind
        {
            let covered = frame.slot(addr, at).is_some_and(|slot| {
                slot <= start && start + i64::from(width) <= slot + i64::from(*written)
            });
            return Ok(if covered { Way::Ends } else { Way::On });
        }
        // A callee reads what its arguments name; one whose arguments are not
        // all known may read anything passed on the stack.
        if stmt.call().is_some_and(Call::may_pass_more) {
            match passed(frame, stmt, at, start, width) {
                Some(false) => {}
                Some(true) => return Err(PASSED),
                None => (self.unnamed)(at)?,
            }
        }
        followed(stmt)?;
        Ok(Way::On)
    }

    fn join(&self, known: &bool, other: &bool) -> Result<bool, &'static str> {
        Ok(*known || *other)
    }

    fn outside(&self, outside: Outside) -> Result<(), &'static str> {
        Err(left(
            outside,
            "a removed store is followed off the end of the blocks",
        ))
    }
}

/// Which bytes of its frame the rewritten side may read after a point, and what that takes
/// on trust.
pub(super) struct Reread {
    frames: [Frame; 2],
    index: FxHashMap<u64, usize>,
}

impl Reread {
    pub(super) fn of(application: &Application) -> Option<Self> {
        Some(Self {
            frames: [Frame::of(application, 0)?, Frame::of(application, 1)?],
            index: vlk_ir::ir::cfg::index(&application.after),
        })
    }

    /// Whether `addr`, at the statement `at` of `side`, may point somewhere in the frame.
    pub(super) fn may_point(&self, side: usize, addr: &Expr, at: (usize, usize)) -> bool {
        self.frames[side].states[at.0][at.1].may_point(addr)
    }

    /// Whether the `width` bytes at `addr`, at the statement `at` of `side`, are none of
    /// those of `slot`.
    pub(super) fn apart(
        &self,
        side: usize,
        (addr, width): (&Expr, u8),
        at: (usize, usize),
        slot: (i64, u8),
    ) -> bool {
        match self.frames[side].slot(addr, at) {
            Some(start) => !overlap(start, width, slot.0, slot.1),
            None => !self.may_point(side, addr, at),
        }
    }

    /// What is assumed for nothing to tell whether the store at `at` of the original was
    /// made: it stores what a scratch register entered with, or it is a callee save, whose
    /// `slot` the rewritten side does not read from its statement `from` on.
    pub(super) fn idle(
        &self,
        application: &Application,
        at: (usize, usize),
        slot: (i64, u8),
        from: (usize, usize),
    ) -> Option<Assumption> {
        let index = vlk_ir::ir::cfg::index(&application.before);
        let graph = Graph {
            blocks: &application.before,
            landing_pads: &application.landing_pads,
            index: &index,
        };
        let frame = &self.frames[0];
        if unspecified(application, graph, &BTreeSet::from([at]), at, frame.sp) {
            return Some(Assumption::MeaninglessScratch);
        }
        (saves(application, frame, at, frame.sp)
            && self.forgets(application, slot, false, from).is_some())
        .then_some(Assumption::UnaddressedSaves)
    }

    /// How far past the stack pointer on entry the store of `width` bytes at `addr`, the
    /// statement `at` of `side`, writes, where those bytes are the function's own.
    pub(super) fn slot(
        &self,
        application: &Application,
        side: usize,
        place: (&Expr, u8),
        at: (usize, usize),
    ) -> Option<i64> {
        own(application, &self.frames[side], place, at)
    }

    /// Whether the store `stmt`, the statement `at` of the block `block` of `side`, writes
    /// the function's own bytes of the frame, or lies outside the frame; none where neither
    /// is known.
    pub(super) fn reaches(
        &self,
        application: &Application,
        &(side, at, stmt): &(usize, usize, &Stmt),
        block: usize,
    ) -> Option<bool> {
        let StmtKind::Store { addr, width, .. } = &stmt.kind else {
            return None;
        };
        let at = (block, at);
        let own = self.slot(application, side, (addr, *width), at);
        if own.is_some_and(|start| start + i64::from(*width) <= 0) {
            return Some(true);
        }
        self.frames[side].states[at.0][at.1]
            .outside(addr)
            .then_some(false)
    }

    /// What is assumed for neither the rewritten side nor code it hands an address of the
    /// frame to read `slot` from its statement `from` on; none where one may. `addressed` is
    /// whether an address handed out may reach the slot.
    pub(super) fn forgets(
        &self,
        application: &Application,
        slot: (i64, u8),
        addressed: bool,
        from: (usize, usize),
    ) -> Option<Option<Assumption>> {
        let ways = (&self.frames[1], &self.index);
        forgets(application, ways, slot, addressed, from)
    }
}

/// How far past the stack pointer on entry the `width` bytes at `addr` start, at the statement
/// `at`, where they are the function's own.
fn own(
    application: &Application,
    frame: &Frame,
    (addr, width): (&Expr, u8),
    at: (usize, usize),
) -> Option<i64> {
    frame.slot(addr, at).filter(|&start| {
        start + i64::from(width) <= 0 || super::slots::within(application.spills, start, width)
    })
}

fn forgets(
    application: &Application,
    (frame, index): (&Frame, &FxHashMap<u64, usize>),
    slot: (i64, u8),
    addressed: bool,
    from: (usize, usize),
) -> Option<Option<Assumption>> {
    let graph = Graph {
        blocks: &application.after,
        landing_pads: &application.landing_pads,
        index,
    };
    let mut forgotten = Forgotten {
        application,
        frame,
        graph,
        absent: &BTreeSet::new(),
        slot,
        passed_on: false,
        reached: false,
        unnamed: &mut |_| Err(PASSED),
    };
    walk(&mut forgotten, graph, from, addressed && frame.escaped).ok()?;
    if forgotten.reached {
        return None;
    }
    let passed_on = forgotten.passed_on;
    Some(passed_on.then_some(Assumption::UnaddressedArguments))
}

/// Whether the statement `at` of the rewritten side only sets a register, or bytes of its
/// frame, that nothing reads again.
pub(super) fn unused(
    application: &Application,
    frame: Option<&Frame>,
    index: &FxHashMap<u64, usize>,
    at: (usize, usize),
) -> bool {
    match &application.after[at.0].stmts[at.1].kind {
        StmtKind::Assign { dest, .. } if dest.index != application.stack_entries.0 => {
            let graph = Graph {
                blocks: &application.after,
                landing_pads: &application.landing_pads,
                index,
            };
            unread(graph, &BTreeSet::new(), at, dest.index).is_ok()
        }
        StmtKind::Store { addr, width, .. } => frame.is_some_and(|frame| {
            own(application, frame, (addr, *width), at).is_some_and(|start| {
                let from = (at.0, at.1 + 1);
                forgets(application, (frame, index), (start, *width), true, from).is_some()
            })
        }),
        _ => false,
    }
}

/// Checks that no path from after `from` reads `register` before it is
/// written again or the function returns, the statements in `absent`
/// left out.
fn unread(
    graph: Graph,
    absent: &BTreeSet<(usize, usize)>,
    from: (usize, usize),
    register: RegisterIndex,
) -> Result<(), &'static str> {
    walk(
        &mut Unread { absent, register },
        graph,
        (from.0, from.1 + 1),
        (),
    )
    .map(drop)
}

struct Unread<'a> {
    absent: &'a BTreeSet<(usize, usize)>,
    register: RegisterIndex,
}

impl Walk for Unread<'_> {
    type State = ();
    type Stop = &'static str;

    fn step(&mut self, (): &mut (), at: (usize, usize), stmt: &Stmt) -> Result<Way, &'static str> {
        if self.absent.contains(&at) {
            return Ok(Way::On);
        }
        // An output narrower than its register keeps the rest of it.
        let kept = matches!(&stmt.kind, StmtKind::Machine { .. })
            && vlk_ir::ir::visit::statement_writes_register(stmt, self.register);
        if kept || vlk_ir::ir::visit::statement_reads(stmt).contains(&self.register) {
            return Err("a register whose reload was removed is read");
        }
        if matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == self.register) {
            return Ok(Way::Ends);
        }
        followed(stmt)?;
        Ok(Way::On)
    }

    fn join(&self, (): &(), (): &()) -> Result<(), &'static str> {
        Ok(())
    }

    fn outside(&self, outside: Outside) -> Result<(), &'static str> {
        Err(left(
            outside,
            "a removed reload is followed off the end of the blocks",
        ))
    }
}

/// Every move of the stack pointer is gone, and nothing kept uses the stack pointer or the
/// frame.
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
                || matches!(&stmt.kind, StmtKind::Store { addr, .. } if frame.slot(addr, at).is_some());
            if uses {
                return Err(
                    "the stack pointer's moves were removed from a function that uses its frame",
                );
            }
            // A callee whose arguments are not known may take some from
            // the stack, which it finds from the stack pointer.
            if matches!(stmt.call(), Some(Call { args: None, .. })) {
                return Err(
                    "the stack pointer's moves were removed before a call of unknown arguments",
                );
            }
        }
    }
    Ok(())
}
