//! The bytes of a frame no address escapes from, which each side keeps apart from the
//! other's and from all other memory, as registers of their own.
//!
//! An access is private to its side when that side hands out no address in its frame
//! ([`super::facts::frame_private`]), the access's address is a frame base plus a constant
//! ([`FrameAddresses::offset`]), and every byte it reaches lies below
//! the stack pointer's value on entry, or where the convention has the caller leave room
//! for the function to keep its register arguments. Nothing but the function then reaches those bytes,
//! and a callee only from its own stack pointer, as far as [`call_reach`] says. Each slot,
//! the bytes such accesses reach, is a register both sides have: a store to it assigns the
//! register, or its bits where the bytes lie, and a load reads those, so that a pass that
//! adds or removes such stores changes only assignments, private to each side. The registers
//! enter the function as the frame's bytes do, alike on both sides.

use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::memory::{CallReach, call_reach, sp_offset};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Block, Expr, FunctionIr, RegRef, Stmt, StmtKind};

use super::Application;
use super::facts::frame_private;
use super::frame::{FrameAddresses, unwound_frame_addresses};
use super::run::observable;
use crate::registers_read;

/// A slot: its register, how far past the stack pointer's entry value it starts, and how
/// many bytes it holds.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Slot {
    pub register: RegisterIndex,
    pub offset: i64,
    pub width: u8,
}

/// The slots, and what each call of each side may write of the caller's stack, by block
/// and position, as [`call_reach`] finds it from the call as the pass left it: a slot the
/// call reads as an argument is no load once it is a register. With them, how far past
/// its entry value the original has its stack pointer at each call, where the frame bases
/// hold it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Separated {
    pub slots: Vec<Slot>,
    pub reaches: [BTreeMap<(usize, usize), CallReach>; 2],
    pub calls_at: BTreeMap<(usize, usize), i64>,
}

/// What a slot a callee of unknown arguments may read as a stack argument compares: the
/// slot model does not see which slots such a callee reads.
pub const UNSEEN_STACK_READ: &str = "a frame slot a callee of unknown arguments may read";

/// Whether the `width` bytes at `offset` all lie in `spills`.
pub(super) fn within(spills: Option<(i64, i64)>, offset: i64, width: u8) -> bool {
    spills.is_some_and(|(start, limit)| start <= offset && offset + i64::from(width) <= limit)
}

/// What registers and memory hold of the frame, and the bytes past the stack pointer on
/// entry that are the function's too.
struct Frame<'s>(&'s FrameAddresses, Option<(i64, i64)>);

/// Where an access goes.
enum Place {
    Slot(i64, u8),
    Memory,
}

/// Where the `width` bytes at `addr` lie, with the frame as `state` holds it; none where
/// the address is in the frame at no constant offset, or reaches both the private bytes,
/// `spills` among them, and others.
fn place(state: &Frame<'_>, addr: &Expr, width: u8) -> Option<Place> {
    let Frame(state, spills) = *state;
    match state.offset(addr) {
        Some(offset)
            if offset.checked_add(i64::from(width))? <= 0 || within(spills, offset, width) =>
        {
            Some(Place::Slot(offset, width))
        }
        Some(offset)
            if offset >= 0
                && spills.is_none_or(|(start, limit)| {
                    offset + i64::from(width) <= start || limit <= offset
                }) =>
        {
            Some(Place::Memory)
        }
        Some(_) => None,
        None => state.outside(addr).then_some(Place::Memory),
    }
}

/// The accesses of the loads in `expr`.
fn loads(state: &Frame<'_>, expr: &Expr, found: &mut Vec<Option<Place>>) {
    if let Expr::Load { addr, width, .. } = expr {
        found.push(place(state, addr, *width));
    }
    for child in vlk_ir::ir::visit::children(expr) {
        loads(state, child, found);
    }
}

/// The accesses `stmt` makes, with the frame as `state` holds it before it.
fn accesses(state: &Frame<'_>, stmt: &Stmt) -> Vec<Option<Place>> {
    let mut found = Vec::new();
    if let StmtKind::Store { addr, width, .. } = &stmt.kind {
        found.push(place(state, addr, *width));
    }
    for expr in stmt.operands() {
        loads(state, expr, &mut found);
    }
    found
}

/// Which of `slots` the `width` bytes at `addr` lie in, and by how many bits its register
/// has them shifted.
fn slot<'a>(
    state: &Frame<'_>,
    addr: &Expr,
    width: u8,
    slots: &'a [Slot],
    big_endian: bool,
) -> Option<(&'a Slot, u8)> {
    let Some(Place::Slot(offset, _)) = place(state, addr, width) else {
        return None;
    };
    slots.iter().find_map(|slot| {
        let past = u8::try_from(offset.checked_sub(slot.offset)?).ok()?;
        let after = slot.width.checked_sub(past.checked_add(width)?)?;
        Some((slot, if big_endian { after } else { past } * 8))
    })
}

/// Whether the bytes a function reaches at a distance and in a width are loaded, and stored.
type Found = BTreeMap<(i64, u8), (bool, bool)>;

/// Adds the accesses `stmt` makes; none where one goes nowhere that is known.
fn find(state: &Frame<'_>, stmt: &Stmt, found: &mut Found) -> Option<()> {
    let stores = matches!(stmt.kind, StmtKind::Store { .. });
    let mut known = Some(());
    for (position, access) in accesses(state, stmt).into_iter().enumerate() {
        match access {
            Some(Place::Slot(offset, width)) => {
                let (loaded, stored) = found.entry((offset, width)).or_default();
                *(if stores && position == 0 {
                    stored
                } else {
                    loaded
                }) = true;
            }
            Some(Place::Memory) => {}
            None => known = None,
        }
    }
    known
}

/// Whether every access to the `width` bytes at `offset` is of all of them, or loads their
/// low part where they start.
fn is_slot(found: &Found, (offset, width): (i64, u8), big_endian: bool) -> bool {
    width <= 8
        && found.iter().all(|(&(other, bytes), &(_, stored))| {
            (other, bytes) == (offset, width)
                || other + i64::from(bytes) <= offset
                || offset + i64::from(width) <= other
                || other == offset && bytes < width && !stored && !big_endian
        })
}

/// The runs of bytes the accesses found reach, each where it starts and how many it has: an
/// access that shares a byte with another is of the same run. None where one is too long for
/// a register.
fn runs(found: &Found) -> Option<Vec<(i64, u8)>> {
    let mut runs: Vec<(i64, i64)> = Vec::new();
    for &(offset, width) in found.keys() {
        let end = offset + i64::from(width);
        match runs.last_mut() {
            Some((_, last)) if offset < *last => *last = end.max(*last),
            _ => runs.push((offset, end)),
        }
    }
    let run = |(start, end)| match u8::try_from(end - start) {
        Ok(width @ 1..=8) => Some((start, width)),
        _ => None,
    };
    runs.into_iter().map(run).collect()
}

/// Replaces the loads of slots in `expr` by their registers.
fn read(state: &Frame<'_>, expr: &mut Expr, slots: &[Slot], big_endian: bool) {
    for child in vlk_ir::ir::visit::children_mut(expr) {
        read(state, child, slots, big_endian);
    }
    if let Expr::Load {
        addr,
        width,
        signed,
    } = expr
        && let Some((slot, shift)) = slot(state, addr, *width, slots, big_endian)
    {
        let value = if shift == 0 {
            Expr::reg(slot.register, *width * 8)
        } else {
            let shifted = Expr::bin(
                BinOp::Shr,
                Expr::reg(slot.register, 64),
                Expr::number(shift.into()),
            );
            shifted.low(*width * 8)
        };
        *expr = if *signed {
            Expr::SignExtend {
                value: Box::new(value),
                width: *width,
            }
        } else {
            value
        };
    }
}

/// The application with each side's slots as registers, when both sides keep their frames
/// private and every access the function makes is in a slot or in memory past the frame.
pub fn separated(application: &Application) -> Option<Application> {
    let apart = keeping_apart(application, None);
    let Some(spills) = application.spills else {
        return apart;
    };
    // The room for register arguments is told from the caller's memory only where the two
    // sides do not store to it alike.
    let alike = |apart: &Application| {
        let counted = |blocks: &[Block]| -> Vec<usize> {
            blocks
                .iter()
                .map(|block| block.stmts.iter().filter(|stmt| observable(stmt)).count())
                .collect()
        };
        counted(&apart.before) == counted(&apart.after)
    };
    if apart.as_ref().is_some_and(alike) {
        return apart;
    }
    keeping_apart(application, Some(spills)).or(apart)
}

fn keeping_apart(application: &Application, spills: Option<(i64, i64)>) -> Option<Application> {
    let sp = application.private_frame?;
    if !application.landing_pads.is_empty() || !frame_private(&application.after, &[], sp) {
        return None;
    }
    let [old, new] = [0, 1].map(|side| application.followed(side));
    let (old, new) = (old?, new?);
    let sides = [(&application.before, &old), (&application.after, &new)];
    let mut found = Found::new();
    let mut highest = 0;
    let mut reaches = [BTreeMap::new(), BTreeMap::new()];
    let mut calls_at = BTreeMap::new();
    for (side, ((blocks, entries), reaches)) in sides.into_iter().zip(&mut reaches).enumerate() {
        for (index, (block, entry)) in blocks.iter().zip(entries).enumerate() {
            let mut state = entry.clone();
            for (position, stmt) in block.stmts.iter().enumerate() {
                find(&Frame(&state, spills), stmt, &mut found)?;
                if matches!(&stmt.kind, StmtKind::Call(_)) {
                    let reach =
                        call_reach(stmt, application.convention, |addr| sp_offset(addr, sp))?;
                    reaches.insert((index, position), reach);
                    if side == 0
                        && let Some(&at) = state.bases.get(&sp)
                    {
                        calls_at.insert((index, position), at);
                    }
                }
                highest = highest.max(highest_register(stmt));
                state.step(stmt, sp)?;
            }
        }
    }
    if found.is_empty() {
        return None;
    }
    let base = highest.checked_add(1)?;
    let slots: Vec<Slot> = runs(&found)?
        .into_iter()
        .zip(base..)
        .map(|((offset, width), register)| Slot {
            register,
            offset,
            width,
        })
        .collect();
    if slots
        .last()
        .is_some_and(|slot| super::poison::is(slot.register))
    {
        return None;
    }
    let rewrite = |blocks, entries| {
        in_registers(
            blocks,
            entries,
            (spills, sp),
            &slots,
            application.big_endian,
        )
    };
    Some(Application {
        before: rewrite(&application.before, &old),
        after: rewrite(&application.after, &new),
        separated: Some(Separated {
            slots,
            reaches,
            calls_at,
        }),
        ..application.clone()
    })
}

/// `register` with its `bits` bits from `shift` on replaced by the low ones of `value`.
fn inserted(register: RegisterIndex, value: Expr, bits: u8, shift: u8) -> Expr {
    let part = mask(bits.into()) << shift;
    let kept = Expr::bin(BinOp::And, Expr::reg(register, 64), Expr::number(!part));
    let low = Expr::bin(BinOp::And, value, Expr::number(mask(bits.into())));
    let placed = Expr::bin(BinOp::Shl, low, Expr::number(shift.into()));
    Expr::bin(BinOp::Or, kept, placed)
}

/// `blocks`, entered with the frame as `entries` holds it, with the accesses to `slots` on
/// their registers.
fn in_registers(
    blocks: &[Block],
    entries: &[FrameAddresses],
    (spills, sp): (Option<(i64, i64)>, RegisterIndex),
    slots: &[Slot],
    big_endian: bool,
) -> Vec<Block> {
    let rewritten = |state: &FrameAddresses, stmt: &Stmt| {
        let mut rewritten = stmt.clone();
        for expr in rewritten.operands_mut() {
            read(&Frame(state, spills), expr, slots, big_endian);
        }
        if let StmtKind::Store { addr, value, width } = &rewritten.kind
            && let Some((slot, shift)) =
                slot(&Frame(state, spills), addr, *width, slots, big_endian)
        {
            let (width, value) = if *width == slot.width {
                (width * 8, value.clone())
            } else {
                (64, inserted(slot.register, value.clone(), width * 8, shift))
            };
            rewritten.kind = StmtKind::Assign {
                dest: RegRef {
                    index: slot.register,
                    width,
                },
                value,
            };
        }
        rewritten
    };
    let in_block = |(block, entry): (&Block, &FrameAddresses)| {
        let mut state = entry.clone();
        let stmts = block.stmts.iter().map(|stmt| {
            let stmt_rewritten = rewritten(&state, stmt);
            let _ = state.step(stmt, sp);
            stmt_rewritten
        });
        Block {
            start: block.start,
            stmts: stmts.collect(),
        }
    };
    blocks.iter().zip(entries).map(in_block).collect()
}

/// The blocks of `ir` with the slots it only spills values to as registers: those below the
/// stack pointer's entry value that it loads again, that it stores whole wherever it stores
/// at a constant distance, of which it hands out no address, and that lie past the stack
/// arguments of every call that names its own. An address of other bytes of the frame, and a
/// callee whose arguments are not known, are taken not to reach them.
pub fn spilled(ir: &FunctionIr) -> Option<Vec<Block>> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let narrow = vlk_arch::arch::pointer_bits(ir.isa) == 32;
    let entries = unwound_frame_addresses(&ir.code.blocks, sp, narrow, &ir.code.landing_pads)?;
    let mut found = Found::new();
    // Bytes that others may read.
    let mut shared: Vec<(i64, i64)> = Vec::new();
    let mut highest = 0;
    for (block, entry) in ir.code.blocks.iter().zip(&entries) {
        let mut state = entry.clone();
        for stmt in &block.stmts {
            // One at a distance not known is taken to go elsewhere.
            let _ = find(&Frame(&state, None), stmt, &mut found);
            let mut handed = |value: &Expr| {
                shared.extend(state.offset(value).map(|offset| (offset, offset + 1)));
            };
            match &stmt.kind {
                StmtKind::Assign { .. } => {}
                StmtKind::Store { value, .. } => handed(value),
                _ => stmt.operands().into_iter().for_each(&mut handed),
            }
            if let (Some(call), Some(&at)) = (stmt.call(), state.bases.get(&sp))
                && let Some(CallReach::Stack { past, .. }) =
                    call_reach(stmt, call.convention, |addr| Some(state.offset(addr)? - at))
            {
                shared.push((i64::MIN, at + past));
            }
            highest = highest.max(highest_register(stmt));
            state.step(stmt, sp)?;
        }
    }
    let loaded: BTreeSet<i64> = found
        .iter()
        .filter(|(_, (loaded, _))| *loaded)
        .map(|(&(offset, _), _)| offset)
        .collect();
    let slots: Vec<Slot> = found
        .keys()
        .filter(|&&(offset, width)| {
            loaded.contains(&offset)
                && is_slot(&found, (offset, width), ir.big_endian)
                && shared
                    .iter()
                    .all(|&(start, end)| end <= offset || offset + i64::from(width) <= start)
        })
        .zip(highest.checked_add(1)?..)
        .map(|(&(offset, width), register)| Slot {
            register,
            offset,
            width,
        })
        .collect();
    if slots
        .last()
        .is_some_and(|slot| super::poison::is(slot.register))
    {
        return None;
    }
    Some(in_registers(
        &ir.code.blocks,
        &entries,
        (None, sp),
        &slots,
        ir.big_endian,
    ))
}

/// The highest register `stmt` names.
fn highest_register(stmt: &Stmt) -> RegisterIndex {
    let mut named = BTreeSet::new();
    for expr in stmt.operands() {
        registers_read(expr, &mut named);
    }
    vlk_ir::ir::visit::for_each_write(stmt, |register| {
        named.insert(register);
    });
    named.last().copied().unwrap_or(0)
}

/// The slots a call may write, from the stack pointer `at` past its value on entry, where
/// known: those `call_reach` gives, or every slot. With each, whether the call may write all
/// its bytes.
pub fn written(slots: &[Slot], reach: CallReach, at: Option<i64>) -> Vec<(&Slot, bool)> {
    let kept = |byte: i64| {
        at.and_then(|at| {
            let start = byte.checked_sub(at)?;
            reach.keeps(start, start.saturating_add(1))
        }) == Some(true)
    };
    slots
        .iter()
        .filter_map(|slot| {
            let mut bytes = slot.offset..slot.offset + i64::from(slot.width);
            (!bytes.clone().all(kept)).then(|| (slot, !bytes.any(kept)))
        })
        .collect()
}
