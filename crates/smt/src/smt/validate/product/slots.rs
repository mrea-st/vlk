//! The bytes of a frame no address escapes from, which each side keeps apart from the
//! other's and from all other memory, as registers of their own.
//!
//! An access is private to its side when that side hands out no address in its frame
//! ([`super::facts::frame_private`]), the access's address is a frame base plus a constant
//! ([`vlk_ir::ir::memory::FrameAddresses::offset`]), and every byte it reaches lies below
//! the stack pointer's value on entry, or where the convention has the caller leave room
//! for the function to keep its register arguments. Nothing but the function then reaches those bytes,
//! and a callee only from its own stack pointer, as far as [`call_reach`] says. Each slot,
//! the bytes such accesses reach, is a register both sides have: a store to it assigns the
//! register and a load reads it, so that a pass that adds or removes such stores changes
//! only assignments, private to each side. The registers enter the function as the frame's
//! bytes do, alike on both sides.

use std::collections::{BTreeMap, BTreeSet};

use vlk_ir::ir::memory::{CallReach, FrameAddresses, call_reach, sp_offset};
use vlk_ir::ir::{Block, Expr, RegRef, Stmt, StmtKind};

use super::Application;
use super::facts::frame_private;
use super::run::observable;
use crate::smt::validate::registers_read;

/// A slot: its register, how far past the stack pointer's entry value it starts, and how
/// many bytes it holds.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Slot {
    pub register: u16,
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

/// Replaces the loads of slots in `expr` by their registers.
fn read(state: &Frame<'_>, expr: &mut Expr, slots: &[Slot]) {
    for child in vlk_ir::ir::visit::children_mut(expr) {
        read(state, child, slots);
    }
    if let Expr::Load {
        addr,
        width,
        signed,
    } = expr
        && let Some(Place::Slot(offset, _)) = place(state, addr, *width)
    {
        let slot = slots
            .iter()
            .find(|slot| slot.offset == offset)
            .expect("every access to a slot found");
        let value = Expr::reg(slot.register, slot.width * 8);
        *expr = if *signed {
            Expr::SignExtend {
                value: Box::new(value),
                width: slot.width,
            }
        } else {
            value
        };
    }
}

/// The application with each side's slots as registers, when both sides keep their frames
/// private and every access the function makes is a slot whole, a slot no access overlaps
/// otherwise, or memory past the frame.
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
    let [Some(old), Some(new)] = &application.frame_addresses else {
        return None;
    };
    let sides = [(&application.before, old), (&application.after, new)];
    let mut found = BTreeSet::new();
    let mut highest = 0;
    let mut reaches = [BTreeMap::new(), BTreeMap::new()];
    let mut calls_at = BTreeMap::new();
    for (side, ((blocks, entries), reaches)) in sides.into_iter().zip(&mut reaches).enumerate() {
        for (index, (block, entry)) in blocks.iter().zip(entries).enumerate() {
            let mut state = entry.clone();
            for (position, stmt) in block.stmts.iter().enumerate() {
                for access in accesses(&Frame(&state, spills), stmt) {
                    if let Place::Slot(offset, width) = access? {
                        found.insert((offset, width));
                    }
                }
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
                let mut read = BTreeSet::new();
                for expr in stmt.operands() {
                    registers_read(expr, &mut read);
                }
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    read.insert(register);
                });
                highest = highest.max(read.last().copied().unwrap_or(0));
                state.step(stmt, sp)?;
            }
        }
    }
    if found.is_empty() {
        return None;
    }
    // Each byte is in one slot at most, and a slot fits a register.
    let found: Vec<(i64, u8)> = found.into_iter().collect();
    if found.iter().any(|&(_, width)| width > 8)
        || found
            .windows(2)
            .any(|pair| pair[0].0 + i64::from(pair[0].1) > pair[1].0)
    {
        return None;
    }
    let base = highest.checked_add(1)?;
    let slots: Vec<Slot> = found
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
    let rewrite = |blocks: &[Block], entries: &[FrameAddresses]| -> Vec<Block> {
        blocks
            .iter()
            .zip(entries)
            .map(|(block, entry)| {
                let mut state = entry.clone();
                let stmts = block
                    .stmts
                    .iter()
                    .map(|stmt| {
                        let mut rewritten = stmt.clone();
                        for expr in rewritten.operands_mut() {
                            read(&Frame(&state, spills), expr, &slots);
                        }
                        if let Stmt {
                            at,
                            kind: StmtKind::Store { addr, value, width },
                        } = &rewritten
                            && let Some(Place::Slot(offset, _)) =
                                place(&Frame(&state, spills), addr, *width)
                        {
                            let slot = slots
                                .iter()
                                .find(|slot| slot.offset == offset)
                                .expect("every access to a slot found");
                            rewritten = Stmt {
                                at: *at,
                                kind: StmtKind::Assign {
                                    dest: RegRef {
                                        index: slot.register,
                                        width: slot.width * 8,
                                    },
                                    value: value.clone(),
                                },
                            };
                        }
                        let _ = state.step(stmt, sp);
                        rewritten
                    })
                    .collect();
                Block {
                    start: block.start,
                    stmts,
                }
            })
            .collect()
    };
    Some(Application {
        before: rewrite(&application.before, old),
        after: rewrite(&application.after, new),
        separated: Some(Separated {
            slots,
            reaches,
            calls_at,
        }),
        ..application.clone()
    })
}

/// The slots a call may write, from the stack pointer `at` past its value on entry, where
/// known: those `call_reach` gives, or every slot.
pub fn written(slots: &[Slot], reach: CallReach, at: Option<i64>) -> Vec<&Slot> {
    slots
        .iter()
        .filter(|slot| {
            at.and_then(|at| {
                let start = slot.offset.checked_sub(at)?;
                reach.keeps(start, start.saturating_add(i64::from(slot.width)))
            }) != Some(true)
        })
        .collect()
}
