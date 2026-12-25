use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashMap;
use vlk_ir::ir::cfg::Place;
use vlk_ir::ir::frame::{Displacements, Frame};
use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};

use super::FrameAccess;
use crate::observer::ArgumentReach;

/// What is known of the bytes that start at a frame offset.
#[derive(Default)]
struct Slot {
    widest: u8,
    widths: Vec<u8>,
    buffer: bool,
    indexed: bool,
    /// The address is taken with no index added.
    whole: bool,
    saved: bool,
}

/// The frame offsets the function accesses, takes the address of or saves a register at.
pub(super) struct Slots(BTreeMap<i64, Slot>);

impl Slots {
    pub fn of(accesses: &[FrameAccess], saved: &[i64]) -> Self {
        let mut slots: BTreeMap<i64, Slot> = BTreeMap::new();
        for (slot, _, width, signed) in accesses {
            let Some(slot) = slot else { continue };
            let slot = slots.entry(*slot).or_default();
            slot.widest = slot.widest.max(*width);
            if *width == 0 {
                slot.buffer = true;
                slot.indexed |= *signed == Some(false);
                slot.whole |= signed.is_none();
            } else if !slot.widths.contains(width) {
                slot.widths.push(*width);
            }
        }
        for saved in saved {
            slots.entry(*saved).or_default().saved = true;
        }
        Self(slots)
    }

    pub fn accessed_in(&self, start: i64, end: i64) -> bool {
        self.0.range(start..end).any(|(_, slot)| slot.accessed())
    }

    /// The highest slot above `slot` and below `end` whose address is taken whole.
    pub fn last_between(&self, slot: i64, end: i64) -> Option<i64> {
        self.0
            .range(..end.min(0))
            .rev()
            .take_while(|(at, _)| **at > slot)
            .find(|(_, slot)| slot.whole)
            .map(|(at, _)| *at)
    }

    pub fn lowest(&self) -> Option<i64> {
        self.0
            .iter()
            .find(|(_, slot)| slot.accessed())
            .map(|(at, _)| *at)
    }

    /// Where the buffer at `slot` ends. A slot above is an element of it when it is a whole
    /// number of elements away and accessed at the element's width, or 4, 8 or 16 bytes at
    /// a time as an initializer is copied. Another slot, a buffer, a saved register or the
    /// frame's top ends it; an indexed buffer does not where `crossing`.
    pub fn end(&self, slot: i64, element: Option<u8>, crossing: bool) -> i64 {
        if slot >= 0 {
            return 0;
        }
        self.0
            .range((Bound::Excluded(slot), Bound::Excluded(0)))
            .find(|(at, other)| other.bounds(crossing) || other.foreign(slot, **at, element))
            .map_or(0, |(at, _)| *at)
    }

    /// Where the object at `slot` ends for whoever is handed its address. A saved register
    /// ends it, and so does another address `handed` out by itself, except where all up to
    /// there may be the elements of one array.
    pub fn handed_end(&self, slot: i64, handed: &BTreeSet<i64>) -> i64 {
        let element = self.0.get(&slot).map_or(0, |at| at.widest);
        let mut next = slot.checked_add(element.into()).filter(|_| element > 0);
        self.0
            .range((Bound::Excluded(slot), Bound::Excluded(0)))
            .find(|(at, other)| {
                next = next
                    .filter(|next| next == *at && other.widest == element)
                    .and_then(|next| next.checked_add(element.into()));
                other.saved || next.is_none() && handed.contains(at)
            })
            .map_or(0, |(at, _)| *at)
    }

    /// Whether an index added to `slot` may stay in an object that starts there: its address
    /// is taken whole, and it has room for more than a scalar.
    pub fn names_object(&self, slot: i64) -> bool {
        self.0.get(&slot).is_some_and(|at| at.whole)
            && self.end(slot, None, false).saturating_sub(slot) > 8
    }

    /// The nearest slots below and above `slot` whose address is taken whole, with no
    /// saved register between. One with room for a scalar alone is no array the index is
    /// in: the next with more is taken instead, where there is one.
    pub fn beside(&self, slot: i64) -> (Option<i64>, Option<i64>) {
        let nearest = |slots: &mut dyn Iterator<Item = (&i64, &Slot)>| {
            let mut first = None;
            for (at, _) in slots
                .take_while(|(_, slot)| !slot.saved)
                .filter(|(_, slot)| slot.whole)
            {
                if self.names_object(*at) {
                    return Some(*at);
                }
                first = first.or(Some(*at));
            }
            first
        };
        (
            nearest(&mut self.0.range(..slot).rev()),
            nearest(&mut self.0.range((Bound::Excluded(slot), Bound::Excluded(0)))),
        )
    }

    /// Where an indexed buffer at `slot` starts, whose index may be negative: the slots
    /// below are taken as [`Slots::end`] takes those above. A buffer below that is not
    /// indexed already reaches up here.
    pub fn start(&self, slot: i64, element: Option<u8>, bottom: i64) -> Option<i64> {
        if bottom >= slot {
            return None;
        }
        for (at, other) in self.0.range(bottom..slot).rev() {
            if !other.saved && other.bounds(true) {
                return None;
            }
            if other.saved || other.foreign(slot, *at, element) {
                let bytes = if other.accessed() {
                    i64::from(other.widest).max(1)
                } else {
                    8
                };
                let end = at.saturating_add(bytes);
                return (end < slot).then_some(end);
            }
        }
        Some(bottom)
    }
}

impl Slot {
    fn accessed(&self) -> bool {
        self.buffer || self.widest > 0
    }

    fn bounds(&self, crossing: bool) -> bool {
        self.saved || self.buffer && !(crossing && self.indexed)
    }

    /// Whether the slot at `at` is no element of the buffer at `buffer`, as far as the size
    /// of its elements is known.
    fn foreign(&self, buffer: i64, at: i64, element: Option<u8>) -> bool {
        let Some(element) = element.filter(|element| *element > 0) else {
            return false;
        };
        !at.abs_diff(buffer).is_multiple_of(u64::from(element))
            || self.widths.iter().any(|width| {
                *width > element && !(matches!(width, 4 | 8 | 16) && width % element == 0)
            })
    }
}

/// The lowest the stack pointer goes in the function: below it nothing is
/// the frame's.
pub(super) fn lowest_frame(frames: &Displacements) -> i64 {
    frames
        .iter()
        .flatten()
        .flatten()
        .copied()
        .min()
        .unwrap_or(0)
        .min(0)
}

/// The bytes a call writes at the result address it passes last, to a
/// callee returning a structure in memory: those of the structure it defines.
fn returned_bytes(ir: &FunctionIr, stmt: &Stmt) -> Option<i64> {
    let StmtKind::Call(Call {
        target: Some(target),
        through: None,
        convention,
        ..
    }) = &stmt.kind
    else {
        return None;
    };
    let result = ir
        .callee_composite(*target)?
        .abi
        .as_ref()
        .ok()?
        .result
        .as_ref()?;
    let vlk_types::types::Passing::Indirect {
        pointer: vlk_types::types::AbiLocation::Register(register),
        ..
    } = result.passing
    else {
        return None;
    };
    if convention.indirect_result() != Some(register) {
        return None;
    }
    i64::try_from(result.defined_bytes()).ok()
}

/// The arguments of calls through which a known number of bytes is reached.
pub(super) type Bounded = rustc_hash::FxHashSet<(Place, usize)>;

/// Where each frame buffer passed to a call ends, by its start, and the bytes
/// calls reach through arguments as their callees' declarations say. One whose reach is
/// not known ends at `end_of` its start.
pub(super) fn buffer_extents(
    ir: &FunctionIr,
    frame: &Frame,
    call_names: &dyn Fn(&Stmt) -> Option<String>,
    end_of: &dyn Fn(i64) -> i64,
) -> (FxHashMap<i64, i64>, Vec<ArgumentReach>, Bounded) {
    let mut extents = FxHashMap::default();
    let mut reaches = Vec::new();
    let mut bounded = Bounded::default();
    // A frame address kept in a frame slot reaches a call that takes the
    // slot's value, loaded directly or through a register, as far as one
    // passed directly does.
    let mut kept: FxHashMap<i64, Vec<i64>> = FxHashMap::default();
    frame.visit(&ir.code.blocks, |state, _, stmt| {
        if let StmtKind::Store { addr, value, .. } = &stmt.kind
            && let Some(slot) = state.stack(addr)
            && let Some(address) = state.stack(value)
        {
            kept.entry(slot).or_default().push(address);
        }
    });
    for (block, code) in ir.code.blocks.iter().enumerate() {
        let Some(mut state) = frame.entry(block).cloned() else {
            continue;
        };
        let mut loaded: FxHashMap<RegisterIndex, i64> = FxHashMap::default();
        for (position, stmt) in code.stmts.iter().enumerate() {
            if let Stmt {
                at,
                kind:
                    StmtKind::Call(Call {
                        args: Some(args), ..
                    }),
            } = stmt
            {
                let name = call_names(stmt);
                let buffer = name
                    .as_deref()
                    .and_then(vlk_prototypes::prototypes::effects::lookup)
                    .and_then(|effects| effects.buffer.as_ref());
                let size = buffer.and_then(|buffer| match args.get(buffer.size_argument) {
                    Some(Expr::Const(size, _)) => i64::try_from(*size).ok(),
                    _ => None,
                });
                let returned = returned_bytes(ir, stmt);
                for (index, arg) in args.iter().enumerate() {
                    let reach = match (size, returned) {
                        (_, Some(bytes)) if index + 1 == args.len() => Some(bytes),
                        (Some(size), _)
                            if buffer.is_some_and(|buffer| buffer.arguments.contains(&index)) =>
                        {
                            Some(size)
                        }
                        _ => None,
                    };
                    if reach.is_some() {
                        bounded.insert((Place { block, position }, index));
                    }
                    if let (Some(at), Some(bytes)) = (at, reach)
                        && let Ok(bytes) = u64::try_from(bytes)
                    {
                        reaches.push(ArgumentReach {
                            at: *at,
                            argument: index,
                            bytes,
                        });
                    }
                    let holder = match arg {
                        Expr::Load { addr, .. } => state.stack(addr),
                        Expr::Reg { index, .. } => loaded.get(index).copied(),
                        _ => None,
                    };
                    let buffers = match state.stack(arg) {
                        Some(slot) => vec![slot],
                        None => holder
                            .and_then(|holder| kept.get(&holder).cloned())
                            .unwrap_or_default(),
                    };
                    for slot in buffers {
                        if slot >= 0 {
                            continue;
                        }
                        let end = match reach {
                            Some(bytes) => slot.checked_add(bytes).filter(|end| *end <= 0),
                            None => Some(end_of(slot)),
                        };
                        if let Some(end) = end {
                            extents
                                .entry(slot)
                                .and_modify(|old: &mut i64| *old = (*old).max(end))
                                .or_insert(end);
                        }
                    }
                }
            }
            let holder = match &stmt.kind {
                StmtKind::Assign {
                    value: Expr::Load { addr, .. },
                    ..
                } => state.stack(addr),
                _ => None,
            };
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                loaded.remove(&register);
            });
            if let (
                Stmt {
                    kind: StmtKind::Assign { dest, .. },
                    ..
                },
                Some(holder),
            ) = (stmt, holder)
            {
                loaded.insert(dest.index, holder);
            }
            state.step(Place { block, position }, stmt);
        }
    }
    (extents, reaches, bounded)
}
