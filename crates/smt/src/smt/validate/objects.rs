//! Checks the objects a function's frame is printed as against what the function
//! does: C lets an access to an object reach no other, so each access the frame
//! addresses place at a constant offset must lie inside the one object it reaches,
//! and so must the bytes a callee reaches through such an address. Taken as given:
//! a callee reaches as many bytes through an argument as its declaration says. What the
//! check cannot place leaves the function unchecked.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use vlk_ir::ir::memory::{FrameAddresses, unwound_frame_addresses};
use vlk_ir::ir::{BinOp, Block, Expr, FrameObjects, FunctionIr, RegRef, Stmt};

use super::expressions;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Holds,
    /// An access or a callee's reach outside the object it starts in, or across
    /// two.
    Refuted(String),
    /// The frame addresses are not followed through the function.
    Unchecked(&'static str),
}

/// Whether the accesses of `ir` keep to its frame objects.
#[must_use]
pub fn check(ir: &FunctionIr) -> Outcome {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let narrow = vlk_arch::arch::pointer_bytes(ir.isa) == 4;
    let Some(entries) = unwound_frame_addresses(&ir.blocks, sp, narrow, &ir.landing_pads) else {
        return Outcome::Unchecked("the frame addresses are not followed");
    };
    let mut kept = kept_addresses(ir, &entries, sp);
    if narrow {
        // Offsets of narrow addresses leave no room to tell the copies apart.
        for address in kept.values_mut() {
            *address = None;
        }
    }
    let known: Vec<(i64, i64)> = kept
        .iter()
        .filter_map(|(slot, address)| Some((*slot, (*address)?)))
        .collect();
    let (blocks, entries) = if known.is_empty() {
        (Cow::Borrowed(&ir.blocks), entries)
    } else {
        let blocks = with_kept_named(&ir.blocks, &entries, &known, sp);
        let Some(entries) = unwound_frame_addresses(&blocks, sp, narrow, &ir.landing_pads) else {
            return Outcome::Unchecked("the frame addresses are not followed");
        };
        (Cow::Owned(blocks), entries)
    };
    let objects = &ir.frame_objects;
    let mut passed_over = None;
    for (block, mut state) in blocks.iter().zip(entries) {
        for stmt in &block.stmts {
            if let Some(what) = outside(objects, &known, &state, stmt) {
                return Outcome::Refuted(format!("{what} in {stmt:?}"));
            }
            passed_over = passed_over
                .or_else(|| {
                    reads_unfollowed(&state, &kept, stmt)
                        .then_some("a frame address kept in the frame is not followed")
                })
                .or_else(|| unplaced(objects, &state, stmt));
            if state.step(stmt, sp).is_none() {
                return Outcome::Unchecked("the frame addresses are not followed");
            }
        }
    }
    passed_over.map_or(Outcome::Holds, Outcome::Unchecked)
}

/// The frame address each frame slot holds that is given one and nothing else by the
/// stores the frame addresses place; none for a slot given several, or one a callee
/// reaches.
fn kept_addresses(
    ir: &FunctionIr,
    entries: &[FrameAddresses],
    sp: u16,
) -> BTreeMap<i64, Option<i64>> {
    let mut stored: BTreeMap<i64, (u8, Vec<Option<i64>>)> = BTreeMap::new();
    let mut spans: Vec<(i64, i64)> = Vec::new();
    let mut reached: Vec<(i64, i64)> = Vec::new();
    for (block, state) in ir.blocks.iter().zip(entries) {
        let mut state = state.clone();
        for stmt in &block.stmts {
            if let Stmt::Store {
                addr, value, width, ..
            } = stmt
                && let Some(slot) = state.offset(addr)
            {
                let (widest, values) = stored.entry(slot).or_default();
                *widest = (*widest).max(*width);
                values.push(state.offset(value));
                spans.push((slot, slot.saturating_add(i64::from(*width))));
            }
            for (addr, bytes) in given(&ir.frame_objects, stmt) {
                if let Some(start) = state.offset(addr) {
                    reached.push((start, start.saturating_add_unsigned(bytes)));
                }
            }
            if state.step(stmt, sp).is_none() {
                return BTreeMap::new();
            }
        }
    }
    stored
        .into_iter()
        .filter(|(_, (_, values))| values.iter().any(Option::is_some))
        .map(|(slot, (width, values))| {
            let end = slot.saturating_add(i64::from(width));
            let clear = |(start, other): &(i64, i64)| *other <= slot || end <= *start;
            let alone =
                reached.iter().all(clear) && spans.iter().all(|span| span.0 == slot || clear(span));
            let one = values.iter().all(|value| *value == values[0]);
            (slot, values[0].filter(|_| alone && one))
        })
        .collect()
}

/// How far apart the addresses loaded from the slots of `known` are put, so that an
/// offset tells which of them it was computed from.
const APART: i64 = 1 << 40;

/// The place in the known addresses, from 1, of the one `offset` was computed from; 0 for
/// an address the function computes.
fn from_place(offset: i64) -> i64 {
    offset.saturating_add(APART / 2).div_euclid(APART)
}

/// `blocks` with each load of a slot of `known` read from a register of its own, which
/// the entry block sets to the address the slot holds, moved [`APART`] by its place.
fn with_kept_named(
    blocks: &[Block],
    entries: &[FrameAddresses],
    known: &[(i64, i64)],
    sp: u16,
) -> Vec<Block> {
    let mut used: BTreeSet<u16> = BTreeSet::from([sp]);
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        used.extend(vlk_ir::ir::visit::statement_writes(stmt));
        for expr in expressions(stmt) {
            registers(expr, &mut used);
        }
    }
    let named: BTreeMap<i64, (u16, i64)> = known
        .iter()
        .zip((0..=u16::MAX).rev().filter(|index| !used.contains(index)))
        .zip(1..)
        .map(|(((slot, address), register), place)| (*slot, (register, address + place * APART)))
        .collect();
    let mut blocks = blocks.to_vec();
    for (block, state) in blocks.iter_mut().zip(entries) {
        let mut state = state.clone();
        for stmt in &mut block.stmts {
            let before = state.clone();
            // Every statement was followed when `kept` was found.
            let _ = state.step(stmt, sp);
            if !vlk_ir::ir::visit::statement_writes_register(stmt, sp) {
                for expr in super::expressions_mut(stmt) {
                    name_loads(expr, &before, &named);
                }
            }
        }
    }
    if let Some(entry) = blocks.first_mut() {
        let assigned = named.values().map(|(register, address)| Stmt::Assign {
            dest: RegRef {
                index: *register,
                width: 64,
            },
            value: Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(*address as u64)),
            at: None,
        });
        entry.stmts.splice(0..0, assigned);
    }
    blocks
}

fn name_loads(expr: &mut Expr, state: &FrameAddresses, named: &BTreeMap<i64, (u16, i64)>) {
    if let Expr::Load { addr, width: 8, .. } = expr
        && let Some((register, _)) = state.offset(addr).and_then(|slot| named.get(&slot))
    {
        *expr = Expr::reg(*register, 64);
        return;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        name_loads(child, state, named);
    }
}

fn registers(expr: &Expr, found: &mut BTreeSet<u16>) {
    if let Expr::Reg { index, .. } = expr {
        found.insert(*index);
    }
    for child in vlk_ir::ir::visit::children(expr) {
        registers(child, found);
    }
}

/// Why what `stmt` reaches of the frame is not known, when it is not.
fn unplaced(objects: &FrameObjects, state: &FrameAddresses, stmt: &Stmt) -> Option<&'static str> {
    let mut reached = Vec::new();
    if let Stmt::Store { addr, width, .. } = stmt {
        reached.push((addr, u64::from(*width)));
    }
    for expr in expressions(stmt) {
        loads(expr, &mut reached);
    }
    for (addr, bytes) in reached {
        if let Some(offset) = state.offset(addr) {
            let offset = offset - from_place(offset) * APART;
            if offset < 0
                && !objects
                    .objects
                    .iter()
                    .any(|object| touches(object, offset, bytes))
            {
                return Some("an access to frame bytes that are in no object");
            }
        }
        if state.offset(addr).is_none() && !state.outside(addr) {
            return Some(if from_a_base(state, addr) {
                "an access at an offset from a frame address that is not constant"
            } else {
                "an access through a pointer that may be a frame address"
            });
        }
    }
    match stmt {
        Stmt::Store { addr, value, .. }
            if !state.outside(value) && state.offset(addr).is_none() =>
        {
            Some("a frame address is stored outside the frame")
        }
        Stmt::Call { args, at, .. } => args
            .iter()
            .flatten()
            .enumerate()
            .any(|(argument, arg)| {
                !state.outside(arg)
                    && (state.offset(arg).is_none()
                        || !objects
                            .reaches
                            .iter()
                            .any(|reach| Some(reach.at) == *at && reach.argument == argument))
            })
            .then_some("a callee is given a frame address with no known reach"),
        Stmt::Machine { inputs, .. } => inputs
            .iter()
            .any(|input| !state.outside(input))
            .then_some("a machine instruction is given a frame address"),
        _ => None,
    }
}

/// Whether `addr` computes with a register at a known place in the frame.
fn from_a_base(state: &FrameAddresses, addr: &Expr) -> bool {
    match addr {
        Expr::Reg { index, .. } => state.bases.contains_key(index),
        Expr::Load { .. } => false,
        _ => vlk_ir::ir::visit::children(addr)
            .into_iter()
            .any(|child| from_a_base(state, child)),
    }
}

/// Whether `stmt` loads a slot of `kept` whose address is not known.
fn reads_unfollowed(
    state: &FrameAddresses,
    kept: &BTreeMap<i64, Option<i64>>,
    stmt: &Stmt,
) -> bool {
    let mut read = Vec::new();
    for expr in expressions(stmt) {
        loads(expr, &mut read);
    }
    read.into_iter().any(|(addr, _)| {
        state
            .offset(addr)
            .is_some_and(|slot| kept.get(&slot) == Some(&None))
    })
}

/// What of `stmt` reaches past the object it starts in, with the frame as `state`
/// holds it before it.
fn outside(
    objects: &FrameObjects,
    known: &[(i64, i64)],
    state: &FrameAddresses,
    stmt: &Stmt,
) -> Option<String> {
    let mut reached: Vec<(&Expr, u64)> = Vec::new();
    if let Stmt::Store { addr, width, .. } = stmt {
        reached.push((addr, u64::from(*width)));
    }
    for expr in expressions(stmt) {
        loads(expr, &mut reached);
    }
    reached.extend(given(objects, stmt));
    reached.into_iter().find_map(|(addr, bytes)| {
        let offset = state.offset(addr)?;
        let place = from_place(offset);
        let offset = offset - place * APART;
        let from = usize::try_from(place - 1)
            .ok()
            .and_then(|place| known.get(place))
            .map(|(_, address)| *address);
        let apart = from.is_some_and(|from| {
            objects.objects.iter().any(|(start, size)| {
                let holds = |at: i64| {
                    (0..i128::from(*size)).contains(&(i128::from(at) - i128::from(*start)))
                };
                holds(from) && !holds(offset)
            })
        });
        (apart || !within(&objects.objects, offset, bytes))
            .then(|| format!("{bytes} bytes at frame offset {offset}"))
    })
}

/// The arguments a call reaches memory through, each with the bytes it reaches.
fn given<'s>(objects: &FrameObjects, stmt: &'s Stmt) -> Vec<(&'s Expr, u64)> {
    let Stmt::Call {
        at: Some(at),
        args: Some(args),
        ..
    } = stmt
    else {
        return Vec::new();
    };
    let reaches = objects.reaches.iter().filter(|reach| reach.at == *at);
    reaches
        .filter_map(|reach| Some((args.get(reach.argument)?, reach.bytes)))
        .collect()
}

fn loads<'e>(expr: &'e Expr, found: &mut Vec<(&'e Expr, u64)>) {
    if let Expr::Load { addr, width, .. } = expr {
        found.push((addr, u64::from(*width)));
    }
    for child in vlk_ir::ir::visit::children(expr) {
        loads(child, found);
    }
}

fn touches((start, size): &(i64, u64), offset: i64, bytes: u64) -> bool {
    let end = i128::from(offset) + i128::from(bytes.max(1));
    i128::from(*start) < end && i128::from(offset) < i128::from(*start) + i128::from(*size)
}

/// Whether the `bytes` at `offset` reach no object, or lie inside one.
fn within(objects: &[(i64, u64)], offset: i64, bytes: u64) -> bool {
    let end = i128::from(offset) + i128::from(bytes.max(1));
    let mut touched = objects
        .iter()
        .filter(|object| touches(object, offset, bytes));
    match (touched.next(), touched.next()) {
        (None, _) => true,
        (Some((start, size)), None) => {
            i128::from(*start) <= i128::from(offset)
                && end <= i128::from(*start) + i128::from(*size)
        }
        (Some(_), Some(_)) => false,
    }
}

#[cfg(test)]
mod tests;
