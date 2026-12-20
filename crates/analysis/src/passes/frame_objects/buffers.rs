use rustc_hash::FxHashMap;
use vlk_ir::ir::{ArgumentReach, Expr, FunctionIr, Stmt};

use super::{FrameAccess, frame_after};

/// Slots below are its own elements as `indexed_end` takes those above, down to a saved
/// register, a non-element slot or the frame bottom. A buffer below already reaches up
/// here unless it is in `crossed`.
pub(super) fn indexed_start(
    slot: i64,
    element: Option<u8>,
    accesses: &[FrameAccess],
    buffers: &rustc_hash::FxHashSet<i64>,
    crossed: &rustc_hash::FxHashSet<i64>,
    saved: &[i64],
    bottom: i64,
) -> Option<i64> {
    let mut below: Vec<i64> = accesses
        .iter()
        .filter_map(|(other, ..)| *other)
        .chain(saved.iter().copied())
        .filter(|other| *other < slot && *other >= bottom)
        .collect();
    below.sort_unstable_by(|a, b| b.cmp(a));
    below.dedup();
    let mut start = bottom;
    for other in below {
        let end = accesses
            .iter()
            .filter(|(at, ..)| *at == Some(other))
            .map(|(_, _, width, _)| other.saturating_add(i64::from(*width).max(1)))
            .max()
            .unwrap_or_else(|| other.saturating_add(8))
            .min(slot);
        if saved.contains(&other) {
            start = end;
            break;
        }
        if buffers.contains(&other) && !crossed.contains(&other) {
            return None;
        }
        let Some(element) = element.filter(|element| *element > 0) else {
            continue;
        };
        let element = i64::from(element);
        let foreign = (slot - other) % element != 0
            || accesses.iter().any(|(at, _, width, _)| {
                *at == Some(other)
                    && *width != 0
                    && i64::from(*width) > element
                    && !(matches!(width, 4 | 8 | 16) && i64::from(*width) % element == 0)
            });
        if foreign {
            start = end;
            break;
        }
    }
    (start < slot).then_some(start)
}

/// The lowest the stack pointer goes in the function: below it nothing is
/// the frame's.
pub(super) fn lowest_frame(ir: &FunctionIr, frames: &[Option<i64>], sp: u16) -> i64 {
    let mut bottom = 0;
    for (position, block) in ir.blocks.iter().enumerate() {
        let mut frame = frames.get(position).copied().flatten();
        for stmt in &block.stmts {
            if let Some(frame) = frame {
                bottom = frame.min(bottom);
            }
            frame = frame_after(stmt, frame, sp);
        }
        if let Some(frame) = frame {
            bottom = frame.min(bottom);
        }
    }
    bottom
}

/// A slot above a whole number of elements away, accessed only at the element width or
/// 4, 8 or 16 bytes at a time as an initializer is copied, is an element. Another slot,
/// buffer, a `saved` slot or the frame top ends it; one in `crossed` does not.
pub(super) fn indexed_end(
    slot: i64,
    element: Option<u8>,
    accesses: &[FrameAccess],
    buffers: &rustc_hash::FxHashSet<i64>,
    crossed: &rustc_hash::FxHashSet<i64>,
    saved: &[i64],
) -> i64 {
    let mut above: Vec<i64> = accesses
        .iter()
        .filter_map(|(other, ..)| *other)
        .chain(saved.iter().copied())
        .filter(|other| *other > slot && *other < 0)
        .collect();
    above.sort_unstable();
    above.dedup();
    for other in above {
        if saved.contains(&other) {
            return other;
        }
        if buffers.contains(&other) && !crossed.contains(&other) {
            return other;
        }
        let Some(element) = element.filter(|element| *element > 0) else {
            continue;
        };
        let element = i64::from(element);
        let foreign = (other - slot) % element != 0
            || accesses.iter().any(|(at, _, width, _)| {
                *at == Some(other)
                    && *width != 0
                    && i64::from(*width) > element
                    && !(matches!(width, 4 | 8 | 16) && i64::from(*width) % element == 0)
            });
        if foreign {
            return other;
        }
    }
    0
}

/// The bytes a call writes at the result address it passes last, to a
/// callee returning a structure in memory: those of the structure it defines.
fn returned_bytes(ir: &FunctionIr, stmt: &Stmt) -> Option<i64> {
    let Stmt::Call {
        target: Some(target),
        through: None,
        convention,
        ..
    } = stmt
    else {
        return None;
    };
    let result = ir
        .callee_composites
        .get(target)?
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

/// Where each frame buffer passed to a call ends, by its start, and the bytes
/// calls reach through arguments as their callees' declarations say.
pub(super) fn buffer_extents(
    ir: &FunctionIr,
    sp: u16,
    call_names: &dyn Fn(&Stmt) -> Option<String>,
    accesses: &[FrameAccess],
) -> (FxHashMap<i64, i64>, Vec<ArgumentReach>) {
    use crate::passes::stack_origins::{origin, origins, transfer};
    let mut extents = FxHashMap::default();
    let mut reaches = Vec::new();
    if ir.blocks.is_empty() {
        return (extents, reaches);
    }
    let Some(entries) = origins(ir, &std::collections::BTreeMap::from([(sp, Some(0))])) else {
        return (extents, reaches);
    };
    // A frame address kept in a frame slot reaches a call that takes the
    // slot's value, loaded directly or through a register, as far as one
    // passed directly does.
    let mut kept: FxHashMap<i64, Vec<i64>> = FxHashMap::default();
    for (position, block) in ir.blocks.iter().enumerate() {
        let Some(mut state) = entries.get(position).cloned().flatten() else {
            continue;
        };
        for stmt in &block.stmts {
            if let Stmt::Store { addr, value, .. } = stmt
                && let Some(Some(slot)) = origin(addr, &state)
                && let Some(Some(address)) = origin(value, &state)
            {
                kept.entry(slot).or_default().push(address);
            }
            transfer(stmt, &mut state);
        }
    }
    for (position, block) in ir.blocks.iter().enumerate() {
        let Some(mut state) = entries.get(position).cloned().flatten() else {
            continue;
        };
        let mut loaded: FxHashMap<u16, i64> = FxHashMap::default();
        for stmt in &block.stmts {
            if let Stmt::Call {
                args: Some(args),
                at,
                ..
            } = stmt
            {
                let name = call_names(stmt);
                let name = name.as_deref().map(|name| name.trim_start_matches('_'));
                let buffer = name
                    .and_then(vlk_prototypes::prototypes::effects::lookup)
                    .and_then(|effects| effects.buffer.as_ref());
                let size = buffer.and_then(|buffer| match args.get(buffer.size_argument) {
                    Some(Expr::Const(size)) => i64::try_from(*size).ok(),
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
                        Expr::Load { addr, .. } => origin(addr, &state).flatten(),
                        Expr::Reg { index, .. } => loaded.get(index).copied(),
                        _ => None,
                    };
                    let slots = match origin(arg, &state) {
                        Some(Some(slot)) => vec![slot],
                        _ => holder
                            .and_then(|holder| kept.get(&holder).cloned())
                            .unwrap_or_default(),
                    };
                    for slot in slots {
                        if slot >= 0 {
                            continue;
                        }
                        let end = match reach {
                            Some(bytes) => slot.checked_add(bytes).filter(|end| *end <= 0),
                            None => {
                                let boundary = accesses
                                    .iter()
                                    .filter_map(|(offset, _, width, _)| {
                                        let Some(offset) = offset else { return None };
                                        (*offset > slot && *width == 0).then_some(*offset)
                                    })
                                    .chain(
                                        ir.saved_slots
                                            .iter()
                                            .copied()
                                            .filter(|saved| *saved > slot),
                                    )
                                    .min();
                                boundary.or(Some(0))
                            }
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
            let holder = match stmt {
                Stmt::Assign {
                    value: Expr::Load { addr, .. },
                    ..
                } => origin(addr, &state).flatten(),
                _ => None,
            };
            for register in vlk_ir::ir::visit::statement_writes(stmt) {
                loaded.remove(&register);
            }
            if let (Stmt::Assign { dest, .. }, Some(holder)) = (stmt, holder) {
                loaded.insert(dest.index, holder);
            }
            transfer(stmt, &mut state);
        }
    }
    (extents, reaches)
}
