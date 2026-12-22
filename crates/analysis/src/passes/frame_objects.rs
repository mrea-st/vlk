//! The objects a function's frame holds, as its accesses bound them: where
//! each starts and how many bytes it spans, and which accessed slots lie
//! inside a wider one. The printer names and types them; the checker holds
//! the accesses to them as [`place`] records them.

mod accesses;
mod buffers;
mod debug;
mod indexed;
mod kept;
#[cfg(test)]
mod tests;

pub use accesses::{
    FrameAccess, frame_accesses, frame_after, frame_operands, offset_local, stack_arguments,
};
use buffers::{buffer_extents, indexed_end, indexed_start, lowest_frame};
pub use debug::candidates;

use std::collections::BTreeMap;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::stack_pointer;
use vlk_ir::ir::{ArgumentReach, Expr, FrameObjects, FunctionIr, Stmt};
use vlk_types::types::CType;

/// How far above a buffer's start another indexed place still counts as
/// inside it.
pub const BUFFER_REACH: i64 = 16;

/// A frame object: its first slot, the widest access there, the bytes it
/// spans when more than one access's, and whether a load reads it signed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Object {
    pub slot: i64,
    pub width: u8,
    pub size: i64,
    pub signed: bool,
}

pub struct Layout {
    /// The frame offset the stack pointer has on entry to each block.
    pub frames: Vec<Option<i64>>,
    pub accesses: Vec<FrameAccess>,
    /// Every address that may be a stack argument's, with its slot and
    /// the width accessed there.
    pub argument_accesses: Vec<(Expr, Option<i64>, u8)>,
    pub objects: FxHashMap<i64, Object>,
    /// The object each slot inside a wider one belongs to.
    pub enclosing: FxHashMap<i64, i64>,
    /// The slots whose address is taken as a value.
    pub buffers: FxHashSet<i64>,
    /// The buffers read at an index.
    pub indexed: FxHashSet<i64>,
    /// Whether an escaped frame pointer is offset by amounts no bound is
    /// proved for.
    pub frame_pointer_indexed: bool,
    /// Where the frame object an advancing pointer may reach ends.
    pub frame_end: i64,
    /// The bytes calls reach through arguments, as their callees'
    /// declarations say.
    pub reaches: Vec<ArgumentReach>,
}

impl Layout {
    /// The objects as the printer declares them, each slot inside a wider
    /// one part of it.
    #[must_use]
    pub fn placement(&self) -> FrameObjects {
        let mut objects: Vec<(i64, u64)> = self
            .objects
            .values()
            .filter(|object| !self.enclosing.contains_key(&object.slot))
            .map(|object| {
                (
                    object.slot,
                    object.size.max(i64::from(object.width)).unsigned_abs(),
                )
            })
            .collect();
        objects.sort_unstable();
        FrameObjects {
            objects,
            reaches: self.reaches.clone(),
        }
    }
}

/// Records the objects `layout` places in the frame of `ir`, the function
/// it was found from.
pub fn place(ir: &mut FunctionIr, layout: &Layout) {
    ir.frame_objects = layout.placement();
    super::recorded("passes::frame_objects::place", ir);
}

/// The frame objects of a function, with `objects` the ranges known to be
/// single objects already and `call_names` the name of the function a
/// call reaches, whose buffer arguments bound the objects passed to it.
pub fn layout(
    ir: &FunctionIr,
    frames: Vec<Option<i64>>,
    objects: &[(i64, i64)],
    call_names: &dyn Fn(&Stmt) -> Option<String>,
) -> Layout {
    let sp = stack_pointer(ir.isa);
    let frames_ref = &frames;
    let (accesses, elements) = frame_accesses(ir, sp, frames_ref);
    let mut slot_names: FxHashMap<i64, Object> = FxHashMap::default();
    // The slots some load extends with zeros below 32 bits, or takes as a
    // buffer, and those some load extends with its sign.
    let mut zero_loads = rustc_hash::FxHashSet::default();
    let mut sign_loads = rustc_hash::FxHashSet::default();
    for (slot, _, width, signed) in &accesses {
        let Some(slot) = slot else {
            continue;
        };
        if !crate::passes::memory::private_slot(
            *slot,
            *width,
            crate::passes::memory::spill_range(ir),
        ) {
            continue;
        }
        slot_names.entry(*slot).or_insert(Object {
            slot: *slot,
            width: 0,
            size: 0,
            signed: true,
        });
        if let Some(local) = slot_names.get_mut(slot) {
            local.width = local.width.max(*width);
            match signed {
                Some(true) => {
                    sign_loads.insert(*slot);
                }
                Some(false) if *width < 4 => {
                    zero_loads.insert(*slot);
                }
                _ => {}
            }
        }
    }
    debug::extend(ir, &mut slot_names);
    let origins = if ir.blocks.is_empty() {
        None
    } else {
        crate::passes::stack_origins::origins(ir, &BTreeMap::from([(sp, Some(0))]))
    };
    let (extents, reaches) = origins
        .as_deref()
        .map(|entries| buffer_extents(ir, entries, call_names, &accesses))
        .unwrap_or_default();
    let indexed_extents = indexed::extents(ir, sp);
    let buffers: rustc_hash::FxHashSet<i64> = accesses
        .iter()
        .filter(|(_, _, width, _)| *width == 0)
        .filter_map(|(slot, ..)| *slot)
        .collect();
    // Buffers read at an index may reach one another, as the fields of an
    // array of records each indexed from their own address do.
    let indexed: rustc_hash::FxHashSet<i64> = accesses
        .iter()
        .filter(|(_, _, width, signed)| *width == 0 && *signed == Some(false))
        .filter_map(|(slot, ..)| *slot)
        .collect();
    // A leaf function may use the bytes below the stack pointer, too.
    let bottom = accesses.iter().filter_map(|(slot, ..)| *slot).fold(
        lowest_frame(ir, frames_ref, sp).min(ir.frame_bottom),
        i64::min,
    );
    let mut merged_ranges: Vec<(i64, i64)> = objects.to_vec();
    if let Some(entries) = &origins {
        let end_of = |slot| {
            indexed_end(
                slot,
                None,
                &accesses,
                &buffers,
                &Default::default(),
                &ir.saved_slots,
            )
        };
        merged_ranges.extend(kept::ranges(ir, entries, &end_of).into_iter().filter(
            |(start, end)| {
                // A slot reached only as it is accessed by name is no wider for it.
                slot_names
                    .get(start)
                    .is_none_or(|local| end - start > i64::from(local.width))
            },
        ));
    }
    let argument_accesses = stack_arguments(ir, sp, frames_ref);
    let in_parameter = |slot: i64| {
        ir.stack_params.iter().any(|param| {
            slot.checked_sub(param.offset)
                .is_some_and(|within| within >= 0 && (within as u64) < param.size)
        })
    };
    let frame_pointer_indexed =
        !ir.variadic && !buffers.is_empty() && indexed::offsets_frame_pointer(ir, sp, frames_ref);
    let frame_end = if frame_pointer_indexed {
        // An induction pointer can advance past the last access before its
        // exit test. Keep such addresses in the same object as the frame.
        argument_accesses
            .iter()
            .filter_map(|(_, slot, width)| slot.filter(|_| *width == 0))
            .filter(|slot| {
                !argument_accesses
                    .iter()
                    .any(|(_, at, width)| at == &Some(*slot) && *width > 0)
                    && !in_parameter(*slot)
            })
            .max()
            .unwrap_or(0)
            .max(0)
    } else {
        0
    };
    if frame_pointer_indexed && bottom < 0 {
        // Separate slots do not establish separate objects when a pointer
        // reaches them at offsets whose bounds have not been proved.
        merged_ranges.push((bottom, frame_end));
    }
    // Where the function's own storage ends: on MIPS it takes in the
    // bytes the caller keeps for the arguments in registers.
    let top = match crate::passes::memory::spill_range(ir) {
        Some((0, end)) if ir.isa == vlk_base::target::Isa::Mips32 => end,
        _ => 0,
    };
    for (slot, _, width, signed) in &accesses {
        let Some(slot) = slot else { continue };
        if *slot >= top || *width != 0 {
            continue;
        }
        // An address taken as a value may reach anything up to another buffer or the
        // top of the frame; in a variadic function it may be the end of the register
        // save area, which reaches below it instead.
        let next = match signed {
            Some(false) => indexed_end(
                *slot,
                elements.get(slot).copied().flatten(),
                &accesses,
                &buffers,
                &indexed,
                &ir.saved_slots,
            ),
            _ if !ir.variadic => indexed_end(
                *slot,
                None,
                &accesses,
                &buffers,
                &Default::default(),
                &ir.saved_slots,
            ),
            _ => slot_names
                .keys()
                .copied()
                .filter(|next| next > slot)
                .min()
                .unwrap_or(0),
        };
        let proven = extents
            .iter()
            .filter(|(start, _)| **start >= *slot && (**start < next || **start == *slot))
            .map(|(_, end)| *end)
            .max();
        let end =
            if vlk_arch::arch::pointer_bytes(ir.isa) == 4 && proven.is_none() && signed.is_none() {
                // An escaping pointer can advance across other local objects.
                merged_ranges.push((bottom, top));
                top
            } else {
                proven.unwrap_or(next)
            };
        let end = end.max(indexed_extents.get(slot).copied().unwrap_or(end));
        if let Some(size) = end.checked_sub(*slot)
            && size >= i64::from(slot_names[slot].width)
            && (size > 8 || *signed == Some(false) || proven.is_some())
            && size > 0
            && let Some(local) = slot_names.get_mut(slot)
        {
            local.size = size;
        }
        // An index may be negative too: it reaches down to the bytes below
        // as far as it reaches up.
        if *signed == Some(false)
            && let Some(start) = indexed_start(
                *slot,
                elements.get(slot).copied().flatten(),
                &accesses,
                &buffers,
                &indexed,
                &ir.saved_slots,
                bottom,
            )
            && start < *slot
        {
            merged_ranges.push((start, end.max(slot.saturating_add(1))));
        }
    }
    for (start, end) in merged_ranges {
        let local = slot_names.entry(start).or_insert(Object {
            slot: start,
            width: 0,
            size: 0,
            signed: true,
        });
        local.size = local.size.max(end.saturating_sub(start));
    }
    let enclosing_slots = merge_overlapping_slots(&mut slot_names, &sign_loads, &zero_loads);
    Layout {
        frames,
        accesses,
        argument_accesses,
        objects: slot_names,
        enclosing: enclosing_slots,
        buffers,
        indexed,
        frame_pointer_indexed,
        frame_end,
        reaches,
    }
}

/// The bytes a scalar of the type takes in a frame slot on `isa`.
pub fn scalar_storage_size(ty: &CType, isa: vlk_base::target::Isa) -> Option<u8> {
    if ty.is_pointer() {
        Some(vlk_arch::arch::pointer_bytes(isa))
    } else if ty.is_sse_float() {
        Some(if ty.to_string().contains("double") {
            8
        } else {
            4
        })
    } else {
        ty.integer()
            .and_then(|(bits, _)| matches!(bits, 8 | 16 | 32 | 64).then_some((bits / 8) as u8))
    }
}

fn merge_overlapping_slots(
    slot_names: &mut FxHashMap<i64, Object>,
    sign_loads: &rustc_hash::FxHashSet<i64>,
    zero_loads: &rustc_hash::FxHashSet<i64>,
) -> FxHashMap<i64, i64> {
    // An untyped address still needs scalar storage when no extent is known.
    for local in slot_names.values_mut() {
        if local.width == 0 {
            local.width = if local.size > 0 { 1 } else { 8 };
        }
        // Only a load's extension says how the value is signed: one of 32
        // bits or fewer that no load extends with its sign is read whole
        // without one.
        local.signed = if local.width <= 4 {
            sign_loads.contains(&local.slot)
        } else {
            !zero_loads.contains(&local.slot)
        };
    }
    let mut ordered: Vec<_> = slot_names.keys().copied().collect();
    ordered.sort_unstable();
    let mut outer: Option<i64> = None;
    for slot in ordered {
        if let Some(start) = outer {
            let end = start.saturating_add(
                slot_names[&start]
                    .size
                    .max(i64::from(slot_names[&start].width)),
            );
            if slot < end {
                let next_end = slot.saturating_add(
                    slot_names[&slot]
                        .size
                        .max(i64::from(slot_names[&slot].width)),
                );
                if (next_end > end || slot_names[&start].size > 0 || slot_names[&slot].size > 0)
                    && let Some(local) = slot_names.get_mut(&start)
                {
                    local.size = end.max(next_end).saturating_sub(start);
                }
                continue;
            }
        }
        outer = Some(slot);
    }
    // A slot that lies within a wider local is part of it: as a local of its
    // own, the wider one would not see what is written there.
    let within: FxHashMap<i64, i64> = slot_names
        .keys()
        .filter_map(|inner| {
            let end = inner.saturating_add(
                slot_names[inner]
                    .size
                    .max(i64::from(slot_names[inner].width)),
            );
            slot_names
                .values()
                .filter(|outer| {
                    outer.slot < *inner
                        && end
                            <= outer
                                .slot
                                .saturating_add(outer.size.max(i64::from(outer.width)))
                })
                .map(|outer| outer.slot)
                .min()
                .map(|outer| (*inner, outer))
        })
        .collect();
    within
}
