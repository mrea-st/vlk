//! The objects a function's frame holds, as its accesses bound them: where
//! each starts and how many bytes it spans, and which accessed slots lie
//! inside a wider one. The printer names and types them; the checker holds
//! the accesses to them as [`place`] gives them.

mod accesses;
mod buffers;
mod debug;
mod ends;
mod indexed;
mod kept;
#[cfg(test)]
mod tests;

use crate::passes::frame_slots::Displacements;
pub use accesses::{FrameAccess, frame_accesses, frame_operands, offset_local, stack_arguments};
use buffers::{Slots, buffer_extents, lowest_frame};
pub use debug::candidates;
pub use ends::{End, end_parts, write_ends};

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::stack_pointer;
use vlk_ir::ir::frame::Frame;
use vlk_ir::ir::{Expr, FunctionIr, Stmt};
use vlk_types::types::CType;

/// A frame object: its first slot, the widest access there, the bytes it
/// spans when more than one access's, and whether a load reads it signed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Object {
    pub slot: i64,
    pub width: u8,
    pub size: i64,
    pub signed: bool,
}

/// The objects a frame holds as C declares them: an access that reaches an
/// object's bytes may reach no others, nor may a callee through its address.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FrameObjects {
    /// Each object's offset past the stack pointer's entry value and its
    /// size, in order of offset.
    pub objects: Vec<(i64, u64)>,
    /// The bytes calls reach through an argument, as their callees'
    /// declarations say.
    pub reaches: Vec<ArgumentReach>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArgumentReach {
    /// The call's instruction.
    pub at: u64,
    pub argument: usize,
    pub bytes: u64,
}

pub struct Layout {
    pub frames: Displacements,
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
    /// The addresses written as the end of an object rather than as the start of the next.
    pub ends: Vec<End>,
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

/// Gives the checker the objects `layout` places in the frame of `ir`, the
/// function it was found from.
pub fn place(ir: &FunctionIr, layout: &Layout) {
    super::placed("passes::frame_objects::place", ir, layout);
}

/// The frame objects of a function, with `call_names` the name of the function a
/// call reaches, whose buffer arguments bound the objects passed to it.
pub fn layout(
    ir: &FunctionIr,
    frames: Displacements,
    call_names: &dyn Fn(&Stmt) -> Option<String>,
) -> Layout {
    let sp = stack_pointer(ir.isa);
    let frames_ref = &frames;
    let (accesses, elements) = frame_accesses(ir, sp, frames_ref);
    let slots = Slots::of(&accesses, &ir.saved_slots);
    let spills = crate::passes::memory::spill_range(ir);
    let mut slot_names: FxHashMap<i64, Object> = FxHashMap::default();
    // The slots some load extends with zeros below 32 bits, or takes as a
    // buffer, and those some load extends with its sign.
    let mut zero_loads = rustc_hash::FxHashSet::default();
    let mut sign_loads = rustc_hash::FxHashSet::default();
    for (slot, _, width, signed) in &accesses {
        let Some(slot) = slot else {
            continue;
        };
        if !crate::passes::memory::private_slot(*slot, *width, spills) {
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
    let declared = debug::ranges(ir);
    let declared_end = |slot| {
        declared
            .iter()
            .find(|(start, end)| (*start..*end).contains(&slot))
            .map(|(_, end)| *end)
    };
    let end_of = |slot| declared_end(slot).unwrap_or_else(|| slots.end(slot, None, false));
    let frame = Frame::of(ir);
    let buffers: rustc_hash::FxHashSet<i64> = accesses
        .iter()
        .filter(|(_, _, width, _)| *width == 0)
        .filter_map(|(slot, ..)| *slot)
        .collect();
    let kept = (!buffers.is_empty()).then(|| kept::Solved::of(ir, &frame));
    let handed = kept.as_ref().map(kept::Solved::handed).unwrap_or_default();
    // An address handed out reaches no other object the debug information declares, nor into
    // or out of the registers a variadic function saves.
    let saves = if ir.variadic {
        crate::analysis::variadic::save_areas(ir)
    } else {
        Vec::new()
    };
    let bounds: Vec<i64> = declared
        .iter()
        .map(|(start, _)| *start)
        .chain(saves.iter().flat_map(|(start, end)| [*start, *end]))
        .collect();
    let handed_end = |slot: i64| {
        declared_end(slot).unwrap_or_else(|| {
            let next = bounds.iter().copied().filter(|bound| *bound > slot).min();
            slots.handed_end(slot, &handed).min(next.unwrap_or(0))
        })
    };
    // An index added to an address where no object starts may lead into any object above.
    let indexed_end = |slot: i64| {
        if declared_end(slot).is_some() || slots.names_object(slot) {
            return handed_end(slot);
        }
        let saved = saves.iter().map(|(start, _)| *start);
        let saved = saved.filter(|start| *start > slot).min().unwrap_or(0);
        slots.handed_end(slot, &Default::default()).min(saved)
    };
    let (extents, reaches, bounded) = buffer_extents(ir, &frame, call_names, &handed_end);
    // Buffers read at an index may reach one another, as the fields of an
    // array of records each indexed from their own address do.
    let indexed: rustc_hash::FxHashSet<i64> = accesses
        .iter()
        .filter(|(_, _, width, signed)| *width == 0 && *signed == Some(false))
        .filter_map(|(slot, ..)| *slot)
        .collect();
    let (indexed_extents, proved) = indexed::extents(ir, sp);
    // The constant in `&a[i - 1]` puts the base below the array, in `&a[i + 1]` past its
    // start: a base that no object is known to start at says nothing of which it is in.
    // The range of the index does where it is accessed there, but not for an address that
    // is only taken, to which more may be added.
    let unnamed = indexed.iter().copied().filter(|slot| {
        !slots.names_object(*slot)
            && !(proved.contains(slot) && elements.get(slot).copied().flatten().is_some())
    });
    // A leaf function may use the bytes below the stack pointer, too.
    let bottom = lowest_frame(frames_ref)
        .min(ir.frame_bottom)
        .min(slots.lowest().unwrap_or(0));
    let mut merged_ranges: Vec<(i64, i64)> = ir
        .pointed_ranges
        .iter()
        .copied()
        .filter(|(start, end)| slot_names.keys().any(|slot| (*start..*end).contains(slot)))
        .collect();
    if let Some(kept) = &kept {
        for (start, end) in kept.ranges(&end_of, [&handed_end, &indexed_end], &bounded, &saves) {
            match slot_names.get_mut(&start) {
                // A slot reached only as it is accessed by name is no wider for it.
                Some(local) if end - start <= i64::from(local.width) => {}
                // The declared scalar holds the parts accessed on their own.
                Some(local)
                    if local.size == 0 && end - start <= 8 && declared.contains(&(start, end)) =>
                {
                    local.width = (end - start) as u8;
                }
                _ => merged_ranges.push((start, end)),
            }
        }
    }
    // A pointer into any object there passes the test, so C has them in one.
    merged_ranges.extend(indexed::tested(ir, sp, frames_ref));
    let argument_accesses = stack_arguments(ir, sp, frames_ref);
    let in_parameter = |slot: i64| {
        ir.stack_params.iter().any(|param| {
            slot.checked_sub(param.offset)
                .is_some_and(|within| within >= 0 && (within as u64) < param.size)
        })
    };
    let aggregates = debug::aggregates(ir);
    let (frame_pointer_indexed, offset) = if ir.variadic || buffers.is_empty() {
        Default::default()
    } else {
        indexed::offsets_frame_pointer(ir, &aggregates, sp, frames_ref)
    };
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
    let top = match spills {
        Some((0, end)) if ir.isa == vlk_base::target::Isa::Mips32 => end,
        _ => 0,
    };
    for (slot, _, width, signed) in &accesses {
        let Some(slot) = slot else { continue };
        if *slot >= top || *width != 0 {
            continue;
        }
        // An address taken as a value may reach anything up to the end of the local the
        // debug information declares there, another buffer or the top of the frame; in a
        // variadic function it may be the end of the register save area, which reaches
        // below it instead.
        let next = match signed {
            Some(false) if !aggregates.contains_key(slot) => {
                slots.end(*slot, elements.get(slot).copied().flatten(), true)
            }
            _ if !ir.variadic => end_of(*slot),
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
        let end = proven.unwrap_or(next);
        let end = end.max(indexed_extents.get(slot).copied().unwrap_or(end));
        if let Some(size) = end.checked_sub(*slot)
            && size >= i64::from(slot_names[slot].width)
            && (size > 8
                || *signed == Some(false)
                || proven.is_some() && declared_end(*slot) != Some(end))
            && size > 0
            && let Some(local) = slot_names.get_mut(slot)
        {
            local.size = size;
        }
        // An index may be negative too: it reaches down to the bytes below
        // as far as it reaches up, but not out of a declared object.
        if *signed == Some(false)
            && !aggregates.contains_key(slot)
            && let Some(start) = slots.start(*slot, elements.get(slot).copied().flatten(), bottom)
        {
            merged_ranges.push((start, end.max(slot.saturating_add(1))));
        }
    }
    // Where the constants of an indexed address add up to the start of one object, but the
    // code counts from another, the index may be in either. Where it counts from none, it
    // may be in one beside.
    let starts = |slot: i64| aggregates.contains_key(&slot) || slots.names_object(slot);
    let mut from_none = Vec::new();
    for (slot, anchor) in indexed::anchors(ir, sp, frames_ref) {
        if anchor == bottom || proved.contains(&slot) {
            continue;
        }
        let (low, high) = (slot.min(anchor), slot.max(anchor));
        if anchor < 0 && starts(anchor) {
            if high >= end_of(low) {
                merged_ranges.push((low, high.saturating_add(1)));
            }
        } else if starts(slot) {
            from_none.push(slot);
        }
    }
    let ends = |(start, size): (&i64, &i64)| (*start, start.saturating_add(*size));
    // A loop may count its index from one, and so from an element below the object.
    let object_end = |slot: i64| {
        aggregates
            .iter()
            .map(ends)
            .filter(|(start, end)| start.saturating_sub(16) < slot && slot < *end)
            .max()
            .map_or_else(|| end_of(slot), |(_, end)| end)
    };
    for (slot, reach) in indexed::outgrown(ir, sp, frames_ref, &object_end) {
        if let Some(last) = slots.last_between(slot, reach) {
            merged_ranges.push((slot, last.saturating_add(1)));
        }
    }
    // An index may be meant for a declared object that nothing else reaches, from the start
    // of its neighbour.
    // Where both are reached and nothing tells the index, it stays in the object it is added
    // to: `a[i]` and `b[i - 8]` are one instruction, and joining every pair would lose both.
    for (start, end) in aggregates.iter().map(ends) {
        let unproved = indexed.contains(&start) && !proved.contains(&start);
        if !unproved && !offset.contains(&start) {
            continue;
        }
        for (other, other_end) in aggregates.iter().map(ends) {
            let beside = (0..16).contains(&other.saturating_sub(end))
                || (0..16).contains(&start.saturating_sub(other_end));
            if beside && !slots.accessed_in(other, other_end) {
                merged_ranges.push((start.min(other), end.max(other_end)));
            }
        }
    }
    for slot in unnamed.chain(from_none) {
        let (below, above) = slots.beside(slot);
        if let Some(above) = above {
            merged_ranges.push((slot, above.saturating_add(1)));
        }
        if let Some(below) = below {
            merged_ranges.push((below, slot.saturating_add(1)));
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
        ends: Vec::new(),
    }
}

/// The bytes a scalar of the type takes in a frame slot on `isa`.
pub fn scalar_storage_size(ty: &CType, isa: vlk_base::target::Isa) -> Option<u8> {
    if ty.is_pointer() {
        Some(vlk_arch::arch::pointer_bytes(isa))
    } else if let Some(precision) = ty.precision() {
        Some(precision.bits() / 8)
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
    // A slot that lies within a wider local is part of it: as a local of its
    // own, the wider one would not see what is written there.
    let mut within = FxHashMap::default();
    let mut outer: Option<(i64, i64)> = None;
    for slot in ordered {
        let object = &slot_names[&slot];
        let size = object.size;
        let end = slot.saturating_add(size.max(i64::from(object.width)));
        match &mut outer {
            Some((start, outer_end)) if slot < *outer_end => {
                let local = slot_names.get_mut(start).expect("an object");
                if end > *outer_end || local.size > 0 || size > 0 {
                    *outer_end = end.max(*outer_end);
                    local.size = outer_end.saturating_sub(*start);
                }
                within.insert(slot, *start);
            }
            _ => outer = Some((slot, end)),
        }
    }
    within
}
