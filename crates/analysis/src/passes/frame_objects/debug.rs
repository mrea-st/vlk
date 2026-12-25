use rustc_hash::FxHashMap;
use vlk_ir::ir::FunctionIr;
use vlk_types::types::{CType, DebugLocal};

use super::{Object, scalar_storage_size};

fn supported(ir: &FunctionIr, var: &DebugLocal) -> bool {
    match &var.ty {
        CType::Array(element) => scalar_storage_size(element, ir.isa).is_some_and(|size| {
            var.size.is_multiple_of(u64::from(size)) && !matches!(element.as_ref(), CType::Array(_))
        }),
        CType::Named(name) if name.starts_with("struct ") || name.starts_with("union ") => {
            ir.types.definitions.iter().any(|def| {
                def.name == *name
                    && !def.fields.is_empty()
                    && def.size == var.size
                    && ir.declaration.convention.stack_slot_bytes() == 8
                    && def.laid_out_for(ir.declaration.convention)
            })
        }
        ty => {
            scalar_storage_size(ty, ir.isa).is_some_and(|size| u64::from(size) == var.size)
                && !ty.is_bool()
                && !ty.is_plain_char()
        }
    }
}

/// The debug locals the frame can hold: of a supported type, overlapping no other.
pub fn candidates(ir: &FunctionIr) -> Vec<&DebugLocal> {
    ir.frame
        .debug_locals
        .iter()
        .filter(|var| {
            if !supported(ir, var) {
                return false;
            }
            let Some(end) = i64::try_from(var.size)
                .ok()
                .and_then(|size| var.slot.checked_add(size))
            else {
                return false;
            };
            !ir.frame.debug_locals.iter().any(|other| {
                !std::ptr::eq(*var, other)
                    && other.slot < end
                    && i128::from(other.slot) + i128::from(other.size) > i128::from(var.slot)
            })
        })
        .collect()
}

/// Where each debug local the frame can hold starts and ends.
pub(super) fn ranges(ir: &FunctionIr) -> Vec<(i64, i64)> {
    candidates(ir)
        .into_iter()
        .filter_map(|var| {
            let size = i64::try_from(var.size).ok()?;
            Some((var.slot, var.slot.checked_add(size)?))
        })
        .collect()
}

fn aggregate(var: &DebugLocal) -> bool {
    matches!(var.ty, CType::Array(_))
        || matches!(&var.ty, CType::Named(name) if name.starts_with("struct ") || name.starts_with("union "))
}

/// Where each array, structure and union among them starts, with its size.
pub(super) fn aggregates(ir: &FunctionIr) -> FxHashMap<i64, i64> {
    candidates(ir)
        .into_iter()
        .filter(|var| aggregate(var))
        .filter_map(|var| Some((var.slot, i64::try_from(var.size).ok()?)))
        .collect()
}

/// Widens an accessed slot to the aggregate a debug local declares there.
pub(super) fn extend(ir: &FunctionIr, slots: &mut FxHashMap<i64, Object>) {
    for var in candidates(ir) {
        if !aggregate(var) {
            continue;
        }
        let Ok(size) = i64::try_from(var.size) else {
            continue;
        };
        let Some(end) = var.slot.checked_add(size) else {
            continue;
        };
        if slots.values().any(|local| {
            let local_end = local
                .slot
                .saturating_add(local.size.max(i64::from(local.width)));
            local.slot < end && local_end > var.slot && (local.slot < var.slot || local_end > end)
        }) {
            continue;
        }
        if !slots.keys().any(|slot| *slot >= var.slot && *slot < end) {
            continue;
        }
        slots
            .entry(var.slot)
            .or_insert_with(|| Object {
                slot: var.slot,
                width: 1,
                size: 0,
                signed: false,
            })
            .size = size;
    }
}
