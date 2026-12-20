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
            ir.definitions.iter().any(|def| {
                def.name == *name
                    && !def.fields.is_empty()
                    && def.alignment.is_none_or(|alignment| alignment <= 16)
                    && def.size == var.size
                    && match ir.convention {
                        vlk_types::types::Convention::SysV => def
                            .compatible_profiles
                            .contains(&vlk_types::types::AbiProfile::SysV),
                        vlk_types::types::Convention::Win64 => def
                            .compatible_profiles
                            .contains(&vlk_types::types::AbiProfile::Win64),
                        vlk_types::types::Convention::Aapcs64 => def
                            .compatible_profiles
                            .contains(&vlk_types::types::AbiProfile::Aapcs64),
                        _ => false,
                    }
            })
        }
        ty => {
            scalar_storage_size(ty, ir.isa).is_some_and(|size| u64::from(size) == var.size)
                && !matches!(ty, CType::Named(name) if matches!(name.as_str(), "bool" | "_Bool" | "char"))
        }
    }
}

/// The debug locals the frame can hold: of a supported type, overlapping no other.
pub fn candidates(ir: &FunctionIr) -> Vec<&DebugLocal> {
    ir.debug_locals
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
            !ir.debug_locals.iter().any(|other| {
                !std::ptr::eq(*var, other)
                    && other.slot < end
                    && i128::from(other.slot) + i128::from(other.size) > i128::from(var.slot)
            })
        })
        .collect()
}

/// Widens an accessed slot to the aggregate a debug local declares there.
pub(super) fn extend(ir: &FunctionIr, slots: &mut FxHashMap<i64, Object>) {
    for var in candidates(ir) {
        let aggregate = matches!(var.ty, CType::Array(_))
            || matches!(&var.ty, CType::Named(name) if name.starts_with("struct ") || name.starts_with("union "));
        if !aggregate {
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
