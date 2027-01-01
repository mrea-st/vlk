use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_analysis::passes::memory::{private_slot, spill_range};
use vlk_ir::ir::{Expr, FunctionIr, StmtKind};
use vlk_types::types::{CType, type_of};

use super::{Layout, Local, scalar_storage_size, stack_pointer};
use crate::render::places::{self, Key, ParameterRead, Part, Place, Places, Variable};

/// An address in the frame, or of what is accessed there.
pub(super) struct Access {
    pub(super) key: Key,
    pub(super) slot: Option<i64>,
    /// The bytes accessed, none where only the address is taken.
    pub(super) width: u8,
    /// Whether the address is a register as it is.
    bare: bool,
}

impl Access {
    pub(super) fn all(ir: &FunctionIr, layout: &Layout) -> Vec<Self> {
        let sp = stack_pointer(ir.isa);
        layout
            .argument_accesses
            .iter()
            .filter_map(|(address, slot, width)| {
                Some(Self {
                    key: places::key(address, sp)?,
                    slot: *slot,
                    width: *width,
                    bare: matches!(address, Expr::Reg { .. }),
                })
            })
            .collect()
    }
}

/// What the body prints at each address that means one slot.
pub(super) fn places(
    ir: &FunctionIr,
    layout: &Layout,
    objects: &FxHashMap<i64, Local>,
    accesses: &[Access],
    meant: &FxHashMap<Key, i64>,
) -> Places {
    let slots = slots(ir, layout, objects, accesses);
    let read: FxHashSet<Key> = accesses
        .iter()
        .filter(|access| access.width != 0)
        .map(|access| access.key)
        .collect();
    let sp = stack_pointer(ir.isa);
    let handed: FxHashSet<Key> = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Call(call) => call.args.as_ref(),
            _ => None,
        })
        .flatten()
        .filter_map(|argument| places::key(argument, sp))
        .collect();
    // A stack pointer moved to a parameter goes on to what lies beside it, so an address
    // that is only taken is not that of the parameter alone, unless a call gets it.
    let named = |key: Key, slot: i64| {
        read.contains(&key) || handed.contains(&key) || !in_parameter(ir, slot)
    };
    let mut places = Places::default();
    // The value of the stack pointer names no variable, so one that it held before it
    // moved keeps its name.
    let accessed = accesses
        .iter()
        .filter(|access| access.width != 0 || !access.bare)
        .map(|access| (access.key, access.slot));
    for (key, slot) in places::slots_meant(accessed) {
        if let Some(place) = slots.get(&slot).filter(|_| named(key, slot)) {
            *places.at(key) = Place {
                variable: place.variable.clone(),
                parts: place.parts.clone(),
                ..Place::default()
            };
        }
    }
    for (key, slot) in meant {
        if let Some(place) = slots.get(slot).filter(|_| named(*key, *slot)) {
            *places.at(*key) = place.clone();
        }
    }
    for end in &layout.ends {
        let Some(local) = objects.get(&end.slot) else {
            continue;
        };
        let (address, target) = local.end(ir.isa);
        *places.end_at(end.start, end.size) = Place {
            address: Some(address.clone()),
            bound: Some(address),
            target,
            ..Place::default()
        };
    }
    places
}

fn in_parameter(ir: &FunctionIr, slot: i64) -> bool {
    ir.declaration.stack_params.iter().any(|param| {
        slot.checked_sub(param.offset)
            .is_some_and(|within| within >= 0 && (within as u64) < param.size)
    })
}

fn slots(
    ir: &FunctionIr,
    layout: &Layout,
    objects: &FxHashMap<i64, Local>,
    accesses: &[Access],
) -> FxHashMap<i64, Place> {
    let mut widths: FxHashMap<i64, BTreeSet<u8>> = FxHashMap::default();
    for access in accesses {
        if let Some(slot) = access.slot {
            widths.entry(slot).or_default().insert(access.width);
        }
    }
    let spills = spill_range(ir);
    let private: FxHashSet<i64> = layout
        .accesses
        .iter()
        .filter_map(|(slot, _, width, _)| slot.filter(|slot| private_slot(*slot, *width, spills)))
        .collect();
    widths
        .into_iter()
        .map(|(slot, mut widths)| {
            let taken = widths.remove(&0);
            let parameter = in_parameter(ir, slot);
            let mut place = if private.contains(&slot) && !parameter {
                in_object(slot, layout, objects)
            } else {
                Place::default()
            };
            // An address that no access has may lie inside an object, or, where nothing
            // starts there, one past it.
            if taken && !parameter && place.address.is_none() {
                place.bound = bound(slot, !widths.is_empty(), layout, objects);
                // Incoming variadic storage does not belong to the callee's frame object.
                if !ir.declaration.variadic || slot < 0 {
                    place.address.clone_from(&place.bound);
                }
            }
            place.parts = widths
                .iter()
                .filter_map(|width| parameter_part(ir, slot, *width))
                .collect();
            // Only the address of the parameter is taken.
            if widths.is_empty() {
                let param = ir
                    .declaration
                    .stack_params
                    .iter()
                    .find(|param| param.offset == slot);
                widths.extend(param.and_then(|param| scalar_storage_size(&param.ty, ir.isa)));
            }
            if let Some(variable) = parameter_variable(ir, slot, &widths, &place.parts) {
                place.variable = Some(variable);
            }
            (slot, place)
        })
        .collect()
}

/// The slot of a local, or one in it.
fn in_object(slot: i64, layout: &Layout, objects: &FxHashMap<i64, Local>) -> Place {
    let mut place = Place::default();
    let outer = layout.enclosing.get(&slot).copied().unwrap_or(slot);
    let Some(local) = objects.get(&outer) else {
        return place;
    };
    let from_start = |offset: i64| match offset {
        0 => format!("(uint8_t *)&{}", local.name),
        offset => format!("(uint8_t *)&{} + 0x{offset:x}", local.name),
    };
    let offset = slot.saturating_sub(local.slot);
    if outer == slot && local.size == 0 {
        place.variable = Some(Variable::of(local));
    } else {
        place.address = Some(local.byte_address(slot));
    }
    // An address names the field there, or the widest union member there, whose other
    // members of the same address are its views.
    if let Some(field) = local
        .fields
        .iter()
        .find(|field| field.slot == slot || field.views.iter().any(|view| view.slot == slot))
    {
        let views = || field.views.iter().filter(|view| view.slot == slot);
        let named = views().max_by_key(|view| view.width).unwrap_or(field);
        place.address = Some(format!("&{}", named.name));
        place.variable = Some(Variable {
            within: Some(outer),
            views: views()
                .filter(|view| view.width != named.width)
                .map(Variable::of)
                .collect(),
            ..Variable::of(named)
        });
    }
    // An index into a region with fields counts bytes from the region's first byte, not
    // from a field C would scale it by or bound it to.
    let indexed = layout.indexed.contains(&slot)
        || layout.frame_pointer_indexed && layout.buffers.contains(&slot);
    if indexed && !local.fields.is_empty() {
        place.address = Some(from_start(offset));
    }
    if local.size > 0 && offset >= 0 && offset < local.size {
        place.transfer = Some((from_start(offset), (local.size - offset) as u64));
    }
    if outer == slot
        && local.size > 0
        && let Some(ty) = &local.ty
        && ty.structure().is_some()
    {
        place.structure = Some((local.name.clone(), ty.clone()));
    }
    place
}

/// `slot` as bytes into the object it lies in, or past the object it ends.
fn bound(
    slot: i64,
    accessed: bool,
    layout: &Layout,
    objects: &FxHashMap<i64, Local>,
) -> Option<String> {
    let (_, local) = objects
        .values()
        .filter(|local| local.slot < 0 && slot <= layout.frame_end && local.slot <= slot)
        .filter_map(|local| {
            let end = local
                .slot
                .checked_add(local.size.max(i64::from(local.width)))?;
            let past = slot == end;
            let holds = slot < end && (local.size > 0 || local.slot < slot);
            (holds || past && !accessed).then_some((past, local))
        })
        .min_by_key(|(past, local)| (*past, local.slot))?;
    Some(local.byte_address(slot))
}

/// The parameter at `slot`, or the bytes of a structure passed there, where every access
/// of the slot is as wide.
fn parameter_variable(
    ir: &FunctionIr,
    slot: i64,
    widths: &BTreeSet<u8>,
    parts: &[Part],
) -> Option<Variable> {
    // A part of a scalar does not compete with the whole of it.
    let mut whole = widths
        .iter()
        .copied()
        .filter(|width| parts.iter().all(|part| part.width != *width));
    let width = whole.next().filter(|_| whole.next().is_none())?;
    if !matches!(width, 1 | 2 | 4 | 8) {
        return None;
    }
    let mut parameters = ir.declaration.stack_params.iter().filter(|param| {
        slot.checked_sub(param.offset).is_some_and(|within| {
            within >= 0
                && (within as u64)
                    .checked_add(u64::from(width))
                    .is_some_and(|end| end <= param.size)
        })
    });
    let param = parameters.next()?;
    if parameters.next().is_some() {
        return None;
    }
    let within = slot - param.offset;
    // A field of the structure the analysis made for the argument, as wide as the access.
    let field = ir
        .types
        .structures
        .iter()
        .find(|structure| param.ty.structure() == Some(structure.name.as_str()))
        .and_then(|structure| {
            let field = structure.fields.iter().find(|(offset, ty)| {
                i64::try_from(*offset).is_ok_and(|offset| offset == within)
                    && ty
                        .integer()
                        .is_some_and(|(bits, _)| bits == u32::from(width) * 8)
            });
            field.map(|(offset, ty)| (structure.member(*offset), ty))
        });
    // A pointer to a structure is a scalar; a `long double` is read by its words, as a
    // structure is.
    let aggregate = param.ty.record().is_some() || param.ty.is_long_double();
    let (name, ty) = if let Some((member, ty)) = field {
        (format!("{}.{member}", param.name), ty.clone())
    } else if aggregate && width == 1 {
        let name = format!("*((uint8_t *)&{} + 0x{within:x})", param.name);
        (name, CType::int(width, false))
    } else if aggregate {
        (
            part_of(&param.name, width, within),
            CType::int(width, false),
        )
    } else if scalar_storage_size(&param.ty, ir.isa) == Some(width) && within == 0 {
        (param.name.clone(), param.ty.clone())
    } else {
        return None;
    };
    Some(Variable::new(name, width, ty))
}

/// `width` bytes of the parameter `name`, `within` bytes into it.
pub(in crate::render) fn part_of(name: &str, width: u8, within: i64) -> String {
    format!(
        "*({} *)((uint8_t *)&{name} + 0x{within:x})",
        type_of(width, false)
    )
}

/// The `width` bytes at `slot` as a part of the scalar parameter they belong to.
fn parameter_part(ir: &FunctionIr, slot: i64, width: u8) -> Option<Part> {
    if !matches!(width, 1 | 2 | 4 | 8) {
        return None;
    }
    let mut found = ir.declaration.stack_params.iter().filter_map(|param| {
        let size = scalar_storage_size(&param.ty, ir.isa)?;
        let extent = param.size.min(u64::from(size));
        let within = slot.checked_sub(param.offset)?;
        let end = within.checked_add(i64::from(width))?;
        (within >= 0 && end <= extent as i64).then_some((param, within, size))
    });
    let (param, within, size) = found.next()?;
    if found.next().is_some() || (within == 0 && width == size) {
        return None;
    }
    // Extract bytes in the order memory holds them.
    let place = if ir.big_endian {
        i64::from(size) - within - i64::from(width)
    } else {
        within
    };
    Some(Part {
        width,
        address: format!("(uint8_t *)&{} + 0x{within:x}", param.name),
        read: param.ty.integer().map(|(_, signed)| ParameterRead {
            name: param.name.clone(),
            size,
            shift: place as u32 * 8,
            signed,
        }),
    })
}
