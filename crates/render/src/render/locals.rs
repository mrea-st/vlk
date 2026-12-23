mod accesses;
mod argument_slots;
mod caller_arguments;
mod copies;
mod debug;
mod results;
mod returns;
mod storage;
mod values;

use accesses::build_regions;
pub(super) use argument_slots::ArgumentSlot;
pub(super) use caller_arguments::CallerArgument;
pub(super) use returns::fold as fold_returns;
use storage::{declaration_order, name_fields, name_storage, region_field, type_storage};
pub(super) use values::fold as fold_values;
pub(crate) use vlk_analysis::passes::frame_objects::offset_local;
use vlk_analysis::passes::frame_objects::{FrameAccess, frame_accesses, stack_arguments};
pub(super) use vlk_analysis::passes::frame_objects::{Layout, scalar_storage_size};

use rustc_hash::FxHashMap;
use vlk_arch::arch::stack_pointer;
use vlk_types::types::unions::MemberIndex;

use crate::render::expr::Ctx;
use crate::render::places::{self, Key, ParameterRead, Part, Places, Variable};
use vlk_analysis::analysis::slot_types::{SlotTypes, byte_pointer, char_pointer};
use vlk_ir::ir::frame::Frame;
use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::CType;
use vlk_types::types::type_of;

#[derive(Clone)]
pub(super) struct Local {
    pub(super) name: String,
    pub(super) slot: i64,
    pub(super) width: u8,
    pub(super) size: i64,
    pub(super) signed: bool,
    pub(super) ty: Option<CType>,
    pub(super) fields: Vec<Local>,
    /// For a field the overlapping accesses of a region share: its union's
    /// members, one per slot and width read or written there.
    pub(super) views: Vec<Local>,
}

impl Local {
    pub(super) fn named(&self) -> impl Iterator<Item = &Local> {
        std::iter::once(self)
            .chain(&self.fields)
            .chain(self.fields.iter().flat_map(|field| &field.views))
    }

    fn byte_address(&self, slot: i64) -> String {
        let offset = slot.saturating_sub(self.slot);
        if self.size > 0 && self.ty.is_some() {
            return if offset == 0 {
                format!("(uint8_t *)&{}", self.name)
            } else {
                format!("(uint8_t *)&{} + 0x{offset:x}", self.name)
            };
        }
        let mut start = 0;
        let mut gap = (self.size > 0 && self.fields.is_empty() && self.ty.is_none())
            .then_some(self.name.clone());
        for field in &self.fields {
            let field_offset = field.slot.saturating_sub(self.slot);
            if offset >= start && offset < field_offset {
                gap = Some(format!("{}.gap_{start:x}", self.name));
                break;
            }
            start = field_offset.saturating_add(i64::from(field.width));
        }
        if gap.is_none() && !self.fields.is_empty() && offset >= start && offset < self.size {
            gap = Some(format!("{}.gap_{start:x}", self.name));
        }
        let (base, delta) = match gap {
            Some(base) => (base, offset.saturating_sub(start)),
            None => (format!("(uint8_t *)&{}", self.name), offset),
        };
        if delta == 0 {
            base
        } else {
            format!("{base} + 0x{delta:x}")
        }
    }
}

#[derive(Clone)]
pub(crate) struct Locals {
    pub(super) places: Places,
    pub(super) declarations: Vec<Local>,
    pub(super) argument_slots: Vec<ArgumentSlot>,
    pub(super) caller_argument: Option<CallerArgument>,
}

impl Locals {
    pub(super) fn bind_register_tops(&mut self, ir: &FunctionIr) {
        let Some(saves) = vlk_analysis::analysis::variadic::register_saves(ir) else {
            return;
        };
        let mut starts = rustc_hash::FxHashSet::default();
        let mut ends = rustc_hash::FxHashSet::default();
        Frame::of(ir).visit(&ir.blocks, |state, at, stmt| {
            if saves.stores.contains(&(at.block, at.position))
                && let StmtKind::Store { addr, width, .. } = &stmt.kind
                && let Some(slot) = state.stack(addr)
                && let Some(end) = slot.checked_add(i64::from(*width))
            {
                starts.insert(slot);
                ends.insert(end);
            }
        });
        ends.retain(|end| !starts.contains(end));
        for local in &self.declarations {
            if local.size == 0 {
                continue;
            }
            let Some(end) = local.slot.checked_add(local.size) else {
                continue;
            };
            if !ends.contains(&end) {
                continue;
            }
            for next in self.declarations.iter().filter(|next| next.slot == end) {
                for place in self.places.values_mut() {
                    if place
                        .variable
                        .as_ref()
                        .is_some_and(|variable| variable.name == next.name)
                    {
                        place.address = Some(local.byte_address(end));
                    }
                }
            }
        }
    }
}

impl Locals {
    /// A byte pointer reloaded from a local that holds a char pointer is
    /// that char pointer.
    pub(super) fn type_char_reloads(
        &self,
        ir: &FunctionIr,
        variable_types: &mut std::collections::BTreeMap<u16, CType>,
    ) {
        Frame::of(ir).visit(&ir.blocks, |state, _, stmt| {
            if let StmtKind::Assign {
                dest,
                value: Expr::Load { addr, width: 8, .. },
                ..
            } = &stmt.kind
                && variable_types.get(&dest.index).is_some_and(byte_pointer)
                && let Some(slot) = state.stack(addr)
                && let Some(ty) = self
                    .declarations
                    .iter()
                    .find(|local| local.slot == slot)
                    .and_then(|local| local.ty.as_ref())
                    .filter(|ty| char_pointer(ty))
            {
                variable_types.insert(dest.index, ty.clone());
            }
        });
    }
}

/// Names frame slots in order of first use. Accesses to one slot
/// share the name even when the stack pointer moved between them; a rendered
/// address that maps to two different slots stays unnamed.
#[cfg(test)]
pub(crate) fn stack_locals(
    ir: &FunctionIr,
    frames: &[Option<i64>],
    variables: &std::collections::BTreeMap<u16, CType>,
    symbols: &super::Symbols,
) -> Locals {
    let roles = super::naming::roles::infer(ir, symbols);
    let layout =
        vlk_analysis::passes::frame_objects::layout(ir, frames.to_vec(), &[], &call_names(symbols));
    stack_locals_with_roles(ir, &layout, variables, symbols, &roles)
}

/// The name the program gives the function a call reaches.
pub(super) fn call_names(symbols: &super::Symbols) -> impl Fn(&Stmt) -> Option<String> + '_ {
    |stmt| {
        let StmtKind::Call(Call {
            target, through, ..
        }) = &stmt.kind
        else {
            return None;
        };
        match through {
            Some(Expr::Load { addr, width: 8, .. }) if let Expr::Const(slot) = addr.as_ref() => {
                symbols.import_name(slot).cloned()
            }
            None => target
                .and_then(|target| symbols.original_or_printed_function_name(target))
                .cloned(),
            _ => None,
        }
    }
}

fn slot_types(
    ir: &FunctionIr,
    frame: &Frame,
    variables: &std::collections::BTreeMap<u16, CType>,
    symbols: &super::Symbols,
) -> SlotTypes {
    vlk_analysis::analysis::slot_types::slot_types(ir, frame, variables, &|target| {
        Some(symbols.runtime_parameters.get(&target)?)
    })
}

/// The type of what is stored at each address that means one slot of the frame.
pub(super) fn stored_types(ir: &FunctionIr, symbols: &super::Symbols) -> FxHashMap<Key, CType> {
    let sp = stack_pointer(ir.isa);
    let frame = Frame::of(ir);
    let mut slots: FxHashMap<Key, Option<i64>> = FxHashMap::default();
    frame.visit(&ir.blocks, |state, _, stmt| {
        if let StmtKind::Store { addr, .. } = &stmt.kind
            && let Some(key) = places::key(addr, sp)
        {
            let slot = state.stack(addr);
            let known = slots.entry(key).or_insert(slot);
            if *known != slot {
                *known = None;
            }
        }
    });
    let variables = vlk_analysis::analysis::variables::types(ir);
    let types = slot_types(ir, &frame, &variables, symbols).types;
    slots
        .into_iter()
        .filter_map(|(key, slot)| Some((key, types.get(&slot?)?.clone())))
        .collect()
}

pub(super) fn stack_locals_with_roles(
    ir: &FunctionIr,
    layout: &Layout,
    variables: &std::collections::BTreeMap<u16, CType>,
    symbols: &super::Symbols,
    roles: &super::naming::roles::Roles,
) -> Locals {
    let sp = stack_pointer(ir.isa);
    let key = |addr: &Expr| places::key(addr, sp);
    let Layout {
        accesses,
        argument_accesses,
        enclosing: enclosing_slots,
        buffers,
        indexed,
        frame_pointer_indexed,
        frame_end,
        ..
    } = layout;
    let frame_pointer_indexed = *frame_pointer_indexed;
    let frame_end = *frame_end;
    let mut reserved = super::naming::roles::reserved(ir, symbols);
    reserved.extend((0..accesses.len()).map(|index| format!("local_{index}")));
    let mut slot_names: FxHashMap<i64, Local> = layout
        .objects
        .values()
        .map(|object| {
            (
                object.slot,
                Local {
                    name: String::new(),
                    slot: object.slot,
                    width: object.width,
                    size: object.size,
                    signed: object.signed,
                    ty: None,
                    fields: Vec::new(),
                    views: Vec::new(),
                },
            )
        })
        .collect();
    let mut rendered: FxHashMap<Key, Option<i64>> = FxHashMap::default();
    for (slot, address, width, _) in accesses {
        let Some(slot) = slot else {
            continue;
        };
        if !vlk_analysis::passes::memory::private_slot(
            *slot,
            *width,
            vlk_analysis::passes::memory::spill_range(ir),
        ) {
            continue;
        }
        let Some(key) = key(address) else {
            continue;
        };
        match rendered.get(&key) {
            Some(Some(existing)) if existing != slot => {
                rendered.insert(key, None);
            }
            Some(_) => {}
            None => {
                rendered.insert(key, Some(*slot));
            }
        }
    }
    let in_parameter = |slot: i64| {
        ir.stack_params.iter().any(|param| {
            slot.checked_sub(param.offset)
                .is_some_and(|within| within >= 0 && (within as u64) < param.size)
        })
    };
    let frame = Frame::of(ir);
    type_storage(ir, &frame, variables, symbols, &mut slot_names);
    build_regions(&mut slot_names, enclosing_slots, accesses);
    slot_names.retain(|slot, _| !enclosing_slots.contains_key(slot));
    let order = declaration_order(accesses, enclosing_slots, &slot_names);
    name_storage(
        ir,
        symbols,
        roles,
        accesses,
        &order,
        &mut slot_names,
        &mut reserved,
    );
    results::apply(ir, &frame, &mut slot_names, accesses);
    let mut parts: FxHashMap<Key, String> = rendered
        .iter()
        .filter_map(|(key, slot)| {
            let Some(slot) = slot else {
                return None;
            };
            let outer = enclosing_slots.get(slot).copied().unwrap_or(*slot);
            let Some(local) = slot_names.get(&outer) else {
                return None;
            };
            if outer == *slot && local.size == 0 {
                return None;
            }
            Some((*key, local.byte_address(*slot)))
        })
        .collect();
    let mut slots: FxHashMap<Key, Variable> = rendered
        .iter()
        .filter_map(|(key, slot)| {
            let Some(slot) = slot else {
                return None;
            };
            slot_names
                .get(slot)
                .filter(|local| local.size == 0)
                .map(|local| (*key, Variable::of(local)))
        })
        .collect();
    name_fields(&mut slot_names);
    // An address names the field there, or the widest union member there,
    // whose other members of the same address are its views.
    for (key, slot) in &rendered {
        let Some(slot) = slot else { continue };
        let outer = enclosing_slots.get(slot).copied().unwrap_or(*slot);
        let Some(local) = slot_names.get(&outer) else {
            continue;
        };
        let Some(field) = local
            .fields
            .iter()
            .find(|field| field.slot == *slot || field.views.iter().any(|view| view.slot == *slot))
        else {
            continue;
        };
        let at: Vec<&Local> = field
            .views
            .iter()
            .filter(|view| view.slot == *slot)
            .collect();
        let named = at
            .iter()
            .copied()
            .max_by_key(|view| view.width)
            .unwrap_or(field);
        let mut variable = Variable::of(named);
        variable.within = Some(outer);
        variable.views = at
            .iter()
            .filter(|view| view.width != named.width)
            .map(|view| Variable::of(view))
            .collect();
        parts.insert(*key, format!("&{}", named.name));
        slots.insert(*key, variable);
    }
    // An index into a region with fields counts bytes from the region's
    // first byte, not from a field C would scale it by or bound it to.
    for (key, slot) in &rendered {
        let Some(slot) = slot else { continue };
        if !indexed.contains(slot) && !(frame_pointer_indexed && buffers.contains(slot)) {
            continue;
        }
        let outer = enclosing_slots.get(slot).copied().unwrap_or(*slot);
        let Some(local) = slot_names
            .get(&outer)
            .filter(|local| !local.fields.is_empty())
        else {
            continue;
        };
        let offset = slot.saturating_sub(local.slot);
        let address = if offset == 0 {
            format!("(uint8_t *)&{}", local.name)
        } else {
            format!("(uint8_t *)&{} + 0x{offset:x}", local.name)
        };
        parts.insert(*key, address);
    }
    let argument_accesses: Vec<(Key, bool, Option<i64>, u8)> = argument_accesses
        .iter()
        .filter_map(|(address, slot, width)| {
            let register = matches!(address, Expr::Reg { .. });
            Some((key(address)?, register, *slot, *width))
        })
        .collect();
    let parameter_parts = scalar_parameter_parts(ir, &argument_accesses);
    let has_part = |key: Key, width: u8| {
        parameter_parts
            .get(&key)
            .is_some_and(|parts| parts.iter().any(|part| part.width == width))
    };
    let mut origins: FxHashMap<Key, Option<i64>> = FxHashMap::default();
    let mut part_origins: FxHashMap<Key, Option<i64>> = FxHashMap::default();
    let mut access_widths: FxHashMap<Key, Vec<u8>> = FxHashMap::default();
    for (key, register, slot, width) in &argument_accesses {
        // A register-valued address consults parts, but not whole-slot names.
        if *width != 0 || !register {
            let origin = origins.entry(*key).or_insert(*slot);
            if *origin != *slot {
                *origin = None;
            }
        }
        let origin = part_origins.entry(*key).or_insert(*slot);
        if *origin != *slot {
            *origin = None;
        }
        if *width != 0 {
            let seen = access_widths.entry(*key).or_default();
            if !seen.contains(width) {
                seen.push(*width);
            }
        }
    }
    parts.retain(|key, _| !matches!(part_origins.get(key), Some(None)));
    for (key, slot) in &origins {
        if slot.is_none() || slot.is_some_and(in_parameter) {
            slots.remove(key);
            parts.remove(key);
        }
    }
    let mut bounds = FxHashMap::default();
    // An address that no access has may lie inside an object, or, where nothing starts
    // there, one past it.
    for (key, _, slot, width) in &argument_accesses {
        let Some(slot) = slot else { continue };
        if *width != 0
            || in_parameter(*slot)
            || parts.contains_key(key)
            || part_origins.get(key) != Some(&Some(*slot))
        {
            continue;
        }
        let starts = argument_accesses
            .iter()
            .any(|(_, _, at, width)| at == &Some(*slot) && *width != 0);
        let Some((_, local)) = slot_names
            .values()
            .filter(|local| local.slot < 0 && *slot <= frame_end && local.slot <= *slot)
            .filter_map(|local| {
                let end = local
                    .slot
                    .checked_add(local.size.max(i64::from(local.width)))?;
                let past = *slot == end;
                let holds = *slot < end && (local.size > 0 || local.slot < *slot);
                (holds || past && !starts).then_some((past, local))
            })
            .min_by_key(|(past, local)| (*past, local.slot))
        else {
            continue;
        };
        let address = local.byte_address(*slot);
        bounds.insert(*key, address.clone());
        // Incoming variadic storage does not belong to the callee's frame object.
        if !ir.variadic || *slot < 0 {
            parts.insert(*key, address);
        }
    }
    let mut bindings: std::collections::BTreeMap<Key, Option<Variable>> = Default::default();
    for (key, _, slot, width) in &argument_accesses {
        if *width == 0 {
            continue;
        }
        let binding = (|| {
            let Some(slot) = *slot else {
                return None;
            };
            if origins.get(key) != Some(&Some(slot)) || !matches!(*width, 1 | 2 | 4 | 8) {
                return None;
            }
            let mut parameters = ir.stack_params.iter().filter(|param| {
                slot.checked_sub(param.offset).is_some_and(|within| {
                    within >= 0
                        && (within as u64)
                            .checked_add(u64::from(*width))
                            .is_some_and(|end| end <= param.size)
                })
            });
            let Some(param) = parameters.next() else {
                return None;
            };
            if parameters.next().is_some() {
                return None;
            }
            let Some(within) = slot.checked_sub(param.offset) else {
                return None;
            };
            let spelling = param.ty.to_string();
            // A pointer to a structure is a scalar; a `long double` is read
            // by its words, as a structure is.
            let aggregate = (spelling.starts_with("struct ") || spelling.starts_with("union "))
                && !spelling.ends_with('*')
                || spelling == "long double";
            // A field of the structure the analysis made for the argument,
            // as wide as the access.
            let field = ir
                .structures
                .iter()
                .find(|structure| format!("struct {}", structure.name) == spelling)
                .and_then(|structure| {
                    structure.fields.iter().find(|(offset, ty)| {
                        i64::try_from(*offset).is_ok_and(|offset| offset == within)
                            && ty
                                .integer()
                                .is_some_and(|(bits, _)| bits == u32::from(*width) * 8)
                    })
                });
            let bytes = CType::int(*width, false);
            let (name, ty) = if let Some((offset, ty)) = field {
                (format!("{}.f_{offset:x}", param.name), ty.clone())
            } else if aggregate && *width == 1 {
                let name = format!("*((uint8_t *)&{} + 0x{within:x})", param.name);
                (name, bytes)
            } else if aggregate {
                (part_of(&param.name, *width, within), bytes)
            } else if scalar_storage_size(&param.ty, ir.isa) == Some(*width) && within == 0 {
                (param.name.clone(), param.ty.clone())
            } else {
                // Partial scalar accesses use the width-specific byte address below.
                return None;
            };
            if access_widths[key]
                .iter()
                .any(|other| other != width && (aggregate || !has_part(*key, *other)))
            {
                return None;
            }
            Some(Variable::new(name, *width, ty))
        })();
        // A partial scalar view does not compete with its whole-storage name.
        if binding.is_none() && has_part(*key, *width) {
            continue;
        }
        let entry = bindings.entry(*key).or_insert_with(|| binding.clone());
        if *entry != binding {
            *entry = None;
        }
    }
    for (key, binding) in bindings {
        if let Some(variable) = binding {
            slots.insert(key, variable);
        }
    }
    let mut places = Places::default();
    for (key, slot) in &part_origins {
        let Some(slot) = slot.filter(|_| parts.contains_key(key)) else {
            continue;
        };
        let outer = enclosing_slots.get(&slot).copied().unwrap_or(slot);
        let Some(local) = slot_names.get(&outer).filter(|local| local.size > 0) else {
            continue;
        };
        let Some(offset) = slot.checked_sub(local.slot).filter(|offset| *offset >= 0) else {
            continue;
        };
        if let Some(remaining) = local.size.checked_sub(offset).filter(|size| *size > 0) {
            places.at(*key).transfer = Some((
                format!("(uint8_t *)&{} + 0x{offset:x}", local.name),
                remaining as u64,
            ));
        }
    }
    for (key, variable) in slots {
        places.at(key).variable = Some(variable);
    }
    for (key, address) in parts {
        let place = places.at(key);
        place.address = Some(address);
        place.structure = rendered
            .get(&key)
            .copied()
            .flatten()
            .and_then(|slot| slot_names.get(&slot))
            .filter(|local| local.size > 0)
            .and_then(|local| match &local.ty {
                Some(ty @ CType::Named(name)) if name.starts_with("struct ") => {
                    Some((local.name.clone(), ty.clone()))
                }
                _ => None,
            });
    }
    for (key, bound) in bounds {
        places.at(key).bound = Some(bound);
    }
    for (key, parts) in parameter_parts {
        places.at(key).parts = parts;
    }
    let mut locals = Locals {
        argument_slots: Vec::new(),
        caller_argument: None,
        places,
        declarations: order
            .into_iter()
            .filter_map(|slot| slot_names.remove(&slot))
            .collect(),
    };
    locals.bind_argument_slots(ir, &argument_accesses, symbols);
    locals.caller_argument = locals.bind_caller_arguments(ir, &argument_accesses, symbols);
    locals
}

/// `width` bytes of the parameter `name`, `within` bytes into it.
pub(super) fn part_of(name: &str, width: u8, within: i64) -> String {
    format!(
        "*({} *)((uint8_t *)&{name} + 0x{within:x})",
        type_of(width, false)
    )
}

fn scalar_parameter_parts(
    ir: &FunctionIr,
    accesses: &[(Key, bool, Option<i64>, u8)],
) -> FxHashMap<Key, Vec<Part>> {
    let mut found: FxHashMap<(Key, u8), Option<Part>> = FxHashMap::default();
    for (key, _, slot, width) in accesses {
        let source = (|| {
            if !matches!(*width, 1 | 2 | 4 | 8) {
                return None;
            }
            let Some(slot) = *slot else {
                return None;
            };
            let mut parts = ir.stack_params.iter().filter_map(|param| {
                let Some(size) = scalar_storage_size(&param.ty, ir.isa) else {
                    return None;
                };
                let extent = param.size.min(u64::from(size));
                let Some(within) = slot.checked_sub(param.offset) else {
                    return None;
                };
                let Some(end) = within.checked_add(i64::from(*width)) else {
                    return None;
                };
                (within >= 0 && end <= extent as i64).then_some((param, within, size))
            });
            let Some((param, within, size)) = parts.next() else {
                return None;
            };
            if parts.next().is_some() || (within == 0 && *width == size) {
                return None;
            }
            // Extract bytes in the order memory holds them.
            let place = if ir.big_endian {
                i64::from(size) - within - i64::from(*width)
            } else {
                within
            };
            let read = param.ty.integer().map(|(_, signed)| ParameterRead {
                name: param.name.clone(),
                size,
                shift: place as u32 * 8,
                signed,
            });
            Some(Part {
                width: *width,
                address: format!("(uint8_t *)&{} + 0x{within:x}", param.name),
                read,
            })
        })();
        let entry = found
            .entry((*key, *width))
            .or_insert_with(|| source.clone());
        if *entry != source {
            *entry = None;
        }
    }
    let mut parts: FxHashMap<Key, Vec<Part>> = FxHashMap::default();
    for ((key, _), part) in found {
        parts.entry(key).or_default().extend(part);
    }
    parts
}

pub(super) fn bind_return_slot(ir: &FunctionIr, provider: &str, ctx: &mut Ctx<'_>) {
    let sp = stack_pointer(ir.isa);
    let frames = vlk_analysis::passes::frame_slots::block_entry_frame_offsets(ir, sp);
    let home = ir.convention == vlk_types::types::Convention::Win64
        && ir.stack_params.is_empty()
        && frame_accesses(ir, sp, &frames)
            .0
            .iter()
            .any(|(slot, _, width, _)| {
                *width == 0 && slot.is_some_and(|slot| (8..40).contains(&slot))
            });
    let accesses: Vec<_> = stack_arguments(ir, sp, &frames)
        .into_iter()
        .filter_map(|(address, slot, width)| {
            Some((places::key(&address, sp)?, address, slot, width))
        })
        .collect();
    let mut origins = FxHashMap::default();
    for (key, _, slot, _) in &accesses {
        let origin = origins.entry(*key).or_insert(*slot);
        if *origin != *slot {
            *origin = None;
        }
    }
    for (key, address, slot, width) in accesses {
        if origins.get(&key) != Some(&slot) {
            continue;
        }
        match (slot, width) {
            (Some(offset), width) if home && (8..40).contains(&offset) => {
                let pointer = format!("((uint8_t *){provider}() + 0x{offset:x})");
                let place = ctx.places.at(key);
                place.address = Some(pointer.clone());
                if width == 0 {
                    ctx.frame_addresses.push((address, pointer));
                } else if matches!(width, 1 | 2 | 4 | 8) {
                    let name = format!("*({} *){pointer}", type_of(width, false));
                    let ty = CType::int(width, false);
                    place.variable = Some(Variable::new(name, width, ty));
                }
            }
            (Some(0), 8) => {
                let name = format!("*{provider}()");
                let place = ctx.places.at(key);
                place
                    .variable
                    .get_or_insert_with(|| Variable::new(name, 8, CType::U64));
                place.address.get_or_insert_with(|| format!("{provider}()"));
            }
            (Some(0), 0) if ir.convention == vlk_types::types::Convention::Win64 => {
                ctx.frame_addresses.push((address, format!("{provider}()")));
            }
            (Some(8), 0) => {
                ctx.frame_addresses
                    .push((address, format!("({provider}() + 1)")));
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests;
