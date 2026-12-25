mod accesses;
mod argument_slots;
mod caller_arguments;
mod copies;
mod debug;
mod frame;
mod results;
mod returns;
mod storage;
mod values;

use accesses::build_regions;
pub(super) use argument_slots::ArgumentSlot;
pub(super) use caller_arguments::CallerArgument;
use frame::Access;
pub(super) use frame::part_of;
pub(super) use returns::fold as fold_returns;
use storage::{declaration_order, name_fields, name_storage, region_field, type_storage};
pub(super) use values::fold as fold_values;
pub(crate) use vlk_analysis::passes::frame_objects::offset_local;
use vlk_analysis::passes::frame_objects::{FrameAccess, frame_accesses, stack_arguments};
pub(super) use vlk_analysis::passes::frame_objects::{Layout, scalar_storage_size};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::frame::displacements;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::stack_pointer;
use vlk_types::types::unions::MemberIndex;

use crate::render::expr::Ctx;
use crate::render::places::{self, Key, Places, Variable};
use vlk_analysis::analysis::slot_types::{SlotTypes, byte_pointer, char_pointer};
use vlk_ir::ir::frame::Frame;
use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::{CType, type_of};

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

    /// Its end, with what that points at where it is no byte.
    fn end(&self, isa: vlk_base::target::Isa) -> (String, Option<CType>) {
        if let Some(CType::Array(element)) = &self.ty
            && let Some(width) = scalar_storage_size(element, isa)
            && self.size % i64::from(width) == 0
        {
            let count = self.size / i64::from(width);
            return (
                format!("{} + 0x{count:x}", self.name),
                Some(*element.clone()),
            );
        }
        let size = self.size.max(i64::from(self.width));
        (self.byte_address(self.slot.saturating_add(size)), None)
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
    /// Declares the locals `names` as pointers to bytes.
    pub(super) fn hold_addresses(&mut self, names: &FxHashSet<String>) {
        let pointer = CType::pointer_to(CType::int(1, false));
        for local in &mut self.declarations {
            if names.contains(&local.name) {
                local.ty = Some(pointer.clone());
            }
        }
        for place in self.places.values_mut() {
            if let Some(variable) = &mut place.variable
                && names.contains(&variable.name)
            {
                variable.ty = pointer.clone();
            }
        }
    }

    /// A byte pointer reloaded from a local that holds a char pointer is
    /// that char pointer.
    pub(super) fn type_char_reloads(
        &self,
        ir: &FunctionIr,
        variable_types: &mut std::collections::BTreeMap<RegisterIndex, CType>,
    ) {
        let mut types = self
            .declarations
            .iter()
            .filter_map(|local| local.ty.as_ref());
        if !types.any(char_pointer) {
            return;
        }
        Frame::of(ir).visit(&ir.code.blocks, |state, _, stmt| {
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
    frames: &vlk_ir::ir::frame::Displacements,
    variables: &std::collections::BTreeMap<RegisterIndex, CType>,
    symbols: &super::Symbols,
) -> Locals {
    let roles = super::naming::roles::infer(ir, symbols);
    let layout = vlk_analysis::passes::frame_objects::layout(
        ir,
        frames.clone(),
        &call_names(ir.isa, symbols),
    );
    let mut names = super::naming::roles::reserved(ir, symbols);
    stack_locals_with_roles(ir, &layout, variables, symbols, &roles, &mut names)
}

/// The name the program gives the function a call reaches.
pub(super) fn call_names(
    isa: vlk_base::target::Isa,
    symbols: &super::Symbols,
) -> impl Fn(&Stmt) -> Option<String> + '_ {
    move |stmt| {
        let StmtKind::Call(Call { through, .. }) = &stmt.kind else {
            return None;
        };
        let address = super::calls::named_address(stmt, isa)?;
        let name = match through {
            Some(_) => symbols.import_name(&address),
            None => symbols.original_or_printed_function_name(address),
        };
        name.cloned()
    }
}

fn slot_types(
    ir: &FunctionIr,
    frame: &Frame,
    variables: &std::collections::BTreeMap<RegisterIndex, CType>,
    symbols: &super::Symbols,
) -> SlotTypes {
    vlk_analysis::analysis::slot_types::slot_types(ir, frame, variables, &|target| {
        Some(symbols.runtime_parameters.get(&target)?)
    })
}

/// The type of what is stored at each address that means one slot of the frame.
pub(super) fn stored_types(ir: &FunctionIr, symbols: &super::Symbols) -> FxHashMap<Key, CType> {
    let sp = stack_pointer(ir.isa);
    let named = |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Store { addr, .. } if places::key(addr, sp).is_some());
    if !ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(named)
    {
        return FxHashMap::default();
    }
    let frame = Frame::of(ir);
    let mut stores = Vec::new();
    frame.visit(&ir.code.blocks, |state, _, stmt| {
        if let StmtKind::Store { addr, .. } = &stmt.kind
            && let Some(key) = places::key(addr, sp)
        {
            stores.push((key, state.stack(addr)));
        }
    });
    let variables = vlk_analysis::types::variables::types(ir);
    let types = slot_types(ir, &frame, &variables, symbols).types;
    places::slots_meant(stores)
        .into_iter()
        .filter_map(|(key, slot)| Some((key, types.get(&slot)?.clone())))
        .collect()
}

/// The names of locals that nothing names otherwise, at least as many as there are.
pub(super) fn usual_names(layout: &Layout) -> impl Iterator<Item = String> {
    (0..layout.accesses.len()).map(|index| format!("local_{index}"))
}

pub(super) fn stack_locals_with_roles(
    ir: &FunctionIr,
    layout: &Layout,
    variables: &std::collections::BTreeMap<RegisterIndex, CType>,
    symbols: &super::Symbols,
    roles: &super::naming::roles::Roles,
    names: &mut super::names::Names<'_>,
) -> Locals {
    names.extend(usual_names(layout));
    let mut objects: FxHashMap<i64, Local> = layout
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
    let (accesses, enclosing) = (&layout.accesses, &layout.enclosing);
    let frame = Frame::of(ir);
    type_storage(ir, &frame, variables, symbols, &mut objects);
    build_regions(&mut objects, enclosing, accesses);
    if vlk_arch::arch::pointer_bytes(ir.isa) == 4 {
        // A pointer of the host is wider and would move the fields after it.
        let fields = objects.values_mut().flat_map(|local| &mut local.fields);
        for field in fields {
            for part in std::iter::once(&mut field.ty)
                .chain(field.views.iter_mut().map(|view| &mut view.ty))
            {
                part.take_if(|ty| ty.is_pointer());
            }
        }
    }
    objects.retain(|slot, _| !enclosing.contains_key(slot));
    let order = declaration_order(accesses, enclosing, &objects);
    name_storage(ir, symbols, roles, accesses, &order, &mut objects, names);
    results::apply(ir, &frame, &mut objects, accesses);
    name_fields(&mut objects);
    let accesses = Access::all(ir, layout);
    let meant = places::slots_meant(accesses.iter().map(|access| (access.key, access.slot)));
    let mut locals = Locals {
        argument_slots: Vec::new(),
        caller_argument: None,
        places: frame::places(ir, layout, &objects, &accesses, &meant),
        declarations: order
            .into_iter()
            .filter_map(|slot| objects.remove(&slot))
            .collect(),
    };
    locals.bind_argument_slots(ir, &accesses, &meant, names);
    locals.caller_argument = locals.bind_caller_arguments(ir, &accesses, &meant, names);
    locals
}

pub(super) fn bind_return_slot(ir: &FunctionIr, provider: &str, ctx: &mut Ctx<'_>) {
    let sp = stack_pointer(ir.isa);
    let frames = displacements(ir);
    let home = ir.declaration.convention == vlk_types::types::Convention::Win64
        && ir.declaration.stack_params.is_empty()
        && frame_accesses(ir, sp, &frames)
            .0
            .iter()
            .any(|(slot, _, width, _)| {
                *width == 0 && slot.is_some_and(|slot| (8..40).contains(&slot))
            });
    let accesses: Vec<_> = stack_arguments(ir, sp, &frames)
        .into_iter()
        .filter_map(|(address, slot, width)| Some((places::key(&address, sp)?, slot, width)))
        .collect();
    let meant = places::slots_meant(accesses.iter().map(|(key, slot, _)| (*key, *slot)));
    for (key, slot, width) in accesses {
        let Some(slot) = slot.filter(|slot| meant.get(&key) == Some(slot)) else {
            continue;
        };
        match (slot, width) {
            (offset, width) if home && (8..40).contains(&offset) => {
                let pointer = format!("((uint8_t *){provider}() + 0x{offset:x})");
                let place = ctx.places.at(key);
                place.address = Some(pointer.clone());
                if width == 0 {
                    ctx.frame_addresses.insert(key.1, pointer);
                } else if matches!(width, 1 | 2 | 4 | 8) {
                    let name = format!("*({} *){pointer}", type_of(width, false));
                    let ty = CType::int(width, false);
                    place.variable = Some(Variable::new(name, width, ty));
                }
            }
            (0, 8) => {
                let name = format!("*{provider}()");
                let place = ctx.places.at(key);
                place
                    .variable
                    .get_or_insert_with(|| Variable::new(name, 8, CType::U64));
                place.address.get_or_insert_with(|| format!("{provider}()"));
            }
            (0, 0) if ir.declaration.convention == vlk_types::types::Convention::Win64 => {
                ctx.frame_addresses.insert(key.1, format!("{provider}()"));
            }
            (8, 0) if ctx.places.at(key).address.is_none() => {
                ctx.frame_addresses
                    .insert(key.1, format!("({provider}() + 1)"));
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests;
