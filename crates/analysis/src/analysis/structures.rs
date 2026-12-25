use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};

use vlk_arch::arch::{pointer_bits, pointer_bytes};
use vlk_ir::ir::frame::Frame;
use vlk_ir::ir::visit::address_terms;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind};
use vlk_program::program::Program;
use vlk_types::types::{CType, Member, Structure, structure_prefix};

mod accesses;
mod members;
mod pointers;

use accesses::Held;
pub(crate) use accesses::Strides;
pub(super) use accesses::{Accesses, Copies, Settings, constant_of, summed_constant};
pub use members::{Layout, element_name, extent};

/// What the names of the structures of the function at `addr` start with: no other
/// function's do, so that a program can define them all.
pub(crate) fn prefix(program: &Program, name: Option<&str>, addr: u64) -> String {
    let prefix = structure_prefix(name, addr);
    let repeated = program.facts().repeated_prefixes.get_or_init(|| {
        let mut seen = FxHashSet::default();
        let functions = program.image().functions.values();
        functions
            .map(|function| structure_prefix(function.name.as_deref(), function.addr))
            .filter(|prefix| !seen.insert(prefix.clone()))
            .collect()
    });
    if repeated.contains(&prefix) {
        format!("{prefix}_{addr:x}")
    } else {
        prefix
    }
}

/// A pointer parameter read at several fixed offsets gets a structure, one field per
/// offset; one indexed or stepped by multiples of one size points into an array of them.
/// The names of the structures start with `function`; `mapped` tells whether something of
/// the image lies at an address.
pub(crate) fn recover(ir: &mut FunctionIr, function: &str, mapped: &dyn Fn(u64) -> bool) {
    let mut accesses = Accesses::of(ir, FrameSlots::of(ir));
    let mut structures = parameter_structures(ir, function, &mut accesses, mapped);
    let declared = declared_slots(ir);
    let variables = declared_variables(ir, &declared);
    let declared_types: Vec<CType> = declared
        .values()
        .chain(variables.values())
        .cloned()
        .collect();
    for (variable, ty) in variables {
        ir.value_types.insert(variable, ty);
    }
    variable_structures(
        ir,
        function,
        &mut accesses,
        &mut structures,
        &declared_types,
    );
    copied_parameters(ir, &accesses);
    declare_stack_parameters(ir);
    ir.slot_types.extend(declared);
    slot_structures(ir, function, &accesses, &mut structures);
    ir.structures.extend(structures);
}

fn pointer_to(structure: &str) -> CType {
    CType::pointer_to(CType::Named(format!("struct {structure}")))
}

fn parameter_structures(
    ir: &mut FunctionIr,
    function: &str,
    accesses: &mut Accesses,
    mapped: &dyn Fn(u64) -> bool,
) -> Vec<Structure> {
    let assigned: FxHashSet<u16> = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, .. } => Some(dest.index),
            _ => None,
        })
        .collect();
    let mut structures = Vec::new();
    let pointer = pointer_bytes(ir.isa);
    for at in 0..ir.params.len() {
        let param = &ir.params[at];
        let untyped = matches!(&param.ty, CType::Int { bytes, .. } if *bytes == pointer);
        let plain = (untyped && pointer == 8 && !assigned.contains(&param.index))
            .then(|| accesses.pointee(ir, param.index, mapped))
            .flatten();
        // An integer only ever offset may be the pointer into an array too, and is a
        // pointer where the code reaches memory a number past it.
        let integer = match &param.ty {
            CType::Pointer(target)
                if matches!(target.unqualified(), CType::Int { .. } | CType::Void) =>
            {
                false
            }
            // A 32-bit target keeps its pointers in integers, so there one tells nothing.
            CType::Int { bytes, .. } if *bytes == pointer && only_offset(ir, param.index) => {
                pointer == 8 && plain.is_none()
            }
            _ => continue,
        };
        let index = param.index;
        let name = format!("{function}_{}", param.name);
        let held = match (assigned.contains(&index), integer) {
            (true, _) => Held::InSlots,
            (false, true) => Held::MayBeIndex,
            (false, false) => Held::Throughout,
        };
        let Some(pointed) = accesses.pointed(ir, index, held) else {
            if let Some(width) = plain {
                ir.params[at].ty = CType::pointer_to(CType::int(width, false));
            }
            continue;
        };
        let ty = pointer_to(&name);
        if pointed.size.is_none() {
            for copy in &pointed.copies {
                ir.value_types.insert(*copy, ty.clone());
            }
        }
        ir.params[at].ty = ty;
        let (structure, inner) = pointed.layout.declare(&name, pointed.size, pointed.copies);
        structures.extend(inner);
        structures.push(structure);
    }
    structures
}

/// An integer parameter that is only copied or offset is the pointer that a variable it is
/// copied to holds, though that may hold others as well.
fn copied_parameters(ir: &mut FunctionIr, accesses: &Accesses) {
    let pointer = pointer_bytes(ir.isa);
    for at in 0..ir.params.len() {
        let param = &ir.params[at];
        if !matches!(&param.ty, CType::Int { bytes, .. } if *bytes == pointer)
            || !only_offset(ir, param.index)
        {
            continue;
        }
        let mut types = accesses
            .copies_of(param.index)
            .iter()
            .map(|copy| ir.value_types.get(copy));
        if let Some(Some(ty)) = types.next()
            && matches!(ty, CType::Pointer(_))
            && types.all(|other| other == Some(ty))
        {
            ir.params[at].ty = ty.clone();
        }
    }
}

/// Whether `width` bits of a register hold a whole pointer where pointers have `bits`:
/// that many, or all 64 of a register that an address is widened to.
pub(super) fn holds_pointer(width: u8, bits: u8) -> bool {
    width == 64 || width == bits
}

fn stepped_variables(ir: &FunctionIr) -> FxHashSet<u16> {
    ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| {
            let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
                return None;
            };
            let mut reads = FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(value, &mut reads);
            (reads.contains(&dest.index) && !matches!(value, Expr::Reg { .. } | Expr::Load { .. }))
                .then_some(dest.index)
        })
        .collect()
}

/// The variables that addresses are computed from, and those copied into them.
fn pointer_variables(ir: &FunctionIr, accesses: &Accesses) -> BTreeSet<u16> {
    let bits = pointer_bits(ir.isa);
    let mut copies: FxHashMap<u16, Vec<u16>> = FxHashMap::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Assign {
            dest,
            value: Expr::Reg { index, width },
            ..
        } = &stmt.kind
            && dest.width == bits
            && *width == bits
        {
            copies.entry(dest.index).or_default().push(*index);
        }
    }
    let mut variables = BTreeSet::new();
    let mut pending: Vec<u16> = accesses.pointers().collect();
    while let Some(variable) = pending.pop() {
        if variable >= vlk_ir::ir::VARIABLE_BASE && variables.insert(variable) {
            pending.extend(copies.get(&variable).into_iter().flatten());
        }
    }
    variables
}

/// A pointer a call returns or the code loads points at a structure as a parameter
/// does; one loaded from its own field, as in a list walk, still does. Variables whose
/// fields match share one structure.
fn variable_structures(
    ir: &mut FunctionIr,
    function: &str,
    accesses: &mut Accesses,
    structures: &mut Vec<Structure>,
    declared: &[CType],
) {
    let stepped = stepped_variables(ir);
    let mut number = 0;
    let mut layouts = Layouts::default();
    layouts.read(structures);
    let mut elements: FxHashSet<u16> = structures
        .iter()
        .flat_map(|structure| structure.elements.iter().copied())
        .collect();
    for variable in pointer_variables(ir, accesses) {
        if stepped.contains(&variable)
            || ir
                .value_types
                .get(&variable)
                .is_some_and(|ty| declared.contains(ty))
            || elements.contains(&variable)
        {
            continue;
        }
        let Some(pointed) = accesses.pointed(ir, variable, Held::Throughout) else {
            continue;
        };
        let (layout, size) = (pointed.layout, pointed.size);
        let mut holders = pointed.copies;
        holders.push(variable);
        elements.extend(holders.iter().copied());
        let name = match layouts.declared_as(structures, &layout, size) {
            Some(at) => {
                let known = &mut structures[at];
                known.elements.extend(holders.iter().copied());
                known.elements.sort_unstable();
                known.elements.dedup();
                known.name.clone()
            }
            None => {
                number += 1;
                let name = format!("{function}_s{number}");
                let (structure, inner) = layout.declare(&name, size, holders.clone());
                structures.extend(inner);
                layouts.read(structures);
                structures.push(structure);
                layouts.0.push(Some(layout));
                name
            }
        };
        if size.is_none() {
            for holder in holders {
                ir.value_types.insert(holder, pointer_to(&name));
            }
        }
    }
}

/// The layouts of the structures found so far, in their order.
#[derive(Default)]
struct Layouts(Vec<Option<Layout>>);

impl Layouts {
    /// Reads those of the structures added since the last time.
    fn read(&mut self, structures: &[Structure]) {
        let added = &structures[self.0.len()..];
        self.0
            .extend(added.iter().map(|known| Layout::of(known, structures)));
    }

    /// The structure of `structures` with the members of `layout` and `size`.
    fn declared_as(
        &self,
        structures: &[Structure],
        layout: &Layout,
        size: Option<u64>,
    ) -> Option<usize> {
        structures.iter().zip(&self.0).position(|(known, members)| {
            known.size == size
                && members
                    .as_ref()
                    .is_some_and(|members| members.declares_as(layout))
        })
    }
}

/// A frame slot that only ever holds a pointer loaded or computed, rather than a
/// register's value, gets a structure as a variable does when the code reads through
/// it at several fixed offsets. One stepped by a constant may point into an array, and
/// is left alone.
fn slot_structures(
    ir: &mut FunctionIr,
    function: &str,
    accesses: &Accesses,
    structures: &mut Vec<Structure>,
) {
    let frame = &accesses.frame;
    let mut layouts = Layouts::default();
    layouts.read(structures);
    for (slot, values) in &frame.stored {
        let stepped = || {
            values.iter().any(|value| {
                let mut terms = Vec::new();
                vlk_ir::ir::visit::sum_terms(value, false, &mut terms);
                terms.len() > 1
                    && terms
                        .iter()
                        .any(|(term, _)| frame.loaded(term) == Some(*slot))
            })
        };
        if frame.held.contains_key(slot) || ir.slot_types.contains_key(slot) || stepped() {
            continue;
        }
        let Some(layout) = accesses.slot_layout(*slot, 2) else {
            continue;
        };
        let name = match layouts.declared_as(structures, &layout, None) {
            Some(at) => structures[at].name.clone(),
            None => {
                let name = (1..)
                    .map(|number| format!("{function}_s{number}"))
                    .find(|name| !structures.iter().any(|known| known.name == *name))
                    .expect("an unused name");
                let (structure, inner) = layout.declare(&name, None, Vec::new());
                structures.extend(inner);
                structures.push(structure);
                layouts.read(structures);
                name
            }
        };
        ir.slot_types.insert(*slot, pointer_to(&name));
    }
}

fn only_offset(ir: &FunctionIr, register: u16) -> bool {
    fn whole(expr: &Expr, register: u16, bits: u8, as_value: bool) -> bool {
        match expr {
            Expr::Reg { index, width } => *index != register || (as_value && *width == bits),
            Expr::Bin {
                op: BinOp::Add | BinOp::Sub,
                lhs,
                rhs,
                ..
            } => whole(lhs, register, bits, true) && whole(rhs, register, bits, true),
            Expr::Load { addr, .. } => whole(addr, register, bits, true),
            other => vlk_ir::ir::visit::children(other)
                .into_iter()
                .all(|child| whole(child, register, bits, false)),
        }
    }
    let bits = pointer_bits(ir.isa);
    ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(Stmt::operands)
        .all(|operand| whole(operand, register, bits, true))
}

/// The constant each register adds to the rest of its value: one assigned once, to a sum
/// with a constant term and some other.
pub fn index_constants(ir: &FunctionIr) -> FxHashMap<u16, u64> {
    let mut assigned: FxHashMap<u16, Option<u64>> = FxHashMap::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
            continue;
        };
        let constant = (dest.width == pointer_bits(ir.isa) && vlk_ir::ir::is_temp(dest.index))
            .then(|| {
                let mut terms = Vec::new();
                vlk_ir::ir::visit::sum_terms(value, false, &mut terms);
                terms
                    .iter()
                    .any(|(term, _)| !matches!(term, Expr::Const(..)))
                    .then(|| summed_constant(value))
            })
            .flatten()
            .filter(|constant| *constant != 0);
        assigned
            .entry(dest.index)
            .and_modify(|known| *known = None)
            .or_insert(constant);
    }
    assigned
        .into_iter()
        .filter_map(|(index, constant)| Some((index, constant?)))
        .collect()
}

/// The frame slots -O0 code keeps whole values in between their uses: every store
/// that reaches such a slot writes all of its eight bytes, and no frame address leaves
/// the function's view. A callee writes no slot the caller reads after the call: below
/// the stack pointer is its own frame, and the stack arguments above it are its own
/// as well.
pub(super) struct FrameSlots {
    /// Each address of such a slot with its offset from the stack pointer on entry,
    /// where the address names that slot wherever it is used.
    pub(super) places: FxHashMap<Expr, i64>,
    /// The values stored to each slot.
    pub(super) stored: BTreeMap<i64, Vec<Expr>>,
    /// The register each slot that only ever holds the value of one holds: every
    /// store writes it, or a whole load of a slot holding it. Stores of a register
    /// the function writes only count when there is one, as later ones could store
    /// another value of it.
    pub(super) held: BTreeMap<i64, u16>,
    /// The addresses naming each slot, and the slots that hold each register.
    addresses: FxHashMap<i64, Vec<Expr>>,
    holding: FxHashMap<u16, Vec<i64>>,
    /// The width of a pointer in bytes.
    pointer: u8,
}

impl FrameSlots {
    pub(super) fn of(ir: &FunctionIr) -> Self {
        let pointer = pointer_bytes(ir.isa);
        let mut slots = FrameSlots {
            places: FxHashMap::default(),
            stored: BTreeMap::new(),
            held: BTreeMap::new(),
            addresses: FxHashMap::default(),
            holding: FxHashMap::default(),
            pointer,
        };
        // The writes to the frame as the bytes they cover, with the value of
        // each whole store of a pointer's width.
        let mut places: FxHashMap<Expr, Option<i64>> = FxHashMap::default();
        let mut writes: Vec<(i64, i64, Option<Expr>)> = Vec::new();
        let mut escapes = false;
        Frame::of(ir).visit(&ir.blocks, |state, _, stmt| {
            escapes |= state.escaped();
            let mut addresses: Vec<&Expr> = vlk_ir::ir::visit::statement_loads(stmt)
                .into_iter()
                .map(|(addr, _)| addr)
                .collect();
            if let StmtKind::Store {
                addr, value, width, ..
            } = &stmt.kind
            {
                addresses.push(addr);
                if let Some(start) = state.stack(addr) {
                    writes.push((
                        start,
                        start.saturating_add(i64::from(*width)),
                        (*width == pointer).then(|| value.clone()),
                    ));
                }
            }
            for addr in addresses {
                let offset = state.stack(addr);
                let place = places.entry(addr.clone()).or_insert(offset);
                if *place != offset {
                    *place = None;
                }
            }
        });
        // Other code may write to a slot it has the address of.
        if escapes {
            return slots;
        }
        for (start, end, value) in &writes {
            if let Some(value) = value
                && start.checked_add(i64::from(pointer)) == Some(*end)
            {
                slots.stored.entry(*start).or_default().push(value.clone());
            }
        }
        slots.stored.retain(|slot, _| {
            writes.iter().all(|(start, end, value)| {
                *end <= *slot
                    || *start >= slot.saturating_add(i64::from(pointer))
                    || (value.is_some()
                        && start == slot
                        && *end == slot.saturating_add(i64::from(pointer)))
            })
        });
        slots.places = places
            .into_iter()
            .filter_map(|(addr, place)| {
                place
                    .filter(|slot| slots.stored.contains_key(slot))
                    .map(|slot| (addr, slot))
            })
            .collect();
        let mut written = FxHashSet::default();
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                written.insert(register);
            });
        }
        loop {
            let mut changed = false;
            for (slot, values) in &slots.stored {
                if slots.held.contains_key(slot) {
                    continue;
                }
                let mut registers = values.iter().map(|value| match value {
                    Expr::Reg { index, width }
                        if *width == pointer * 8
                            && (values.len() == 1 || !written.contains(index)) =>
                    {
                        Some(*index)
                    }
                    Expr::Load { addr, width, .. } if *width == pointer => slots
                        .places
                        .get(&**addr)
                        .and_then(|from| slots.held.get(from).copied()),
                    _ => None,
                });
                let Some(Some(register)) = registers.next() else {
                    continue;
                };
                if registers.all(|other| other == Some(register)) {
                    slots.held.insert(*slot, register);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for (addr, slot) in &slots.places {
            slots.addresses.entry(*slot).or_default().push(addr.clone());
        }
        for (slot, register) in &slots.held {
            slots.holding.entry(*register).or_default().push(*slot);
        }
        slots
    }

    /// The slot `value` loads whole.
    pub(super) fn loaded(&self, value: &Expr) -> Option<i64> {
        match value {
            Expr::Load { addr, width, .. } if *width == self.pointer => {
                self.places.get(&**addr).copied()
            }
            _ => None,
        }
    }

    /// The addresses naming `slot`.
    pub(super) fn addresses(&self, slot: i64) -> FxHashSet<&Expr> {
        self.addresses.get(&slot).into_iter().flatten().collect()
    }

    /// The addresses of the slots that only ever hold one of `registers`.
    fn holding(&self, registers: &FxHashSet<u16>) -> FxHashSet<&Expr> {
        registers
            .iter()
            .filter_map(|register| self.holding.get(register))
            .flatten()
            .filter_map(|slot| self.addresses.get(slot))
            .flatten()
            .collect()
    }
}

/// The frame slots the debug information declares as pointers to a structure it
/// defines, with their types.
fn declared_slots(ir: &FunctionIr) -> BTreeMap<i64, CType> {
    declared_pointer_slots(ir)
        .into_iter()
        .filter(|(_, ty)| {
            ty.pointee_struct().is_some_and(|name| {
                ir.definitions
                    .iter()
                    .any(|definition| definition.name == format!("struct {name}"))
            })
        })
        .collect()
}

/// The frame slots the debug information declares as pointers to a structure.
fn declared_pointer_slots(ir: &FunctionIr) -> BTreeMap<i64, CType> {
    let pointer = u64::from(pointer_bytes(ir.isa));
    let mut slots: BTreeMap<i64, Option<CType>> = BTreeMap::new();
    for local in &ir.debug_locals {
        if local.size == pointer && local.ty.pointee_struct().is_some() {
            let slot = slots
                .entry(local.slot)
                .or_insert_with(|| Some(local.ty.clone()));
            if slot.as_ref() != Some(&local.ty) {
                *slot = None;
            }
        }
    }
    slots
        .into_iter()
        .filter_map(|(slot, ty)| Some((slot, ty?)))
        .collect()
}

/// The loads of a whole stack parameter that the function never writes, each with the
/// place of the parameter.
pub(crate) fn parameter_loads(ir: &FunctionIr) -> FxHashMap<&Expr, usize> {
    if ir.stack_params.is_empty() {
        return FxHashMap::default();
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let offset = |addr| vlk_ir::ir::memory::sp_offset(addr, sp);
    let mut loads = Vec::new();
    let mut writes = Vec::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        loads.extend(vlk_ir::ir::visit::statement_loads(stmt));
        if let StmtKind::Store { addr, width, .. } = &stmt.kind
            && let Some(start) = offset(addr)
        {
            writes.push((start, start.saturating_add(i64::from(*width))));
        }
    }
    loads
        .into_iter()
        .filter_map(|(addr, width)| {
            let start = offset(addr)?;
            let end = start.saturating_add(i64::from(width));
            let at = ir
                .stack_params
                .iter()
                .position(|param| param.offset == start && param.size == u64::from(width))?;
            writes
                .iter()
                .all(|(from, to)| *to <= start || end <= *from)
                .then_some((addr, at))
        })
        .collect()
}

/// Gives a stack parameter declared as no structure the type of the structure that a
/// variable holding it points to.
fn declare_stack_parameters(ir: &mut FunctionIr) {
    let pointer = pointer_bytes(ir.isa);
    let loads = parameter_loads(ir);
    let mut found: BTreeMap<usize, Option<CType>> = BTreeMap::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind
            && let Expr::Load { addr, width, .. } = value
            && *width == pointer
            && let Some(at) = loads.get(&**addr)
            && let Some(ty) = ir.value_types.get(&dest.index)
            && ty.pointee_struct().is_some()
        {
            found
                .entry(*at)
                .and_modify(|known| {
                    if known.as_ref() != Some(ty) {
                        *known = None;
                    }
                })
                .or_insert_with(|| Some(ty.clone()));
        }
    }
    for (at, ty) in found {
        let param = &mut ir.stack_params[at];
        let open = match &param.ty {
            CType::Int { .. } => true,
            CType::Pointer(target) => {
                matches!(target.unqualified(), CType::Int { .. } | CType::Void)
            }
            _ => false,
        };
        if let Some(ty) = ty
            && open
        {
            param.ty = ty;
        }
    }
}

/// Gives each variable that holds the pointer a slot the debug information declares
/// as a pointer to a structure the slot's type, while the code still stores and
/// loads the slot.
pub(crate) fn declare_slot_values(ir: &mut FunctionIr) {
    let slots = declared_pointer_slots(ir);
    for (variable, ty) in declared_variables(ir, &slots) {
        ir.value_types.entry(variable).or_insert(ty);
    }
}

/// The members of each structure the debug information gives, with those of a union
/// that share bytes with one before them.
struct DeclaredMembers<'ir> {
    structures: FxHashMap<&'ir str, Vec<&'ir Member>>,
    /// The structures and unions each holds by value.
    embedded: &'ir [Member],
    defined: FxHashSet<&'ir str>,
    pointer: u8,
}

impl<'ir> DeclaredMembers<'ir> {
    fn of(ir: &'ir FunctionIr) -> Self {
        let mut structures: FxHashMap<&str, Vec<&Member>> = FxHashMap::default();
        for member in ir.members.iter().chain(&ir.union_members) {
            structures
                .entry(&member.structure)
                .or_default()
                .push(member);
        }
        DeclaredMembers {
            structures,
            embedded: &ir.embedded_members,
            defined: ir
                .definitions
                .iter()
                .filter_map(|definition| definition.name.strip_prefix("struct "))
                .collect(),
            pointer: pointer_bits(ir.isa) / 8,
        }
    }

    /// Whether `ty` points at a structure the debug information defines.
    fn defines(&self, ty: &CType) -> bool {
        ty.pointee_struct()
            .is_some_and(|name| self.defined.contains(name))
    }

    /// Whether no member of `structure` shares bytes with `member` but those `within` it.
    fn alone(&self, member: &Member, within: impl Fn(&Member) -> bool) -> bool {
        let end = |member: &Member| i128::from(member.offset) + i128::from(member.width);
        self.structures[member.structure.as_str()]
            .iter()
            .all(|other| {
                within(other)
                    || other.offset != member.offset
                        && (end(other) <= i128::from(member.offset)
                            || end(member) <= i128::from(other.offset))
            })
    }

    /// The type of the member of `structure` at `offset`, where it points at a structure
    /// the debug information defines and shares its bytes with no other member.
    fn pointer(&self, structure: &str, offset: i64) -> Option<CType> {
        let member = *self
            .structures
            .get(structure)?
            .iter()
            .find(|member| member.offset == offset)?;
        (self.defines(&member.ty) && self.alone(member, |other| std::ptr::eq(other, member)))
            .then(|| member.ty.clone())
    }

    /// The type of the member of `structure` at `offset`, where it points at a scalar and
    /// shares its bytes with no other member.
    fn scalar_pointer(&self, structure: &str, offset: i64) -> Option<CType> {
        let member = *self
            .structures
            .get(structure)?
            .iter()
            .find(|member| member.offset == offset)?;
        (member
            .ty
            .pointee_size(self.pointer)
            .is_some_and(|size| size != 0)
            && self.alone(member, |other| std::ptr::eq(other, member)))
        .then(|| member.ty.clone())
    }

    /// The type of the address of the structure that `structure` holds by value at
    /// `offset`, where it is the only one there and shares its bytes with no other member.
    fn address(&self, structure: &str, offset: i64) -> Option<CType> {
        let mut held = self
            .embedded
            .iter()
            .filter(|member| member.structure == structure && member.offset == offset);
        let member = held.next()?;
        let ty = CType::pointer_to(member.ty.clone());
        (held.next().is_none()
            && self.structures.contains_key(structure)
            && self.defines(&ty)
            && self.alone(member, |other| {
                other
                    .name
                    .strip_prefix(&member.name)
                    .is_some_and(|path| path.starts_with('.'))
            }))
        .then_some(ty)
    }
}

/// Where the pointer a variable holds is held as well.
enum HeldAt<'ir> {
    Register(u16),
    /// In memory, at this address.
    Memory(&'ir Expr),
    /// As the address of a structure another holds.
    Address(&'ir Expr),
}

impl<'ir> HeldAt<'ir> {
    /// Where the pointer `bits` wide that `value` reads is.
    fn by(value: &'ir Expr, bits: u8) -> Option<Self> {
        match value {
            Expr::Load { addr, width, .. } if *width * 8 == bits => Some(HeldAt::Memory(addr)),
            Expr::Reg { index, width } if holds_pointer(*width, bits) => {
                Some(HeldAt::Register(*index))
            }
            Expr::Bin { .. } => Some(HeldAt::Address(value)),
            _ => None,
        }
    }
}

/// Gives the variables of split code the types that declared slots and members give the
/// pointers they hold: a web of values split off a typed variable is a variable without
/// a type.
pub(crate) fn declare_split_variables(ir: &mut FunctionIr) {
    for (variable, ty) in declared_variables(ir, &declared_slots(ir)) {
        let typed = ir.value_types.get(&variable);
        if typed.is_none_or(|ty| ty.pointee_struct().is_none()) {
            ir.value_types.insert(variable, ty);
        }
    }
}

/// The bytes that adding `term` to a pointer moves it by are a multiple of `size`.
fn whole_elements(term: &Expr, size: u64) -> bool {
    match term {
        _ if size == 1 => true,
        Expr::Const(value, _) => value.is_multiple_of(size),
        _ => vlk_ir::ir::visit::scaled(term).1.is_multiple_of(size),
    }
}

/// What `value` adds to `variable`, a pointer of `bits`, where it is that variable moved.
fn moved_by(value: &Expr, variable: u16, bits: u8) -> Option<Vec<&Expr>> {
    let mut terms = Vec::new();
    address_terms(value, false, bits / 8, &mut terms);
    let base = terms.iter().position(|(term, negative)| {
        !negative
            && matches!(term, Expr::Reg { index, width }
                if *index == variable && holds_pointer(*width, bits))
    })?;
    terms.swap_remove(base);
    Some(terms.into_iter().map(|(term, _)| term).collect())
}

/// Gives a variable the type of the declared members that hold it, a pointer to a scalar,
/// where every definition loads one of that type, moves the variable by whole elements or
/// sets it to null, unless `types` already gives it a more specific pointer type; whether
/// any variable took one.
pub(crate) fn declare_scalar_pointers(ir: &mut FunctionIr, types: &BTreeMap<u16, CType>) -> bool {
    if ir.members.is_empty() {
        return false;
    }
    let bits = pointer_bits(ir.isa);
    let slots = declared_slots(ir);
    let pointers = DeclaredPointers::of(ir, &slots);
    let mut moves: Vec<(u16, Vec<&Expr>)> = Vec::new();
    // None for a variable whose definitions differ.
    let mut held: BTreeMap<u16, Option<CType>> = BTreeMap::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Assign {
                value: Expr::Const(0, _),
                ..
            } => {}
            StmtKind::Assign { dest, value, .. } => {
                if holds_pointer(dest.width, bits)
                    && let Some(terms) = moved_by(value, dest.index, bits)
                {
                    moves.push((dest.index, terms));
                    continue;
                }
                let ty = match HeldAt::by(value, bits) {
                    Some(HeldAt::Memory(addr)) if holds_pointer(dest.width, bits) => pointers
                        .member(addr, DeclaredMembers::scalar_pointer)
                        .flatten(),
                    _ => None,
                };
                let known = held.entry(dest.index).or_insert_with(|| ty.clone());
                if *known != ty {
                    *known = None;
                }
            }
            _ => vlk_ir::ir::visit::for_each_write(stmt, |register| {
                held.insert(register, None);
            }),
        }
    }
    for (variable, terms) in moves {
        if let Some(ty) = held.get_mut(&variable)
            && let Some(size) = ty.as_ref().and_then(|ty| ty.pointee_size(bits / 8))
            && !terms
                .iter()
                .all(|term| whole_elements(term, u64::from(size)))
        {
            *ty = None;
        }
    }
    let typed = |variable: &u16| {
        types
            .get(variable)
            .is_some_and(|ty| ty.is_pointer() && !vlk_prototypes::prototypes::void_pointer(ty))
    };
    held.retain(|variable, ty| {
        *variable >= vlk_ir::ir::VARIABLE_BASE && ty.is_some() && !typed(variable)
    });
    let mut changed = false;
    for (variable, ty) in held {
        let Some(ty) = ty else {
            continue;
        };
        if !ir.pointer_values.contains(&variable) {
            ir.pointer_values.push(variable);
        }
        changed |= ir.value_types.insert(variable, ty.clone()) != Some(ty);
    }
    changed
}

/// The type of a pointer, or None for one that two types reach.
type PointerType = Option<CType>;

/// The types of the pointers that variables, declared slots and declared members hold.
struct DeclaredPointers<'ir> {
    ir: &'ir FunctionIr,
    slots: &'ir BTreeMap<i64, CType>,
    frame: FrameSlots,
    parameters: FxHashMap<&'ir Expr, usize>,
    members: DeclaredMembers<'ir>,
    variables: FxHashMap<u16, PointerType>,
}

impl<'ir> DeclaredPointers<'ir> {
    /// Those `slots` and the declarations of `ir` give. A type a variable already has
    /// from a declaration stays.
    fn of(ir: &'ir FunctionIr, slots: &'ir BTreeMap<i64, CType>) -> Self {
        let members = DeclaredMembers::of(ir);
        DeclaredPointers {
            ir,
            slots,
            frame: FrameSlots::of(ir),
            parameters: parameter_loads(ir),
            variables: ir
                .value_types
                .iter()
                .filter(|(_, ty)| members.defines(ty))
                .map(|(variable, ty)| (*variable, Some(ty.clone())))
                .collect(),
            members,
        }
    }

    /// Gives each variable of `links` the type of what holds the same pointer, until no
    /// type reaches further.
    fn settle(&mut self, links: &[(u16, HeldAt<'_>)]) {
        loop {
            let mut changed = false;
            for (variable, place) in links {
                let Some(ty) = self.at(place) else {
                    continue;
                };
                match self.variables.get(variable) {
                    Some(known) if *known == ty || known.is_none() => {}
                    known => {
                        let joined = if known.is_none() { ty } else { None };
                        self.variables.insert(*variable, joined);
                        changed = true;
                    }
                }
            }
            if !changed {
                return;
            }
        }
    }

    fn at(&self, place: &HeldAt<'_>) -> Option<PointerType> {
        match place {
            HeldAt::Register(register) => self.register(*register),
            HeldAt::Memory(addr) => self.memory(addr),
            HeldAt::Address(addr) => self.member(addr, DeclaredMembers::address),
        }
    }

    fn register(&self, register: u16) -> Option<PointerType> {
        self.variables.get(&register).cloned().or_else(|| {
            self.ir
                .params
                .iter()
                .find(|param| param.index == register && self.members.defines(&param.ty))
                .map(|param| Some(param.ty.clone()))
        })
    }

    /// The pointer held at `addr`, a declared slot, a stack parameter or a member.
    fn memory(&self, addr: &Expr) -> Option<PointerType> {
        if let Some(at) = self.parameters.get(addr) {
            let ty = &self.ir.stack_params[*at].ty;
            return self.members.defines(ty).then(|| Some(ty.clone()));
        }
        match self.frame.places.get(addr) {
            Some(slot) => self.slots.get(slot).cloned().map(Some),
            None => self.member(addr, DeclaredMembers::pointer),
        }
    }

    /// What `find` gives for the structure and the offset in it that `addr` names, by a
    /// pointer of known type and a constant.
    fn member(
        &self,
        addr: &Expr,
        find: impl Fn(&DeclaredMembers<'ir>, &str, i64) -> Option<CType>,
    ) -> Option<PointerType> {
        let pointer = pointer_bytes(self.ir.isa);
        let mut terms = Vec::new();
        address_terms(addr, false, pointer, &mut terms);
        let (base, offset) = match terms.as_slice() {
            [(base, false)] => (*base, 0),
            [(base, false), (Expr::Const(offset, _), false)] => {
                (*base, i64::try_from(*offset).ok()?)
            }
            _ => return None,
        };
        let base = match base {
            Expr::Reg { index, width } if holds_pointer(*width, pointer * 8) => {
                self.register(*index)
            }
            Expr::Load { addr, width, .. } if *width == pointer => self.memory(addr),
            _ => None,
        }?;
        let Some(base) = base else {
            return Some(None);
        };
        find(&self.members, base.pointee_struct()?, offset).map(Some)
    }
}

/// The variables holding the pointer a declared slot or member holds: those stored to
/// it whole, those loaded from it whole, and their whole copies, each with the slot's
/// or the member's type. So are those holding the address of a structure that another
/// holds by value. A variable of several definitions takes a type only where each of them
/// gives it that type or null, as it may hold another thing after each. The structure a
/// member is in is known from the type of a parameter, or of another such variable. One
/// that two types reach has neither.
fn declared_variables(ir: &FunctionIr, slots: &BTreeMap<i64, CType>) -> FxHashMap<u16, CType> {
    if slots.is_empty() && ir.members.is_empty() {
        return FxHashMap::default();
    }
    let bits = pointer_bits(ir.isa);
    let mut pointers = DeclaredPointers::of(ir, slots);
    let typed = pointers.variables.clone();
    let definitions = vlk_ir::ir::def_use::Definitions::new(&ir.blocks);
    let source = |(block, position): (usize, usize)| {
        let StmtKind::Assign { dest, value, .. } = &ir.blocks[block].stmts[position].kind else {
            return None;
        };
        holds_pointer(dest.width, bits)
            .then(|| HeldAt::by(value, bits))
            .flatten()
    };
    let null = |(block, position): (usize, usize)| {
        matches!(
            &ir.blocks[block].stmts[position].kind,
            StmtKind::Assign {
                value: Expr::Const(0, _),
                ..
            }
        )
    };
    let open = |variable: u16| {
        let definitions = definitions.of(variable);
        variable >= vlk_ir::ir::VARIABLE_BASE
            && !typed.contains_key(&variable)
            && (definitions.len() == 1
                || definitions
                    .iter()
                    .all(|at| null(*at) || source(*at).is_some()))
    };
    let mut links: Vec<(u16, HeldAt<'_>)> = Vec::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if holds_pointer(dest.width, bits) => {
                if let Some(place) = HeldAt::by(value, bits) {
                    if let HeldAt::Register(from) = place
                        && open(from)
                    {
                        links.push((from, HeldAt::Register(dest.index)));
                    }
                    if open(dest.index) {
                        links.push((dest.index, place));
                    }
                }
            }
            StmtKind::Store {
                addr,
                value: Expr::Reg { index, width },
                width: stored,
                ..
            } if holds_pointer(*width, bits) && *stored * 8 == bits && open(*index) => {
                links.push((*index, HeldAt::Memory(addr)));
            }
            _ => {}
        }
    }
    loop {
        pointers.settle(&links);
        let unsettled: FxHashSet<u16> = links
            .iter()
            .map(|(variable, _)| *variable)
            .filter(|variable| {
                let definitions = definitions.of(*variable);
                definitions.len() > 1
                    && matches!(pointers.variables.get(variable), Some(Some(_)))
                    && !definitions.iter().all(|at| {
                        null(*at)
                            || source(*at).is_some_and(|place| {
                                pointers.at(&place) == pointers.register(*variable)
                            })
                    })
            })
            .collect();
        if unsettled.is_empty() {
            break;
        }
        // What their types gave other variables goes with them.
        links.retain(|(variable, _)| !unsettled.contains(variable));
        pointers.variables.clone_from(&typed);
    }
    pointers
        .variables
        .into_iter()
        .filter_map(|(variable, ty)| Some((variable, ty?)))
        .collect()
}

/// The type of each frame slot that holds a pointer to a recovered structure, by the
/// address naming the slot.
pub(crate) fn slot_pointers(ir: &FunctionIr) -> FxHashMap<Expr, CType> {
    if ir.slot_types.is_empty() {
        return FxHashMap::default();
    }
    let frame = FrameSlots::of(ir);
    frame
        .places
        .iter()
        .filter_map(|(addr, slot)| Some((addr.clone(), ir.slot_types.get(slot)?.clone())))
        .collect()
}

/// One field per access no other overlaps; overlaps within an aligned 2-, 4- or 8-byte
/// cell become a union, and other overlaps or misaligned fields give `None`.
fn settle(fields: &BTreeMap<(u64, u8), bool>) -> Option<Vec<(u64, CType)>> {
    let mut settled = Vec::new();
    let entries: Vec<((u64, u8), bool)> =
        fields.iter().map(|(key, signed)| (*key, *signed)).collect();
    let mut first = 0;
    while first < entries.len() {
        let ((start, width), _) = entries[first];
        let mut stop = start.saturating_add(u64::from(width));
        let mut next = first + 1;
        while let Some(((offset, width), _)) = entries.get(next).copied()
            && offset < stop
        {
            stop = stop.max(offset.saturating_add(u64::from(width)));
            next += 1;
        }
        let group = &entries[first..next];
        first = next;
        let Ok(relative) = group
            .iter()
            .map(|((offset, width), _)| i64::try_from(*offset).map(|offset| (offset, *width)))
            .collect::<Result<Vec<(i64, u8)>, _>>()
        else {
            return None;
        };
        if group.len() > 1 && vlk_types::types::unions::cell(&relative).is_none() {
            return None;
        }
        for ((offset, width), _) in group {
            if !matches!(width, 1 | 2 | 4 | 8) || !offset.is_multiple_of(u64::from(*width)) {
                return None;
            }
            let signed = group
                .iter()
                .any(|((_, other), signed)| other == width && *signed);
            settled.push((*offset, field_type(*width, signed)));
        }
    }
    Some(settled)
}

fn field_type(width: u8, signed: bool) -> CType {
    CType::Int {
        bytes: width,
        signed,
    }
}

#[cfg(test)]
mod tests;
