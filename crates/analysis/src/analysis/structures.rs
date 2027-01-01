use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::{pointer_bits, pointer_bytes};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::{CType, Origin, Precision, Structure, vacant};

use crate::types::declared_pointers::{
    declared_pointer_slots, declared_slots, declared_variables, parameter_loads,
};

mod accesses;
mod bits;
mod members;
mod pointers;

use accesses::Held;
pub(crate) use accesses::Strides;
pub(super) use accesses::{Accesses, Copies, Settings, constant_of, summed_constant};
pub(super) use members::{Indexed, place as place_members};
pub use members::{Layout, element_name, extent};

/// The tag of the structure that `origin`, a place in `ir`, shows first.
fn tag(ir: &FunctionIr, origin: Origin) -> String {
    vacant(&origin.tag(), |tag| {
        let mut definitions = ir.types.definitions.iter();
        definitions.any(|known| known.name.split_whitespace().next_back() == Some(tag))
    })
}

/// The positions of the parameters of `ir` in registers among all it has.
pub(super) fn positions(ir: &FunctionIr) -> impl Iterator<Item = usize> + '_ {
    let stack = &ir.declaration.stack_params;
    (0..).filter(move |position| !stack.iter().any(|param| param.position == *position))
}

/// Gives the recovered structures that `ir` names the tags that `retag` makes of those they
/// have.
pub fn retag(ir: &mut FunctionIr, retag: &dyn Fn(&str) -> Option<String>) {
    let (declaration, types) = (&mut ir.declaration, &mut ir.types);
    let params = declaration.params.iter_mut().map(|param| &mut param.ty);
    let stack = declaration.stack_params.iter_mut();
    let fields = types.structures.iter_mut();
    let fields = fields.flat_map(|structure| structure.fields.iter_mut().map(|(_, ty)| ty));
    params
        .chain(stack.map(|param| &mut param.ty))
        .chain([&mut declaration.ret_type])
        .chain(types.value_types.values_mut())
        .chain(types.slot_types.values_mut())
        .chain(types.data.iter_mut().map(|(_, ty, _)| ty))
        .chain(fields)
        .for_each(|ty| ty.retag(retag));
    for structure in &mut types.structures {
        if let Some(tag) = retag(&structure.name) {
            structure.name = tag;
        }
    }
    let shared = std::mem::take(&mut types.shared_structures).into_iter();
    types.shared_structures = shared.map(|tag| retag(&tag).unwrap_or(tag)).collect();
}

/// A pointer parameter read at several fixed offsets gets a structure, one field per
/// offset; one indexed or stepped by multiples of one size points into an array of them.
/// `mapped` tells whether something of the image lies at an address.
pub(crate) fn recover(ir: &mut FunctionIr, mapped: &dyn Fn(u64) -> bool) {
    let mut accesses = Accesses::of(ir);
    let mut structures = parameter_structures(ir, &mut accesses, mapped);
    let declared = declared_slots(ir);
    let variables = declared_variables(ir, &declared);
    let declared_types: Vec<CType> = declared
        .values()
        .chain(variables.values())
        .cloned()
        .collect();
    for (variable, ty) in variables {
        ir.types.value_types.insert(variable, ty);
    }
    variable_structures(ir, &mut accesses, &mut structures, &declared_types);
    copied_parameters(ir, &accesses);
    declare_stack_parameters(ir);
    ir.types.slot_types.extend(declared);
    slot_structures(ir, &accesses, &mut structures);
    ir.types.structures.extend(structures);
}

fn pointer_to(structure: &str) -> CType {
    CType::pointer_to(CType::Named(format!("struct {structure}")))
}

fn parameter_structures(
    ir: &mut FunctionIr,
    accesses: &mut Accesses,
    mapped: &dyn Fn(u64) -> bool,
) -> Vec<Structure> {
    let assigned: FxHashSet<RegisterIndex> = ir
        .code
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
    let positions: Vec<usize> = positions(ir).take(ir.declaration.params.len()).collect();
    for at in 0..ir.declaration.params.len() {
        let param = &ir.declaration.params[at];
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
        let name = tag(ir, Origin::Parameter(ir.addr, positions[at]));
        let held = match (assigned.contains(&index), integer) {
            (true, _) => Held::InSlots,
            (false, true) => Held::MayBeIndex,
            (false, false) => Held::Throughout,
        };
        let Some(pointed) = accesses.pointed(ir, index, held) else {
            if let Some(pointee) = plain {
                ir.declaration.params[at].ty = CType::pointer_to(pointee);
            }
            continue;
        };
        let ty = pointer_to(&name);
        if pointed.size.is_none() {
            for copy in &pointed.copies {
                ir.types.value_types.insert(*copy, ty.clone());
            }
        }
        ir.declaration.params[at].ty = ty;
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
    for at in 0..ir.declaration.params.len() {
        let param = &ir.declaration.params[at];
        if !matches!(&param.ty, CType::Int { bytes, .. } if *bytes == pointer)
            || !only_offset(ir, param.index)
        {
            continue;
        }
        let mut types = accesses
            .copies_of(param.index)
            .iter()
            .map(|copy| ir.types.value_types.get(copy));
        if let Some(Some(ty)) = types.next()
            && matches!(ty, CType::Pointer(_))
            && types.all(|other| other == Some(ty))
        {
            ir.declaration.params[at].ty = ty.clone();
        }
    }
}

fn stepped_variables(ir: &FunctionIr) -> FxHashSet<RegisterIndex> {
    ir.code
        .blocks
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
fn pointer_variables(ir: &FunctionIr, accesses: &Accesses) -> BTreeSet<RegisterIndex> {
    let bits = pointer_bits(ir.isa);
    let mut copies: FxHashMap<RegisterIndex, Vec<RegisterIndex>> = FxHashMap::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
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
    let mut pending: Vec<RegisterIndex> = accesses.pointers().collect();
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
    accesses: &mut Accesses,
    structures: &mut Vec<Structure>,
    declared: &[CType],
) {
    let stepped = stepped_variables(ir);
    let mut number = 0;
    let mut layouts = Layouts::default();
    layouts.read(structures);
    let mut elements: FxHashSet<RegisterIndex> = structures
        .iter()
        .flat_map(|structure| structure.elements.iter().copied())
        .collect();
    for variable in pointer_variables(ir, accesses) {
        if stepped.contains(&variable)
            || ir
                .types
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
                let name = tag(ir, Origin::Variable(ir.addr, number));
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
                ir.types.value_types.insert(holder, pointer_to(&name));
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
fn slot_structures(ir: &mut FunctionIr, accesses: &Accesses, structures: &mut Vec<Structure>) {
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
        if frame.held.contains_key(slot) || ir.types.slot_types.contains_key(slot) || stepped() {
            continue;
        }
        let Some(layout) = accesses.slot_layout(*slot, 2) else {
            continue;
        };
        let name = match layouts.declared_as(structures, &layout, None) {
            Some(at) => structures[at].name.clone(),
            None => {
                let name = (1..)
                    .map(|number| tag(ir, Origin::Variable(ir.addr, number)))
                    .find(|name| !structures.iter().any(|known| known.name == *name))
                    .expect("an unused name");
                let (structure, inner) = layout.declare(&name, None, Vec::new());
                structures.extend(inner);
                structures.push(structure);
                layouts.read(structures);
                name
            }
        };
        ir.types.slot_types.insert(*slot, pointer_to(&name));
    }
}

fn only_offset(ir: &FunctionIr, register: RegisterIndex) -> bool {
    fn whole(expr: &Expr, register: RegisterIndex, bits: u8, as_value: bool) -> bool {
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
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(Stmt::operands)
        .all(|operand| whole(operand, register, bits, true))
}

/// The constant each register adds to the rest of its value: one assigned once, to a sum
/// with a constant term and some other.
pub fn index_constants(ir: &FunctionIr) -> FxHashMap<RegisterIndex, u64> {
    let mut assigned: FxHashMap<RegisterIndex, Option<u64>> = FxHashMap::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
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

/// Gives a stack parameter declared as no structure the type of the structure that a
/// variable holding it points to.
fn declare_stack_parameters(ir: &mut FunctionIr) {
    let pointer = pointer_bytes(ir.isa);
    let loads = parameter_loads(ir);
    let mut found: BTreeMap<usize, Option<CType>> = BTreeMap::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind
            && let Expr::Load { addr, width, .. } = value
            && *width == pointer
            && let Some(at) = loads.get(&**addr)
            && let Some(ty) = ir.types.value_types.get(&dest.index)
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
        let param = &mut ir.declaration.stack_params[at];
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
        ir.types.value_types.entry(variable).or_insert(ty);
    }
}

/// One field per access no other overlaps; overlaps within an aligned 2-, 4- or 8-byte
/// cell become a union, and other overlaps or misaligned fields give `None`.
pub(super) fn settle(fields: &BTreeMap<(u64, u8), Shown>) -> Option<Vec<(u64, CType)>> {
    let mut settled = Vec::new();
    let entries: Vec<((u64, u8), Shown)> =
        fields.iter().map(|(key, shown)| (*key, *shown)).collect();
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
        for ((offset, width), own) in group {
            if !matches!(width, 1 | 2 | 4 | 8) || !offset.is_multiple_of(u64::from(*width)) {
                return None;
            }
            let shown = (group.iter())
                .filter(|((_, other), shown)| other == width && *shown != Shown::Float)
                .map(|(_, shown)| *shown)
                .fold(*own, Shown::max);
            settled.push((*offset, field_type(*width, shown)));
        }
    }
    Some(settled)
}

/// What the code shows of a number in memory, the less telling first.
#[derive(
    Debug,
    Clone,
    Copy,
    Default,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    serde::Serialize,
    serde::Deserialize,
)]
pub(super) enum Shown {
    #[default]
    Unsigned,
    Signed,
    Float,
}

fn field_type(width: u8, shown: Shown) -> CType {
    match (shown, width) {
        (Shown::Float, 4) => CType::Named(Precision::Single.name().to_owned()),
        (Shown::Float, 8) => CType::Named(Precision::Double.name().to_owned()),
        _ => CType::Int {
            bytes: width,
            signed: shown == Shown::Signed,
        },
    }
}

#[cfg(test)]
mod tests;
