use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;

use vlk_arch::arch::pointer_bytes;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::{CType, Member, Structure};

mod members;
mod pointers;

pub use members::{Layout, element_name, extent};

pub(super) struct MemoryAccess {
    addr: Expr,
    width: u8,
    signed: Option<bool>,
    /// What the address adds through constants inside its index registers.
    hidden: u64,
}

/// A pointer parameter read at several fixed offsets gets a structure, one field per
/// offset; one indexed or stepped by multiples of one size points into an array of them.
pub(crate) fn recover(ir: &mut FunctionIr) {
    let function = vlk_types::types::structure_prefix(ir.name.as_deref(), ir.addr);
    let mut structures = parameter_structures(ir, &function);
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
    variable_structures(ir, &function, &mut structures, &declared_types);
    declare_stack_parameters(ir);
    ir.slot_types.extend(declared);
    slot_structures(ir, &function, &mut structures);
    ir.structures.extend(structures);
}

fn parameter_structures(ir: &mut FunctionIr, function: &str) -> Vec<Structure> {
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
    let mut scans = Scans::default();
    let pointer = pointer_bytes(ir.isa);
    for at in 0..ir.params.len() {
        let param = &ir.params[at];
        let masked = (pointer == 4).then(|| unmasked(ir, param.index)).flatten();
        let original = masked.map(|blocks| {
            scans = Scans::default();
            std::mem::replace(&mut ir.blocks, blocks)
        });
        let param = &ir.params[at];
        // An integer only ever offset may be the pointer into an array too.
        let integer = match &param.ty {
            CType::Pointer(target)
                if matches!(target.as_ref(), CType::Int { .. } | CType::Void) =>
            {
                false
            }
            // A 32-bit target keeps its pointers in integers, so there one tells nothing.
            CType::Int { bytes, .. } if *bytes == pointer && only_offset(ir, param.index) => {
                pointer == 8
            }
            _ => {
                if let Some(original) = original {
                    ir.blocks = original;
                    scans = Scans::default();
                }
                continue;
            }
        };
        let index = param.index;
        let direct = !assigned.contains(&index);
        let name = format!("{function}_{}", param.name);
        let sources = holders(ir, scans.writes(ir), index, direct);
        let mut found = Strides::of(&sources, index, direct, scans.touches(ir))
            .and_then(|strides| strides.array(2));
        // An index the code scaled into a register of its own is put back
        // into the addresses, where it shows the size.
        if found.is_none()
            && let Some(blocks) = inline_indexes(ir, &sources)
        {
            let original = std::mem::replace(&mut ir.blocks, blocks);
            found = array(ir, index, direct, &memory_accesses(ir), 2);
            if found.is_none() {
                ir.blocks = original;
            } else {
                scans = Scans::default();
            }
        }
        let structure = match found {
            Some(mut array) => {
                let normalized = pointers::normalize(ir, &array.phases);
                if !normalized.is_empty() {
                    scans = Scans::default();
                }
                array.elements.extend(normalized);
                array.elements.sort_unstable();
                array.elements.dedup();
                Structure {
                    name,
                    fields: array.fields,
                    size: Some(array.size),
                    elements: array.elements,
                }
            }
            None if !direct || integer => {
                if let Some(original) = original {
                    ir.blocks = original;
                    scans = Scans::default();
                }
                continue;
            }
            None => {
                let Some(FixedLayout { layout, aliases }) = fixed_layout(ir, index, &mut scans)
                else {
                    if let Some(original) = original {
                        ir.blocks = original;
                        scans = Scans::default();
                    }
                    continue;
                };
                let (structure, inner) = layout.declare(
                    &name,
                    None,
                    aliases.into_iter().filter(|copy| *copy != index).collect(),
                );
                structures.extend(inner);
                structure
            }
        };
        ir.params[at].ty = CType::pointer_to(CType::Named(format!("struct {}", structure.name)));
        if structure.size.is_none() {
            for copy in &structure.elements {
                ir.value_types.insert(*copy, ir.params[at].ty.clone());
            }
        }
        structures.push(structure);
        // The wrap stays in the code: only the C of a 32-bit target, whose address
        // arithmetic wraps at 32 bits, may read a field address without it.
        if let Some(original) = original {
            ir.blocks = original;
            scans = Scans::default();
        }
    }
    structures
}

/// Whether `width` bits of a register hold a whole pointer where pointers have `bits`:
/// that many, or all 64 of a register that an address is widened to.
fn holds_pointer(width: u8, bits: u8) -> bool {
    width == 64 || width == bits
}

/// The width in bits of the registers that hold pointers on the target of `ir`.
fn pointer_bits(ir: &FunctionIr) -> u8 {
    pointer_bytes(ir.isa) * 8
}

/// The blocks of `ir` with the addresses at a small offset from `register`, or from a
/// copy of it, no longer wrapped to 32 bits, or None where none is, for finding the
/// fields of the object a 32-bit pointer points to: they lie within the address space,
/// so their addresses never wrap.
fn unmasked(ir: &FunctionIr, register: u16) -> Option<Vec<vlk_ir::ir::Block>> {
    fn unmask(expr: &mut Expr, registers: &[u16], bits: u8) -> bool {
        if let Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } = expr
            && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff))
            && matches!(lhs.as_ref(), Expr::Bin { op: BinOp::Add, lhs: base, rhs: offset }
                if matches!(base.as_ref(), Expr::Reg { index, width } if registers.contains(index) && *width == bits)
                    && matches!(offset.as_ref(), Expr::Const(offset) if *offset < 1 << 31))
        {
            *expr = lhs.as_ref().clone();
            return true;
        }
        let mut changed = false;
        for child in vlk_ir::ir::visit::children_mut(expr) {
            changed |= unmask(child, registers, bits);
        }
        changed
    }
    let bits = pointer_bits(ir);
    let registers = copies_among(&copy_sources(ir, &FrameSlots::of(ir)), register);
    let mut blocks = ir.blocks.clone();
    let mut changed = false;
    for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for operand in stmt.operands_mut() {
            changed |= unmask(operand, &registers, bits);
        }
    }
    changed.then_some(blocks)
}

/// The registers the slots `expr` loads from hold.
fn slot_loads(expr: &Expr, frame: &FrameSlots, out: &mut Vec<u16>) {
    if let Some(register) = frame.loaded(expr).and_then(|slot| frame.held.get(&slot)) {
        out.push(*register);
    }
    for child in vlk_ir::ir::visit::children(expr) {
        slot_loads(child, frame, out);
    }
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

fn pointer_variables(ir: &FunctionIr, touches: &[MemoryAccess]) -> Vec<u16> {
    // A variable a frame slot holds is read through the slot.
    let frame = FrameSlots::of(ir);
    let mut variables: Vec<u16> = touches
        .iter()
        .flat_map(|touch| {
            let mut reads = FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(&touch.addr, &mut reads);
            let mut held = Vec::new();
            slot_loads(&touch.addr, &frame, &mut held);
            reads
                .into_iter()
                .chain(held)
                .filter(|base| *base >= vlk_ir::ir::VARIABLE_BASE)
        })
        .collect();
    let bits = pointer_bits(ir);
    loop {
        let mut changed = false;
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            if let StmtKind::Assign {
                dest,
                value: Expr::Reg { index, width },
                ..
            } = &stmt.kind
                && dest.width == bits
                && *width == bits
                && *index >= vlk_ir::ir::VARIABLE_BASE
                && variables.contains(&dest.index)
                && !variables.contains(index)
            {
                variables.push(*index);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    variables.sort_unstable();
    variables.dedup();
    variables
}

/// A pointer a call returns or the code loads points at a structure as a parameter
/// does; one loaded from its own field, as in a list walk, still does. Variables whose
/// fields match share one structure.
fn variable_structures(
    ir: &mut FunctionIr,
    function: &str,
    structures: &mut Vec<Structure>,
    declared: &[CType],
) {
    let stepped = stepped_variables(ir);
    let mut scans = Scans::default();
    let mut number = 0;
    // The layouts named so far, to share a name between equal ones.
    let mut named: Vec<(String, Layout, Option<u64>)> = Vec::new();
    let pointer = pointer_bytes(ir.isa);
    for variable in pointer_variables(ir, scans.touches(ir)) {
        if stepped.contains(&variable)
            || ir
                .value_types
                .get(&variable)
                .is_some_and(|ty| declared.contains(ty))
            || structures
                .iter()
                .any(|structure| structure.elements.contains(&variable))
        {
            continue;
        }
        let masked = (pointer == 4).then(|| unmasked(ir, variable)).flatten();
        let original = masked.map(|blocks| {
            scans = Scans::default();
            std::mem::replace(&mut ir.blocks, blocks)
        });
        let sources = holders(ir, scans.writes(ir), variable, true);
        let mut found = Strides::of(&sources, variable, true, scans.touches(ir))
            .and_then(|strides| strides.array(2));
        if found.is_none()
            && let Some(blocks) = inline_indexes(ir, &sources)
        {
            let original = std::mem::replace(&mut ir.blocks, blocks);
            found = array(ir, variable, true, &memory_accesses(ir), 2);
            if found.is_none() {
                ir.blocks = original;
            } else {
                scans = Scans::default();
            }
        }
        let (layout, size, aliases) = match found {
            Some(mut array) => {
                let normalized = pointers::normalize(ir, &array.phases);
                if !normalized.is_empty() {
                    scans = Scans::default();
                }
                array.elements.extend(normalized);
                array.elements.sort_unstable();
                array.elements.dedup();
                let mut aliases = array.elements;
                aliases.push(variable);
                (Layout::scalars(array.fields), Some(array.size), aliases)
            }
            None => {
                let Some(FixedLayout { layout, aliases }) = fixed_layout(ir, variable, &mut scans)
                else {
                    if let Some(original) = original {
                        ir.blocks = original;
                        scans = Scans::default();
                    }
                    continue;
                };
                (layout, None, aliases)
            }
        };
        let known = named
            .iter()
            .find(|(_, known, known_size)| known.declares_as(&layout) && *known_size == size)
            .map(|(name, _, _)| name.clone())
            .or_else(|| {
                // A parameter's structure of the same layout.
                structures
                    .iter()
                    .find(|known| {
                        known.size == size
                            && Layout::of(known, structures)
                                .is_some_and(|known| known.declares_as(&layout))
                    })
                    .map(|known| known.name.clone())
            });
        let name = match known {
            Some(name) => {
                let known = structures
                    .iter_mut()
                    .find(|known| known.name == name)
                    .expect("a known structure");
                known.elements.extend(aliases.iter().copied());
                known.elements.sort_unstable();
                known.elements.dedup();
                name
            }
            None => {
                number += 1;
                let name = format!("{function}_s{number}");
                let (structure, inner) = layout.declare(&name, size, aliases.clone());
                structures.extend(inner);
                structures.push(structure);
                named.push((name.clone(), layout, size));
                name
            }
        };
        if size.is_none() {
            for alias in aliases {
                ir.value_types.insert(
                    alias,
                    CType::pointer_to(CType::Named(format!("struct {name}"))),
                );
            }
        }
        if let Some(original) = original {
            ir.blocks = original;
            scans = Scans::default();
        }
    }
}

/// A frame slot that only ever holds a pointer loaded or computed, rather than a
/// register's value, gets a structure as a variable does when the code reads through
/// it at several fixed offsets. One stepped by a constant may point into an array, and
/// is left alone.
fn slot_structures(ir: &mut FunctionIr, function: &str, structures: &mut Vec<Structure>) {
    let found: Vec<(i64, Layout)> = {
        let frame = FrameSlots::of(ir);
        let touches = memory_accesses(ir);
        frame
            .stored
            .iter()
            .filter(|(slot, values)| {
                !frame.held.contains_key(slot)
                    && !ir.slot_types.contains_key(slot)
                    && !values.iter().any(|value| {
                        let mut terms = Vec::new();
                        vlk_ir::ir::visit::sum_terms(value, false, &mut terms);
                        terms.len() > 1
                            && terms
                                .iter()
                                .any(|(term, _)| frame.loaded(term) == Some(**slot))
                    })
            })
            .filter_map(|(slot, _)| {
                layout_aliases(
                    &[],
                    &frame.addresses(*slot),
                    &touches,
                    2,
                    pointer_bytes(ir.isa),
                )
                .map(|fields| (*slot, fields))
            })
            .collect()
    };
    for (slot, layout) in found {
        let name = match structures.iter().find(|known| {
            known.size.is_none()
                && Layout::of(known, structures).is_some_and(|known| known.declares_as(&layout))
        }) {
            Some(known) => known.name.clone(),
            None => {
                let name = (1..)
                    .map(|number| format!("{function}_s{number}"))
                    .find(|name| !structures.iter().any(|known| known.name == *name))
                    .expect("an unused name");
                let (structure, inner) = layout.declare(&name, None, Vec::new());
                structures.extend(inner);
                structures.push(structure);
                name
            }
        };
        ir.slot_types.insert(
            slot,
            CType::pointer_to(CType::Named(format!("struct {name}"))),
        );
    }
}

struct FixedLayout {
    layout: Layout,
    aliases: Vec<u16>,
}

fn fixed_layout(ir: &mut FunctionIr, base: u16, scans: &mut Scans) -> Option<FixedLayout> {
    if let Some(layout) = adjusted_layout(ir, base, scans) {
        return Some(layout);
    }
    let aliases = copies_among(scans.copies(ir), base);
    layout(ir, &aliases, scans.touches(ir)).map(|layout| FixedLayout { layout, aliases })
}

fn adjusted_layout(ir: &mut FunctionIr, base: u16, scans: &mut Scans) -> Option<FixedLayout> {
    let sources = holders(ir, scans.writes(ir), base, true);
    let mut offsets = FxHashMap::from_iter([(Base::Register(base), 0i64), (Base::Slot, 0)]);
    loop {
        let mut changed = false;
        for (register, definitions) in &sources.definitions {
            let own = Base::Register(*register);
            if offsets.contains_key(&own) {
                continue;
            }
            let offset = definitions.iter().find_map(|definition| {
                if !definition.scales.is_empty() {
                    return None;
                }
                offsets
                    .get(&definition.base)
                    .and_then(|offset| offset.checked_add(definition.constant))
            });
            if let Some(offset) = offset {
                offsets.insert(own, offset);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut phases = Vec::new();
    for (register, definitions) in &sources.definitions {
        let Some(offset) = offsets.get(&Base::Register(*register)) else {
            continue;
        };
        if definitions.iter().any(|definition| {
            !definition.scales.is_empty()
                || offsets
                    .get(&definition.base)
                    .and_then(|from| from.checked_add(definition.constant))
                    != Some(*offset)
        }) {
            continue;
        }
        if *offset != 0 {
            phases.push((*register, *offset as u64));
        }
    }
    if phases.is_empty() {
        let aliases = copies_among(scans.copies(ir), base);
        return layout(ir, &aliases, scans.touches(ir))
            .map(|layout| FixedLayout { layout, aliases });
    }
    if ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(
            &stmt.kind,
            StmtKind::Machine {
                instruction: vlk_ir::ir::MachineInstruction::ArmExclusive { .. }
                    | vlk_ir::ir::MachineInstruction::ArmCacheZero,
                ..
            }
        )
    }) {
        return None;
    }
    let mut candidate = ir.clone();
    if pointers::normalize(&mut candidate, &phases).len() != phases.len() {
        return None;
    }
    let candidate_sources = copy_sources(&candidate, &FrameSlots::of(&candidate));
    let aliases = copies_among(&candidate_sources, base);
    let Some(found) = layout(&candidate, &aliases, &memory_accesses(&candidate)) else {
        return None;
    };
    if !found.arrays.is_empty() {
        return None;
    }
    let mut end = 0;
    for (offset, ty) in &found.fields {
        if *offset < end {
            return None;
        }
        let Some(width) = CType::pointer_to(ty.clone()).pointee_size() else {
            return None;
        };
        let Some(next) = offset.checked_add(u64::from(width)) else {
            return None;
        };
        end = next;
    }
    // Adjusted aliases must not hide conflicting or unsupported accesses.
    if phases
        .iter()
        .any(|(register, _)| !aliases.contains(register))
    {
        return None;
    }
    *ir = candidate;
    *scans = Scans {
        copies: Some(candidate_sources),
        ..Scans::default()
    };
    Some(FixedLayout {
        layout: found,
        aliases,
    })
}

/// What the pointers of a function are found from, each read from its code when first
/// asked for. They hold until the code changes, when they start anew.
#[derive(Default)]
struct Scans {
    touches: Option<Vec<MemoryAccess>>,
    writes: Option<Writes>,
    copies: Option<CopySources>,
}

impl Scans {
    fn touches(&mut self, ir: &FunctionIr) -> &[MemoryAccess] {
        self.touches.get_or_insert_with(|| memory_accesses(ir))
    }

    fn writes(&mut self, ir: &FunctionIr) -> &Writes {
        self.writes.get_or_insert_with(|| Writes::of(ir))
    }

    fn copies(&mut self, ir: &FunctionIr) -> &CopySources {
        self.copies
            .get_or_insert_with(|| copy_sources(ir, &FrameSlots::of(ir)))
    }
}

type CopySources = BTreeMap<u16, Vec<Option<u16>>>;

/// Each register the function writes, with the register each definition copies whole,
/// if it is such a copy: of the register itself, or a whole load of a frame slot that
/// only ever holds it.
fn copy_sources(ir: &FunctionIr, frame: &FrameSlots) -> CopySources {
    let bits = pointer_bits(ir);
    let mut definitions: BTreeMap<u16, Vec<Option<u16>>> = BTreeMap::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let source = match &stmt.kind {
            StmtKind::Assign {
                dest,
                value: Expr::Reg { index, width },
                ..
            } if dest.width == bits && *width == bits => Some(*index),
            StmtKind::Assign { dest, value, .. } if dest.width == bits => frame
                .loaded(value)
                .and_then(|slot| frame.held.get(&slot).copied()),
            _ => None,
        };
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            definitions.entry(register).or_default().push(source);
        });
    }
    definitions
}

fn copies_among(definitions: &CopySources, base: u16) -> Vec<u16> {
    let mut aliases = vec![base];
    loop {
        let mut changed = false;
        for (dest, sources) in definitions {
            // A reload of a register from its own slot copies the register.
            if !aliases.contains(dest)
                && sources.iter().any(|source| {
                    source.is_some_and(|source| source != *dest && aliases.contains(&source))
                })
                && sources.iter().all(|source| {
                    source.is_some_and(|source| source == *dest || aliases.contains(&source))
                })
            {
                aliases.push(*dest);
                changed = true;
            }
        }
        if !changed {
            return aliases;
        }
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
            } => whole(lhs, register, bits, true) && whole(rhs, register, bits, true),
            Expr::Load { addr, .. } => whole(addr, register, bits, true),
            other => vlk_ir::ir::visit::children(other)
                .into_iter()
                .all(|child| whole(child, register, bits, false)),
        }
    }
    let bits = pointer_bits(ir);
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
        let constant = (dest.width == pointer_bits(ir) && vlk_ir::ir::is_temp(dest.index))
            .then(|| {
                let mut terms = Vec::new();
                vlk_ir::ir::visit::sum_terms(value, false, &mut terms);
                terms
                    .iter()
                    .any(|(term, _)| !matches!(term, Expr::Const(_)))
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

pub(super) fn memory_accesses(ir: &FunctionIr) -> Vec<MemoryAccess> {
    let constants = index_constants(ir);
    let mut touches = memory_accesses_of(ir);
    if !constants.is_empty() {
        for touch in &mut touches {
            let mut terms = Vec::new();
            vlk_ir::ir::visit::sum_terms(&touch.addr, false, &mut terms);
            touch.hidden = terms
                .iter()
                .fold(0u64, |sum, (term, negative)| match scaled(term) {
                    Some((Expr::Reg { index, width }, scale))
                        if !negative && *width == pointer_bits(ir) =>
                    {
                        constants.get(index).map_or(sum, |constant| {
                            sum.wrapping_add(constant.wrapping_mul(scale))
                        })
                    }
                    _ => sum,
                });
        }
    }
    touches
}

fn memory_accesses_of(ir: &FunctionIr) -> Vec<MemoryAccess> {
    let mut touches = Vec::new();
    // A load into a variable only ever used as a signed number, or compared as one
    // itself, reads a signed field.
    let signs = crate::analysis::typing::SignEvidence::of(ir);
    let signed_load = |value: &Expr, touches: &mut Vec<MemoryAccess>| {
        let Expr::Load {
            addr,
            width,
            signed: false,
        } = value
        else {
            return false;
        };
        touches.push(MemoryAccess {
            addr: addr.as_ref().clone(),
            width: *width,
            signed: Some(true),
            hidden: 0,
        });
        loads(addr, touches);
        true
    };
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Brif {
            cond:
                vlk_ir::ir::Cond::Lt
                | vlk_ir::ir::Cond::Le
                | vlk_ir::ir::Cond::Gt
                | vlk_ir::ir::Cond::Ge,
            lhs,
            rhs,
            ..
        } = &stmt.kind
        {
            for operand in [lhs, rhs] {
                if !signed_load(operand, &mut touches) {
                    loads(operand, &mut touches);
                }
            }
            continue;
        }
        if let StmtKind::Assign {
            dest,
            value:
                Expr::Load {
                    addr,
                    width,
                    signed: false,
                },
            ..
        } = &stmt.kind
            && u32::from(dest.width) == u32::from(*width) * 8
            && signs.signed.contains(&dest.index)
            && !signs.unsigned.contains(&dest.index)
        {
            touches.push(MemoryAccess {
                addr: addr.as_ref().clone(),
                width: *width,
                signed: Some(true),
                hidden: 0,
            });
            loads(addr, &mut touches);
            continue;
        }
        if let StmtKind::Store { addr, width, .. } = &stmt.kind {
            touches.push(MemoryAccess {
                addr: addr.clone(),
                width: *width,
                signed: None,
                hidden: 0,
            });
        }
        if let StmtKind::Machine {
            instruction: vlk_ir::ir::MachineInstruction::Atomic { width, .. },
            inputs,
            ..
        } = &stmt.kind
            && let Some(addr) = inputs.first()
        {
            touches.push(MemoryAccess {
                addr: addr.clone(),
                width: *width,
                signed: None,
                hidden: 0,
            });
        }
        for value in stmt.operands() {
            loads(value, &mut touches);
        }
    }
    touches
}

fn layout(ir: &FunctionIr, aliases: &[u16], touches: &[MemoryAccess]) -> Option<Layout> {
    // Only a slot some alias is stored to can hold one.
    let pointer = pointer_bytes(ir.isa);
    let spilled = ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(
            &stmt.kind,
            StmtKind::Store {
                value: Expr::Reg { index, width: bits },
                width,
                ..
            } if *width == pointer && *bits == pointer * 8 && aliases.contains(index)
        )
    });
    if !spilled {
        return layout_aliases(
            aliases,
            &FxHashSet::default(),
            touches,
            2,
            pointer_bytes(ir.isa),
        );
    }
    let frame = FrameSlots::of(ir);
    layout_aliases(
        aliases,
        &frame.holding(aliases),
        touches,
        2,
        pointer_bytes(ir.isa),
    )
}

/// What the layouts of a function's pointers are read from, gathered once for the many
/// pointers asked about.
pub(super) struct Facts {
    pub(super) touches: Vec<MemoryAccess>,
    pub(super) writes: Writes,
    frame: FrameSlots,
    copies: CopySources,
    pointer: u8,
}

impl Facts {
    pub(super) fn of(ir: &FunctionIr, frame: FrameSlots) -> Self {
        Facts {
            touches: memory_accesses(ir),
            writes: Writes::of(ir),
            copies: copy_sources(ir, &frame),
            frame,
            pointer: pointer_bytes(ir.isa),
        }
    }

    /// The fields read through `base` and the registers and slots holding what it
    /// copies, or the copies of it.
    pub(super) fn layout_at_least(&self, base: u16, minimum: usize) -> Option<Layout> {
        let aliases = copies_among(&self.copies, self.copied_from(base));
        layout_aliases(
            &aliases,
            &self.frame.holding(&aliases),
            &self.touches,
            minimum,
            self.pointer,
        )
    }

    /// The register `base` copies, through copies every definition of which is one.
    fn copied_from(&self, base: u16) -> u16 {
        let mut root = base;
        let mut seen = vec![root];
        loop {
            let Some(sources) = self.copies.get(&root) else {
                return root;
            };
            let mut others = sources.iter().filter(|source| **source != Some(root));
            let Some(Some(source)) = others.next().copied() else {
                return root;
            };
            if others.any(|other| *other != Some(source)) || seen.contains(&source) {
                return root;
            }
            root = source;
            seen.push(root);
        }
    }

    /// The fields read through the pointers a frame slot holds.
    pub(super) fn slot_layout(&self, slot: i64) -> Option<Layout> {
        layout_aliases(
            &[],
            &self.frame.addresses(slot),
            &self.touches,
            0,
            self.pointer,
        )
    }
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
    /// The width of a pointer in bytes.
    pointer: u8,
}

impl FrameSlots {
    pub(super) fn of(ir: &FunctionIr) -> Self {
        use vlk_ir::ir::memory::{frame_offset, statement_frame_bases};
        fn loads<'e>(expr: &'e Expr, out: &mut Vec<&'e Expr>) {
            if let Expr::Load { addr, .. } = expr {
                out.push(addr);
            }
            for child in vlk_ir::ir::visit::children(expr) {
                loads(child, out);
            }
        }
        let pointer = pointer_bytes(ir.isa);
        let mut slots = FrameSlots {
            places: FxHashMap::default(),
            stored: BTreeMap::new(),
            held: BTreeMap::new(),
            pointer,
        };
        let sp = vlk_arch::arch::stack_pointer(ir.isa);
        let Some(bases) = statement_frame_bases(&ir.blocks, sp, &[]) else {
            return slots;
        };
        // The writes to the frame as the bytes they cover, with the value of
        // each whole 64-bit store.
        let mut places: FxHashMap<&Expr, Option<i64>> = FxHashMap::default();
        let mut writes: Vec<(i64, i64, Option<&Expr>)> = Vec::new();
        for (block, before) in ir.blocks.iter().zip(&bases) {
            for (stmt, bases) in block.stmts.iter().zip(before) {
                let mut addresses = Vec::new();
                for operand in stmt.operands() {
                    loads(operand, &mut addresses);
                }
                if let StmtKind::Store {
                    addr, value, width, ..
                } = &stmt.kind
                {
                    addresses.push(addr);
                    if let Some(start) = frame_offset(addr, bases) {
                        writes.push((
                            start,
                            start.saturating_add(i64::from(*width)),
                            (*width == pointer).then_some(value),
                        ));
                    }
                }
                for addr in addresses {
                    let offset = frame_offset(addr, bases);
                    let place = places.entry(addr).or_insert(offset);
                    if *place != offset {
                        *place = None;
                    }
                }
            }
        }
        for (start, end, value) in &writes {
            if let Some(value) = value
                && start.checked_add(i64::from(pointer)) == Some(*end)
            {
                slots
                    .stored
                    .entry(*start)
                    .or_default()
                    .push((*value).clone());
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
                    .map(|slot| (addr.clone(), slot))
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
                return slots;
            }
        }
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
        self.places
            .iter()
            .filter(|(_, place)| **place == slot)
            .map(|(addr, _)| addr)
            .collect()
    }

    /// The addresses of the slots that only ever hold one of `aliases`.
    fn holding(&self, aliases: &[u16]) -> FxHashSet<&Expr> {
        self.places
            .iter()
            .filter(|(_, slot)| {
                self.held
                    .get(slot)
                    .is_some_and(|register| aliases.contains(register))
            })
            .map(|(addr, _)| addr)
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
fn parameter_loads(ir: &FunctionIr) -> FxHashMap<&Expr, usize> {
    fn addresses<'ir>(expr: &'ir Expr, out: &mut Vec<(&'ir Expr, u8)>) {
        if let Expr::Load { addr, width, .. } = expr {
            out.push((addr, *width));
        }
        for child in vlk_ir::ir::visit::children(expr) {
            addresses(child, out);
        }
    }
    if ir.stack_params.is_empty() {
        return FxHashMap::default();
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let offset = |addr| vlk_ir::ir::memory::sp_offset(addr, sp);
    let mut loads = Vec::new();
    let mut writes = Vec::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        for operand in stmt.operands() {
            addresses(operand, &mut loads);
        }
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
                matches!(target.as_ref(), CType::Int { .. } | CType::Void)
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
        (member.ty.pointee_size().is_some_and(|size| size != 0)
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
        Expr::Const(value) => value.is_multiple_of(size),
        Expr::Bin {
            op: BinOp::Mul,
            rhs,
            ..
        } => matches!(rhs.as_ref(), Expr::Const(factor) if factor.is_multiple_of(size)),
        Expr::Bin {
            op: BinOp::Shl,
            rhs,
            ..
        } => matches!(rhs.as_ref(), Expr::Const(shift)
            if *shift < 64 && (1u64 << shift).is_multiple_of(size)),
        _ => false,
    }
}

/// What `value` adds to `variable`, a pointer of `bits`, where it is that variable moved.
fn moved_by(value: &Expr, variable: u16, bits: u8) -> Option<Vec<&Expr>> {
    let value = match value {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if bits == 32 && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) => lhs,
        _ => value,
    };
    let mut terms = Vec::new();
    vlk_ir::ir::visit::sum_terms(value, false, &mut terms);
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
    let bits = pointer_bits(ir);
    let members = DeclaredMembers::of(ir);
    let slots = declared_slots(ir);
    let pointers = DeclaredPointers {
        ir,
        slots: &slots,
        frame: FrameSlots::of(ir),
        parameters: parameter_loads(ir),
        variables: ir
            .value_types
            .iter()
            .filter(|(_, ty)| members.defines(ty))
            .map(|(variable, ty)| (*variable, Some(ty.clone())))
            .collect(),
        members,
    };
    let mut moves: Vec<(u16, Vec<&Expr>)> = Vec::new();
    // None for a variable whose definitions differ.
    let mut held: BTreeMap<u16, Option<CType>> = BTreeMap::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Assign {
                value: Expr::Const(0),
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
            && let Some(size) = ty.as_ref().and_then(CType::pointee_size)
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
        // A member lies within the address space, so its address never wraps.
        let addr = match addr {
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
            } if pointer == 4 && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) => lhs,
            _ => addr,
        };
        let (base, offset) = match addr {
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
            } => match rhs.as_ref() {
                Expr::Const(offset) => (lhs.as_ref(), i64::try_from(*offset).ok()?),
                _ => return None,
            },
            _ => (addr, 0),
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
    let bits = pointer_bits(ir);
    let members = DeclaredMembers::of(ir);
    // A type the variable already has from a declaration stays.
    let typed: FxHashMap<u16, PointerType> = ir
        .value_types
        .iter()
        .filter(|(_, ty)| members.defines(ty))
        .map(|(variable, ty)| (*variable, Some(ty.clone())))
        .collect();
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
                value: Expr::Const(0),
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
    let mut pointers = DeclaredPointers {
        ir,
        slots,
        frame: FrameSlots::of(ir),
        parameters: parameter_loads(ir),
        members,
        variables: typed.clone(),
    };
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

/// Where a pointer the aliases or the frame slots hold is read: in a whole register, or
/// loaded whole from a slot that only ever holds it.
struct Holder<'a> {
    aliases: &'a [u16],
    slots: &'a FxHashSet<&'a Expr>,
    pointer: u8,
}

impl Holder<'_> {
    fn is(&self, term: &Expr) -> bool {
        match term {
            Expr::Reg { index, width } if *width == self.pointer * 8 => {
                self.aliases.contains(index)
            }
            Expr::Load { addr, width, .. } if *width == self.pointer => {
                self.slots.contains(&**addr)
            }
            _ => false,
        }
    }

    fn used_in(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Reg { index, .. } => self.aliases.contains(index),
            Expr::Load { .. } if self.is(expr) => true,
            Expr::Load { .. } => false,
            other => vlk_ir::ir::visit::children(other)
                .into_iter()
                .any(|child| self.used_in(child)),
        }
    }
}

/// How an address uses the pointer: at a fixed offset, at an offset an index chooses, or
/// in some other way. The stride of an index is 0 when a term of it may have been scaled
/// elsewhere, as one added unscaled may.
enum Placement {
    Fixed(u64),
    Indexed { constant: u64, stride: u64 },
    Other,
}

fn placement(addr: &Expr, holder: &Holder<'_>) -> Placement {
    let mut terms = Vec::new();
    vlk_ir::ir::visit::sum_terms(addr, false, &mut terms);
    let mut bases = 0;
    let mut constant = 0u64;
    let mut stride = 0;
    let mut indexed = false;
    let mut unscaled = false;
    for (term, negative) in terms {
        if holder.is(term) {
            if negative {
                return Placement::Other;
            }
            bases += 1;
            continue;
        }
        if let Expr::Const(value) = term {
            constant = if negative {
                constant.wrapping_sub(*value)
            } else {
                constant.wrapping_add(*value)
            };
            continue;
        }
        if negative || holder.used_in(term) {
            return Placement::Other;
        }
        indexed = true;
        match scaled(term) {
            Some((index, scale)) => {
                stride = gcd(stride, scale);
                // (i + c) * scale reaches c * scale past i * scale.
                constant = constant.wrapping_add(summed_constant(index).wrapping_mul(scale));
            }
            None => unscaled = true,
        }
    }
    match (bases, indexed) {
        (1, false) if constant < 1 << 31 => Placement::Fixed(constant),
        (1, true) => Placement::Indexed {
            constant,
            stride: if unscaled { 0 } else { stride },
        },
        _ => Placement::Other,
    }
}

fn layout_aliases(
    aliases: &[u16],
    slots: &FxHashSet<&Expr>,
    touches: &[MemoryAccess],
    minimum: usize,
    pointer: u8,
) -> Option<Layout> {
    let holder = Holder {
        aliases,
        slots,
        pointer,
    };
    let mut fields: BTreeMap<(u64, u8), bool> = BTreeMap::new();
    let mut indexed: Vec<members::Indexed> = Vec::new();
    for touch in touches {
        // A pointer loaded from a field and then read through is another pointer.
        if !holder.used_in(&touch.addr) {
            continue;
        }
        if !matches!(touch.width, 1 | 2 | 4 | 8) {
            return None;
        }
        let signed = touch.signed.unwrap_or(false);
        let offset = match placement(&touch.addr, &holder) {
            Placement::Fixed(offset) => offset,
            Placement::Indexed { constant, stride } => {
                indexed.push(members::Indexed {
                    constant: constant.wrapping_add(touch.hidden),
                    width: touch.width,
                    stride,
                    signed,
                });
                continue;
            }
            Placement::Other => return None,
        };
        // An access C could not place as a member, such as one wide access to
        // two adjacent fields, leaves the members it overlaps.
        if !offset.is_multiple_of(u64::from(touch.width)) {
            continue;
        }
        *fields.entry((offset, touch.width)).or_default() |= signed;
    }
    // Indexed accesses of one width, which every fixed one shares, may be
    // the elements of an array of scalars rather than members.
    if let Some(first) = indexed.first() {
        let element = u64::from(first.width);
        if indexed.iter().all(|access| {
            access.width == first.width
                && access.stride.is_multiple_of(element)
                && access.constant.is_multiple_of(element)
        }) && fields
            .keys()
            .all(|(offset, other)| *other == first.width && offset.is_multiple_of(element))
        {
            return None;
        }
    }
    // An access that fits no member reads through a cast.
    let arrays = members::place(&indexed, &mut fields);
    let Some(settled) = settle(&fields) else {
        return None;
    };
    let layout = Layout {
        fields: settled,
        arrays,
    };
    if !layout.arrays.iter().all(|array| {
        layout.fields.iter().all(|(offset, ty)| {
            let width = ty.integer().map_or(0, |(bits, _)| u64::from(bits / 8));
            offset.saturating_add(width) <= array.offset || *offset >= array.end()
        })
    }) || layout.members(pointer) < minimum
    {
        return None;
    }
    Some(layout)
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

const MAX_STRUCTURE_SIZE: u64 = 1 << 16;

struct Array {
    size: u64,
    fields: Vec<(u64, CType)>,
    elements: Vec<u16>,
    phases: Vec<(u16, u64)>,
}

/// What the accesses through a pointer show of the array of structures it points
/// into, apart from the IR they come from: each access split at the pointer or at a
/// register stepping it, with its width and sign, and the definitions of those
/// registers.
pub(crate) struct Strides {
    param: u16,
    direct: bool,
    definitions: BTreeMap<u16, Vec<AddressParts>>,
    touched: Vec<(AddressParts, u8, Option<bool>)>,
}

impl Strides {
    /// None where an access uses the pointer in a way no split shows.
    fn of(
        holders: &PointerSources<'_>,
        param: u16,
        direct: bool,
        touches: &[MemoryAccess],
    ) -> Option<Self> {
        let mut touched = Vec::new();
        for touch in touches {
            match holders.split(&touch.addr) {
                Some(split) => touched.push((split, touch.width, touch.signed)),
                None if holders.exposes(&touch.addr) => return None,
                None => {}
            }
        }
        Some(Self {
            param,
            direct,
            definitions: holders.definitions.clone(),
            touched,
        })
    }

    pub(super) fn of_register(
        ir: &FunctionIr,
        base: u16,
        writes: &Writes,
        touches: &[MemoryAccess],
    ) -> Option<Self> {
        Self::of(&holders(ir, writes, base, true), base, true, touches)
    }

    fn splits(&self) -> impl Iterator<Item = &AddressParts> {
        self.touched
            .iter()
            .map(|(split, _, _)| split)
            .chain(self.definitions.values().flatten())
    }

    /// The fields of an element `size` bytes long.
    pub(super) fn with_size(&self, size: u64) -> Option<Vec<(u64, CType)>> {
        if !(2..=MAX_STRUCTURE_SIZE).contains(&size)
            || self
                .splits()
                .any(|split| split.scales.iter().any(|scale| !scale.is_multiple_of(size)))
        {
            return None;
        }
        self.arrange(size, 0).map(|array| array.fields)
    }

    /// The element size the accesses show.
    pub(super) fn size(&self) -> Option<u64> {
        self.array(1).map(|array| array.size)
    }

    /// The fields must sit where C would place them, so that the size is the
    /// structure's own and indexing by it moves as the code does.
    fn array(&self, minimum: usize) -> Option<Array> {
        let scale = self
            .splits()
            .flat_map(|split| split.scales.iter().copied())
            .fold(0, gcd);
        let sizes = 2..=MAX_STRUCTURE_SIZE;
        if scale != 0 {
            return sizes
                .contains(&scale)
                .then(|| self.arrange(scale, minimum))
                .flatten();
        }
        // Without an index, the steps of a loop's pointer give the size, or a
        // multiple of it when the loop handles several elements a turn: then
        // the fields repeat within a step.
        let step = self
            .definitions
            .iter()
            .flat_map(|(register, splits)| {
                splits
                    .iter()
                    .filter(move |split| split.base == Base::Register(*register))
            })
            .map(|split| split.constant.unsigned_abs())
            .fold(0, gcd);
        if !sizes.contains(&step) {
            return None;
        }
        let Some(whole) = self.arrange(step, minimum) else {
            return None;
        };
        let fields: FxHashMap<u64, &CType> = whole
            .fields
            .iter()
            .map(|(offset, ty)| (*offset, ty))
            .collect();
        let period = (2..step).filter(|size| step % size == 0).find(|size| {
            whole
                .fields
                .iter()
                .all(|(offset, ty)| fields.get(&((offset + size) % step)) == Some(&ty))
        });
        match period {
            Some(size) => self.arrange(size, minimum),
            None => Some(whole),
        }
    }

    fn arrange(&self, size: u64, minimum: usize) -> Option<Array> {
        // Where in an element each pointer points; a register stepped by whole
        // elements keeps its place.
        let mut phases: FxHashMap<Base, u64> = FxHashMap::from_iter([(Base::Slot, 0)]);
        if self.direct {
            phases.insert(Base::Register(self.param), 0);
        }
        let within = |phase: u64, constant: i64| {
            (i128::from(phase) + i128::from(constant)).rem_euclid(i128::from(size)) as u64
        };
        loop {
            let mut progress = false;
            for (register, splits) in &self.definitions {
                let own = Base::Register(*register);
                if phases.contains_key(&own) {
                    continue;
                }
                if let Some(phase) = splits.iter().find_map(|split| {
                    if split.base == own {
                        return None;
                    }
                    let Some(from) = phases.get(&split.base) else {
                        return None;
                    };
                    Some(within(*from, split.constant))
                }) {
                    phases.insert(own, phase);
                    progress = true;
                }
            }
            if !progress {
                break;
            }
        }
        for (register, splits) in &self.definitions {
            let own = Base::Register(*register);
            let Some(&phase) = phases.get(&own) else {
                return None;
            };
            for split in splits {
                let (from, to) = if split.base == own {
                    (0, 0)
                } else {
                    let Some(&from) = phases.get(&split.base) else {
                        return None;
                    };
                    (from, phase)
                };
                if within(from, split.constant) != to {
                    return None;
                }
            }
        }

        let mut fields: BTreeMap<u64, (u8, Option<bool>)> = BTreeMap::new();
        for (split, width, signed) in &self.touched {
            if !matches!(*width, 1 | 2 | 4 | 8) {
                return None;
            }
            let offset = within(phases[&split.base], split.constant);
            let field = fields.entry(offset).or_insert((*width, *signed));
            if field.0 != *width {
                return None;
            }
            match (field.1, *signed) {
                (Some(known), Some(signed)) if known != signed && *width < 4 => return None,
                (None, signed) => field.1 = signed,
                _ => {}
            }
        }
        if fields.len() < minimum {
            return None;
        }
        let mut end = 0;
        for (offset, (width, _)) in &fields {
            let width = u64::from(*width);
            if *offset < end || !offset.is_multiple_of(width) || !size.is_multiple_of(width) {
                return None;
            }
            let Some(next) = offset.checked_add(width) else {
                return None;
            };
            end = next;
        }
        if end > size {
            return None;
        }
        Some(Array {
            size,
            fields: fields
                .into_iter()
                .map(|(offset, (width, signed))| {
                    (offset, field_type(width, signed.unwrap_or(false)))
                })
                .collect(),
            elements: self
                .definitions
                .keys()
                .filter(|register| phases[&Base::Register(**register)] == 0)
                .copied()
                .collect(),
            phases: self
                .definitions
                .keys()
                .filter_map(|register| {
                    let phase = phases[&Base::Register(*register)];
                    (phase != 0).then_some((*register, phase))
                })
                .collect(),
        })
    }
}

/// The array `param` points into, from its accesses in `ir`.
fn array(
    ir: &FunctionIr,
    param: u16,
    direct: bool,
    touches: &[MemoryAccess],
    minimum: usize,
) -> Option<Array> {
    Strides::of(
        &holders(ir, &Writes::of(ir), param, direct),
        param,
        direct,
        touches,
    )?
    .array(minimum)
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Base {
    Register(u16),
    Slot,
}

#[derive(Debug, Clone)]
struct AddressParts {
    base: Base,
    scales: Vec<u64>,
    constant: i64,
}

struct PointerSources<'ir> {
    direct: Option<u16>,
    slots: FxHashSet<&'ir Expr>,
    definitions: BTreeMap<u16, Vec<AddressParts>>,
    pointer: u8,
}

/// Where a statement is: its block and its place there.
type Position = (usize, usize);

/// How a function writes its registers and memory, for finding what holds a pointer.
pub(super) struct Writes {
    /// The assignments to each register that only assignments as wide as a pointer write.
    values: FxHashMap<u16, Vec<Position>>,
    /// A store to each address that every store writes the same whole register to, by
    /// that register.
    slots: FxHashMap<u16, Vec<Position>>,
    /// The registers of `values` that some assignment sets to a sum with each register,
    /// or with what is loaded whole from the address of a store in `slots`.
    register_sums: FxHashMap<u16, Vec<u16>>,
    slot_sums: FxHashMap<Position, Vec<u16>>,
}

impl Writes {
    fn of(ir: &FunctionIr) -> Self {
        let pointer = pointer_bytes(ir.isa);
        let stmts = || {
            ir.blocks.iter().enumerate().flat_map(|(at, block)| {
                block
                    .stmts
                    .iter()
                    .enumerate()
                    .map(move |(position, stmt)| ((at, position), stmt))
            })
        };
        let mut stored: FxHashMap<&Expr, (Position, Option<u16>)> = FxHashMap::default();
        let mut values: FxHashMap<u16, Vec<Position>> = FxHashMap::default();
        let mut others: FxHashSet<u16> = FxHashSet::default();
        let mut atomic = false;
        for (at, stmt) in stmts() {
            match &stmt.kind {
                StmtKind::Store {
                    addr, value, width, ..
                } => {
                    let register = match value {
                        Expr::Reg { index, .. } if *width == pointer => Some(*index),
                        _ => None,
                    };
                    let (_, known) = stored.entry(addr).or_insert((at, register));
                    if *known != register {
                        *known = None;
                    }
                }
                StmtKind::Assign { dest, .. } => {
                    if dest.width == pointer * 8 {
                        values.entry(dest.index).or_default().push(at);
                    } else {
                        others.insert(dest.index);
                    }
                }
                _ => {
                    atomic |= matches!(
                        &stmt.kind,
                        StmtKind::Machine {
                            instruction: vlk_ir::ir::MachineInstruction::Atomic { .. },
                            ..
                        }
                    );
                    vlk_ir::ir::visit::for_each_write(stmt, |register| {
                        others.insert(register);
                    });
                }
            }
        }
        values.retain(|register, _| !others.contains(register));
        let sp = vlk_arch::arch::stack_pointer(ir.isa);
        if atomic && !crate::passes::memory::fixed_private_frame(ir, sp) {
            stored.clear();
        } else if atomic {
            stored.retain(|addr, _| crate::passes::memory::private_address(addr, 8, sp));
        }
        let stored: FxHashMap<_, _> = stored
            .into_iter()
            .filter_map(|(addr, (at, register))| Some((addr, (at, register?))))
            .collect();
        let mut slots: FxHashMap<u16, Vec<Position>> = FxHashMap::default();
        for (at, register) in stored.values() {
            slots.entry(*register).or_default().push(*at);
        }
        let mut register_sums: FxHashMap<u16, Vec<u16>> = FxHashMap::default();
        let mut slot_sums: FxHashMap<Position, Vec<u16>> = FxHashMap::default();
        for (_, stmt) in stmts() {
            let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
                continue;
            };
            if !values.contains_key(&dest.index) {
                continue;
            }
            let mut terms = Vec::new();
            vlk_ir::ir::visit::sum_terms(value, false, &mut terms);
            for (term, negative) in terms {
                match term {
                    Expr::Reg { index, width } if !negative && *width == pointer * 8 => {
                        register_sums.entry(*index).or_default().push(dest.index);
                    }
                    Expr::Load { addr, width, .. } if !negative && *width == pointer => {
                        if let Some((at, _)) = stored.get(&**addr) {
                            slot_sums.entry(*at).or_default().push(dest.index);
                        }
                    }
                    _ => {}
                }
            }
        }
        Writes {
            values,
            slots,
            register_sums,
            slot_sums,
        }
    }
}

fn holders<'ir>(
    ir: &'ir FunctionIr,
    writes: &Writes,
    param: u16,
    direct: bool,
) -> PointerSources<'ir> {
    let stmt = |(block, position): Position| &ir.blocks[block].stmts[position];
    let slots = writes.slots.get(&param).map_or(&[][..], Vec::as_slice);
    let mut holders = PointerSources {
        direct: direct.then_some(param),
        slots: slots
            .iter()
            .filter_map(|at| match &stmt(*at).kind {
                StmtKind::Store { addr, .. } => Some(addr),
                _ => None,
            })
            .collect(),
        definitions: BTreeMap::new(),
        pointer: pointer_bytes(ir.isa),
    };
    // Every register some definition of which adds to a holder, and then
    // only those every definition of which splits, stepping themselves or
    // each other as loops do. Only registers assignments alone define can
    // become holders.
    let sums = |register: u16| writes.register_sums.get(&register).into_iter().flatten();
    let mut reached: Vec<u16> = slots
        .iter()
        .filter_map(|at| writes.slot_sums.get(at))
        .flatten()
        .chain(direct.then(|| sums(param)).into_iter().flatten())
        .copied()
        .collect();
    while let Some(register) = reached.pop() {
        if register != param && !holders.definitions.contains_key(&register) {
            holders.definitions.insert(register, Vec::new());
            reached.extend(sums(register));
        }
    }
    loop {
        let registers: Vec<u16> = holders.definitions.keys().copied().collect();
        let mut shrank = false;
        for register in registers {
            let splits: Option<Vec<AddressParts>> = writes.values[&register]
                .iter()
                .map(|at| match &stmt(*at).kind {
                    StmtKind::Assign { value, .. } => holders.split(value),
                    _ => None,
                })
                .collect();
            match splits {
                Some(splits) => {
                    holders.definitions.insert(register, splits);
                }
                None => {
                    holders.definitions.remove(&register);
                    shrank = true;
                }
            }
        }
        if !shrank {
            break;
        }
    }
    holders
}

impl PointerSources<'_> {
    fn base(&self, term: &Expr) -> Option<Base> {
        match term {
            Expr::Reg { index, width }
                if *width == self.pointer * 8
                    && (Some(*index) == self.direct || self.definitions.contains_key(index)) =>
            {
                Some(Base::Register(*index))
            }
            Expr::Load { addr, width, .. }
                if *width == self.pointer && self.slots.contains(&**addr) =>
            {
                Some(Base::Slot)
            }
            _ => None,
        }
    }

    fn adds_to(&self, value: &Expr) -> bool {
        let mut terms = Vec::new();
        vlk_ir::ir::visit::sum_terms(value, false, &mut terms);
        terms
            .iter()
            .any(|(term, negative)| !negative && self.base(term).is_some())
    }

    fn split(&self, addr: &Expr) -> Option<AddressParts> {
        let mut terms = Vec::new();
        vlk_ir::ir::visit::sum_terms(addr, false, &mut terms);
        let mut base = None;
        let mut scales = Vec::new();
        let mut constant: i64 = 0;
        for (term, negative) in terms {
            if let Expr::Const(value) = term {
                constant = if negative {
                    constant.wrapping_sub(*value as i64)
                } else {
                    constant.wrapping_add(*value as i64)
                };
                continue;
            }
            if negative {
                return None;
            }
            if let Some(found) = self.base(term) {
                if base.replace(found).is_some() {
                    return None;
                }
                continue;
            }
            match scaled(term) {
                Some((index, scale)) if scale != 0 && !self.exposes(index) => scales.push(scale),
                _ => return None,
            }
        }
        let Some(base) = base else {
            return None;
        };
        Some(AddressParts {
            base,
            scales,
            constant,
        })
    }

    fn exposes(&self, expr: &Expr) -> bool {
        if self.base(expr).is_some() {
            return true;
        }
        match expr {
            Expr::Load { .. } => false,
            other => vlk_ir::ir::visit::children(other)
                .into_iter()
                .any(|child| self.exposes(child)),
        }
    }
}

/// Puts a register holding a scaled index (`i << n`, `i * k`, `i + i * k`) back into
/// the addresses computed from `param` where `i` reads the same there.
fn inline_indexes(ir: &FunctionIr, holders: &PointerSources<'_>) -> Option<Vec<vlk_ir::ir::Block>> {
    let mut writes: FxHashMap<u16, usize> = FxHashMap::default();
    let mut assigns: FxHashMap<u16, usize> = FxHashMap::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        for register in vlk_ir::ir::visit::statement_writes(stmt) {
            *writes.entry(register).or_default() += 1;
        }
        if let StmtKind::Assign { dest, .. } = &stmt.kind {
            *assigns.entry(dest.index).or_default() += 1;
        }
    }
    let mut indexes: FxHashMap<u16, (Expr, u64, (usize, usize))> = FxHashMap::default();
    for (at, block) in ir.blocks.iter().enumerate() {
        for (position, stmt) in block.stmts.iter().enumerate() {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && dest.index >= vlk_ir::ir::VARIABLE_BASE
                && writes.get(&dest.index) == Some(&1)
                && let Some((index, scale)) = index_scale(value)
            {
                indexes.insert(dest.index, (index.clone(), scale, (at, position)));
            }
        }
    }
    if indexes.is_empty() {
        return None;
    }
    let blocks = &ir.blocks;
    // Whether `index`, read where it is set, reads the same at `used`: in
    // the same block when nothing between writes what it reads, elsewhere
    // when it reads no memory and only registers set at most once.
    let same = |index: &Expr, (block, position): (usize, usize), (at, used): (usize, usize)| {
        let mut reads = FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(index, &mut reads);
        let memory = vlk_ir::ir::visit::reads_memory(index);
        if at == block && used > position {
            return blocks[at].stmts[position + 1..used].iter().all(|stmt| {
                vlk_ir::ir::visit::statement_writes(stmt)
                    .iter()
                    .all(|register| !reads.contains(register))
                    && !(memory
                        && matches!(
                            &stmt.kind,
                            StmtKind::Store { .. }
                                | StmtKind::Call(_)
                                | StmtKind::Unsupported { .. }
                                | StmtKind::Machine { .. }
                        ))
            });
        }
        !memory
            && reads.iter().all(|register| match writes.get(register) {
                None => true,
                Some(1) => assigns.get(register) == Some(&1),
                Some(_) => false,
            })
    };
    let mut changed = blocks.clone();
    let mut any = false;
    for (at, block) in changed.iter_mut().enumerate() {
        for (position, stmt) in block.stmts.iter_mut().enumerate() {
            let mut lookup = |register: u16| {
                let Some((index, scale, set)) = indexes.get(&register) else {
                    return None;
                };
                same(index, *set, (at, position)).then(|| (index.clone(), *scale))
            };
            for operand in stmt.operands_mut() {
                any |= rewrite(operand, holders, &mut lookup);
            }
        }
    }
    if !any {
        return None;
    }
    let read: FxHashSet<u16> = changed
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(vlk_ir::ir::visit::statement_reads)
        .collect();
    let unread: FxHashSet<(usize, usize)> = indexes
        .iter()
        .filter(|(register, _)| !read.contains(register))
        .map(|(_, (_, _, set))| *set)
        .collect();
    for (at, block) in changed.iter_mut().enumerate() {
        let mut position = 0;
        block.stmts.retain(|_| {
            position += 1;
            !unread.contains(&(at, position - 1))
        });
    }
    Some(changed)
}

fn index_scale(value: &Expr) -> Option<(&Expr, u64)> {
    match scaled(value) {
        Some((inner, scale)) => Some(match repeated(inner) {
            Some((index, times)) => (index, times.wrapping_mul(scale)),
            None => (inner, scale),
        }),
        None => repeated(value),
    }
}

fn repeated(value: &Expr) -> Option<(&Expr, u64)> {
    let Expr::Bin {
        op: BinOp::Add,
        lhs,
        rhs,
    } = value
    else {
        return None;
    };
    [(lhs, rhs), (rhs, lhs)]
        .into_iter()
        .find_map(|(one, other)| {
            let Some((index, times)) = scaled(other) else {
                return None;
            };
            (index == one.as_ref()).then_some((one.as_ref(), times.wrapping_add(1)))
        })
}

fn rewrite(
    expr: &mut Expr,
    holders: &PointerSources<'_>,
    lookup: &mut dyn FnMut(u16) -> Option<(Expr, u64)>,
) -> bool {
    let sum = matches!(
        expr,
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            ..
        }
    ) && holders.adds_to(expr);
    if !sum {
        return vlk_ir::ir::visit::children_mut(expr)
            .into_iter()
            .fold(false, |changed, child| {
                rewrite(child, holders, lookup) | changed
            });
    }
    let mut changed = false;
    for term in terms_mut(expr) {
        let bits = holders.pointer * 8;
        let (register, factor) = match term {
            Expr::Reg { index, width } if *width == bits => (*index, 1),
            Expr::Bin {
                op: BinOp::Mul,
                lhs,
                rhs,
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (Expr::Reg { index, width }, Expr::Const(factor))
                | (Expr::Const(factor), Expr::Reg { index, width })
                    if *width == bits =>
                {
                    (*index, *factor)
                }
                _ => {
                    changed |= rewrite(term, holders, lookup);
                    continue;
                }
            },
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (Expr::Reg { index, width }, Expr::Const(shift))
                    if *width == bits && *shift < 32 =>
                {
                    (*index, 1 << shift)
                }
                _ => {
                    changed |= rewrite(term, holders, lookup);
                    continue;
                }
            },
            other => {
                changed |= rewrite(other, holders, lookup);
                continue;
            }
        };
        if let Some((index, scale)) = lookup(register) {
            *term = Expr::bin(BinOp::Mul, index, Expr::Const(scale.wrapping_mul(factor)));
            changed = true;
        }
    }
    changed
}

fn terms_mut(expr: &mut Expr) -> Vec<&mut Expr> {
    let sum = match expr {
        Expr::Bin { op: BinOp::Add, .. } => true,
        Expr::Bin {
            op: BinOp::Sub,
            rhs,
            ..
        } => matches!(rhs.as_ref(), Expr::Const(_)),
        _ => false,
    };
    if !sum {
        return vec![expr];
    }
    match expr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let mut terms = terms_mut(lhs);
            terms.extend(terms_mut(rhs));
            terms
        }
        Expr::Bin { lhs, .. } => terms_mut(lhs),
        _ => Vec::new(),
    }
}

/// The constant terms of the sum `expr`, added up.
fn summed_constant(expr: &Expr) -> u64 {
    let mut terms = Vec::new();
    vlk_ir::ir::visit::sum_terms(expr, false, &mut terms);
    terms.iter().fold(0u64, |sum, (term, negative)| match term {
        Expr::Const(value) if *negative => sum.wrapping_sub(*value),
        Expr::Const(value) => sum.wrapping_add(*value),
        _ => sum,
    })
}

fn scaled(term: &Expr) -> Option<(&Expr, u64)> {
    match term {
        Expr::Bin {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (index, Expr::Const(scale)) | (Expr::Const(scale), index) => Some((index, *scale)),
            _ => None,
        },
        Expr::Bin {
            op: BinOp::Shl,
            lhs,
            rhs,
        } => match rhs.as_ref() {
            Expr::Const(shift) if *shift < 32 => Some((lhs.as_ref(), 1 << shift)),
            _ => None,
        },
        _ => None,
    }
}

fn loads(expr: &Expr, out: &mut Vec<MemoryAccess>) {
    if let Expr::SignExtend { value, width } = expr
        && let Expr::Load {
            addr,
            width: loaded,
            ..
        } = value.as_ref()
        && width == loaded
    {
        out.push(MemoryAccess {
            addr: addr.as_ref().clone(),
            width: *width,
            signed: Some(true),
            hidden: 0,
        });
        loads(addr, out);
        return;
    }
    if let Expr::Load {
        addr,
        width,
        signed,
    } = expr
    {
        out.push(MemoryAccess {
            addr: addr.as_ref().clone(),
            width: *width,
            signed: Some(*signed),
            hidden: 0,
        });
    }
    for child in vlk_ir::ir::visit::children(expr) {
        loads(child, out);
    }
}

#[cfg(test)]
mod tests;
