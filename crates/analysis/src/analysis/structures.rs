use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;

use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt};
use vlk_types::types::{CType, Structure};

mod pointers;

pub(super) struct MemoryAccess {
    addr: Expr,
    width: u8,
    signed: Option<bool>,
}

/// A pointer parameter read at several fixed offsets gets a structure, one field per
/// offset; one indexed or stepped by multiples of one size points into an array of them.
pub(crate) fn recover(ir: &mut FunctionIr) {
    let function = vlk_types::types::structure_prefix(ir.name.as_deref(), ir.addr);
    let mut structures = parameter_structures(ir, &function);
    variable_structures(ir, &function, &mut structures);
    ir.structures.extend(structures);
}

fn parameter_structures(ir: &mut FunctionIr, function: &str) -> Vec<Structure> {
    let assigned: FxHashSet<u16> = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match stmt {
            Stmt::Assign { dest, .. } => Some(dest.index),
            _ => None,
        })
        .collect();
    let mut structures = Vec::new();
    for at in 0..ir.params.len() {
        let param = &ir.params[at];
        // An integer only ever offset may be the pointer into an array too.
        let integer = match &param.ty {
            CType::Pointer(target)
                if matches!(target.as_ref(), CType::Int { .. } | CType::Void) =>
            {
                false
            }
            CType::Int { bytes: 8, .. } if only_offset(ir, param.index) => true,
            _ => continue,
        };
        let index = param.index;
        let direct = !assigned.contains(&index);
        let name = format!("{function}_{}", param.name);
        let touches = memory_accesses(ir);
        let sources = holders(ir, index, direct);
        let mut found = array_from(&sources, index, direct, &touches, 2);
        // An index the code scaled into a register of its own is put back
        // into the addresses, where it shows the size.
        if found.is_none()
            && let Some(blocks) = inline_indexes(ir, &sources)
        {
            let original = std::mem::replace(&mut ir.blocks, blocks);
            found = array(ir, index, direct, &memory_accesses(ir), 2);
            if found.is_none() {
                ir.blocks = original;
            }
        }
        let structure = match found {
            Some(mut array) => {
                array
                    .elements
                    .extend(pointers::normalize(ir, &array.phases));
                array.elements.sort_unstable();
                array.elements.dedup();
                Structure {
                    name,
                    fields: array.fields,
                    size: Some(array.size),
                    elements: array.elements,
                }
            }
            None if !direct || integer => continue,
            None => {
                let Some(FixedLayout { fields, aliases }) = fixed_layout(ir, index, &touches)
                else {
                    continue;
                };
                Structure {
                    name,
                    fields,
                    size: None,
                    elements: aliases.into_iter().filter(|copy| *copy != index).collect(),
                }
            }
        };
        ir.params[at].ty = CType::pointer_to(CType::Named(format!("struct {}", structure.name)));
        if structure.size.is_none() {
            for copy in &structure.elements {
                ir.value_types.insert(*copy, ir.params[at].ty.clone());
            }
        }
        structures.push(structure);
    }
    structures
}

fn stepped_variables(ir: &FunctionIr) -> FxHashSet<u16> {
    ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| {
            let Stmt::Assign { dest, value, .. } = stmt else {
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
    let mut variables: Vec<u16> = touches
        .iter()
        .flat_map(|touch| {
            let mut reads = FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(&touch.addr, &mut reads);
            reads
                .into_iter()
                .filter(|base| *base >= vlk_ir::ir::VARIABLE_BASE)
        })
        .collect();
    loop {
        let mut changed = false;
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            if let Stmt::Assign {
                dest,
                value: Expr::Reg { index, width: 64 },
                ..
            } = stmt
                && dest.width == 64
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
fn variable_structures(ir: &mut FunctionIr, function: &str, structures: &mut Vec<Structure>) {
    let stepped = stepped_variables(ir);
    let mut touches = memory_accesses(ir);
    let mut number = 0;
    for variable in pointer_variables(ir, &touches) {
        if stepped.contains(&variable)
            || structures
                .iter()
                .any(|structure| structure.elements.contains(&variable))
        {
            continue;
        }
        let sources = holders(ir, variable, true);
        let mut found = array_from(&sources, variable, true, &touches, 2);
        if found.is_none()
            && let Some(blocks) = inline_indexes(ir, &sources)
        {
            let original = std::mem::replace(&mut ir.blocks, blocks);
            let inlined = memory_accesses(ir);
            found = array(ir, variable, true, &inlined, 2);
            if found.is_none() {
                ir.blocks = original;
            } else {
                touches = inlined;
            }
        }
        let (fields, size, aliases) = match found {
            Some(mut array) => {
                let normalized = pointers::normalize(ir, &array.phases);
                if !normalized.is_empty() {
                    touches = memory_accesses(ir);
                }
                array.elements.extend(normalized);
                array.elements.sort_unstable();
                array.elements.dedup();
                let mut aliases = array.elements;
                aliases.push(variable);
                (array.fields, Some(array.size), aliases)
            }
            None => {
                let Some(FixedLayout { fields, aliases }) = fixed_layout(ir, variable, &touches)
                else {
                    continue;
                };
                touches = memory_accesses(ir);
                (fields, None, aliases)
            }
        };
        let name = match structures
            .iter_mut()
            .find(|known| known.fields == fields && known.size == size)
        {
            Some(known) => {
                known.elements.extend(aliases.iter().copied());
                known.elements.sort_unstable();
                known.elements.dedup();
                known.name.clone()
            }
            None => {
                number += 1;
                let name = format!("{function}_s{number}");
                structures.push(Structure {
                    name: name.clone(),
                    fields,
                    size,
                    elements: aliases.clone(),
                });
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
    }
}

struct FixedLayout {
    fields: Vec<(u64, CType)>,
    aliases: Vec<u16>,
}

fn fixed_layout(ir: &mut FunctionIr, base: u16, touches: &[MemoryAccess]) -> Option<FixedLayout> {
    if let Some(layout) = adjusted_layout(ir, base, touches) {
        return Some(layout);
    }
    let aliases = copies(ir, base);
    layout(&aliases, touches).map(|fields| FixedLayout { fields, aliases })
}

fn adjusted_layout(
    ir: &mut FunctionIr,
    base: u16,
    touches: &[MemoryAccess],
) -> Option<FixedLayout> {
    let sources = holders(ir, base, true);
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
        let aliases = copies(ir, base);
        return layout(&aliases, touches).map(|fields| FixedLayout { fields, aliases });
    }
    if ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(
            stmt,
            Stmt::Machine {
                instruction: vlk_ir::ir::MachineInstruction::ArmLoadAcquire { .. }
                    | vlk_ir::ir::MachineInstruction::ArmExclusive { .. }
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
    let aliases = copies(&candidate, base);
    let Some(fields) = layout(&aliases, &memory_accesses(&candidate)) else {
        return None;
    };
    let mut end = 0;
    for (offset, ty) in &fields {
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
    Some(FixedLayout { fields, aliases })
}

fn copies(ir: &FunctionIr, base: u16) -> Vec<u16> {
    let mut definitions: BTreeMap<u16, Vec<Option<u16>>> = BTreeMap::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let source = match stmt {
            Stmt::Assign {
                dest,
                value: Expr::Reg { index, width: 64 },
                ..
            } if dest.width == 64 => Some(*index),
            _ => None,
        };
        for register in vlk_ir::ir::visit::statement_writes(stmt) {
            definitions.entry(register).or_default().push(source);
        }
    }
    let mut aliases = vec![base];
    loop {
        let mut changed = false;
        for (dest, sources) in &definitions {
            if !aliases.contains(dest)
                && sources
                    .iter()
                    .all(|source| source.is_some_and(|source| aliases.contains(&source)))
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
    fn whole(expr: &Expr, register: u16, as_value: bool) -> bool {
        match expr {
            Expr::Reg { index, width } => *index != register || (as_value && *width == 64),
            Expr::Bin {
                op: BinOp::Add | BinOp::Sub,
                lhs,
                rhs,
            } => whole(lhs, register, true) && whole(rhs, register, true),
            Expr::Load { addr, .. } => whole(addr, register, true),
            other => vlk_ir::ir::visit::children(other)
                .into_iter()
                .all(|child| whole(child, register, false)),
        }
    }
    ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(Stmt::operands)
        .all(|operand| whole(operand, register, true))
}

pub(super) fn memory_accesses(ir: &FunctionIr) -> Vec<MemoryAccess> {
    let mut touches = Vec::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let Stmt::Store { addr, width, .. } = stmt {
            touches.push(MemoryAccess {
                addr: addr.clone(),
                width: *width,
                signed: None,
            });
        }
        if let Stmt::Machine {
            instruction: vlk_ir::ir::MachineInstruction::Atomic { width, .. },
            inputs,
            ..
        } = stmt
            && let Some(addr) = inputs.first()
        {
            touches.push(MemoryAccess {
                addr: addr.clone(),
                width: *width,
                signed: None,
            });
        }
        for value in stmt.operands() {
            loads(value, &mut touches);
        }
    }
    touches
}

fn layout(aliases: &[u16], touches: &[MemoryAccess]) -> Option<Vec<(u64, CType)>> {
    layout_aliases(aliases, touches, 2)
}

pub(super) fn layout_at_least(
    base: u16,
    touches: &[MemoryAccess],
    minimum: usize,
) -> Option<Vec<(u64, CType)>> {
    layout_aliases(&[base], touches, minimum)
}

pub(super) fn layout_with_size(
    ir: &FunctionIr,
    base: u16,
    touches: &[MemoryAccess],
    size: u64,
) -> Option<Vec<(u64, CType)>> {
    if !(2..=MAX_STRUCTURE_SIZE).contains(&size) {
        return None;
    }
    let holders = holders(ir, base, true);
    let Some(touched) = split_touches(&holders, touches) else {
        return None;
    };
    for split in touched
        .iter()
        .map(|(split, _)| split)
        .chain(holders.definitions.values().flatten())
    {
        if split.scales.iter().any(|scale| !scale.is_multiple_of(size)) {
            return None;
        }
    }
    match arrange(size, base, true, &holders, &touched, 0) {
        Some(array) => Some(array.fields),
        None => None,
    }
}

pub(super) fn array_size(ir: &FunctionIr, base: u16, touches: &[MemoryAccess]) -> Option<u64> {
    array(ir, base, true, touches, 1).map(|array| array.size)
}

fn layout_aliases(
    aliases: &[u16],
    touches: &[MemoryAccess],
    minimum: usize,
) -> Option<Vec<(u64, CType)>> {
    fn uses_address(expr: &Expr, aliases: &[u16]) -> bool {
        match expr {
            Expr::Reg { index, .. } => aliases.contains(index),
            Expr::Load { .. } => false,
            other => vlk_ir::ir::visit::children(other)
                .into_iter()
                .any(|child| uses_address(child, aliases)),
        }
    }
    let mut fields: BTreeMap<(u64, u8), bool> = BTreeMap::new();
    let mut indirect = false;
    for touch in touches {
        if !uses_address(&touch.addr, aliases) {
            let mut reads = FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(&touch.addr, &mut reads);
            indirect |= aliases.iter().any(|base| reads.contains(base));
            continue;
        }
        let offset = match &touch.addr {
            Expr::Reg { index, width: 64 } if aliases.contains(index) => 0,
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (Expr::Reg { index, width: 64 }, Expr::Const(offset))
                | (Expr::Const(offset), Expr::Reg { index, width: 64 })
                    if aliases.contains(index) && *offset < 1 << 31 =>
                {
                    *offset
                }
                _ => return None,
            },
            _ => return None,
        };
        if !matches!(touch.width, 1 | 2 | 4 | 8) {
            return None;
        }
        *fields.entry((offset, touch.width)).or_default() |= touch.signed.unwrap_or(false);
    }
    if indirect {
        let mut end = 0;
        for (offset, width) in fields.keys() {
            if *offset < end {
                return None;
            }
            let Some(next) = offset.checked_add(u64::from(*width)) else {
                return None;
            };
            end = next;
        }
    }
    let Some(settled) = settle(&fields) else {
        return None;
    };
    if vlk_types::types::unions::cells(&settled).len() < minimum {
        return None;
    }
    Some(settled)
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

fn split_touches<'a>(
    holders: &PointerSources<'_>,
    touches: &'a [MemoryAccess],
) -> Option<Vec<(AddressParts, &'a MemoryAccess)>> {
    let mut touched = Vec::new();
    for touch in touches {
        match holders.split(&touch.addr) {
            Some(split) => touched.push((split, touch)),
            None if holders.exposes(&touch.addr) => return None,
            None => {}
        }
    }
    Some(touched)
}

/// The fields must sit where C would place them, so that the size is the structure's
/// own and indexing by it moves as the code does.
fn array(
    ir: &FunctionIr,
    param: u16,
    direct: bool,
    touches: &[MemoryAccess],
    minimum: usize,
) -> Option<Array> {
    array_from(&holders(ir, param, direct), param, direct, touches, minimum)
}

fn array_from(
    holders: &PointerSources<'_>,
    param: u16,
    direct: bool,
    touches: &[MemoryAccess],
    minimum: usize,
) -> Option<Array> {
    let Some(touched) = split_touches(holders, touches) else {
        return None;
    };
    let splits = || {
        touched
            .iter()
            .map(|(split, _)| split)
            .chain(holders.definitions.values().flatten())
    };
    let scale = splits()
        .flat_map(|split| split.scales.iter().copied())
        .fold(0, gcd);
    let sizes = 2..=MAX_STRUCTURE_SIZE;
    if scale != 0 {
        return sizes
            .contains(&scale)
            .then(|| arrange(scale, param, direct, holders, &touched, minimum))
            .flatten();
    }
    // Without an index, the steps of a loop's pointer give the size, or a
    // multiple of it when the loop handles several elements a turn: then
    // the fields repeat within a step.
    let step = holders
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
    let Some(whole) = arrange(step, param, direct, holders, &touched, minimum) else {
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
        Some(size) => arrange(size, param, direct, holders, &touched, minimum),
        None => Some(whole),
    }
}

fn arrange(
    size: u64,
    param: u16,
    direct: bool,
    holders: &PointerSources<'_>,
    touched: &[(AddressParts, &MemoryAccess)],
    minimum: usize,
) -> Option<Array> {
    // Where in an element each pointer points; a register stepped by whole
    // elements keeps its place.
    let mut phases: FxHashMap<Base, u64> = FxHashMap::from_iter([(Base::Slot, 0)]);
    if direct {
        phases.insert(Base::Register(param), 0);
    }
    let within = |phase: u64, constant: i64| {
        (i128::from(phase) + i128::from(constant)).rem_euclid(i128::from(size)) as u64
    };
    loop {
        let mut progress = false;
        for (register, splits) in &holders.definitions {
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
    for (register, splits) in &holders.definitions {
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
    for (split, touch) in touched {
        if !matches!(touch.width, 1 | 2 | 4 | 8) {
            return None;
        }
        let offset = within(phases[&split.base], split.constant);
        let field = fields.entry(offset).or_insert((touch.width, touch.signed));
        if field.0 != touch.width {
            return None;
        }
        match (field.1, touch.signed) {
            (Some(known), Some(signed)) if known != signed && touch.width < 4 => return None,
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
            .map(|(offset, (width, signed))| (offset, field_type(width, signed.unwrap_or(false))))
            .collect(),
        elements: holders
            .definitions
            .keys()
            .filter(|register| phases[&Base::Register(**register)] == 0)
            .copied()
            .collect(),
        phases: holders
            .definitions
            .keys()
            .filter_map(|register| {
                let phase = phases[&Base::Register(*register)];
                (phase != 0).then_some((*register, phase))
            })
            .collect(),
    })
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Base {
    Register(u16),
    Slot,
}

#[derive(Debug)]
struct AddressParts {
    base: Base,
    scales: Vec<u64>,
    constant: i64,
}

struct PointerSources<'ir> {
    direct: Option<u16>,
    slots: FxHashSet<&'ir Expr>,
    definitions: BTreeMap<u16, Vec<AddressParts>>,
}

fn holders(ir: &FunctionIr, param: u16, direct: bool) -> PointerSources<'_> {
    let stmts = || ir.blocks.iter().flat_map(|block| &block.stmts);
    let mut stored: FxHashMap<&Expr, bool> = FxHashMap::default();
    let mut values: BTreeMap<u16, Vec<Option<&Expr>>> = BTreeMap::new();
    for stmt in stmts() {
        match stmt {
            Stmt::Store {
                addr, value, width, ..
            } => {
                let from_param =
                    *width == 8 && matches!(value, Expr::Reg { index, .. } if *index == param);
                *stored.entry(addr).or_insert(true) &= from_param;
            }
            Stmt::Assign { dest, value, .. } => values
                .entry(dest.index)
                .or_default()
                .push((dest.width == 64).then_some(value)),
            _ => {}
        }
    }
    // Only registers some assignment defines can become holders.
    for stmt in stmts() {
        if !matches!(stmt, Stmt::Store { .. } | Stmt::Assign { .. }) {
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                if let Some(definitions) = values.get_mut(&register) {
                    definitions.push(None);
                }
            });
        }
    }
    let mut holders = PointerSources {
        direct: direct.then_some(param),
        slots: stored
            .into_iter()
            .filter_map(|(slot, only)| only.then_some(slot))
            .collect(),
        definitions: BTreeMap::new(),
    };
    if stmts().any(|stmt| {
        matches!(
            stmt,
            Stmt::Machine {
                instruction: vlk_ir::ir::MachineInstruction::Atomic { .. },
                ..
            }
        )
    }) {
        let sp = vlk_arch::arch::stack_pointer(ir.isa);
        if !crate::passes::memory::fixed_private_frame(ir, sp) {
            holders.slots.clear();
        } else {
            let private: FxHashSet<_> = stmts()
                .filter_map(|stmt| match stmt {
                    Stmt::Store { addr, .. }
                        if crate::passes::memory::private_address(addr, 8, sp) =>
                    {
                        Some(addr)
                    }
                    _ => None,
                })
                .collect();
            holders.slots.retain(|slot| private.contains(slot));
        }
    }
    // Every register some definition of which adds to a holder, and then
    // only those every definition of which splits, stepping themselves or
    // each other as loops do.
    let assigned = |values: &[Option<&Expr>]| values.iter().all(Option::is_some);
    loop {
        let mut grew = false;
        for (register, values) in &values {
            if *register == param || holders.definitions.contains_key(register) || !assigned(values)
            {
                continue;
            }
            if values.iter().flatten().any(|value| holders.adds_to(value)) {
                holders.definitions.insert(*register, Vec::new());
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }
    loop {
        let registers: Vec<u16> = holders.definitions.keys().copied().collect();
        let mut shrank = false;
        for register in registers {
            let splits: Option<Vec<AddressParts>> = values[&register]
                .iter()
                .map(|value| {
                    let Some(value) = value else {
                        return None;
                    };
                    holders.split(value)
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
            Expr::Reg { index, width: 64 }
                if Some(*index) == self.direct || self.definitions.contains_key(index) =>
            {
                Some(Base::Register(*index))
            }
            Expr::Load { addr, width: 8, .. } if self.slots.contains(&**addr) => Some(Base::Slot),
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
        if let Stmt::Assign { dest, .. } = stmt {
            *assigns.entry(dest.index).or_default() += 1;
        }
    }
    let mut indexes: FxHashMap<u16, (Expr, u64, (usize, usize))> = FxHashMap::default();
    for (at, block) in ir.blocks.iter().enumerate() {
        for (position, stmt) in block.stmts.iter().enumerate() {
            if let Stmt::Assign { dest, value, .. } = stmt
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
                            stmt,
                            Stmt::Store { .. }
                                | Stmt::Call { .. }
                                | Stmt::Unsupported { .. }
                                | Stmt::Machine { .. }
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
        let (register, factor) = match term {
            Expr::Reg { index, width: 64 } => (*index, 1),
            Expr::Bin {
                op: BinOp::Mul,
                lhs,
                rhs,
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (Expr::Reg { index, width: 64 }, Expr::Const(factor))
                | (Expr::Const(factor), Expr::Reg { index, width: 64 }) => (*index, *factor),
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
                (Expr::Reg { index, width: 64 }, Expr::Const(shift)) if *shift < 32 => {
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
        });
    }
    for child in vlk_ir::ir::visit::children(expr) {
        loads(child, out);
    }
}

#[cfg(test)]
mod tests;
