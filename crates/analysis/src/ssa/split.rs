use super::{Phi, Ssa, build, explicit_reads, lower_with, named, rename_reads};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};
use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind, VALUE_BASE};

#[derive(Clone, Copy)]
enum UpdateScope {
    Locals,
    Parameters,
}

/// The values joined through φs: each set is one variable of the program.
/// A φ whose value nothing in `needed` reads joins nothing.
fn congruence_classes(ssa: &Ssa, needed: &FxHashSet<u16>, scope: UpdateScope) -> Vec<usize> {
    let mut parent: Vec<usize> = (0..ssa.origin.len()).collect();
    fn find(parent: &mut [usize], mut index: usize) -> usize {
        while parent[index] != index {
            parent[index] = parent[parent[index]];
            index = parent[index];
        }
        index
    }
    for phi in ssa.phis.iter().flatten() {
        if !needed.contains(&phi.value) {
            continue;
        }
        let value = usize::from(phi.value - VALUE_BASE);
        for arg in &phi.args {
            let (a, b) = (
                find(&mut parent, value),
                find(&mut parent, usize::from(arg - VALUE_BASE)),
            );
            parent[a] = b;
        }
    }
    // Intermediate updates of a loop-carried local belong to that local too,
    // including a value restored from a spill before the final increment.
    let mut joined_phi = vec![false; parent.len()];
    for phi in ssa.phis.iter().flatten() {
        if needed.contains(&phi.value) {
            let root = find(&mut parent, usize::from(phi.value - VALUE_BASE));
            joined_phi[root] = true;
        }
    }
    fn note_address(expr: &Expr, values: &mut FxHashSet<u16>) {
        match expr {
            Expr::Reg {
                index,
                width: 32 | 64,
            } => {
                values.insert(*index);
            }
            Expr::Bin {
                op: vlk_ir::ir::BinOp::Add | vlk_ir::ir::BinOp::Sub,
                lhs,
                rhs,
            } if matches!(rhs.as_ref(), Expr::Const(_)) => note_address(lhs, values),
            _ => {}
        }
    }
    fn memory_addresses(expr: &Expr, values: &mut FxHashSet<u16>) {
        if let Expr::Load { addr, .. } = expr {
            note_address(addr, values);
        }
        for child in vlk_ir::ir::visit::children(expr) {
            memory_addresses(child, values);
        }
    }
    let mut addresses = FxHashSet::default();
    for stmt in ssa.ir.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Store { addr, .. } => note_address(addr, &mut addresses),
            StmtKind::Ret { value, .. } if ssa.ir.ret_type.is_pointer() => {
                note_address(value, &mut addresses)
            }
            _ => {}
        }
        for operand in stmt.operands() {
            memory_addresses(operand, &mut addresses);
        }
    }
    let mut addressed = vec![false; parent.len()];
    for value in addresses {
        let root = find(&mut parent, usize::from(value - VALUE_BASE));
        addressed[root] = true;
    }
    let mut updates = Vec::new();
    for stmt in ssa.ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
            let defined = usize::from(dest.index - VALUE_BASE);
            let origin = ssa.origin[defined];
            let parameter = ssa.ir.params.iter().find(|param| param.index == origin);
            if origin < vlk_ir::ir::VARIABLE_BASE
                && (matches!(scope, UpdateScope::Locals) || parameter.is_none())
            {
                continue;
            }
            let pointer = parameter.is_some_and(|param| param.ty.is_pointer())
                || ssa
                    .ir
                    .value_types
                    .get(&origin)
                    .is_some_and(vlk_types::types::CType::is_pointer)
                || ssa.ir.pointer_values.contains(&origin)
                || ssa
                    .ir
                    .structures
                    .iter()
                    .any(|structure| structure.elements.contains(&origin));
            let updated = dest.width >= vlk_arch::arch::pointer_bytes(ssa.ir.isa) * 8
                && match value {
                    Expr::Bin {
                        op: vlk_ir::ir::BinOp::And | vlk_ir::ir::BinOp::Or | vlk_ir::ir::BinOp::Xor,
                        ..
                    } => !pointer,
                    Expr::Bin {
                        op: vlk_ir::ir::BinOp::Add | vlk_ir::ir::BinOp::Sub,
                        lhs,
                        rhs,
                    } if pointer => {
                        matches!((lhs.as_ref(), rhs.as_ref()), (Expr::Reg { index, width }, Expr::Const(_)) if *width == dest.width && ssa.register_of(*index) == origin)
                    }
                    Expr::Bin { .. } if origin < vlk_ir::ir::VARIABLE_BASE && !pointer => true,
                    _ => false,
                };
            for read in explicit_reads(stmt) {
                let used = usize::from(read - VALUE_BASE);
                if origin == ssa.origin[used] {
                    updates.push((defined, used, pointer && updated));
                    let entry_update = origin >= vlk_ir::ir::VARIABLE_BASE
                        || pointer
                        || matches!(
                            value,
                            Expr::Bin {
                                op: vlk_ir::ir::BinOp::And
                                    | vlk_ir::ir::BinOp::Or
                                    | vlk_ir::ir::BinOp::Xor,
                                ..
                            }
                        )
                        || ssa.entry.get(&origin).is_some_and(|entry| {
                            find(&mut parent, usize::from(*entry - VALUE_BASE))
                                == find(&mut parent, used)
                        });
                    let address_update = !pointer || addressed[find(&mut parent, defined)];
                    if updated && entry_update && address_update {
                        let a = find(&mut parent, defined);
                        let b = find(&mut parent, used);
                        parent[b] = a;
                        joined_phi[a] |= joined_phi[b];
                        addressed[a] |= addressed[b];
                    }
                }
            }
        }
    }
    loop {
        let mut changed = false;
        for &(defined, used, pointer_update) in &updates {
            let a = find(&mut parent, defined);
            let b = find(&mut parent, used);
            if a != b && (joined_phi[a] || (pointer_update && addressed[a])) {
                parent[b] = a;
                joined_phi[a] |= joined_phi[b];
                addressed[a] |= addressed[b];
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    (0..parent.len())
        .map(|index| find(&mut parent, index))
        .collect()
}

/// Vector register halves holding vector data rather than a scalar float: loaded with
/// the other half, read or given by an integer lane operation, computed from those
/// without floating-point arithmetic, or joined from those alone.
fn vector_values(ssa: &Ssa) -> FxHashSet<u16> {
    let isa = ssa.ir.isa;
    let half = |value: u16| {
        Ssa::is_value(value) && vlk_arch::arch::vector_half(isa, ssa.register_of(value)).is_some()
    };
    let mut vectors = FxHashSet::default();
    let mut derived: Vec<(u16, FxHashSet<u16>)> = Vec::new();
    for block in &ssa.ir.blocks {
        for (position, stmt) in block.stmts.iter().enumerate() {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && half(dest.index)
            {
                let mut lanes = false;
                let mut float = false;
                lane_operands(value, &mut lanes, &mut float, &mut vectors, &half);
                // Integer sums and products of halves are lane arithmetic too.
                if let Expr::Bin {
                    op: vlk_ir::ir::BinOp::Add | vlk_ir::ir::BinOp::Sub | vlk_ir::ir::BinOp::Mul,
                    lhs,
                    rhs,
                } = value
                {
                    lanes = true;
                    for operand in [lhs, rhs] {
                        if let Expr::Reg { index, .. } = operand.as_ref()
                            && half(*index)
                        {
                            vectors.insert(*index);
                        }
                    }
                }
                if lanes && !float {
                    vectors.insert(dest.index);
                }
                let expected = match vlk_arch::arch::vector_half(isa, ssa.register_of(dest.index)) {
                    Some(true) => -8,
                    _ => 8,
                };
                if let Expr::Load { addr, width: 8, .. } = value
                    && let Some(other) = [position.checked_sub(1), Some(position + 1)]
                        .into_iter()
                        .flatten()
                        .find_map(|at| match block.stmts.get(at) {
                            Some(Stmt {
                                kind:
                                    StmtKind::Assign {
                                        dest: other,
                                        value:
                                            Expr::Load {
                                                addr: other_addr,
                                                width: 8,
                                                ..
                                            },
                                        ..
                                    },
                                ..
                            }) if half(other.index)
                                && ssa.register_of(other.index) ^ 1
                                    == ssa.register_of(dest.index)
                                && address_difference(addr, other_addr) == Some(expected) =>
                            {
                                Some(other.index)
                            }
                            _ => None,
                        })
                {
                    vectors.insert(dest.index);
                    vectors.insert(other);
                }
                if !float {
                    let mut reads = FxHashSet::default();
                    named(value, &mut reads);
                    derived.push((dest.index, reads));
                }
            }
        }
    }
    // A φ joins vector data when every value it joins is vector data: one that may join a
    // scalar float, as a callee returns, may hold that float. Each φ is taken to join
    // vector data until a value it joins is found not to.
    let phis: FxHashMap<u16, &Phi> = ssa
        .phis
        .iter()
        .flatten()
        .filter(|phi| half(phi.value))
        .map(|phi| (phi.value, phi))
        .collect();
    let mut joined: FxHashSet<u16> = phis.keys().copied().collect();
    loop {
        let mut held = vectors.clone();
        held.extend(&joined);
        loop {
            let before = held.len();
            for (value, reads) in &derived {
                if reads.iter().any(|read| held.contains(read)) {
                    held.insert(*value);
                }
            }
            if held.len() == before {
                break;
            }
        }
        let before = joined.len();
        joined.retain(|value| phis[value].args.iter().all(|arg| held.contains(arg)));
        if joined.len() == before {
            return held;
        }
    }
}

/// Notes whether `expr` holds an integer lane operation or floating-point
/// arithmetic, adding the vector halves a lane operation reads to `vectors`.
fn lane_operands(
    expr: &Expr,
    lanes: &mut bool,
    float: &mut bool,
    vectors: &mut FxHashSet<u16>,
    half: &dyn Fn(u16) -> bool,
) {
    use vlk_ir::ir::Operation;
    if let Expr::Apply { op, args } = expr {
        match op {
            Operation::Lanes(..)
            | Operation::InterleaveLow(_)
            | Operation::InterleaveHigh(_)
            | Operation::SignBits(_)
            | Operation::SumLanes(_)
            | Operation::Pack { .. }
            | Operation::MultiplyAddPairs
            | Operation::SumAbsoluteDifferences
            | Operation::SumLanesLong { .. } => {
                *lanes = true;
                for arg in args {
                    if let Expr::Reg { index, .. } = arg
                        && half(*index)
                    {
                        vectors.insert(*index);
                    }
                }
            }
            Operation::FloatAdd(_)
            | Operation::FloatSub(_)
            | Operation::FloatMul(_)
            | Operation::FloatDiv(_)
            | Operation::FloatSqrt(_)
            | Operation::FloatNegate(_)
            | Operation::FloatAbs(_)
            | Operation::FloatMulAdd(_)
            | Operation::FloatExtreme { .. }
            | Operation::FloatEqual(_)
            | Operation::FloatLess(_)
            | Operation::FloatLessEqual(_)
            | Operation::FloatUnordered(_)
            | Operation::Extended(
                vlk_ir::ir::ExtendedOp::Equal
                | vlk_ir::ir::ExtendedOp::Less
                | vlk_ir::ir::ExtendedOp::LessEqual
                | vlk_ir::ir::ExtendedOp::Unordered,
            )
            | Operation::IntToFloat { .. }
            | Operation::FloatToInt { .. }
            | Operation::FloatRound(..)
            | Operation::FloatConvert { .. }
            | Operation::ExtendSignificand(_)
            | Operation::ExtendTop(_)
            | Operation::RoundExtended(_)
            | Operation::FloatQuiet(_)
            | Operation::Extended(_) => *float = true,
            _ => {}
        }
    }
    for child in vlk_ir::ir::visit::children(expr) {
        lane_operands(child, lanes, float, vectors, half);
    }
}

fn address_difference(low: &Expr, high: &Expr) -> Option<i64> {
    fn split(addr: &Expr) -> (Option<&Expr>, i64) {
        match addr {
            Expr::Const(offset) => (None, *offset as i64),
            Expr::Bin {
                op: vlk_ir::ir::BinOp::Add,
                lhs,
                rhs,
            } => match rhs.as_ref() {
                Expr::Const(offset) => (Some(lhs), *offset as i64),
                _ => (Some(addr), 0),
            },
            _ => (Some(addr), 0),
        }
    }
    let (low_base, low_offset) = split(low);
    let (high_base, high_offset) = split(high);
    (low_base == high_base).then(|| high_offset.wrapping_sub(low_offset))
}

/// Registers read unnamed that hold only scratch, by the block, as an
/// index or a start, and the position of the statement reading them.
pub(crate) type ScratchReads<B> = BTreeMap<(B, usize), BTreeSet<u16>>;

/// A value read unnamed must stay in its register, except vector data a call of unknown
/// float arguments could only take as a scalar, and a value the function computes with in
/// a register a call reads besides its arguments (`AArch64`'s indirect result, `SysV`'s
/// vector count). What a call returns there may be what the next call reads.
fn unnamed_reads(ssa: &Ssa, needed: &FxHashSet<u16>) -> (FxHashSet<u16>, ScratchReads<usize>) {
    let vectors = vector_values(ssa);
    let assigned = assigned_values(ssa);
    let mut implicit: FxHashSet<u16> = FxHashSet::default();
    let mut scratch: ScratchReads<usize> = BTreeMap::new();
    for (&(block, position), reads) in &ssa.implicit_reads {
        let stmt = &ssa.ir.blocks[block].stmts[position];
        let preserved = stmt.preserved_output_sources();
        let (floats, extra) = match &stmt.kind {
            StmtKind::Call(Call { convention, .. }) => {
                (convention.float_arguments(), convention.call_extra())
            }
            _ => (&[][..], &[][..]),
        };
        for (register, value) in reads {
            if preserved.iter().any(|(_, source)| source == register)
                || (!(floats.contains(register) && vectors.contains(value))
                    && !(extra.contains(register)
                        && needed.contains(value)
                        && assigned.contains(value)))
            {
                implicit.insert(*value);
            } else {
                scratch
                    .entry((block, position))
                    .or_default()
                    .insert(*register);
            }
        }
    }
    (implicit, scratch)
}

/// The values assignments compute, directly or through φs of them alone.
fn assigned_values(ssa: &Ssa) -> FxHashSet<u16> {
    let mut assigned: FxHashSet<u16> = ssa
        .ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, .. } => Some(dest.index),
            _ => None,
        })
        .chain(ssa.phis.iter().flatten().map(|phi| phi.value))
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for phi in ssa.phis.iter().flatten() {
            if assigned.contains(&phi.value) && phi.args.iter().any(|arg| !assigned.contains(arg)) {
                assigned.remove(&phi.value);
                changed = true;
            }
        }
    }
    assigned
}

#[cfg(test)]
pub fn scratch_call_reads(ir: &FunctionIr) -> ScratchReads<u64> {
    let Some(ssa) = build(ir) else {
        return BTreeMap::new();
    };
    let mut needed: FxHashSet<u16> = FxHashSet::default();
    for stmt in ssa.ir.blocks.iter().flat_map(|block| &block.stmts) {
        needed.extend(explicit_reads(stmt));
    }
    unnamed_reads(&ssa, &needed)
        .1
        .into_iter()
        .map(|((block, position), registers)| ((ir.blocks[block].start, position), registers))
        .collect()
}

/// Names each variable of `registers` from `VARIABLE_BASE` up; the one holding the
/// entry value keeps the register, as does one a call reads or writes unnamed.
pub fn split_variables(ir: &mut FunctionIr, registers: &[u16]) {
    split(ir, registers, UpdateScope::Locals);
}

pub fn split_render_variables(ir: &mut FunctionIr, registers: &[u16]) {
    split(ir, registers, UpdateScope::Parameters);
}

fn split(ir: &mut FunctionIr, registers: &[u16], scope: UpdateScope) {
    // An unknown successor could read any register.
    if ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| matches!(&stmt.kind, StmtKind::BrIndirect { .. }))
    {
        return;
    }
    let Some(ssa) = build(ir) else {
        return;
    };
    let mut needed: FxHashSet<u16> = FxHashSet::default();
    for stmt in ssa.ir.blocks.iter().flat_map(|block| &block.stmts) {
        needed.extend(explicit_reads(stmt));
    }
    let (implicit, _) = unnamed_reads(&ssa, &needed);
    needed.extend(&implicit);
    // A φ only such a call reads joins nothing, so the vector data and what
    // the register held before it can be variables apart.
    let mut pending: Vec<u16> = needed.iter().copied().collect();
    let phi_of: FxHashMap<u16, &Phi> = ssa
        .phis
        .iter()
        .flatten()
        .map(|phi| (phi.value, phi))
        .collect();
    while let Some(value) = pending.pop() {
        for arg in phi_of
            .get(&value)
            .map(|phi| &phi.args)
            .into_iter()
            .flatten()
        {
            if needed.insert(*arg) {
                pending.push(*arg);
            }
        }
    }
    let class = congruence_classes(&ssa, &needed, scope);
    let mut kept: FxHashSet<usize> = ssa
        .entry
        .values()
        .chain(&implicit)
        .chain(phi_of.keys().filter(|value| !needed.contains(value)))
        .map(|value| class[usize::from(value - VALUE_BASE)])
        .collect();
    // One a call defines, such as its result, moves into its variable
    // right after the call, when anything reads it.
    let mut read: FxHashSet<usize> = FxHashSet::default();
    for stmt in ssa.ir.blocks.iter().flat_map(|block| &block.stmts) {
        for value in explicit_reads(stmt) {
            if Ssa::is_value(value) {
                read.insert(class[usize::from(value - VALUE_BASE)]);
            }
        }
    }
    for arg in ssa.phis.iter().flatten().flat_map(|phi| &phi.args) {
        read.insert(class[usize::from(arg - VALUE_BASE)]);
    }
    for defined in ssa.implicit_writes.values() {
        for (_, value) in defined {
            let root = class[usize::from(value - VALUE_BASE)];
            kept.insert(root);
        }
    }
    for output in ssa
        .ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(Stmt::call_outputs)
    {
        let root = class[usize::from(output.dest.index - VALUE_BASE)];
        if !read.contains(&root)
            || (matches!(scope, UpdateScope::Parameters)
                && ssa.origin[root] < vlk_ir::ir::VARIABLE_BASE)
        {
            kept.insert(root);
        }
    }
    // Unwinding leaves a block at a call, with what the call changed in its registers, and
    // enters a landing pad there: a register the pad reads that the block changes from its
    // first call on keeps the value the block leaves in it, and the one the pad takes. The
    // printed code does not unwind into the middle of a block, so its names are left free.
    if matches!(scope, UpdateScope::Locals) && !ir.landing_pads.is_empty() {
        let edges = vlk_ir::ir::cfg::all_edges(&ir.blocks, &ir.landing_pads);
        let live = vlk_ir::ir::cfg::live_in(ir);
        for (block, edges) in edges.iter().enumerate() {
            if edges.exceptional.is_empty() {
                continue;
            }
            let stmts = &ssa.ir.blocks[block].stmts;
            let Some(first) = stmts.iter().position(|stmt| {
                matches!(&stmt.kind, StmtKind::Call(_) | StmtKind::Unsupported { .. })
            }) else {
                continue;
            };
            let defined: Vec<Vec<u16>> = (0..stmts.len())
                .map(|position| defined_at(&ssa, block, position))
                .collect();
            let late: FxHashSet<u16> = defined[first..]
                .iter()
                .flatten()
                .map(|value| ssa.register_of(*value))
                .chain(stmts[first..].iter().flat_map(Stmt::call_clobbers))
                .collect();
            for register in late.into_iter().filter(|register| {
                edges
                    .exceptional
                    .iter()
                    .any(|pad| live[*pad].contains(register))
            }) {
                let mut values: Vec<u16> = defined
                    .iter()
                    .flatten()
                    .rev()
                    .copied()
                    .find(|value| ssa.register_of(*value) == register)
                    .or_else(|| value_on_entry(&ssa, block, register))
                    .into_iter()
                    .collect();
                for pad in &edges.exceptional {
                    values.extend(
                        ssa.phis[*pad]
                            .iter()
                            .map(|phi| phi.value)
                            .filter(|value| ssa.register_of(*value) == register),
                    );
                }
                for value in values {
                    kept.insert(class[usize::from(value - VALUE_BASE)]);
                }
            }
        }
    }
    // Code no path reaches keeps its registers.
    let dominators = &ssa.dominators;
    for (block, contents) in ssa.ir.blocks.iter().enumerate() {
        if dominators.reachable(block) {
            continue;
        }
        for stmt in &contents.stmts {
            let mut stmt = stmt.clone();
            for dest in vlk_ir::ir::visit::statement_destinations_mut(&mut stmt) {
                kept.insert(class[usize::from(dest.index - VALUE_BASE)]);
            }
        }
    }
    // Number the new variables in the order their first definitions appear
    // in the code, a φ before the statements of its block and a call's
    // results in the order the convention returns them.
    let mut first: FxHashMap<usize, (usize, usize, u16)> = FxHashMap::default();
    let mut note = |value: u16, at: (usize, usize, u16)| {
        let root = class[usize::from(value - VALUE_BASE)];
        let entry = first.entry(root).or_insert(at);
        *entry = (*entry).min(at);
    };
    for (block, list) in ssa.phis.iter().enumerate() {
        for phi in list {
            note(phi.value, (block, 0, 0));
        }
    }
    for (block, contents) in ssa.ir.blocks.iter().enumerate() {
        for (position, stmt) in contents.stmts.iter().enumerate() {
            if let StmtKind::Assign { dest, .. } = &stmt.kind {
                note(dest.index, (block, position + 1, 0));
            }
            for (rank, output) in stmt.call_outputs().iter().enumerate() {
                note(output.dest.index, (block, position + 1, rank as u16));
            }
            for (register, value) in ssa
                .implicit_writes
                .get(&(block, position))
                .into_iter()
                .flatten()
            {
                note(*value, (block, position + 1, *register));
            }
        }
    }
    // An already named local keeps its first defined web. Entry-only reads in
    // disconnected handler blocks must still see the assignment under that name.
    let mut existing: FxHashSet<u16> = needed
        .iter()
        .map(|value| class[usize::from(*value - VALUE_BASE)])
        .filter(|root| kept.contains(root) && first.contains_key(root))
        .map(|root| ssa.origin[root])
        .collect();
    let mut order: Vec<(usize, (usize, usize, u16))> = first
        .into_iter()
        .filter(|(root, _)| registers.contains(&ssa.origin[*root]) && !kept.contains(root))
        .collect();
    order.sort_by_key(|(root, at)| (*at, *root));
    order.retain(|(root, _)| {
        let origin = ssa.origin[*root];
        !ir.variable_registers.contains_key(&origin) || !existing.insert(origin)
    });
    let next = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(|stmt| {
            let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
            writes.into_iter().chain(reads)
        })
        .chain(ir.variable_registers.keys().copied())
        .filter(|index| (vlk_ir::ir::VARIABLE_BASE..VALUE_BASE).contains(index))
        .max()
        .map_or(vlk_ir::ir::VARIABLE_BASE, |index| index.saturating_add(1));
    if order.len() > usize::from(VALUE_BASE.saturating_sub(next)) {
        return;
    }
    let names: FxHashMap<usize, u16> = order
        .into_iter()
        .enumerate()
        .map(|(index, (root, _))| (root, next + index as u16))
        .collect();
    if names.is_empty() {
        return;
    }
    let origins: Vec<(u16, u16)> = names
        .iter()
        .map(|(root, name)| {
            let origin = ssa.origin[*root];
            (
                *name,
                ir.variable_registers
                    .get(&origin)
                    .copied()
                    .unwrap_or(origin),
            )
        })
        .collect();
    let renames: FxHashMap<u16, u16> = (0..ssa.origin.len())
        .filter_map(|index| {
            names
                .get(&class[index])
                .map(|name| (VALUE_BASE + index as u16, *name))
        })
        .collect();
    let mut lowered = lower_with(&ssa, &renames);
    // Code no path reaches, as a landing pad the unwinder enters, finds a
    // callee-saved register holding what it held across the calls: the
    // variable the register holds at every call, when that is one.
    let clobbered = ir.convention.clobbered();
    for register in registers.iter().filter(|register| {
        vlk_arch::arch::machine_registers().contains(register) && !clobbered.contains(register)
    }) {
        let held: FxHashSet<u16> = names
            .iter()
            .filter(|(root, _)| ssa.origin[**root] == *register)
            .map(|(_, name)| *name)
            .collect();
        let Some(variable) = held_across_calls(&lowered, &held, dominators) else {
            continue;
        };
        for (block, contents) in lowered.blocks.iter_mut().enumerate() {
            if dominators.reachable(block) {
                continue;
            }
            for stmt in &mut contents.stmts {
                rename_reads(stmt, &mut |index| {
                    if index == *register { variable } else { index }
                });
                if vlk_ir::ir::visit::statement_writes_register(stmt, *register) {
                    break;
                }
            }
        }
    }
    *ir = lowered;
    ir.variable_registers.extend(origins);
}

/// The values the statement at `position` of `block` defines.
fn defined_at(ssa: &Ssa, block: usize, position: usize) -> Vec<u16> {
    let mut stmt = ssa.ir.blocks[block].stmts[position].clone();
    vlk_ir::ir::visit::statement_destinations_mut(&mut stmt)
        .into_iter()
        .map(|dest| dest.index)
        .filter(|index| Ssa::is_value(*index))
        .chain(
            ssa.implicit_writes
                .get(&(block, position))
                .into_iter()
                .flatten()
                .map(|(_, value)| *value),
        )
        .collect()
}

/// The value `register` holds when `block` starts: its φ there, or the value it holds
/// when the block's immediate dominator ends; none for one the function enters with
/// unread.
fn value_on_entry(ssa: &Ssa, mut block: usize, register: u16) -> Option<u16> {
    loop {
        if let Some(phi) = ssa.phis[block]
            .iter()
            .find(|phi| ssa.register_of(phi.value) == register)
        {
            return Some(phi.value);
        }
        let Some(dominator) = ssa.dominators.idom[block] else {
            return ssa.entry.get(&register).copied();
        };
        for position in (0..ssa.ir.blocks[dominator].stmts.len()).rev() {
            if let Some(value) = defined_at(ssa, dominator, position)
                .into_iter()
                .find(|value| ssa.register_of(*value) == register)
            {
                return Some(value);
            }
        }
        block = dominator;
    }
}

/// The one variable of `held` that every call the entry reaches finds in
/// the register they share, following the writes of them forward. A tail
/// call has left the frame, so no landing pad of it can be entered.
fn held_across_calls(
    ir: &FunctionIr,
    held: &FxHashSet<u16>,
    dominators: &vlk_ir::ir::cfg::Dominators,
) -> Option<u16> {
    if held.is_empty() {
        return None;
    }
    let successors = vlk_ir::ir::cfg::block_successors(&ir.blocks);
    // Per block on entry: the variable in the register, `Some(None)` when
    // paths disagree or none was written.
    let mut entry: Vec<Option<Option<u16>>> = vec![None; ir.blocks.len()];
    entry[0] = Some(None);
    let mut work = vec![0];
    let merge = |before, current| match before {
        None => current,
        Some(old) if old == current => current,
        Some(_) => None,
    };
    let mut seen: Option<Option<u16>> = None;
    while let Some(index) = work.pop() {
        let mut current = entry[index].expect("visited");
        let stmts = &ir.blocks[index].stmts;
        for (position, stmt) in stmts.iter().enumerate() {
            match &stmt.kind {
                StmtKind::Assign { dest, .. } if held.contains(&dest.index) => {
                    current = Some(dest.index);
                }
                StmtKind::Call(_)
                    if matches!(
                        stmts.get(position + 1),
                        Some(Stmt {
                            kind: StmtKind::Ret { .. },
                            ..
                        })
                    ) => {}
                StmtKind::Call(_) => {
                    seen = Some(merge(seen, current));
                }
                _ => {}
            }
        }
        for &next in &successors[index] {
            if !dominators.reachable(next) {
                continue;
            }
            let merged = merge(entry[next], current);
            if entry[next] != Some(merged) {
                entry[next] = Some(merged);
                work.push(next);
            }
        }
    }
    seen.flatten()
}

#[cfg(test)]
mod split_tests;
