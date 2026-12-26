use super::{Phi, Ssa, explicit_reads, lower, lower_with, named, rename_reads, take};
use crate::registers::{RegisterMap, RegisterSet};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::cfg::{Cfg, Dominators, Liveness};
use vlk_ir::ir::visit::{assignment, children, statement_destinations, statement_loads};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Operation, Stmt, StmtKind, VALUE_BASE, VARIABLE_BASE};

#[derive(Clone, Copy)]
enum UpdateScope {
    Locals,
    Parameters,
}

/// Values joined into variables: each set is named by one of its values.
struct Classes(Vec<usize>);

impl Classes {
    /// Every value a variable of its own.
    fn apart(values: usize) -> Self {
        Self((0..values).collect())
    }

    fn root(&mut self, mut index: usize) -> usize {
        while self.0[index] != index {
            self.0[index] = self.0[self.0[index]];
            index = self.0[index];
        }
        index
    }

    fn of(&mut self, value: RegisterIndex) -> usize {
        self.root((value - VALUE_BASE) as usize)
    }

    fn webs(mut self) -> Webs {
        Webs((0..self.0.len()).map(|index| self.root(index)).collect())
    }
}

/// The values a φ joins are one variable. A φ whose value nothing in `needed` reads joins
/// nothing.
fn joined_by_phis(ssa: &Ssa, needed: &RegisterSet) -> Classes {
    let mut classes = Classes::apart(ssa.origin.len());
    for phi in needed_phis(ssa, needed) {
        for arg in &phi.args {
            let (value, arg) = (classes.of(phi.value), classes.of(*arg));
            classes.0[value] = arg;
        }
    }
    classes
}

fn needed_phis<'a>(ssa: &'a Ssa, needed: &'a RegisterSet) -> impl Iterator<Item = &'a Phi> {
    ssa.phis
        .iter()
        .flatten()
        .filter(|phi| needed.contains(phi.value))
}

/// The values the code reads or writes memory at, with what a constant was added to for
/// it, and those it returns as a pointer.
fn addresses(ssa: &Ssa) -> Vec<RegisterIndex> {
    fn note(expr: &Expr, values: &mut Vec<RegisterIndex>) {
        match expr {
            Expr::Reg {
                index,
                width: 32 | 64,
            } => values.push(*index),
            Expr::Bin {
                op: BinOp::Add | BinOp::Sub,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(..)) => note(lhs, values),
            _ => {}
        }
    }
    let mut values = Vec::new();
    for stmt in ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Store { addr, .. } => note(addr, &mut values),
            StmtKind::Ret { value, .. } if ssa.ir.declaration.ret_type.is_pointer() => {
                note(value, &mut values)
            }
            _ => {}
        }
        for (addr, _) in statement_loads(stmt) {
            note(addr, &mut values);
        }
    }
    values
}

/// What the code says of the variable a value belongs to.
#[derive(Clone, Copy, Default)]
struct Use {
    /// A φ joins it with another value.
    joined: bool,
    /// It holds an address the code uses.
    address: bool,
}

/// A value computed from another one of the same register.
struct Update {
    value: RegisterIndex,
    from: RegisterIndex,
    /// The value moves a pointer by a constant.
    pointer: bool,
}

/// Joins a value with the one it updates where a reader takes both for one variable, which
/// no φ asks for: `x = x | 1` of a local, `p = p + 8` of a pointer the code reads at, and
/// every step between two values a φ joins, as one restored from a spill before the last
/// increment of a loop.
fn join_updates(ssa: &Ssa, needed: &RegisterSet, scope: UpdateScope, classes: &mut Classes) {
    let mut uses = vec![Use::default(); classes.0.len()];
    for phi in needed_phis(ssa, needed) {
        uses[classes.of(phi.value)].joined = true;
    }
    for value in addresses(ssa) {
        uses[classes.of(value)].address = true;
    }
    let join = |classes: &mut Classes, uses: &mut [Use], value: usize, from: usize| {
        classes.0[from] = value;
        uses[value].joined |= uses[from].joined;
        uses[value].address |= uses[from].address;
    };
    let mut updates = Vec::new();
    for stmt in ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let Some((dest, value)) = assignment(stmt) else {
            continue;
        };
        let origin = ssa.register_of(dest.index);
        let local = origin >= VARIABLE_BASE;
        let parameter = ssa
            .ir
            .declaration
            .params
            .iter()
            .find(|param| param.index == origin);
        if !local && (matches!(scope, UpdateScope::Locals) || parameter.is_none()) {
            continue;
        }
        let pointer =
            parameter.is_some_and(|param| param.ty.is_pointer()) || holds_pointer(&ssa.ir, origin);
        let bitwise = matches!(
            value,
            Expr::Bin {
                op: BinOp::And | BinOp::Or | BinOp::Xor,
                ..
            }
        );
        let whole = dest.width >= vlk_arch::arch::pointer_bits(ssa.ir.isa);
        let updated = whole
            && match value {
                Expr::Bin { op, lhs, rhs, .. } if pointer => {
                    matches!(op, BinOp::Add | BinOp::Sub)
                        && matches!(rhs.as_ref(), Expr::Const(..))
                        && matches!(lhs.as_ref(), Expr::Reg { index, width }
                            if *width == dest.width && ssa.register_of(*index) == origin)
                }
                Expr::Bin { .. } => bitwise || !local,
                _ => false,
            };
        for from in explicit_reads(stmt) {
            if ssa.register_of(from) != origin {
                continue;
            }
            updates.push(Update {
                value: dest.index,
                from,
                pointer: pointer && updated,
            });
            let entered = |classes: &mut Classes| {
                ssa.entry
                    .get(&origin)
                    .is_some_and(|entry| classes.of(*entry) == classes.of(from))
            };
            let (into, joined) = (classes.of(dest.index), classes.of(from));
            if updated
                && (local || pointer || bitwise || entered(classes))
                && (!pointer || uses[into].address)
            {
                join(classes, &mut uses, into, joined);
            }
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for update in &updates {
            let (into, joined) = (classes.of(update.value), classes.of(update.from));
            if into != joined && (uses[into].joined || (update.pointer && uses[into].address)) {
                join(classes, &mut uses, into, joined);
                changed = true;
            }
        }
    }
}

/// Whether the analyses before took `variable` for a pointer.
fn holds_pointer(ir: &FunctionIr, variable: RegisterIndex) -> bool {
    ir.types
        .value_types
        .get(&variable)
        .is_some_and(vlk_types::types::CType::is_pointer)
        || ir.types.pointer_values.contains(&variable)
        || ir
            .types
            .structures
            .iter()
            .any(|structure| structure.elements.contains(&variable))
}

/// Vector register halves holding vector data rather than a scalar float: loaded with
/// the other half, read or given by an integer lane operation, computed from those
/// without floating-point arithmetic, or joined from those alone.
fn vector_values(ssa: &Ssa) -> FxHashSet<RegisterIndex> {
    let isa = ssa.ir.isa;
    let half = |value: RegisterIndex| {
        Ssa::is_value(value) && vlk_arch::arch::vector_half(isa, ssa.register_of(value)).is_some()
    };
    let mut vectors = FxHashSet::default();
    let mut derived: Vec<(RegisterIndex, FxHashSet<RegisterIndex>)> = Vec::new();
    for block in &ssa.ir.code.blocks {
        for (position, stmt) in block.stmts.iter().enumerate() {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && half(dest.index)
            {
                let mut applied = Vec::new();
                operations(value, &mut applied);
                let float = applied.iter().any(|(op, _)| op.on_floats());
                let mut lanes = false;
                for (_, args) in applied.iter().filter(|(op, _)| op.on_lanes()) {
                    lanes = true;
                    vectors.extend(args.iter().filter_map(|arg| match arg {
                        Expr::Reg { index, .. } if half(*index) => Some(*index),
                        _ => None,
                    }));
                }
                // Integer sums and products of halves are lane arithmetic too.
                if let Expr::Bin {
                    op: BinOp::Add | BinOp::Sub | BinOp::Mul,
                    lhs,
                    rhs,
                    ..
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
    let phis: FxHashMap<RegisterIndex, &Phi> = ssa
        .phis
        .iter()
        .flatten()
        .filter(|phi| half(phi.value))
        .map(|phi| (phi.value, phi))
        .collect();
    let mut joined: FxHashSet<RegisterIndex> = phis.keys().copied().collect();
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

/// The operations in `expr` with their arguments.
fn operations<'e>(expr: &'e Expr, found: &mut Vec<(Operation, &'e [Expr])>) {
    if let Expr::Apply { op, args } = expr {
        found.push((*op, args));
    }
    for child in children(expr) {
        operations(child, found);
    }
}

fn address_difference(low: &Expr, high: &Expr) -> Option<i64> {
    fn split(addr: &Expr) -> (Option<&Expr>, i64) {
        if let Expr::Const(offset, _) = addr {
            return (None, *offset as i64);
        }
        let (base, offset) = vlk_ir::ir::memory::split_offset(addr);
        (Some(base), offset)
    }
    let (low_base, low_offset) = split(low);
    let (high_base, high_offset) = split(high);
    (low_base == high_base).then(|| high_offset.wrapping_sub(low_offset))
}

/// Registers read unnamed that hold only scratch, by the block, as an
/// index or a start, and the position of the statement reading them.
pub(crate) type ScratchReads<B> = BTreeMap<(B, usize), BTreeSet<RegisterIndex>>;

/// A value read unnamed must stay in its register, except vector data a call of unknown
/// float arguments could only take as a scalar, and a value the function computes with in
/// a register a call reads besides its arguments (`AArch64`'s indirect result, `SysV`'s
/// vector count). What a call returns there may be what the next call reads.
fn unnamed_reads(ssa: &Ssa, needed: &RegisterSet) -> (RegisterSet, ScratchReads<usize>) {
    let vectors = vector_values(ssa);
    let assigned = assigned_values(ssa);
    let mut implicit = RegisterSet::default();
    let mut scratch: ScratchReads<usize> = BTreeMap::new();
    for (&(block, position), reads) in &ssa.implicit_reads {
        let stmt = &ssa.ir.code.blocks[block].stmts[position];
        let preserved: Vec<_> = stmt.preserved_output_sources().collect();
        let (floats, extra) = match &stmt.kind {
            StmtKind::Call(call) => (
                call.convention.float_arguments(),
                call.convention.call_extra(),
            ),
            _ => (&[][..], &[][..]),
        };
        for (register, value) in reads {
            if preserved.iter().any(|(_, source)| source == register)
                || (!(floats.contains(register) && vectors.contains(value))
                    && !(extra.contains(register)
                        && needed.contains(*value)
                        && assigned.contains(*value)))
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
fn assigned_values(ssa: &Ssa) -> RegisterSet {
    let mut assigned: RegisterSet = ssa
        .ir
        .code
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
            if assigned.contains(phi.value) && phi.args.iter().any(|arg| !assigned.contains(*arg)) {
                assigned.remove(phi.value);
                changed = true;
            }
        }
    }
    assigned
}

#[cfg(test)]
pub fn scratch_call_reads(ir: &FunctionIr) -> ScratchReads<u64> {
    let Some(ssa) = super::build(ir) else {
        return BTreeMap::new();
    };
    let mut needed = RegisterSet::default();
    for stmt in ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        needed.extend(explicit_reads(stmt));
    }
    unnamed_reads(&ssa, &needed)
        .1
        .into_iter()
        .map(|((block, position), registers)| ((ir.code.blocks[block].start, position), registers))
        .collect()
}

/// Names each variable of `registers` from `VARIABLE_BASE` up; the one holding the
/// entry value keeps the register, as does one a call reads or writes unnamed.
pub fn split_variables(ir: &mut FunctionIr, registers: &[RegisterIndex]) {
    split(ir, registers, UpdateScope::Locals);
}

pub fn split_render_variables(ir: &mut FunctionIr, registers: &[RegisterIndex]) {
    split(ir, registers, UpdateScope::Parameters);
}

fn split(ir: &mut FunctionIr, registers: &[RegisterIndex], scope: UpdateScope) {
    // An unknown successor could read any register.
    if ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| matches!(&stmt.kind, StmtKind::BrIndirect { .. }))
    {
        return;
    }
    // A register no statement names as one it sets gets no name, nor does a variable only
    // one does: a value of it that would keep the name is joined with that one.
    let mut variables = FxHashSet::default();
    let named = (ir.code.blocks.iter())
        .flat_map(|block| &block.stmts)
        .flat_map(statement_destinations)
        .any(|dest| {
            registers.contains(&dest.index)
                && (!ir.code.variable_registers.contains_key(&dest.index)
                    || !variables.insert(dest.index))
        });
    if !named {
        return;
    }
    // The statements dropped before left room that the function would keep.
    for block in &mut ir.code.blocks {
        block.stmts.shrink_to_fit();
    }
    let Some(ssa) = take(ir) else {
        return;
    };
    let (needed, implicit) = needed_values(&ssa);
    let mut classes = joined_by_phis(&ssa, &needed);
    join_updates(&ssa, &needed, scope, &mut classes);
    let webs = classes.webs();
    let mut kept = webs.kept(&ssa, &needed, &implicit, scope);
    for value in values_unreachable_code_hands_on(&ssa) {
        kept[webs.of(value)] = true;
    }
    // The printed code does not unwind into the middle of a block, so its names are left free.
    if matches!(scope, UpdateScope::Locals) {
        for value in values_landing_pads_find(&ssa) {
            kept[webs.of(value)] = true;
        }
    }
    let names = webs.names(&ssa, &needed, &kept, registers);
    if names.is_empty() {
        *ir = lower(ssa);
        return;
    }
    let origins: Vec<(RegisterIndex, RegisterIndex)> = names
        .iter()
        .map(|(root, name)| {
            let origin = ssa.origin[*root];
            (
                *name,
                ir.code
                    .variable_registers
                    .get(&origin)
                    .copied()
                    .unwrap_or(origin),
            )
        })
        .collect();
    let renames: FxHashMap<RegisterIndex, RegisterIndex> = (0..ssa.origin.len())
        .filter_map(|index| {
            names
                .get(&webs.0[index])
                .map(|name| (VALUE_BASE + index as RegisterIndex, *name))
        })
        .collect();
    let mut lowered = lower_with(ssa.ir, &ssa.origin, &renames);
    let clobbered = lowered.declaration.convention.clobbered();
    for register in registers.iter().filter(|register| {
        vlk_arch::arch::machine_registers().contains(register) && !clobbered.contains(**register)
    }) {
        let held: FxHashSet<RegisterIndex> = names
            .iter()
            .filter(|(root, _)| ssa.origin[**root] == *register)
            .map(|(_, name)| *name)
            .collect();
        read_held_variable(&mut lowered, *register, &held, ssa.cfg.dominators());
    }
    // A type found for several webs together may hold for none of them alone.
    for root in names.keys() {
        let divided = ssa.origin[*root];
        lowered.types.value_types.remove(&divided);
        lowered
            .types
            .pointer_values
            .retain(|variable| *variable != divided);
    }
    *ir = lowered;
    ir.code.variable_registers.extend(origins);
}

/// The values the code reads, through φs too, and those among them a statement reads
/// without naming them.
fn needed_values(ssa: &Ssa) -> (RegisterSet, RegisterSet) {
    let mut needed = RegisterSet::default();
    for stmt in ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        needed.extend(explicit_reads(stmt));
    }
    let (implicit, _) = unnamed_reads(ssa, &needed);
    needed.extend(implicit.iter());
    // A φ only a call with scratch in the register reads joins nothing, so the vector data
    // and what the register held before it can be variables apart.
    let mut pending: Vec<RegisterIndex> = needed.iter().collect();
    let mut phi_of: RegisterMap<&Phi> = RegisterMap::default();
    for phi in ssa.phis.iter().flatten() {
        phi_of.or_insert_with(phi.value, || phi);
    }
    while let Some(value) = pending.pop() {
        for arg in phi_of.get(value).into_iter().flat_map(|phi| &phi.args) {
            if needed.insert(*arg) {
                pending.push(*arg);
            }
        }
    }
    (needed, implicit)
}

/// The web of each value, by `value - VALUE_BASE`: one of its values stands for it.
struct Webs(Vec<usize>);

impl Webs {
    fn of(&self, value: RegisterIndex) -> usize {
        self.0[(value - VALUE_BASE) as usize]
    }

    /// The webs that stay in their register: what the function enters with and what a
    /// statement reads or writes there without naming it.
    fn kept(
        &self,
        ssa: &Ssa,
        needed: &RegisterSet,
        implicit: &RegisterSet,
        scope: UpdateScope,
    ) -> Vec<bool> {
        let phis = || ssa.phis.iter().flatten();
        let stmts = || ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts);
        let mut kept = vec![false; self.0.len()];
        let stay = ssa
            .entry
            .values()
            .copied()
            .chain(implicit.iter())
            .chain(
                phis()
                    .map(|phi| phi.value)
                    .filter(|value| !needed.contains(*value)),
            )
            .chain(
                ssa.implicit_writes
                    .values()
                    .flatten()
                    .map(|(_, value)| *value),
            );
        for value in stay {
            kept[self.of(value)] = true;
        }
        // One a call defines, such as its result, moves into its variable
        // right after the call, when anything reads it.
        let mut read = vec![false; self.0.len()];
        for value in stmts()
            .flat_map(explicit_reads)
            .chain(phis().flat_map(|phi| phi.args.iter().copied()))
        {
            read[self.of(value)] = true;
        }
        for output in stmts().flat_map(Stmt::call_outputs) {
            let root = self.of(output.dest.index);
            if !read[root]
                || (matches!(scope, UpdateScope::Parameters) && ssa.origin[root] < VARIABLE_BASE)
            {
                kept[root] = true;
            }
        }
        kept
    }

    /// Where the code first defines each web, a φ before the statements of its block and a
    /// call's results in the order the convention returns them.
    fn first_definitions(&self, ssa: &Ssa) -> Vec<Option<(usize, usize, RegisterIndex)>> {
        let mut first = vec![None; self.0.len()];
        let mut note = |value: RegisterIndex, at: (usize, usize, RegisterIndex)| {
            let entry = first[self.of(value)].get_or_insert(at);
            *entry = (*entry).min(at);
        };
        for (block, phis) in ssa.phis.iter().enumerate() {
            for phi in phis {
                note(phi.value, (block, 0, 0));
            }
        }
        for (block, contents) in ssa.ir.code.blocks.iter().enumerate() {
            for (position, stmt) in contents.stmts.iter().enumerate() {
                if let StmtKind::Assign { dest, .. } = &stmt.kind {
                    note(dest.index, (block, position + 1, 0));
                }
                for (rank, output) in stmt.call_outputs().iter().enumerate() {
                    note(
                        output.dest.index,
                        (block, position + 1, rank as RegisterIndex),
                    );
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
        first
    }

    /// The names of the webs of `registers` that get one, in the order the code first
    /// defines them.
    fn names(
        &self,
        ssa: &Ssa,
        needed: &RegisterSet,
        kept: &[bool],
        registers: &[RegisterIndex],
    ) -> FxHashMap<usize, RegisterIndex> {
        let first = self.first_definitions(ssa);
        // An already named local keeps its first defined web. Entry-only reads in
        // disconnected handler blocks must still see the assignment under that name.
        let mut existing: FxHashSet<RegisterIndex> = needed
            .iter()
            .map(|value| self.of(value))
            .filter(|root| kept[*root] && first[*root].is_some())
            .map(|root| ssa.origin[root])
            .collect();
        let mut order: Vec<(usize, (usize, usize, RegisterIndex))> = first
            .into_iter()
            .enumerate()
            .filter_map(|(root, at)| Some((root, at?)))
            .filter(|(root, _)| !kept[*root] && registers.contains(&ssa.origin[*root]))
            .collect();
        order.sort_by_key(|(root, at)| (*at, *root));
        let variables = &ssa.ir.code.variable_registers;
        order.retain(|(root, _)| {
            let origin = ssa.origin[*root];
            !variables.contains_key(&origin) || !existing.insert(origin)
        });
        let next = ssa
            .origin
            .iter()
            .chain(variables.keys())
            .copied()
            .filter(|index| (VARIABLE_BASE..VALUE_BASE).contains(index))
            .max()
            .map_or(VARIABLE_BASE, |index| index + 1);
        (next..)
            .zip(order)
            .map(|(name, (root, _))| (root, name))
            .collect()
    }
}

/// The function `ssa` was made of.
fn original(ssa: &Ssa) -> FunctionIr {
    lower_with(ssa.ir.clone(), &ssa.origin, &FxHashMap::default())
}

/// The values blocks no path reaches leave in registers another block may read. The blocks
/// are renamed one by one, so such a read finds the value only under the register's name.
fn values_unreachable_code_hands_on(ssa: &Ssa) -> Vec<RegisterIndex> {
    let unreachable: Vec<usize> = (0..ssa.ir.code.blocks.len())
        .filter(|block| !ssa.cfg.dominators().reachable(*block))
        .collect();
    if unreachable.is_empty() {
        return Vec::new();
    }
    let ir = original(ssa);
    let cfg = Cfg::of(&ir);
    let live = Liveness::of(&ir);
    unreachable
        .into_iter()
        .flat_map(|block| {
            let next: Vec<usize> = cfg.successors[block]
                .iter()
                .chain(cfg.landing_pads(block))
                .copied()
                .collect();
            let live = &live;
            (0..ssa.ir.code.blocks[block].stmts.len())
                .flat_map(move |position| ssa.defined((block, position)))
                .filter(move |value| {
                    let register = ssa.register_of(*value);
                    next.iter().any(|next| live.enters(*next, register))
                })
        })
        .collect()
}

/// The values that have to stay in their registers for landing pads. Unwinding leaves a
/// block at a call, with what the call changed in its registers, and enters a pad there: a
/// register the pad reads that the block changes from that call on keeps the value
/// the block leaves in it, and the one the pad takes.
fn values_landing_pads_find(ssa: &Ssa) -> Vec<RegisterIndex> {
    let mut found = Vec::new();
    if ssa.ir.code.landing_pads.is_empty() {
        return found;
    }
    let ir = original(ssa);
    let cfg = Cfg::of(&ir);
    let live = Liveness::of(&ir);
    for (block, body) in ir.code.blocks.iter().enumerate() {
        let pads = cfg.landing_pads(block);
        if pads.is_empty() {
            continue;
        }
        let stmts = &body.stmts;
        let first = cfg.unwinds[block][0].position;
        let late: FxHashSet<RegisterIndex> = (first..stmts.len())
            .flat_map(|position| ssa.defined((block, position)))
            .map(|value| ssa.register_of(value))
            .chain(stmts[first..].iter().flat_map(Stmt::call_clobbers))
            .collect();
        for register in late
            .into_iter()
            .filter(|register| pads.iter().any(|pad| live.enters(*pad, *register)))
        {
            found.extend(value_on_exit(ssa, block, register));
            found.extend(
                pads.iter()
                    .flat_map(|pad| &ssa.phis[*pad])
                    .map(|phi| phi.value)
                    .filter(|value| ssa.register_of(*value) == register),
            );
        }
    }
    found
}

/// The value `register` holds when `block` ends; none for one the function enters with
/// unread.
fn value_on_exit(ssa: &Ssa, mut block: usize, register: RegisterIndex) -> Option<RegisterIndex> {
    let held = |value: &RegisterIndex| ssa.register_of(*value) == register;
    loop {
        let defined = (0..ssa.ir.code.blocks[block].stmts.len())
            .rev()
            .flat_map(|position| ssa.defined((block, position)))
            .chain(ssa.phis[block].iter().map(|phi| phi.value))
            .find(held);
        if defined.is_some() {
            return defined;
        }
        let Some(dominator) = ssa.cfg.dominators().idom[block] else {
            return ssa.entry.get(&register).copied();
        };
        block = dominator;
    }
}

/// Code no path reaches, as a landing pad the unwinder enters, finds a callee-saved
/// register holding what it held across the calls: the variable of `held` that `register`
/// holds at every call, when that is one.
fn read_held_variable(
    ir: &mut FunctionIr,
    register: RegisterIndex,
    held: &FxHashSet<RegisterIndex>,
    dominators: &Dominators,
) {
    let Some(variable) = held_across_calls(ir, held, dominators) else {
        return;
    };
    for (block, contents) in ir.code.blocks.iter_mut().enumerate() {
        if dominators.reachable(block) {
            continue;
        }
        for stmt in &mut contents.stmts {
            rename_reads(stmt, &mut |index| {
                if index == register { variable } else { index }
            });
            if vlk_ir::ir::visit::statement_writes_register(stmt, register) {
                break;
            }
        }
    }
}

/// The one variable of `held` that every call the entry reaches finds in
/// the register they share, following the writes of them forward. A tail
/// call has left the frame, so no landing pad of it can be entered.
fn held_across_calls(
    ir: &FunctionIr,
    held: &FxHashSet<RegisterIndex>,
    dominators: &Dominators,
) -> Option<RegisterIndex> {
    if held.is_empty() {
        return None;
    }
    let successors = Cfg::normal(&ir.code.blocks).successors;
    // Per block on entry: the variable in the register, `Some(None)` when
    // paths disagree or none was written.
    let mut entry: Vec<Option<Option<RegisterIndex>>> = vec![None; ir.code.blocks.len()];
    entry[0] = Some(None);
    let mut work = vec![0];
    let merge = |before, current| match before {
        None => current,
        Some(old) if old == current => current,
        Some(_) => None,
    };
    let mut seen: Option<Option<RegisterIndex>> = None;
    while let Some(index) = work.pop() {
        let mut current = entry[index].expect("visited");
        let stmts = &ir.code.blocks[index].stmts;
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
