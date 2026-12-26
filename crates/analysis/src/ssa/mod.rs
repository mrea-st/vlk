//! Every definition of a register becomes a value of its own, a register index from
//! `VALUE_BASE` up, so the expression types, interpreter and simplifier work unchanged.
//! Implicit reads and writes, such as a call's arguments and clobbers, are kept beside.

mod demand;
pub(crate) mod memory;
pub(crate) mod multiples;
pub mod split;

pub(crate) use demand::entry_demands_for;
pub(crate) use demand::{
    demanded_bits, needed, needed_by, operand_demand, read_for, statement_demand,
};
pub use demand::{
    entry_demands, narrow_partial_writes, needed_as_words, result_demands, unobserved_on_entry,
};
pub use split::{split_render_variables, split_variables};

pub mod ranges;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use crate::registers::RegisterMap;
use vlk_ir::ir::cfg::{Cfg, Liveness};
use vlk_ir::ir::{Call, CallOutput, Expr, FunctionIr, RegRef, Stmt, StmtKind, VALUE_BASE};
use vlk_types::types::Registers;

/// The predecessor standing for the call into the function.
pub const ENTRY: usize = usize::MAX;

/// The value a block starts with for one register, chosen by the
/// predecessor the path came from.
#[derive(Debug, Clone)]
pub struct Phi {
    pub value: RegisterIndex,
    /// One value per predecessor, in the order of `Ssa::predecessors`; the
    /// entry block's first is the value the function was called with.
    pub args: Vec<RegisterIndex>,
}

#[derive(Debug, Clone)]
pub struct Ssa {
    pub ir: FunctionIr,
    /// The blocks each block is entered from; the entry block's list starts
    /// with `ENTRY`, the call into the function.
    pub predecessors: Vec<Vec<usize>>,
    /// The graph, in which a switch with unknown cases leads to every block after it.
    pub cfg: Cfg,
    pub phis: Vec<Vec<Phi>>,
    /// The register each value stands for, by `value - VALUE_BASE`.
    pub origin: Vec<RegisterIndex>,
    pub entry: FxHashMap<RegisterIndex, RegisterIndex>,
    pub implicit_reads: FxHashMap<(usize, usize), Vec<(RegisterIndex, RegisterIndex)>>,
    pub implicit_writes: FxHashMap<(usize, usize), Vec<(RegisterIndex, RegisterIndex)>>,
}

impl Ssa {
    #[must_use]
    pub fn register_of(&self, value: RegisterIndex) -> RegisterIndex {
        self.origin[(value - VALUE_BASE) as usize]
    }

    /// The values the statement at `(block, position)` defines, one for each register.
    pub(crate) fn defined(&self, at: (usize, usize)) -> impl Iterator<Item = RegisterIndex> {
        let implicit = self.implicit_writes.get(&at).into_iter().flatten();
        vlk_ir::ir::visit::statement_writes(&self.ir.code.blocks[at.0].stmts[at.1])
            .into_iter()
            .filter(|index| Self::is_value(*index))
            .chain(implicit.map(|(_, value)| *value))
    }

    #[must_use]
    pub fn is_value(index: RegisterIndex) -> bool {
        index >= VALUE_BASE
    }
}

fn named(expr: &Expr, out: &mut FxHashSet<RegisterIndex>) {
    vlk_ir::ir::visit::collect_reads(expr, out);
}

fn explicit_reads(stmt: &Stmt) -> FxHashSet<RegisterIndex> {
    let mut out = FxHashSet::default();
    for operand in stmt.operands() {
        named(operand, &mut out);
    }
    out
}

fn rename_expr(expr: &mut Expr, rename: &mut dyn FnMut(RegisterIndex) -> RegisterIndex) {
    if let Expr::Reg { index, .. } = expr {
        *index = rename(*index);
    } else {
        for child in vlk_ir::ir::visit::children_mut(expr) {
            rename_expr(child, rename);
        }
    }
}

/// Renames the registers a statement reads, not the one it assigns.
fn rename_reads(stmt: &mut Stmt, rename: &mut dyn FnMut(RegisterIndex) -> RegisterIndex) {
    for operand in stmt.operands_mut() {
        rename_expr(operand, rename);
    }
}

/// What is known of one register while the values are named. No value is 0.
#[derive(Clone, Copy, Default)]
struct Register {
    /// Whether a statement names it, or reads it without naming it.
    named: bool,
    /// Its place among those that may need a φ, counted from 1.
    joined: u32,
    /// The value it holds where the renaming stands, when something set one on the way there.
    current: RegisterIndex,
    entry: RegisterIndex,
}

struct Builder {
    registers: RegisterMap<Register>,
    origin: Vec<RegisterIndex>,
    entry: FxHashMap<RegisterIndex, RegisterIndex>,
    /// What each register set on the way there held before.
    replaced: Vec<(RegisterIndex, RegisterIndex)>,
}

impl Builder {
    fn fresh(&mut self, register: RegisterIndex) -> RegisterIndex {
        let value = VALUE_BASE + self.origin.len() as RegisterIndex;
        self.origin.push(register);
        value
    }

    fn current(&mut self, register: RegisterIndex) -> RegisterIndex {
        let known = *self.registers.or_default(register);
        if known.current != 0 {
            return known.current;
        }
        if known.entry != 0 {
            return known.entry;
        }
        let value = self.fresh(register);
        self.registers.or_default(register).entry = value;
        self.entry.insert(register, value);
        value
    }

    fn set(&mut self, register: RegisterIndex, value: RegisterIndex) {
        let known = self.registers.or_default(register);
        let before = std::mem::replace(&mut known.current, value);
        self.replaced.push((register, before));
    }

    fn define(&mut self, register: RegisterIndex) -> RegisterIndex {
        let value = self.fresh(register);
        self.set(register, value);
        value
    }

    /// Goes back to where only the first `kept` registers had been set.
    fn undo(&mut self, kept: usize) {
        for (register, before) in self.replaced.drain(kept..).rev() {
            self.registers.or_default(register).current = before;
        }
    }
}

/// Calls `write` with each register `stmt` writes for which `wanted` holds; `machine` are those
/// of the machine among them.
fn for_each_wanted_write(
    stmt: &Stmt,
    machine: Registers,
    wanted: impl Fn(RegisterIndex) -> bool,
    mut write: impl FnMut(RegisterIndex),
) {
    match &stmt.kind {
        StmtKind::Call(Call {
            outputs,
            clobbers: Some(clobbers),
            ..
        }) => {
            let mut changed = clobbers.intersection(machine);
            for output in outputs {
                changed.remove(output.register);
                if wanted(output.dest.index) {
                    write(output.dest.index);
                }
            }
            changed.iter().for_each(write);
        }
        _ => vlk_ir::ir::visit::for_each_write(stmt, |register| {
            if wanted(register) {
                write(register);
            }
        }),
    }
}

/// The registers `stmt` reads without naming them, ascending.
fn unnamed_reads(stmt: &Stmt, goroutine: Option<RegisterIndex>) -> Vec<RegisterIndex> {
    match &stmt.kind {
        // A call reads its argument registers whether or not it also names one, as the
        // address it calls through.
        StmtKind::Call(call) => {
            let mut sources = call.unnamed_reads();
            // A register the call reads besides its arguments that holds the address it
            // calls through is read too once a variable holds the address instead.
            if let Some(through) = &call.through {
                sources.extend(
                    call.convention
                        .call_extra()
                        .iter()
                        .filter(|register| vlk_ir::ir::visit::reads_register(through, **register)),
                );
            }
            sources.extend(
                call.preserved_output_sources()
                    .into_iter()
                    .map(|(_, register)| register),
            );
            sources.sort_unstable();
            sources.dedup();
            sources
        }
        StmtKind::Ret { .. } => goroutine.into_iter().collect(),
        // Other statements read only what their operands name.
        _ => Vec::new(),
    }
}

/// The values of `ssa` the ABI extends from their low bits: each argument
/// the declaration makes a narrow integer as the function enters, and the
/// result of each call whose callee is declared to return one.
#[must_use]
pub fn extended_values(ssa: &Ssa) -> FxHashMap<RegisterIndex, vlk_types::types::Extension> {
    let ir = &ssa.ir;
    let mut extended: FxHashMap<RegisterIndex, vlk_types::types::Extension> = ir
        .declaration
        .entry_extensions
        .iter()
        .filter_map(|(register, extension)| Some((*ssa.entry.get(register)?, *extension)))
        .collect();
    if !ir.calls.result_extensions.is_empty() {
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            if let Some(extension) = ir.calls.result_extensions.of(stmt)
                && let Some(output) = stmt.primary_call_output()
                // A register read in part says nothing of the bits above.
                && output.dest.width >= extension.width
            {
                extended.insert(output.dest.index, extension);
            }
        }
    }
    extended
}

/// The registers a statement other than an assignment names as those it sets.
fn destinations(stmt: &Stmt) -> impl Iterator<Item = RegisterIndex> {
    let (machine, call): (&[RegRef], &[CallOutput]) = match &stmt.kind {
        StmtKind::Machine { outputs, .. } => (outputs, &[]),
        StmtKind::Call(call) => (&[], &call.outputs),
        _ => (&[], &[]),
    };
    let results = call.iter().map(|output| output.dest.index);
    machine.iter().map(|dest| dest.index).chain(results)
}

/// Whether no call returns two results in one register or to one place.
fn distinct_outputs(ir: &FunctionIr) -> bool {
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .all(|stmt| {
            let outputs = stmt.call_outputs();
            outputs.iter().enumerate().all(|(position, output)| {
                outputs[..position].iter().all(|other| {
                    other.dest.index != output.dest.index && other.register != output.register
                })
            })
        })
}

/// Puts the function into SSA form, or None where a call returns two results in one
/// register or to one place.
#[must_use]
pub fn build(ir: &FunctionIr) -> Option<Ssa> {
    distinct_outputs(ir).then(|| of(ir.clone()))
}

/// [`build`] of the blocks of `ir` themselves, which it is left without. [`lower`] gives them
/// back.
pub(crate) fn take(ir: &mut FunctionIr) -> Option<Ssa> {
    if !distinct_outputs(ir) {
        return None;
    }
    let blocks = std::mem::take(&mut ir.code.blocks);
    let mut taken = ir.clone();
    taken.code.blocks = blocks;
    Some(of(taken))
}

fn of(mut ir: FunctionIr) -> Ssa {
    let count = ir.code.blocks.len();
    let cfg = Cfg::with_unknown_cases(&ir);
    let dominators = cfg.dominators();
    let frontier = dominators.frontiers(&cfg.predecessors);
    let mut predecessors = cfg.predecessors.clone();
    if count > 0 {
        predecessors[0].insert(0, ENTRY);
    }
    let live = Liveness::on(&ir, &cfg);

    // Only a register live into a block where paths meet can need a φ.
    let mut registers = RegisterMap::<Register>::default();
    let mut joined: Vec<RegisterIndex> = Vec::new();
    let mut joins = vec![false; count];
    for join in frontier.iter().flatten() {
        if std::mem::replace(&mut joins[*join], true) {
            continue;
        }
        for register in live.entering(*join) {
            if std::mem::replace(&mut registers.or_default(register).joined, 1) == 0 {
                joined.push(register);
            }
        }
    }
    joined.sort_unstable();
    let mut machine = Registers::default();
    for (at, register) in (1..).zip(&joined) {
        registers.or_default(*register).joined = at;
        machine.insert(*register);
    }
    // The stack pointer and the goroutine are read where no statement tells.
    let goroutine = ir.declaration.convention.goroutine();
    registers
        .or_default(vlk_arch::arch::stack_pointer(ir.isa))
        .named = true;
    if let Some(goroutine) = goroutine {
        registers.or_default(goroutine).named = true;
    }
    // The blocks defining each of those, ascending, and what the statements name.
    let mut defining: Vec<Vec<usize>> = vec![Vec::new(); joined.len()];
    // The registers the statements of each block read without naming them, by position.
    let mut unnamed: Vec<Vec<(usize, Vec<RegisterIndex>)>> = vec![Vec::new(); count];
    for (block, contents) in ir.code.blocks.iter().enumerate() {
        for (position, stmt) in contents.stmts.iter().enumerate() {
            for operand in stmt.operands() {
                vlk_ir::ir::visit::for_each_expr_read(operand, &mut |register| {
                    registers.or_default(register).named = true;
                });
            }
            let sources = unnamed_reads(stmt, goroutine);
            if !sources.is_empty() {
                for register in &sources {
                    registers.or_default(*register).named = true;
                }
                unnamed[block].push((position, sources));
            }
            for register in destinations(stmt) {
                registers.or_default(register).named = true;
            }
            let place = |register| registers.get(register).map_or(0, |known| known.joined);
            for_each_wanted_write(
                stmt,
                machine,
                |register| place(register) != 0,
                |register| {
                    let blocks = &mut defining[place(register) as usize - 1];
                    if blocks.last() != Some(&block) {
                        blocks.push(block);
                    }
                },
            );
        }
    }
    // What a call may change is a value only where something reads the register. An unmodeled
    // effect may read any.
    let any = ir.code.blocks.iter().any(vlk_ir::ir::cfg::opaque);
    let mut machine = Registers::default();
    for register in 0..Registers::LIMIT {
        if any || registers.get(register).is_some_and(|known| known.named) {
            machine.insert(register);
        }
    }

    // A φ wherever two definitions meet and the register is still live.
    let mut builder = Builder {
        registers,
        origin: Vec::new(),
        entry: FxHashMap::default(),
        replaced: Vec::new(),
    };
    let mut phi_registers: Vec<Vec<RegisterIndex>> = vec![Vec::new(); count];
    // The last register each block was looked at for.
    let mut seen: Vec<Option<RegisterIndex>> = vec![None; count];
    for (register, mut work) in joined.iter().zip(defining) {
        while let Some(block) = work.pop() {
            for join in &frontier[block] {
                if seen[*join].replace(*register) != Some(*register)
                    && live.enters(*join, *register)
                {
                    phi_registers[*join].push(*register);
                    work.push(*join);
                }
            }
        }
    }
    let mut phis: Vec<Vec<Phi>> = phi_registers
        .iter()
        .enumerate()
        .map(|(block, list)| {
            list.iter()
                .map(|register| Phi {
                    value: builder.fresh(*register),
                    args: vec![0; predecessors[block].len()],
                })
                .collect()
        })
        .collect();

    let mut implicit_reads = FxHashMap::default();
    let mut implicit_writes = FxHashMap::default();
    let mut writes = Vec::new();
    // Reachable blocks in dominator-tree order, then each unreachable one on
    // its own, starting from the entry values.
    let mut roots = vec![0];
    roots.extend((1..count).filter(|block| dominators.idom[*block].is_none()));
    enum Step {
        Enter(usize),
        Leave(usize),
    }
    for root in roots {
        if count == 0 {
            break;
        }
        let mut steps = vec![Step::Enter(root)];
        while let Some(step) = steps.pop() {
            let block = match step {
                Step::Enter(block) => block,
                Step::Leave(kept) => {
                    builder.undo(kept);
                    continue;
                }
            };
            let kept = builder.replaced.len();
            for (phi, register) in phis[block].iter().zip(&phi_registers[block]) {
                builder.set(*register, phi.value);
            }
            let mut unnamed = std::mem::take(&mut unnamed[block]).into_iter().peekable();
            for (position, stmt) in ir.code.blocks[block].stmts.iter_mut().enumerate() {
                if let Some((_, sources)) = unnamed.next_if(|(at, _)| *at == position) {
                    let implicit: Vec<(RegisterIndex, RegisterIndex)> = sources
                        .into_iter()
                        .map(|register| (register, builder.current(register)))
                        .collect();
                    implicit_reads.insert((block, position), implicit);
                }
                rename_reads(stmt, &mut |register| builder.current(register));
                if let StmtKind::Assign { dest, .. } = &mut stmt.kind {
                    dest.index = builder.define(dest.index);
                    continue;
                }
                writes.clear();
                let named = |known: &Register| known.named;
                for_each_wanted_write(
                    stmt,
                    machine,
                    |register| any || builder.registers.get(register).is_some_and(named),
                    |register| writes.push(register),
                );
                if writes.is_empty() {
                    continue;
                }
                // Ascending, and so `defined` is too.
                writes.sort_unstable();
                writes.dedup();
                let mut defined = Vec::new();
                let mut destinations = vlk_ir::ir::visit::statement_destinations_mut(stmt);
                for register in &writes {
                    let value = builder.define(*register);
                    if let Some(dest) = destinations.iter_mut().find(|dest| dest.index == *register)
                    {
                        dest.index = value;
                    } else {
                        defined.push((*register, value));
                    }
                }
                if !defined.is_empty() {
                    implicit_writes.insert((block, position), defined);
                }
            }
            for successor in &cfg.successors[block] {
                if phis[*successor].is_empty() {
                    continue;
                }
                // The predecessors come in block order after the call into the function.
                let from = &predecessors[*successor];
                let first = usize::from(*successor == 0);
                let start = first + from[first..].partition_point(|from| *from < block);
                let slots = start..start + from[start..].partition_point(|from| *from == block);
                for (phi, register) in phis[*successor].iter_mut().zip(&phi_registers[*successor]) {
                    let value = builder.current(*register);
                    phi.args[slots.clone()].fill(value);
                }
            }
            steps.push(Step::Leave(kept));
            for child in dominators.children(block).iter().rev() {
                steps.push(Step::Enter(*child));
            }
        }
    }
    // φ arguments from unreachable predecessors read the entry values.
    for (block, list) in phis.iter_mut().enumerate() {
        for (phi, register) in list.iter_mut().zip(&phi_registers[block]) {
            for arg in &mut phi.args {
                if *arg == 0 {
                    *arg = builder.current(*register);
                }
            }
        }
    }
    Ssa {
        ir,
        predecessors,
        cfg,
        phis,
        origin: builder.origin,
        entry: builder.entry,
        implicit_reads,
        implicit_writes,
    }
}

/// What [`propagate_facts`] changed.
pub struct Facts {
    pub changed: bool,
    /// The conditional branches that are none any more.
    pub branches: usize,
}

/// Settles the values and the branches that constants and ranges decide.
pub fn propagate_facts(ir: &mut FunctionIr) -> Facts {
    let conditional = |ir: &FunctionIr| {
        let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        stmts
            .filter(|stmt| matches!(&stmt.kind, StmtKind::Brif { .. }))
            .count()
    };
    let before = conditional(ir);
    vlk_base::timing::scope!("ssa::ranges");
    let changed = ranges::simplify(ir).any();
    Facts {
        changed,
        branches: before.saturating_sub(conditional(ir)),
    }
}

/// Leaves SSA form by giving every value its register back. Correct as long
/// as each value's register still holds it wherever it is read, as it does
/// after transformations that only rewrite reads into equal expressions.
#[must_use]
pub fn lower(ssa: Ssa) -> FunctionIr {
    lower_with(ssa.ir, &ssa.origin, &FxHashMap::default())
}

fn lower_with(
    mut ir: FunctionIr,
    origin: &[RegisterIndex],
    renames: &FxHashMap<RegisterIndex, RegisterIndex>,
) -> FunctionIr {
    let mut back = |index: RegisterIndex| {
        if let Some(name) = renames.get(&index) {
            *name
        } else if Ssa::is_value(index) {
            origin[(index - VALUE_BASE) as usize]
        } else {
            index
        }
    };
    for block in &mut ir.code.blocks {
        for stmt in &mut block.stmts {
            rename_reads(stmt, &mut back);
            for dest in vlk_ir::ir::visit::statement_destinations_mut(stmt) {
                dest.index = back(dest.index);
            }
        }
    }
    ir
}

/// Checks the SSA properties: every value defined once, every read and φ
/// argument a defined value whose definition comes first on every path, and
/// one φ argument per predecessor. Returns the first violation.
pub fn verify(ssa: &Ssa) -> Result<(), String> {
    // Where each value is defined: block, and position (-1 for φ and entry).
    let mut defined: FxHashMap<RegisterIndex, (usize, isize)> = FxHashMap::default();
    let mut define = |value: RegisterIndex, at: (usize, isize)| {
        if defined.insert(value, at).is_some() {
            return Err(format!("s{} is defined twice", value - VALUE_BASE));
        }
        Ok(())
    };
    for value in ssa.entry.values() {
        define(*value, (0, -2))?;
    }
    for (block, list) in ssa.phis.iter().enumerate() {
        for phi in list {
            if phi.args.len() != ssa.predecessors[block].len() {
                return Err(format!(
                    "a φ in block {block} has the wrong number of arguments"
                ));
            }
            define(phi.value, (block, -1))?;
        }
    }
    for (block, contents) in ssa.ir.code.blocks.iter().enumerate() {
        for (position, stmt) in contents.stmts.iter().enumerate() {
            let mut destinations = stmt.clone();
            for dest in vlk_ir::ir::visit::statement_destinations_mut(&mut destinations) {
                if !Ssa::is_value(dest.index) {
                    return Err(format!("block {block} assigns a register, not a value"));
                }
                define(dest.index, (block, position as isize))?;
            }
            for (_, value) in ssa
                .implicit_writes
                .get(&(block, position))
                .into_iter()
                .flatten()
            {
                define(*value, (block, position as isize))?;
            }
        }
    }
    let dominators = ssa.cfg.dominators();
    let check = |value: RegisterIndex,
                 block: usize,
                 position: isize,
                 inclusive: bool|
     -> Result<(), String> {
        let Some((at, place)) = defined.get(&value).copied() else {
            return Err(format!("s{} is read but never defined", value - VALUE_BASE));
        };
        // Entry values hold everywhere, and unreachable code is unordered.
        if place == -2 || !dominators.reachable(block) {
            return Ok(());
        }
        let before = if at == block {
            place < position || (inclusive && place == position)
        } else {
            dominators.dominates(at, block)
        };
        if before {
            Ok(())
        } else {
            Err(format!(
                "s{} is read where its definition does not reach",
                value - VALUE_BASE
            ))
        }
    };
    for (block, contents) in ssa.ir.code.blocks.iter().enumerate() {
        for (position, stmt) in contents.stmts.iter().enumerate() {
            for register in explicit_reads(stmt) {
                if !Ssa::is_value(register) {
                    return Err(format!("block {block} reads a register, not a value"));
                }
                check(register, block, position as isize, false)?;
            }
            for (_, value) in ssa
                .implicit_reads
                .get(&(block, position))
                .into_iter()
                .flatten()
            {
                check(*value, block, position as isize, false)?;
            }
        }
    }
    for (block, list) in ssa.phis.iter().enumerate() {
        for phi in list {
            for (predecessor, arg) in ssa.predecessors[block].iter().zip(&phi.args) {
                if *predecessor == ENTRY {
                    if !ssa.entry.values().any(|value| value == arg) {
                        return Err(
                            "the entry block's φ does not start from an entry value".to_owned()
                        );
                    }
                    continue;
                }
                let end = ssa.ir.code.blocks[*predecessor].stmts.len() as isize;
                check(*arg, *predecessor, end, true)?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests;
