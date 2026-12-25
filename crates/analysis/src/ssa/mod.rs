//! Every definition of a register becomes a value of its own, a register index from
//! `VALUE_BASE` up, so the expression types, interpreter and simplifier work unchanged.
//! Implicit reads and writes, such as a call's arguments and clobbers, are kept beside.

mod demand;
pub(crate) mod memory;
pub(crate) mod multiples;
pub mod split;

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

use vlk_ir::ir::cfg::{Cfg, Liveness};
use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind, VALUE_BASE};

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

struct Builder {
    origin: Vec<RegisterIndex>,
    entry: FxHashMap<RegisterIndex, RegisterIndex>,
    /// The value each register holds where the renaming stands.
    current: FxHashMap<RegisterIndex, RegisterIndex>,
    /// What each register set on the way there held before.
    replaced: Vec<(RegisterIndex, Option<RegisterIndex>)>,
}

impl Builder {
    fn fresh(&mut self, register: RegisterIndex) -> RegisterIndex {
        let value = VALUE_BASE + self.origin.len() as RegisterIndex;
        self.origin.push(register);
        value
    }

    fn current(&mut self, register: RegisterIndex) -> RegisterIndex {
        if let Some(value) = self.current.get(&register) {
            return *value;
        }
        if let Some(value) = self.entry.get(&register) {
            return *value;
        }
        let value = self.fresh(register);
        self.entry.insert(register, value);
        value
    }

    fn set(&mut self, register: RegisterIndex, value: RegisterIndex) {
        let before = self.current.insert(register, value);
        self.replaced.push((register, before));
    }

    /// Goes back to where only the first `kept` registers had been set.
    fn undo(&mut self, kept: usize) {
        for (register, before) in self.replaced.drain(kept..).rev() {
            match before {
                Some(value) => self.current.insert(register, value),
                None => self.current.remove(&register),
            };
        }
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
    if !distinct_outputs(ir) {
        return None;
    }
    let count = ir.code.blocks.len();
    let cfg = Cfg::with_unknown_cases(ir);
    let dominators = cfg.dominators();
    let frontier = dominators.frontiers(&cfg.predecessors);
    let mut predecessors = cfg.predecessors.clone();
    if count > 0 {
        predecessors[0].insert(0, ENTRY);
    }
    let live = Liveness::on(ir, &cfg);

    // Only a register live into a block where paths meet can need a φ.
    let joined: FxHashSet<RegisterIndex> = frontier
        .iter()
        .flatten()
        .collect::<FxHashSet<_>>()
        .into_iter()
        .flat_map(|join| live.entering(*join))
        .collect();
    // The blocks defining each of those, ascending.
    let mut defining: FxHashMap<RegisterIndex, Vec<usize>> = FxHashMap::default();
    for (block, contents) in ir.code.blocks.iter().enumerate() {
        for stmt in &contents.stmts {
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                if !joined.contains(&register) {
                    return;
                }
                let blocks = defining.entry(register).or_default();
                if blocks.last() != Some(&block) {
                    blocks.push(block);
                }
            });
        }
    }
    // A φ wherever two definitions meet and the register is still live.
    let mut builder = Builder {
        origin: Vec::new(),
        entry: FxHashMap::default(),
        current: FxHashMap::default(),
        replaced: Vec::new(),
    };
    let mut phi_registers: Vec<Vec<RegisterIndex>> = vec![Vec::new(); count];
    let mut registers: Vec<RegisterIndex> = defining.keys().copied().collect();
    registers.sort_unstable();
    for register in &registers {
        let mut work = defining[register].clone();
        let mut placed: FxHashSet<usize> = FxHashSet::default();
        while let Some(block) = work.pop() {
            for join in &frontier[block] {
                if live.enters(*join, *register) && placed.insert(*join) {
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

    let mut renamed = ir.clone();
    let mut implicit_reads = FxHashMap::default();
    let mut implicit_writes = FxHashMap::default();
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
            for position in 0..renamed.code.blocks[block].stmts.len() {
                let stmt = &mut renamed.code.blocks[block].stmts[position];
                let writes = vlk_ir::ir::visit::statement_writes(stmt);
                // A call reads its argument registers whether or not it also
                // names one, as the address it calls through.
                let unnamed: Vec<RegisterIndex> = match &stmt.kind {
                    StmtKind::Call(Call {
                        convention,
                        through,
                        ..
                    }) => {
                        let mut sources = stmt.unnamed_call_reads();
                        // A register the call reads besides its arguments that holds the
                        // address it calls through is read too once a variable holds the
                        // address instead.
                        if let Some(through) = through {
                            let mut addressing = FxHashSet::default();
                            vlk_ir::ir::visit::collect_reads(through, &mut addressing);
                            sources.extend(
                                convention
                                    .call_extra()
                                    .iter()
                                    .filter(|register| addressing.contains(register)),
                            );
                        }
                        sources.extend(
                            stmt.preserved_output_sources()
                                .into_iter()
                                .map(|(_, register)| register),
                        );
                        sources.sort_unstable();
                        sources.dedup();
                        sources
                    }
                    StmtKind::Ret { .. } => {
                        ir.declaration.convention.goroutine().into_iter().collect()
                    }
                    // Other statements read only what their operands name.
                    _ => Vec::new(),
                };
                let mut implicit: Vec<(RegisterIndex, RegisterIndex)> = unnamed
                    .into_iter()
                    .map(|register| (register, builder.current(register)))
                    .collect();
                if !implicit.is_empty() {
                    implicit.sort_unstable();
                    implicit_reads.insert((block, position), implicit);
                }
                rename_reads(stmt, &mut |register| builder.current(register));
                // The writes come ascending, and so `defined` does too.
                let mut defined = Vec::new();
                let mut destinations = vlk_ir::ir::visit::statement_destinations_mut(stmt);
                for register in writes {
                    let value = builder.fresh(register);
                    builder.set(register, value);
                    if let Some(dest) = destinations.iter_mut().find(|dest| dest.index == register)
                    {
                        dest.index = value;
                    } else {
                        defined.push((register, value));
                    }
                }
                if !defined.is_empty() {
                    implicit_writes.insert((block, position), defined);
                }
            }
            for successor in &cfg.successors[block] {
                for (slot, from) in predecessors[*successor].iter().enumerate() {
                    if *from != block {
                        continue;
                    }
                    for (phi, register) in
                        phis[*successor].iter_mut().zip(&phi_registers[*successor])
                    {
                        phi.args[slot] = builder.current(*register);
                    }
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
    Some(Ssa {
        ir: renamed,
        predecessors,
        cfg,
        phis,
        origin: builder.origin,
        entry: builder.entry,
        implicit_reads,
        implicit_writes,
    })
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
