//! Every definition of a register becomes a value of its own, a register index from
//! `VALUE_BASE` up, so the expression types, interpreter and simplifier work unchanged.
//! Implicit reads and writes, such as a call's arguments and clobbers, are kept beside.

mod demand;
pub mod split;
mod variadic;

pub(crate) use demand::demanded_bits;
pub use demand::narrow_partial_writes;
pub use demand::{entry_demands, unobserved_on_entry};
pub use split::split_render_variables;
pub use split::split_variables;

pub mod ranges;
pub mod sccp;

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::cfg::{Dominators, live_in};
use vlk_ir::ir::visit::statement_registers;
use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind, VALUE_BASE};

/// The predecessor standing for the call into the function.
pub const ENTRY: usize = usize::MAX;

/// The value a block starts with for one register, chosen by the
/// predecessor the path came from.
#[derive(Debug, Clone)]
pub struct Phi {
    pub value: u16,
    /// One value per predecessor, in the order of `Ssa::predecessors`; the
    /// entry block's first is the value the function was called with.
    pub args: Vec<u16>,
}

#[derive(Debug, Clone)]
pub struct Ssa {
    pub ir: FunctionIr,
    /// The blocks each block is entered from; the entry block's list starts
    /// with `ENTRY`, the call into the function.
    pub predecessors: Vec<Vec<usize>>,
    pub successors: Vec<Vec<usize>>,
    pub dominators: Dominators,
    pub phis: Vec<Vec<Phi>>,
    /// The register each value stands for, by `value - VALUE_BASE`.
    pub origin: Vec<u16>,
    pub entry: FxHashMap<u16, u16>,
    pub implicit_reads: FxHashMap<(usize, usize), Vec<(u16, u16)>>,
    pub implicit_writes: FxHashMap<(usize, usize), Vec<(u16, u16)>>,
}

impl Ssa {
    #[must_use]
    pub fn register_of(&self, value: u16) -> u16 {
        self.origin[usize::from(value - VALUE_BASE)]
    }

    #[must_use]
    pub fn is_value(index: u16) -> bool {
        index >= VALUE_BASE
    }
}

fn named(expr: &Expr, out: &mut FxHashSet<u16>) {
    vlk_ir::ir::visit::collect_reads(expr, out);
}

fn explicit_reads(stmt: &Stmt) -> FxHashSet<u16> {
    let mut out = FxHashSet::default();
    for operand in stmt.operands() {
        named(operand, &mut out);
    }
    out
}

fn rename_expr(expr: &mut Expr, rename: &mut dyn FnMut(u16) -> u16) {
    if let Expr::Reg { index, .. } = expr {
        *index = rename(*index);
    } else {
        for child in vlk_ir::ir::visit::children_mut(expr) {
            rename_expr(child, rename);
        }
    }
}

/// Renames the registers a statement reads, not the one it assigns.
fn rename_reads(stmt: &mut Stmt, rename: &mut dyn FnMut(u16) -> u16) {
    for operand in stmt.operands_mut() {
        rename_expr(operand, rename);
    }
}

struct Builder {
    origin: Vec<u16>,
    entry: FxHashMap<u16, u16>,
    /// The value each register holds where the renaming stands.
    current: FxHashMap<u16, u16>,
    /// What each register set on the way there held before.
    replaced: Vec<(u16, Option<u16>)>,
}

impl Builder {
    /// A new value; past the last index it wraps, and `full` tells.
    fn fresh(&mut self, register: u16) -> u16 {
        let value = VALUE_BASE.wrapping_add(self.origin.len() as u16);
        self.origin.push(register);
        value
    }

    fn full(&self) -> bool {
        self.origin.len() > usize::from(u16::MAX - VALUE_BASE)
    }

    fn current(&mut self, register: u16) -> u16 {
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

    fn set(&mut self, register: u16, value: u16) {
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
pub fn extended_values(ssa: &Ssa) -> FxHashMap<u16, vlk_types::types::Extension> {
    let ir = &ssa.ir;
    let mut extended: FxHashMap<u16, vlk_types::types::Extension> = ir
        .entry_extensions
        .iter()
        .filter_map(|(register, extension)| Some((*ssa.entry.get(register)?, *extension)))
        .collect();
    if !ir.result_extensions.is_empty() {
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            if let Some(extension) = ir.result_extensions.of(stmt)
                && let Some(output) = stmt.primary_call_output()
            {
                extended.insert(output.dest.index, extension);
            }
        }
    }
    extended
}

/// Whether no call returns two results in one register or to one place.
fn distinct_outputs(ir: &FunctionIr) -> bool {
    ir.blocks.iter().flat_map(|block| &block.stmts).all(|stmt| {
        let outputs = stmt.call_outputs();
        outputs.iter().enumerate().all(|(position, output)| {
            outputs[..position].iter().all(|other| {
                other.dest.index != output.dest.index && other.register != output.register
            })
        })
    })
}

/// Puts the function into SSA form, or None when it has more definitions
/// than value indices.
#[must_use]
pub fn build(ir: &FunctionIr) -> Option<Ssa> {
    if !distinct_outputs(ir) {
        return None;
    }
    let count = ir.blocks.len();
    let successors = vlk_ir::ir::cfg::all_successors(ir);
    let mut predecessors = vlk_ir::ir::cfg::predecessors(&successors);
    let dominators = Dominators::new(&successors, &predecessors);
    let frontier = dominators.frontiers(&predecessors);
    if count > 0 {
        predecessors[0].insert(0, ENTRY);
    }
    let live = live_in(ir);

    // Only a register live into a block where paths meet can need a φ.
    let joined: FxHashSet<u16> = frontier
        .iter()
        .flatten()
        .collect::<FxHashSet<_>>()
        .into_iter()
        .flat_map(|join| &live[*join])
        .copied()
        .collect();
    // The blocks defining each of those, ascending.
    let mut defining: FxHashMap<u16, Vec<usize>> = FxHashMap::default();
    for (block, contents) in ir.blocks.iter().enumerate() {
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
    let mut phi_registers: Vec<Vec<u16>> = vec![Vec::new(); count];
    let mut registers: Vec<u16> = defining.keys().copied().collect();
    registers.sort_unstable();
    for register in &registers {
        let mut work = defining[register].clone();
        let mut placed: FxHashSet<usize> = FxHashSet::default();
        while let Some(block) = work.pop() {
            for join in &frontier[block] {
                if live[*join].contains(register) && placed.insert(*join) {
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
    if builder.full() {
        return None;
    }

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
            for position in 0..renamed.blocks[block].stmts.len() {
                let stmt = &mut renamed.blocks[block].stmts[position];
                let writes = vlk_ir::ir::visit::statement_writes(stmt);
                // A call reads its argument registers whether or not it also
                // names one, as the address it calls through.
                let unnamed: Vec<u16> = match &stmt.kind {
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
                    // Other statements read only what their operands name.
                    _ => Vec::new(),
                };
                let mut implicit: Vec<(u16, u16)> = unnamed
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
                if builder.full() {
                    return None;
                }
            }
            for successor in &successors[block] {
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
    if builder.full() {
        return None;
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
        successors,
        dominators,
        phis,
        origin: builder.origin,
        entry: builder.entry,
        implicit_reads,
        implicit_writes,
    })
}

/// A read of what a call leaves in a register it clobbers but returns nothing in reads
/// the undefined value. A value a φ joins with others is left as it is.
pub fn undefine_clobbered_reads(ir: &mut FunctionIr) {
    crate::passes::checked(
        "ssa::undefine_clobbered_reads",
        ir,
        undefine_clobbered_reads_unchecked,
    )
}

fn undefine_clobbered_reads_unchecked(ir: &mut FunctionIr) {
    // The registers of further results that arrive holding nothing. Go
    // returns in the registers of its arguments and is left alone, as is
    // the ARM standard's VFP variant, which passes floats in d0 to d7 and
    // returns them in d0 to d3.
    let mut unset: FxHashSet<u16> = FxHashSet::default();
    let vfp = ir.isa == vlk_base::target::Isa::Arm32 && ir.float_abi.in_registers(8);
    if !ir.convention.go_registers() && !vfp {
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            if let StmtKind::Ret {
                value:
                    Expr::Apply {
                        op: vlk_ir::ir::Operation::Results,
                        args,
                    },
                ..
            } = &stmt.kind
            {
                unset.extend(args.iter().skip(1).filter_map(|value| match value {
                    Expr::Reg { index, .. }
                        if !ir.params.iter().any(|param| param.index == *index) =>
                    {
                        Some(*index)
                    }
                    _ => None,
                }));
            }
        }
    }
    if unset.is_empty()
        && !ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
    {
        return;
    }
    let Some(ssa) = build(ir) else {
        return;
    };
    let mut undefined: FxHashSet<u16> = unset
        .iter()
        .filter_map(|register| ssa.entry.get(register).copied())
        .collect();
    for (&(block, position), defined) in &ssa.implicit_writes {
        let stmt = &ssa.ir.blocks[block].stmts[position];
        let StmtKind::Call(_) = &stmt.kind else {
            continue;
        };
        let results: Vec<u16> = stmt
            .call_outputs()
            .iter()
            .map(|output| output.register)
            .collect();
        undefined.extend(
            defined
                .iter()
                .filter(|(register, _)| {
                    vlk_arch::arch::machine_registers().contains(register)
                        && !results.contains(register)
                })
                .map(|(_, value)| *value),
        );
    }
    if undefined.is_empty() {
        return;
    }
    fn undefine(original: &mut Expr, renamed: &Expr, undefined: &FxHashSet<u16>) {
        if let Expr::Reg { index, .. } = renamed
            && undefined.contains(index)
        {
            *original = Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
            return;
        }
        let children = vlk_ir::ir::visit::children(renamed);
        for (original, renamed) in vlk_ir::ir::visit::children_mut(original)
            .into_iter()
            .zip(children)
        {
            undefine(original, renamed, undefined);
        }
    }
    for (contents, renamed) in ir.blocks.iter_mut().zip(&ssa.ir.blocks) {
        for (stmt, renamed) in contents.stmts.iter_mut().zip(&renamed.stmts) {
            for (original, renamed) in stmt.operands_mut().into_iter().zip(renamed.operands()) {
                undefine(original, renamed, &undefined);
            }
        }
    }
}

/// Gives each call to a variadic library function the arguments its format
/// string's conversions take, where a constant format reaches the call.
pub fn count_variadic_arguments(ir: &mut FunctionIr, image: &vlk_loader::loader::Image) {
    if ir.isa == vlk_base::target::Isa::I386 {
        variadic::recover_i386_arguments(ir, image);
        return;
    }
    // The function a call reaches directly or through the slot of an import.
    let variadic = |stmt: &Stmt| {
        let name = match &stmt.kind {
            StmtKind::Call(Call {
                target: Some(target),
                ..
            }) => image
                .functions
                .get(target)
                .and_then(|function| function.name.as_deref()),
            StmtKind::Call(Call {
                through: Some(through),
                ..
            }) => vlk_prototypes::prototypes::import_name(image, through),
            _ => None,
        };
        let Some(name) = name else {
            return None;
        };
        let Some(prototype) = vlk_prototypes::prototypes::for_image(name, image) else {
            return None;
        };
        if prototype.format.is_none() {
            return None;
        }
        Some(prototype)
    };
    let pending = ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(&stmt.kind, StmtKind::Call(Call { args: None, .. })) && variadic(stmt).is_some()
    });
    if !pending {
        return;
    }
    let Some(ssa) = build(ir) else {
        return;
    };
    let constants = sccp::constants(&ssa);
    for (block, contents) in ir.blocks.iter_mut().enumerate() {
        for (position, stmt) in contents.stmts.iter_mut().enumerate() {
            let Some(prototype) = variadic(stmt) else {
                continue;
            };
            let StmtKind::Call(Call {
                kind,
                args: args @ None,
                convention,
                ..
            }) = &mut stmt.kind
            else {
                continue;
            };
            let Some(format) = prototype.format else {
                continue;
            };
            let registers = convention.arguments();
            let Some(register) = registers.get(format) else {
                continue;
            };
            let Some(address) = ssa
                .implicit_reads
                .get(&(block, position))
                .and_then(|reads| reads.iter().find(|(read, _)| read == register))
                .and_then(|(_, value)| constants.get(value))
            else {
                continue;
            };
            let Some(format) = c_string(image, *address) else {
                continue;
            };
            // A call that names no arguments passes those in the argument
            // registers; a placement anywhere else, on the stack or in vector
            // registers, is the lifter's to make, where the call is first
            // written.
            let word = vlk_arch::arch::pointer_bytes(ir.isa) * 8;
            *args =
                crate::lift::format_call_arguments(image, *kind, *convention, prototype, &format)
                    .filter(|placed| {
                        placed.len() <= registers.len()
                            && placed
                                .iter()
                                .zip(registers)
                                .all(|(arg, register)| *arg == Expr::reg(*register, word))
                    });
        }
    }
}

/// The text at `address`, up to a NUL byte or 256 bytes within its section.
pub(crate) fn c_string(image: &vlk_loader::loader::Image, address: u64) -> Option<String> {
    let section = image.section_at(address)?;
    let available = (section.vaddr + section.size)
        .saturating_sub(address)
        .min(256);
    let bytes = image.read_vaddr(address, available)?;
    let text: Vec<u8> = bytes
        .iter()
        .copied()
        .take_while(|byte| *byte != 0)
        .collect();
    String::from_utf8(text).ok()
}

pub fn propagate_constants(ir: &mut FunctionIr) {
    propagate_constants_in_form(ir);
}

/// [`propagate_constants`], returning whether that changed `ir`, and its SSA form where
/// it did not.
fn propagate_constants_in_form(ir: &mut FunctionIr) -> (bool, Option<Ssa>) {
    crate::passes::checked(
        "ssa::propagate_constants",
        ir,
        propagate_constants_unchecked,
    )
}

fn propagate_constants_unchecked(ir: &mut FunctionIr) -> (bool, Option<Ssa>) {
    let Some(mut ssa) = build(ir) else {
        return (false, None);
    };
    if sccp::propagate(&mut ssa) {
        *ir = lower(&ssa);
        return (true, None);
    }
    (false, Some(ssa))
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
        let stmts = ir.blocks.iter().flat_map(|block| &block.stmts);
        stmts
            .filter(|stmt| matches!(&stmt.kind, StmtKind::Brif { .. }))
            .count()
    };
    let before = conditional(ir);
    let (constants, ssa) = {
        vlk_base::timing::scope!("ssa::constants");
        propagate_constants_in_form(ir)
    };
    vlk_base::timing::scope!("ssa::ranges");
    let ranges = ranges::simplify_with(ir, ssa).any();
    Facts {
        changed: constants || ranges,
        branches: before.saturating_sub(conditional(ir)),
    }
}

/// Leaves SSA form by giving every value its register back. Correct as long
/// as each value's register still holds it wherever it is read, as it does
/// after transformations that only rewrite reads into equal expressions.
#[must_use]
pub fn lower(ssa: &Ssa) -> FunctionIr {
    lower_with(ssa, &FxHashMap::default())
}

/// A call's result that only moves on into another variable right after the
/// call goes there directly: `v1 = f(); v2 = v1;` becomes `v2 = f();`, and
/// every other output retains its own destination.
pub fn take_results_directly(ir: &mut FunctionIr) {
    crate::passes::checked(
        "ssa::take_results_directly",
        ir,
        take_results_directly_unchecked,
    )
}

fn take_results_directly_unchecked(ir: &mut FunctionIr) {
    let mut reads: FxHashMap<u16, usize> = FxHashMap::default();
    let mut definitions: FxHashMap<u16, usize> = FxHashMap::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let (written, read) = statement_registers(stmt);
        for register in read {
            *reads.entry(register).or_default() += 1;
        }
        for register in written {
            *definitions.entry(register).or_default() += 1;
        }
    }
    let variable = |index: u16| index >= vlk_ir::ir::VARIABLE_BASE;
    for block in &mut ir.blocks {
        let mut position = 0;
        while position < block.stmts.len() {
            position += 1;
            if !matches!(&block.stmts[position - 1].kind, StmtKind::Call(_)) {
                continue;
            }
            let position = position - 1;
            let mut next = position + 1;
            while let Some(Stmt {
                kind:
                    StmtKind::Assign {
                        dest,
                        value: Expr::Reg { index, width: 64 },
                        ..
                    },
                ..
            }) = block.stmts.get(next)
            {
                let (dest, taken) = (*dest, *index);
                let written = |stmt: &Stmt| vlk_ir::ir::visit::statement_writes(stmt);
                if !(variable(dest.index)
                    && dest.width == 64
                    && reads.get(&taken) == Some(&1)
                    && definitions.get(&taken) == Some(&1)
                    && !block.stmts[position..next]
                        .iter()
                        .any(|stmt| written(stmt).contains(&dest.index))
                    && !block.stmts[position + 1..next]
                        .iter()
                        .any(|stmt| vlk_ir::ir::visit::statement_reads_register(stmt, dest.index)))
                {
                    next += 1;
                    continue;
                }
                let Some(definition) = block.stmts[position..next].iter_mut().find_map(|stmt| {
                    vlk_ir::ir::visit::statement_destinations_mut(stmt)
                        .into_iter()
                        .find(|dest| dest.index == taken && dest.width == 64)
                }) else {
                    next += 1;
                    continue;
                };
                *definition = dest;
                block.stmts.remove(next);
            }
        }
    }
}

fn lower_with(ssa: &Ssa, renames: &FxHashMap<u16, u16>) -> FunctionIr {
    let mut ir = ssa.ir.clone();
    let mut back = |index: u16| {
        if let Some(name) = renames.get(&index) {
            *name
        } else if Ssa::is_value(index) {
            ssa.register_of(index)
        } else {
            index
        }
    };
    for block in &mut ir.blocks {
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
    let mut defined: FxHashMap<u16, (usize, isize)> = FxHashMap::default();
    let mut define = |value: u16, at: (usize, isize)| {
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
    for (block, contents) in ssa.ir.blocks.iter().enumerate() {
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
    let dominators = &ssa.dominators;
    let check =
        |value: u16, block: usize, position: isize, inclusive: bool| -> Result<(), String> {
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
    for (block, contents) in ssa.ir.blocks.iter().enumerate() {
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
                let end = ssa.ir.blocks[*predecessor].stmts.len() as isize;
                check(*arg, *predecessor, end, true)?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests;
