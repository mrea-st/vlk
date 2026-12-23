//! Where the variables of a function get their values, and whether what a value was
//! computed from is still the same at another place.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::visit::{collect_reads, for_each_write, statement_writes_register};
use vlk_ir::ir::{Expr, FunctionIr, MachineInstruction, RegRef, Stmt, StmtKind};

/// A statement, by its block and its position there.
pub(super) type Place = (usize, usize);

pub(super) struct Definition {
    pub(super) dest: RegRef,
    pub(super) value: Expr,
    pub(super) at: Place,
}

pub(super) struct Definitions {
    /// The variables written once, by an assignment.
    pub(super) single: FxHashMap<u16, Definition>,
    /// Those written with words of the unit's own only.
    pub(super) words: FxHashSet<u16>,
    predecessors: Vec<Vec<usize>>,
}

impl Definitions {
    pub(super) fn of(ir: &FunctionIr) -> Self {
        let mut single = FxHashMap::default();
        let mut words: FxHashMap<u16, usize> = FxHashMap::default();
        let mut writes: FxHashMap<u16, usize> = FxHashMap::default();
        for param in &ir.params {
            *writes.entry(param.index).or_default() += 1;
        }
        for (block, stmts) in ir.blocks.iter().map(|block| &block.stmts).enumerate() {
            for (position, stmt) in stmts.iter().enumerate() {
                for_each_write(stmt, |register| {
                    *writes.entry(register).or_default() += 1;
                });
                if let StmtKind::Machine {
                    instruction: MachineInstruction::X87Word { .. },
                    outputs,
                    ..
                } = &stmt.kind
                {
                    for output in outputs {
                        *words.entry(output.index).or_default() += 1;
                    }
                }
                if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
                    let definition = Definition {
                        dest: *dest,
                        value: value.clone(),
                        at: (block, position),
                    };
                    single.insert(dest.index, definition);
                }
            }
        }
        single.retain(|register, _| writes.get(register) == Some(&1));
        words.retain(|register, count| writes.get(register) == Some(count));
        let mut predecessors = vec![Vec::new(); ir.blocks.len()];
        for (block, next) in vlk_ir::ir::cfg::Cfg::normal(&ir.blocks)
            .successors
            .into_iter()
            .enumerate()
        {
            for successor in next {
                predecessors[successor].push(block);
            }
        }
        Self {
            single,
            words: words.into_keys().collect(),
            predecessors,
        }
    }

    /// Whether `values`, as they were at `from`, are the same at `to` on every way
    /// from the last time `from` ran: nothing between writes what they read.
    pub(super) fn unchanged(
        &self,
        ir: &FunctionIr,
        values: &[Expr],
        from: Place,
        to: Place,
    ) -> bool {
        let mut reads = FxHashSet::default();
        for value in values {
            collect_reads(value, &mut reads);
        }
        let memory = values.iter().any(vlk_ir::ir::visit::reads_memory);
        let kept = |stmts: &[Stmt]| {
            !stmts.iter().any(|stmt| {
                memory
                    && !matches!(
                        &stmt.kind,
                        StmtKind::Assign { .. }
                            | StmtKind::Br { .. }
                            | StmtKind::Brif { .. }
                            | StmtKind::Machine {
                                instruction: MachineInstruction::X87Word { .. },
                                ..
                            }
                    )
                    || reads
                        .iter()
                        .any(|register| statement_writes_register(stmt, *register))
            })
        };
        let stmts = |block: usize| ir.blocks[block].stmts.as_slice();
        if from.0 == to.0 && from.1 < to.1 {
            return kept(&stmts(from.0)[from.1 + 1..to.1]);
        }
        if !kept(&stmts(to.0)[..to.1]) || !kept(&stmts(from.0)[from.1 + 1..]) {
            return false;
        }
        let mut seen = FxHashSet::default();
        let mut waiting = vec![to.0];
        while let Some(block) = waiting.pop() {
            // A way here that never ran `from`.
            if block == 0 || self.predecessors[block].is_empty() {
                return false;
            }
            for &previous in &self.predecessors[block] {
                if previous == from.0 || !seen.insert(previous) {
                    continue;
                }
                if !kept(stmts(previous)) {
                    return false;
                }
                waiting.push(previous);
            }
        }
        true
    }
}
