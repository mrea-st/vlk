//! Where the variables of a function get their values, and whether what a value was
//! computed from is still the same at another place.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::def_use::Definitions;
use vlk_ir::ir::visit::{collect_reads, for_each_write, statement_writes_register};
use vlk_ir::ir::{Expr, FunctionIr, MachineInstruction, RegRef, Stmt, StmtKind};

/// A statement, by its block and its position there.
pub(super) type Place = (usize, usize);

pub(super) struct Definition {
    pub(super) dest: RegRef,
    pub(super) value: Expr,
    pub(super) at: Place,
}

/// Whether `stmt` reads a word of the unit's own.
fn own_word(stmt: &Stmt) -> bool {
    matches!(
        &stmt.kind,
        StmtKind::Machine {
            instruction: MachineInstruction::X87Word { .. },
            ..
        }
    )
}

pub(super) struct Sources {
    /// The variables written once, by an assignment.
    pub(super) single: FxHashMap<u16, Definition>,
    /// Those written with words of the unit's own only.
    pub(super) words: FxHashSet<u16>,
    predecessors: Vec<Vec<usize>>,
}

impl Sources {
    pub(super) fn of(ir: &FunctionIr) -> Self {
        let writes = Definitions::new(&ir.blocks);
        let given: FxHashSet<u16> = ir.params.iter().map(|param| param.index).collect();
        let mut single = FxHashMap::default();
        let mut words = FxHashSet::default();
        for (block, stmts) in ir.blocks.iter().map(|block| &block.stmts).enumerate() {
            for (position, stmt) in stmts.iter().enumerate() {
                match &stmt.kind {
                    StmtKind::Assign { dest, value, .. }
                        if !given.contains(&dest.index) && writes.of(dest.index).len() == 1 =>
                    {
                        let definition = Definition {
                            dest: *dest,
                            value: value.clone(),
                            at: (block, position),
                        };
                        single.insert(dest.index, definition);
                    }
                    _ if own_word(stmt) => for_each_write(stmt, |register| {
                        words.insert(register);
                    }),
                    _ => {}
                }
            }
        }
        words.retain(|register| {
            !given.contains(register)
                && writes
                    .of(*register)
                    .iter()
                    .all(|&(block, position)| own_word(&ir.blocks[block].stmts[position]))
        });
        Self {
            single,
            words,
            predecessors: vlk_ir::ir::cfg::Cfg::normal(&ir.blocks).predecessors,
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
