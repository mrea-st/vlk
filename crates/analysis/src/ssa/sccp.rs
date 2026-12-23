//! Conditional constant propagation: values are computed over the paths that
//! can run, so a branch a constant decides keeps its other side, and what
//! flows only from there, out of the joins.

use rustc_hash::{FxHashMap, FxHashSet};

use super::Ssa;
use vlk_ir::ir::cfg::{BlockSuccessors, all_edges};
use vlk_ir::ir::semantics::{evaluate, holds, mask, operand_width};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Operation, Stmt, StmtKind};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Lattice {
    /// No path that runs has defined it yet.
    Unknown,
    Constant(u64),
    Varying,
}

impl Lattice {
    fn meet(self, other: Lattice) -> Lattice {
        match (self, other) {
            (Lattice::Unknown, other) | (other, Lattice::Unknown) => other,
            (Lattice::Constant(a), Lattice::Constant(b)) if a == b => self,
            _ => Lattice::Varying,
        }
    }
}

struct Solver<'a> {
    ssa: &'a Ssa,
    values: FxHashMap<u16, Lattice>,
    executable: Vec<bool>,
    edges: FxHashSet<(usize, usize)>,
    starts: FxHashMap<u64, usize>,
    /// Each block's normal and landing-pad successors.
    successors: Vec<BlockSuccessors>,
}

impl Solver<'_> {
    fn of(&self, value: u16) -> Lattice {
        self.values.get(&value).copied().unwrap_or(Lattice::Unknown)
    }

    fn expression(&self, expr: &Expr) -> Lattice {
        if matches!(
            expr,
            Expr::Apply {
                op: Operation::Results,
                ..
            }
        ) {
            return Lattice::Varying;
        }
        let mut reads = FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(expr, &mut reads);
        if reads
            .iter()
            .any(|value| self.of(*value) == Lattice::Unknown)
        {
            return Lattice::Unknown;
        }
        let constant = |value: u16| match self.of(value) {
            Lattice::Constant(constant) => Some(constant),
            _ => None,
        };
        match evaluate(expr, &constant) {
            Some(value) => Lattice::Constant(value),
            None => Lattice::Varying,
        }
    }

    fn set(&mut self, value: u16, lattice: Lattice) -> bool {
        let old = self.of(value);
        let new = old.meet(lattice);
        if new != old {
            self.values.insert(value, new);
            return true;
        }
        false
    }

    fn mark(&mut self, from: usize, to: Option<usize>) -> bool {
        let Some(to) = to else {
            return false;
        };
        let mut changed = self.edges.insert((from, to));
        if !self.executable[to] {
            self.executable[to] = true;
            changed = true;
        }
        changed
    }

    fn target(&self, address: u64) -> Option<usize> {
        self.starts.get(&address).copied()
    }

    fn sweep(&mut self) -> bool {
        let ssa = self.ssa;
        let mut changed = false;
        for block in 0..ssa.ir.blocks.len() {
            if !self.executable[block] {
                continue;
            }
            for phi in &ssa.phis[block] {
                let mut lattice = Lattice::Unknown;
                for (predecessor, arg) in ssa.predecessors[block].iter().zip(&phi.args) {
                    if self.edges.contains(&(*predecessor, block)) {
                        lattice = lattice.meet(self.of(*arg));
                    }
                }
                changed |= self.set(phi.value, lattice);
            }
            let stmts = &ssa.ir.blocks[block].stmts;
            for (position, stmt) in stmts.iter().enumerate() {
                if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
                    let lattice = match self.expression(value) {
                        Lattice::Constant(value) => {
                            Lattice::Constant(value & mask(u32::from(dest.width)))
                        }
                        lattice => lattice,
                    };
                    if lattice != Lattice::Unknown {
                        changed |= self.set(dest.index, lattice);
                    }
                }
                if let StmtKind::Machine { outputs, .. } = &stmt.kind {
                    for output in outputs {
                        changed |= self.set(output.index, Lattice::Varying);
                    }
                }
                for output in stmt.call_outputs() {
                    changed |= self.set(output.dest.index, Lattice::Varying);
                }
                for (_, value) in ssa
                    .implicit_writes
                    .get(&(block, position))
                    .into_iter()
                    .flatten()
                {
                    changed |= self.set(*value, Lattice::Varying);
                }
            }
            // A call in the block can unwind whichever way its branch goes.
            for index in 0..self.successors[block].exceptional.len() {
                let pad = self.successors[block].exceptional[index];
                changed |= self.mark(block, Some(pad));
            }
            let fallthrough = (block + 1 < ssa.ir.blocks.len()).then_some(block + 1);
            match stmts.last() {
                Some(Stmt {
                    kind:
                        StmtKind::Brif {
                            cond,
                            lhs,
                            rhs,
                            target,
                            ..
                        },
                    ..
                }) => match (self.expression(lhs), self.expression(rhs)) {
                    (Lattice::Constant(a), Lattice::Constant(b)) => {
                        let taken = holds(*cond, a, b, operand_width(lhs, rhs));
                        let next = if taken {
                            self.target(*target)
                        } else {
                            fallthrough
                        };
                        changed |= self.mark(block, next);
                    }
                    (Lattice::Unknown, _) | (_, Lattice::Unknown) => {}
                    _ => {
                        changed |= self.mark(block, self.target(*target));
                        changed |= self.mark(block, fallthrough);
                    }
                },
                Some(Stmt {
                    kind:
                        StmtKind::Switch {
                            index,
                            cases,
                            default,
                            ..
                        },
                    ..
                }) => match self.expression(index) {
                    Lattice::Constant(value) => {
                        let target = cases
                            .iter()
                            .find(|(case, _)| *case as u64 == value)
                            .map(|(_, target)| *target)
                            .or(*default);
                        changed |= self.mark(block, target.and_then(|target| self.target(target)));
                    }
                    Lattice::Unknown => {}
                    Lattice::Varying => {
                        for next in &ssa.successors[block] {
                            changed |= self.mark(block, Some(*next));
                        }
                    }
                },
                _ => {
                    for next in &ssa.successors[block] {
                        changed |= self.mark(block, Some(*next));
                    }
                }
            }
        }
        changed
    }
}

/// Under a comparison or a signed operation a register's width decides the operation's
/// and a constant has none, so a read is replaced only where the width stays.
fn substitute(expr: &mut Expr, constants: &FxHashMap<u16, u64>, sensitive: bool) {
    match expr {
        Expr::Reg { index, width } => {
            if !sensitive && let Some(value) = constants.get(index) {
                *expr = Expr::Const(value & mask(u32::from(*width)));
            }
        }
        Expr::Const(_) => {}
        Expr::Load { addr, .. } => substitute(addr, constants, false),
        Expr::SignExtend { value, .. } => substitute(value, constants, false),
        Expr::Bin { op, lhs, rhs } => {
            let signed = matches!(op, BinOp::Sar | BinOp::DivS | BinOp::ModS);
            // A low-bits mask sets the width whatever it masks.
            let masked = *op == BinOp::And
                && matches!(rhs.as_ref(), Expr::Const(value) if value.wrapping_add(1).is_power_of_two());
            substitute(lhs, constants, signed || (sensitive && !masked));
            substitute(rhs, constants, signed || sensitive);
            // Two constants fold at full width, as they evaluate; only where
            // no enclosing operation takes its width from this one.
            if !sensitive && let (Expr::Const(_), Expr::Const(_)) = (lhs.as_ref(), rhs.as_ref()) {
                *expr = Expr::bin(*op, (**lhs).clone(), (**rhs).clone());
            }
        }
        Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } => {
            substitute(lhs, constants, true);
            substitute(rhs, constants, true);
            substitute(then, constants, sensitive);
            substitute(els, constants, sensitive);
        }
        // An operation reads the low bits it names, whatever the width.
        Expr::Apply { args, .. } => {
            for arg in args {
                substitute(arg, constants, false);
            }
        }
    }
}

fn replace(expr: &mut Expr, constants: &FxHashMap<u16, u64>) {
    if let Expr::Apply {
        op: Operation::Results,
        args,
    } = expr
    {
        for arg in args {
            replace(arg, constants);
        }
        return;
    }
    if matches!(expr, Expr::Const(_)) {
        return;
    }
    match evaluate(expr, &|value| constants.get(&value).copied()) {
        Some(value) => *expr = Expr::Const(value),
        None => substitute(expr, constants, false),
    }
}

fn solve(ssa: &Ssa) -> Solver<'_> {
    let mut solver = Solver {
        ssa,
        values: FxHashMap::default(),
        executable: vec![false; ssa.ir.blocks.len()],
        edges: FxHashSet::default(),
        starts: vlk_ir::ir::cfg::index(&ssa.ir.blocks),
        successors: all_edges(&ssa.ir.blocks, &ssa.ir.landing_pads),
    };
    solver.executable[0] = true;
    solver.edges.insert((super::ENTRY, 0));
    for value in ssa.entry.values() {
        solver.values.insert(*value, Lattice::Varying);
    }
    while solver.sweep() {}
    solver
}

fn constant_values(solver: &Solver<'_>) -> FxHashMap<u16, u64> {
    solver
        .values
        .iter()
        .filter_map(|(value, lattice)| match lattice {
            Lattice::Constant(constant) => Some((*value, *constant)),
            _ => None,
        })
        .collect()
}

#[must_use]
pub fn constants(ssa: &Ssa) -> FxHashMap<u16, u64> {
    if ssa.ir.blocks.is_empty() {
        return FxHashMap::default();
    }
    let solver = solve(ssa);
    constant_values(&solver)
}

pub fn propagate(ssa: &mut Ssa) -> bool {
    let count = ssa.ir.blocks.len();
    if count == 0 {
        return false;
    }
    let solver = solve(ssa);
    let constants = constant_values(&solver);
    let executable = solver.executable;
    let decided: FxHashMap<usize, Option<u64>> = (0..count)
        .filter(|block| executable[*block])
        .filter_map(|block| {
            let edges = &solver.successors[block].normal;
            let live: Vec<usize> = edges
                .iter()
                .copied()
                .filter(|next| solver.edges.contains(&(block, *next)))
                .collect();
            (live.len() == 1 && edges.len() > 1)
                .then(|| (block, Some(ssa.ir.blocks[live[0]].start)))
        })
        .collect();

    let mut changed = false;
    let fallthrough_start =
        |block: usize, ir: &FunctionIr| ir.blocks.get(block + 1).map(|next| next.start);
    for (block, runs) in executable.iter().enumerate() {
        if !runs {
            continue;
        }
        let next = fallthrough_start(block, &ssa.ir);
        let stmts = &mut ssa.ir.blocks[block].stmts;
        for stmt in stmts.iter_mut() {
            let before = (!changed).then(|| stmt.clone());
            match &mut stmt.kind {
                StmtKind::Assign { dest, value, .. } => match constants.get(&dest.index) {
                    Some(constant) if !matches!(value, Expr::Const(_)) => {
                        *value = Expr::Const(*constant);
                    }
                    _ => substitute(value, &constants, false),
                },
                StmtKind::Brif { lhs, rhs, .. } => {
                    substitute(lhs, &constants, true);
                    substitute(rhs, &constants, true);
                }
                _ => {
                    for operand in stmt.operands_mut() {
                        replace(operand, &constants);
                    }
                }
            }
            changed |= before.is_some_and(|before| *stmt != before);
        }
        // A branch only one side of which can run becomes a jump, or falls through.
        if let Some(Some(target)) = decided.get(&block) {
            match stmts.last() {
                Some(Stmt {
                    kind: StmtKind::Brif { .. },
                    ..
                })
                | Some(Stmt {
                    kind: StmtKind::Switch { .. },
                    ..
                }) => {
                    let at = stmts.pop().and_then(|stmt| stmt.origin());
                    if Some(*target) != next {
                        stmts.push(Stmt {
                            at,
                            kind: StmtKind::Br { target: *target },
                        });
                    }
                    changed = true;
                }
                _ => {}
            }
        }
    }
    changed
}

#[cfg(test)]
mod tests;
