use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use crate::passes::memory::{Moves, crosses_barrier, memory_ordering_barrier};
use crate::registers::RegisterMap;
use vlk_ir::ir::cfg::Liveness;
use vlk_ir::ir::frame::MayBeVolatile;
use vlk_ir::ir::visit::{
    children, children_mut, collect_reads, count_register, deeper_than, faults, for_each_expr_read,
    for_each_read, reads_memory, statement_loads, statement_reads_register, statement_writes,
    statement_writes_register,
};
use vlk_ir::ir::{BinOp, Block, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE};
use vlk_types::types::{CType, Registers};

mod available;
mod stack_locals;
pub use available::redundant_copy_renames;
pub use stack_locals::fold_stack_locals;

/// A larger value reads better under its name.
const SMALL: usize = 8;

/// No value nested deeper is folded into its reader: expressions are walked by recursion.
pub(crate) const DEEPEST: usize = 200;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Moved {
    /// Copies, extensions and values of at most [`SMALL`] nodes.
    Small,
    Any,
    /// Parameters on the stack that nothing writes, to however many reads: each is a name, as
    /// one in a register is.
    Parameters,
}

/// Folds a definition read in one place before its register is written again into that
/// reader, so `x8 = w8; if (x8 & 0x80000000) ...` keeps no temporary. A definition a
/// later block, or the next pass of a loop, may read stays.
pub fn inline_local_copies(ir: &mut FunctionIr) {
    crate::observer::checked("passes::copies::inline_local_copies", ir, |ir| {
        fold(ir, Moved::Any, |_, _| true);
    });
}

/// [`inline_local_copies`] for the values that are as easy to read in their reader.
pub fn copy_propagate(ir: &mut FunctionIr) {
    crate::observer::checked("passes::copies::copy_propagate", ir, |ir| {
        fold(ir, Moved::Small, |_, _| true);
    });
}

/// Reads a parameter on the stack at each use in the statement that reads a copy of it, once
/// no pass gathers the terms of a variable. A pointer keeps its variable, by which what
/// functions share of the structure it points to is found.
pub fn read_stack_parameters(ir: &mut FunctionIr) {
    if ir.declaration.stack_params.is_empty() {
        return;
    }
    crate::observer::checked("passes::copies::read_stack_parameters", ir, |ir| {
        let mut pointers: FxHashSet<RegisterIndex> = (ir.types.value_types.iter())
            .filter(|(_, ty)| ty.is_pointer())
            .map(|(index, _)| *index)
            .collect();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            for (addr, _) in statement_loads(stmt) {
                collect_reads(addr, &mut pointers);
            }
            if let StmtKind::Store { addr, .. } = &stmt.kind {
                collect_reads(addr, &mut pointers);
            }
        }
        fold(ir, Moved::Parameters, |index, _| !pointers.contains(&index));
    });
}

/// The value a register of `width` bits holds once it is assigned `value`:
/// a narrow destination drops the high bits a sum or product may carry.
pub fn truncated(value: &Expr, width: u8) -> Expr {
    let mask = vlk_ir::ir::semantics::mask(u32::from(width));
    if width >= 64 || crate::ssa::ranges::of(value).hi <= mask {
        return value.clone();
    }
    Expr::bin(BinOp::And, value.clone(), Expr::number(mask))
}

/// Folds computed integer temporaries without removing pointer or register bindings.
pub fn integer_expression_candidate(ir: &FunctionIr) -> Option<FunctionIr> {
    let types = std::cell::OnceCell::new();
    let volatile = MayBeVolatile::of(ir);
    let computed = |index: RegisterIndex, value: &Expr| {
        index >= VARIABLE_BASE
            && matches!(value, Expr::Bin { .. } | Expr::SignExtend { .. })
            && !volatile.reads(value)
            && !faults(value)
            && !super::read_once::floats(value)
    };
    // Until one is folded, each has the readers it has here.
    let read_once: Vec<(RegisterIndex, &Expr)> = (ir.code.blocks.iter())
        .flat_map(|block| {
            let stmts = block.stmts.iter().enumerate();
            stmts.filter_map(|(index, stmt)| match &stmt.kind {
                StmtKind::Assign { dest, value }
                    if computed(dest.index, value)
                        && has_one_reader(&block.stmts[index + 1..], dest.index) =>
                {
                    Some((dest.index, value))
                }
                _ => None,
            })
        })
        .collect();
    let none = FxHashSet::default();
    let on_stack = ir.frame.debug_locals.is_empty() && stack_locals::any(ir, &none);
    if !on_stack && read_once.is_empty() {
        return None;
    }
    // A parameter whose register is read above its type's bits is no value of its type.
    let narrow: Vec<(RegisterIndex, u32)> = ir
        .declaration
        .params
        .iter()
        .filter_map(|param| Some((param.index, param.ty.integer()?.0)))
        .filter(|(_, bits)| *bits < 64)
        .collect();
    let demands = if narrow.is_empty() {
        FxHashMap::default()
    } else {
        crate::ssa::entry_demands(ir, &[])?
    };
    let wider: FxHashSet<RegisterIndex> = narrow
        .into_iter()
        .filter(|(index, bits)| {
            demands.get(index).copied().unwrap_or(0) & !vlk_ir::ir::semantics::mask(*bits) != 0
        })
        .map(|(index, _)| index)
        .collect();
    let eligible = |index: RegisterIndex, value: &Expr| {
        if !computed(index, value) {
            return false;
        }
        let mut sources = FxHashSet::default();
        collect_reads(value, &mut sources);
        // Physical vector registers can hold floating values as raw integer bits.
        !sources.iter().any(|source| {
            wider.contains(source) || vlk_arch::arch::vector_half(ir.isa, *source).is_some()
        }) && matches!(
            types
                .get_or_init(|| crate::types::variables::types(ir))
                .get(&index),
            Some(CType::Int { .. })
        )
    };
    if !on_stack && !(read_once.iter()).any(|&(index, value)| eligible(index, value)) {
        return None;
    }
    let statements: usize = ir.code.blocks.iter().map(|block| block.stmts.len()).sum();
    let mut folded = ir.clone();
    if on_stack && fold_stack_locals(&mut folded, &none) {
        super::read_once::fold_values_read_once(&mut folded);
    }
    crate::observer::checked(
        "passes::copies::integer_expression_candidate",
        &mut folded,
        |folded| fold(folded, Moved::Small, eligible),
    );
    let remaining: usize = folded
        .code
        .blocks
        .iter()
        .map(|block| block.stmts.len())
        .sum();
    (remaining < statements).then_some(folded)
}

/// Whether one of `stmts` reads what `register` holds before them, and no other does.
fn has_one_reader(stmts: &[Stmt], register: RegisterIndex) -> bool {
    let mut readers = 0;
    for stmt in stmts {
        readers += usize::from(statement_reads_register(stmt, register));
        if readers > 1 || statement_writes_register(stmt, register) {
            break;
        }
    }
    readers == 1
}

/// The registers and variables declared volatile: each is read and written where the
/// program does it.
pub(crate) fn volatile_registers(ir: &FunctionIr) -> FxHashSet<RegisterIndex> {
    ir.declaration
        .params
        .iter()
        .map(|param| (&param.index, &param.ty))
        .chain(&ir.types.value_types)
        .filter(|(_, ty)| ty.is_volatile())
        .map(|(index, _)| *index)
        .collect()
}

fn fold(ir: &mut FunctionIr, moved: Moved, eligible: impl Fn(RegisterIndex, &Expr) -> bool) {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let moves = Moves::of(ir);
    let on_stack: FxHashSet<Expr> = if moved == Moved::Parameters && moves.private_frame {
        let loads = crate::types::declared_pointers::parameter_loads(ir);
        loads.into_keys().cloned().collect()
    } else {
        FxHashSet::default()
    };
    let parameter =
        |value: &Expr| matches!(value, Expr::Load { addr, .. } if on_stack.contains(addr.as_ref()));
    let candidate = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Assign { dest, value, .. } => {
            let small = match value {
                Expr::Reg { .. } | Expr::SignExtend { .. } => true,
                _ => expr_size(value) <= SMALL && !moves.volatile.reads(value),
            };
            let fits = match moved {
                Moved::Small => small,
                Moved::Any => true,
                Moved::Parameters => parameter(value) && !moves.volatile.reads(value),
            };
            fits && !deeper_than(value, DEEPEST) && eligible(dest.index, value)
        }
        _ => false,
    };
    let candidates = |block: &Block| block.stmts.iter().any(&candidate);
    let Some(first) = ir.code.blocks.iter().position(candidates) else {
        return;
    };
    let liveness = Liveness::of(ir);
    let volatile = volatile_registers(ir);
    let params: FxHashSet<RegisterIndex> = ir
        .declaration
        .params
        .iter()
        .map(|param| param.index)
        .collect();
    let mut uses = Uses::default();
    for position in first..ir.code.blocks.len() {
        if position != first && !candidates(&ir.code.blocks[position]) {
            continue;
        }
        uses.gather(&ir.code.blocks[position].stmts, &moves);
        let mut gone = vec![false; ir.code.blocks[position].stmts.len()];
        for (index, gone) in gone.iter_mut().enumerate() {
            let stmts = &ir.code.blocks[position].stmts;
            if !candidate(&stmts[index]) {
                continue;
            }
            let StmtKind::Assign { dest, value, .. } = &stmts[index].kind else {
                continue;
            };
            if volatile.contains(&dest.index) {
                continue;
            }
            let (dest, value) = (*dest, truncated(value, dest.width));
            let Some(reader) = uses.only_reader(index, dest.index, &liveness, position) else {
                continue;
            };
            let mut sources = FxHashSet::default();
            collect_reads(&value, &mut sources);
            let between = uses.effects(index + 1, reader).iter();
            let reads_in_reader: usize = stmts[reader]
                .operands()
                .into_iter()
                .map(|operand| count_register(operand, dest.index))
                .sum();
            if sources
                .iter()
                .any(|source| uses.written(*source, index + 1, reader))
                || ((reader != index + 1 || reads_in_reader > 1) && !volatile.is_disjoint(&sources))
                || (moves.faults(&value) && uses.seen(index + 1, reader))
                || !between.copied().all(|at| moves.past(&value, &stmts[at]))
                || !crosses_barrier(&value, &stmts[reader], sp, moves.private_frame)
                || (reads_in_reader > 1
                    && moved != Moved::Parameters
                    && !repeats(&value, &stmts[reader], dest.index, reads_in_reader))
                || !further_result_moves(stmts, &uses, &params, index, reader)
                || (dest.index == sp
                    && match &stmts[reader].kind {
                        StmtKind::Call(_) => true,
                        StmtKind::Ret { .. } => ir.frame.returns_moved,
                        _ => false,
                    })
            {
                continue;
            }
            let mut folded = stmts[reader].clone();
            if !substitute(&mut folded, dest, &value) {
                continue;
            }
            ir.code.blocks[position].stmts[reader] = folded;
            *gone = true;
            uses.moved(index, reader, dest.index, &sources);
            if moves.volatile.reads(&value) {
                insert(&mut uses.seen, reader);
            }
        }
        if gone.contains(&true) {
            let mut gone = gone.into_iter();
            let stmts = &mut ir.code.blocks[position].stmts;
            stmts.retain(|_| gone.next() != Some(true));
        }
    }
}

/// Whether `value` may stand in `stmt` for each of the `reads` of `register`, more than
/// one: a name or a number may, and so may the place of an object where every read is
/// the address of an access. Anything else would read as work done again.
fn repeats(value: &Expr, stmt: &Stmt, register: RegisterIndex, reads: usize) -> bool {
    let size = expr_size(value);
    size == 1
        || (size <= SMALL
            && !reads_memory(value)
            && !chooses(value)
            && reads == accesses_at(stmt, register))
}

/// How many of the accesses to memory in `stmt` have `register` as their address, or a
/// constant added to it where the register is no variable the reader sees by name.
fn accesses_at(stmt: &Stmt, register: RegisterIndex) -> usize {
    let at = |addr: &Expr| match addr {
        Expr::Reg { index, .. } => *index == register,
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => {
            register < VARIABLE_BASE
                && matches!(lhs.as_ref(), Expr::Reg { index, width: 64 } if *index == register)
                && matches!(rhs.as_ref(), Expr::Const(..))
        }
        _ => false,
    };
    let stored = match &stmt.kind {
        StmtKind::Store { addr, .. } => Some(addr),
        _ => None,
    };
    statement_loads(stmt)
        .into_iter()
        .map(|(addr, _)| addr)
        .chain(stored)
        .filter(|addr| at(addr))
        .count()
}

fn chooses(value: &Expr) -> bool {
    matches!(value, Expr::Select(_)) || children(value).into_iter().any(chooses)
}

/// Where the statements of a block read and write each register that an assignment there
/// sets or reads, may touch memory and may be seen to run, each list ascending.
#[derive(Default)]
struct Uses {
    registers: RegisterMap<Accesses>,
    effects: Vec<usize>,
    seen: Vec<usize>,
    unmodeled: Vec<usize>,
    count: usize,
}

/// Where a register is read and written.
#[derive(Default)]
struct Accesses {
    reads: Vec<usize>,
    writes: Vec<usize>,
}

fn within(positions: &[usize], from: usize, to: usize) -> &[usize] {
    let start = positions.partition_point(|at| *at < from);
    let end = positions.partition_point(|at| *at < to);
    &positions[start..end.max(start)]
}

fn insert(positions: &mut Vec<usize>, at: usize) {
    if let Err(place) = positions.binary_search(&at) {
        positions.insert(place, at);
    }
}

impl Uses {
    /// Forgets the block before and takes in one of `stmts`.
    fn gather(&mut self, stmts: &[Stmt], moves: &Moves) {
        self.registers.clear();
        self.effects.clear();
        self.seen.clear();
        self.unmodeled.clear();
        self.count = stmts.len();
        for stmt in stmts {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
                self.registers.or_default(dest.index);
                for_each_expr_read(value, &mut |register| {
                    self.registers.or_default(register);
                });
            }
        }
        let machine: Registers = (self.registers.iter())
            .map(|(register, _)| register)
            .filter(|register| *register < Registers::LIMIT)
            .collect();
        for (at, stmt) in stmts.iter().enumerate() {
            // A statement may name a register more than once.
            let note = |positions: &mut Vec<usize>| {
                if positions.last() != Some(&at) {
                    positions.push(at);
                }
            };
            let mut read = |register| {
                if let Some(accesses) = self.registers.get_mut(register) {
                    note(&mut accesses.reads);
                }
            };
            for_each_read(stmt, &mut read);
            // A callee is entered with the stack pointer.
            if matches!(&stmt.kind, StmtKind::Call(_)) {
                read(moves.volatile.sp);
            }
            for register in statement_writes(stmt).among(machine) {
                if let Some(accesses) = self.registers.get_mut(register) {
                    note(&mut accesses.writes);
                }
            }
            if matches!(
                &stmt.kind,
                StmtKind::Store { .. } | StmtKind::Call(_) | StmtKind::Machine { .. }
            ) || memory_ordering_barrier(stmt)
            {
                self.effects.push(at);
            }
            if moves.is_seen(stmt) {
                self.seen.push(at);
            }
            if matches!(&stmt.kind, StmtKind::Unsupported { .. }) {
                self.unmodeled.push(at);
            }
        }
    }

    fn reads(&self, register: RegisterIndex) -> &[usize] {
        (self.registers.get(register)).map_or(&[], |accesses| &accesses.reads)
    }

    fn writes(&self, register: RegisterIndex) -> &[usize] {
        (self.registers.get(register)).map_or(&[], |accesses| &accesses.writes)
    }

    fn effects(&self, from: usize, to: usize) -> &[usize] {
        within(&self.effects, from, to)
    }

    fn seen(&self, from: usize, to: usize) -> bool {
        !within(&self.seen, from, to).is_empty()
    }

    fn written(&self, register: RegisterIndex, from: usize, to: usize) -> bool {
        !within(self.writes(register), from, to).is_empty()
    }

    /// The only statement that reads what `register` is given at `index`; none when what
    /// comes after `block` may read it as well.
    fn only_reader(
        &self,
        index: usize,
        register: RegisterIndex,
        liveness: &Liveness,
        block: usize,
    ) -> Option<usize> {
        let next = within(self.writes(register), index + 1, self.count).first();
        let end = next.map_or(self.count, |next| next + 1);
        if next.is_none() && liveness.leaves(block, register)
            || liveness.unwound(block, index + 1..end, register)
        {
            return None;
        }
        if !within(&self.unmodeled, index + 1, end).is_empty() {
            return None;
        }
        match within(self.reads(register), index + 1, end) {
            [reader] => Some(*reader),
            _ => None,
        }
    }

    /// Records that the value computed at `index` from `sources` is computed at `reader`.
    fn moved(
        &mut self,
        index: usize,
        reader: usize,
        register: RegisterIndex,
        sources: &FxHashSet<RegisterIndex>,
    ) {
        let drop = |positions: &mut Vec<usize>, at: usize| {
            if let Ok(found) = positions.binary_search(&at) {
                positions.remove(found);
            }
        };
        let accesses = self.registers.or_default(register);
        drop(&mut accesses.writes, index);
        drop(&mut accesses.reads, reader);
        for source in sources {
            let reads = &mut self.registers.or_default(*source).reads;
            drop(reads, index);
            insert(reads, reader);
        }
    }
}

/// A copy of what a call left in a parameter's register, such as a further result,
/// only moves into another variable: elsewhere it would read as the parameter.
fn further_result_moves(
    stmts: &[Stmt],
    uses: &Uses,
    params: &FxHashSet<RegisterIndex>,
    index: usize,
    reader: usize,
) -> bool {
    let StmtKind::Assign {
        dest,
        value: Expr::Reg { index: source, .. },
        ..
    } = &stmts[index].kind
    else {
        return true;
    };
    let left_by_call = || {
        within(uses.writes(*source), 0, index)
            .last()
            .is_some_and(|at| matches!(stmts[*at].kind, StmtKind::Call(_)))
    };
    dest.index < VARIABLE_BASE
        || !params.contains(source)
        || !left_by_call()
        || matches!(
            &stmts[reader].kind,
            StmtKind::Assign {
                dest: next,
                value: Expr::Reg { index: read, width: 64 },
                ..
            } if next.index >= VARIABLE_BASE && next.width == 64 && *read == dest.index
        )
}

/// Replaces the reads of `dest` in the statement with the value it was assigned, each
/// read cut to its width. False where a call reads the register without naming it; the
/// statement then stays.
pub fn substitute(stmt: &mut Stmt, dest: RegRef, value: &Expr) -> bool {
    if stmt
        .unnamed_call_reads()
        .any(|register| register == dest.index)
        || stmt
            .preserved_output_sources()
            .any(|(_, register)| register == dest.index)
    {
        return false;
    }
    let value = truncated(value, dest.width);
    for operand in stmt.operands_mut() {
        substitute_in(operand, dest.index, &value);
    }
    true
}

/// Replaces the reads of `dest` in `expr` with the `value` the register holds.
pub(crate) fn substitute_in(expr: &mut Expr, dest: RegisterIndex, value: &Expr) {
    match expr {
        Expr::Reg { index, width } => {
            if *index == dest {
                *expr = truncated(value, *width);
            }
        }
        // The mask and the width of the read decide which bits are read.
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if let (Expr::Reg { index, width }, kept @ Expr::Const(..)) =
            (lhs.as_ref(), rhs.as_ref())
            && *index == dest =>
        {
            *expr = Expr::bin(BinOp::And, value.clone(), kept.clone().low(*width));
        }
        _ => {
            for child in children_mut(expr) {
                substitute_in(child, dest, value);
            }
        }
    }
}

pub fn left_by_call(stmts: &[Stmt], register: RegisterIndex) -> bool {
    stmts
        .iter()
        .rev()
        .find(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register))
        .is_some_and(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
}

/// The nodes of all expressions of the function.
pub(crate) fn nodes(ir: &FunctionIr) -> usize {
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(Stmt::operands)
        .map(expr_size)
        .sum()
}

/// Number of expression nodes, used to keep inlining from exploding.
pub fn expr_size(expr: &Expr) -> usize {
    1 + children(expr).into_iter().map(expr_size).sum::<usize>()
}

#[cfg(test)]
mod tests;
