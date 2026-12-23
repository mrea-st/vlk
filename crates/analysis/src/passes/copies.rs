use rustc_hash::{FxHashMap, FxHashSet};

use crate::passes::frame::reads_outside_frame;
use crate::passes::memory::{crosses_barrier, loads_avoid, memory_ordering_barrier};
use vlk_ir::ir::cfg::live_out;
use vlk_ir::ir::visit::{
    children, children_mut, collect_reads, count_register, deeper_than, expr_width, faults,
    reads_memory, statement_loads, statement_reads, statement_writes,
};
use vlk_ir::ir::{BinOp, Call, Cond, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE};
use vlk_types::types::CType;

mod available;
mod stack_locals;
pub use available::redundant_copy_renames;
pub use stack_locals::fold_stack_locals;

/// A larger value reads better under its name.
const SMALL: usize = 8;

/// No value nested deeper is folded into its reader: expressions are walked by recursion.
const DEEPEST: usize = 200;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Moved {
    /// Copies, extensions and values of at most [`SMALL`] nodes.
    Small,
    Any,
}

/// Folds a definition read in one place before its register is written again into that
/// reader, so `x8 = w8; if (x8 & 0x80000000) ...` keeps no temporary. A definition a
/// later block, or the next pass of a loop, may read stays.
pub fn inline_local_copies(ir: &mut FunctionIr) {
    crate::passes::checked("passes::copies::inline_local_copies", ir, |ir| {
        fold(ir, Moved::Any, |_, _| true);
    });
}

/// [`inline_local_copies`] for the values that are as easy to read in their reader.
pub fn copy_propagate(ir: &mut FunctionIr) {
    crate::passes::checked("passes::copies::copy_propagate", ir, |ir| {
        fold(ir, Moved::Small, |_, _| true);
    });
}

/// The value a register of `width` bits holds once it is assigned `value`:
/// a narrow destination drops the high bits a sum or product may carry.
pub(crate) fn truncated(value: &Expr, width: u8) -> Expr {
    let mask = vlk_ir::ir::semantics::mask(u32::from(width));
    if width >= 64 || crate::ssa::ranges::of(value).hi <= mask {
        return value.clone();
    }
    Expr::bin(BinOp::And, value.clone(), Expr::Const(mask))
}

pub(crate) fn comparison_preserved(cond: Cond, before: u32, lhs: &Expr, rhs: &Expr) -> bool {
    let after = vlk_ir::ir::semantics::operand_width(lhs, rhs);
    let mask = vlk_ir::ir::semantics::mask(before.min(after));
    before == after
        || (matches!(cond, Cond::Eq | Cond::Ne)
            && crate::ssa::ranges::of(lhs).hi <= mask
            && crate::ssa::ranges::of(rhs).hi <= mask)
}

/// Folds computed integer temporaries without removing pointer or register bindings.
pub fn integer_expression_candidate(ir: &FunctionIr) -> Option<FunctionIr> {
    let types = crate::analysis::variables::types(ir);
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    // A parameter whose register is read above its type's bits is no value of its type.
    let narrow: Vec<(u16, u32)> = ir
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
    let wider: FxHashSet<u16> = narrow
        .into_iter()
        .filter(|(index, bits)| {
            demands.get(index).copied().unwrap_or(0) & !vlk_ir::ir::semantics::mask(*bits) != 0
        })
        .map(|(index, _)| index)
        .collect();
    let volatile = ir.debug_locals.iter().any(|local| local.ty.is_volatile());
    let eligible = |index: u16, value: &Expr| {
        if index < VARIABLE_BASE
            || !matches!(types.get(&index), Some(CType::Int { .. }))
            || !matches!(value, Expr::Bin { .. } | Expr::SignExtend { .. })
            || reads_outside_frame(value, sp)
            || (volatile && reads_memory(value))
            || faults(value)
            || super::read_once::floats(value)
        {
            return false;
        }
        let mut sources = FxHashSet::default();
        collect_reads(value, &mut sources);
        // Physical vector registers can hold floating values as raw integer bits.
        !sources.iter().any(|source| {
            wider.contains(source) || vlk_arch::arch::vector_half(ir.isa, *source).is_some()
        })
    };
    let statements: usize = ir.blocks.iter().map(|block| block.stmts.len()).sum();
    let mut folded = ir.clone();
    if folded.debug_locals.is_empty() && fold_stack_locals(&mut folded, &FxHashSet::default()) {
        super::read_once::fold_values_read_once(&mut folded);
    }
    super::checked(
        "passes::copies::integer_expression_candidate",
        &mut folded,
        |folded| fold(folded, Moved::Small, eligible),
    );
    let remaining: usize = folded.blocks.iter().map(|block| block.stmts.len()).sum();
    (remaining < statements).then_some(folded)
}

/// The registers and variables declared volatile: each is read and written where the
/// program does it.
pub(crate) fn volatile_registers(ir: &FunctionIr) -> FxHashSet<u16> {
    ir.params
        .iter()
        .map(|param| (&param.index, &param.ty))
        .chain(&ir.value_types)
        .filter(|(_, ty)| ty.is_volatile())
        .map(|(index, _)| *index)
        .collect()
}

fn fold(ir: &mut FunctionIr, moved: Moved, eligible: impl Fn(u16, &Expr) -> bool) {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let candidate = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Assign { dest, value, .. } => {
            let small = match value {
                Expr::Reg { .. } | Expr::SignExtend { .. } => true,
                // A read outside the frame may be volatile.
                _ => expr_size(value) <= SMALL && !reads_outside_frame(value, sp),
            };
            (small || moved == Moved::Any)
                && !deeper_than(value, DEEPEST)
                && eligible(dest.index, value)
        }
        _ => false,
    };
    if !ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(&candidate)
    {
        return;
    }
    let live_out = live_out(ir);
    let volatile = volatile_registers(ir);
    let params: FxHashSet<u16> = ir.params.iter().map(|param| param.index).collect();
    let private_frame = super::memory::fixed_private_frame(ir, sp);
    let unwinds = !ir.landing_pads.is_empty();
    for (position, block) in ir.blocks.iter_mut().enumerate() {
        let left = |register: u16| live_out[position].contains(&register);
        let mut uses = Uses::new(&block.stmts, sp);
        let mut gone = vec![false; block.stmts.len()];
        for (index, gone) in gone.iter_mut().enumerate() {
            if !candidate(&block.stmts[index]) {
                continue;
            }
            let StmtKind::Assign { dest, value, .. } = &block.stmts[index].kind else {
                continue;
            };
            if volatile.contains(&dest.index) {
                continue;
            }
            let (dest, value) = (*dest, truncated(value, dest.width));
            let Some(reader) = uses.only_reader(index, dest.index, unwinds, &left) else {
                continue;
            };
            let mut sources = FxHashSet::default();
            collect_reads(&value, &mut sources);
            let stmts = &block.stmts;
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
                || !between
                    .copied()
                    .all(|at| moves_past(&value, &stmts[at], sp, private_frame))
                || !crosses_barrier(&value, &stmts[reader], sp, private_frame)
                || (reads_in_reader > 1
                    && !repeats(&value, &stmts[reader], dest.index, reads_in_reader))
                || !further_result_moves(stmts, &uses, &params, index, reader)
            {
                continue;
            }
            let mut folded = stmts[reader].clone();
            if !substitute(&mut folded, dest, &value) {
                continue;
            }
            block.stmts[reader] = folded;
            *gone = true;
            uses.moved(index, reader, dest.index, &sources);
        }
        let mut gone = gone.into_iter();
        block.stmts.retain(|_| gone.next() != Some(true));
    }
}

/// Whether `value` may stand in `stmt` for each of the `reads` of `register`, more than
/// one: a name or a number may, and so may the place of an object where every read is
/// the address of an access. Anything else would read as work done again.
fn repeats(value: &Expr, stmt: &Stmt, register: u16, reads: usize) -> bool {
    let size = expr_size(value);
    size == 1
        || (size <= SMALL
            && !reads_memory(value)
            && !chooses(value)
            && reads == accesses_at(stmt, register))
}

/// How many of the accesses to memory in `stmt` have `register` as their address, or a
/// constant added to it where the register is no variable the reader sees by name.
fn accesses_at(stmt: &Stmt, register: u16) -> usize {
    let at = |addr: &Expr| match addr {
        Expr::Reg { index, .. } => *index == register,
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            register < VARIABLE_BASE
                && matches!(lhs.as_ref(), Expr::Reg { index, width: 64 } if *index == register)
                && matches!(rhs.as_ref(), Expr::Const(_))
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
    matches!(value, Expr::Select { .. }) || children(value).into_iter().any(chooses)
}

/// Where the statements of a block read and write each register and may touch memory,
/// each list ascending.
struct Uses {
    reads: FxHashMap<u16, Vec<usize>>,
    writes: FxHashMap<u16, Vec<usize>>,
    effects: Vec<usize>,
    unmodeled: Vec<usize>,
    count: usize,
}

fn within(positions: &[usize], from: usize, to: usize) -> &[usize] {
    let start = positions.partition_point(|at| *at < from);
    let end = positions.partition_point(|at| *at < to);
    &positions[start..end.max(start)]
}

impl Uses {
    fn new(stmts: &[Stmt], sp: u16) -> Uses {
        let mut uses = Uses {
            reads: FxHashMap::default(),
            writes: FxHashMap::default(),
            effects: Vec::new(),
            unmodeled: Vec::new(),
            count: stmts.len(),
        };
        for (at, stmt) in stmts.iter().enumerate() {
            let mut reads = statement_reads(stmt);
            // A callee is entered with the stack pointer.
            if matches!(&stmt.kind, StmtKind::Call(_)) {
                reads.insert(sp);
            }
            for register in reads {
                uses.reads.entry(register).or_default().push(at);
            }
            for register in statement_writes(stmt) {
                uses.writes.entry(register).or_default().push(at);
            }
            if matches!(
                &stmt.kind,
                StmtKind::Store { .. } | StmtKind::Call(_) | StmtKind::Machine { .. }
            ) || memory_ordering_barrier(stmt)
            {
                uses.effects.push(at);
            }
            if matches!(&stmt.kind, StmtKind::Unsupported { .. }) {
                uses.unmodeled.push(at);
            }
        }
        uses
    }

    fn of(positions: &FxHashMap<u16, Vec<usize>>, register: u16) -> &[usize] {
        positions.get(&register).map_or(&[], Vec::as_slice)
    }

    fn effects(&self, from: usize, to: usize) -> &[usize] {
        within(&self.effects, from, to)
    }

    fn written(&self, register: u16, from: usize, to: usize) -> bool {
        !within(Self::of(&self.writes, register), from, to).is_empty()
    }

    /// The only statement that reads what `register` is given at `index`; none when what
    /// comes after the block may read it as well. `left` tells what it may read.
    fn only_reader(
        &self,
        index: usize,
        register: u16,
        unwinds: bool,
        left: &impl Fn(u16) -> bool,
    ) -> Option<usize> {
        let next = within(Self::of(&self.writes, register), index + 1, self.count).first();
        // A call between the two writes may leave for a landing pad.
        if (next.is_none() || unwinds) && left(register) {
            return None;
        }
        let end = next.map_or(self.count, |next| next + 1);
        if !within(&self.unmodeled, index + 1, end).is_empty() {
            return None;
        }
        match within(Self::of(&self.reads, register), index + 1, end) {
            [reader] => Some(*reader),
            _ => None,
        }
    }

    /// Records that the value computed at `index` from `sources` is computed at `reader`.
    fn moved(&mut self, index: usize, reader: usize, register: u16, sources: &FxHashSet<u16>) {
        let drop = |positions: &mut FxHashMap<u16, Vec<usize>>, register: u16, at: usize| {
            if let Some(positions) = positions.get_mut(&register)
                && let Ok(found) = positions.binary_search(&at)
            {
                positions.remove(found);
            }
        };
        drop(&mut self.writes, register, index);
        drop(&mut self.reads, register, reader);
        for source in sources {
            drop(&mut self.reads, *source, index);
            let positions = self.reads.entry(*source).or_default();
            if let Err(place) = positions.binary_search(&reader) {
                positions.insert(place, reader);
            }
        }
    }
}

/// Whether `value` is the same computed after `stmt`, whose writes to registers are not
/// looked at, as before it.
fn moves_past(value: &Expr, stmt: &Stmt, sp: u16, private_frame: bool) -> bool {
    if memory_ordering_barrier(stmt) {
        return crosses_barrier(value, stmt, sp, private_frame);
    }
    !reads_memory(value)
        || match &stmt.kind {
            StmtKind::Store { addr, width, .. } => loads_avoid(value, addr, *width, None),
            StmtKind::Call(_) | StmtKind::Machine { .. } | StmtKind::Unsupported { .. } => false,
            _ => true,
        }
}

/// A copy of what a call left in a parameter's register, such as a further result,
/// only moves into another variable: elsewhere it would read as the parameter.
fn further_result_moves(
    stmts: &[Stmt],
    uses: &Uses,
    params: &FxHashSet<u16>,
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
        within(Uses::of(&uses.writes, *source), 0, index)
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

/// Replaces the reads of `dest` in the statement with the value it holds. False where
/// that would change a width or a sign, or where a call reads the register without
/// naming it; the statement is then of no use.
pub fn substitute(stmt: &mut Stmt, dest: RegRef, value: &Expr) -> bool {
    let unnamed = |call: &Call| {
        call.unnamed_reads().contains(&dest.index)
            || call
                .preserved_output_sources()
                .iter()
                .any(|(_, register)| *register == dest.index)
    };
    if matches!(&stmt.kind, StmtKind::Call(call) if unnamed(call)) {
        return false;
    }
    let compared = match &mut stmt.kind {
        StmtKind::Brif { lhs, rhs, .. } => vlk_ir::ir::semantics::operand_width(lhs, rhs),
        _ => 0,
    };
    let width = expr_width(value).unwrap_or(dest.width);
    for operand in stmt.operands_mut() {
        if !substitute_in(operand, dest.index, width, value) {
            return false;
        }
    }
    if let StmtKind::Brif { cond, lhs, rhs, .. } = &mut stmt.kind
        && !comparison_preserved(*cond, compared, lhs, rhs)
    {
        return false;
    }
    true
}

/// Replaces the reads of `dest` in `expr` with its `value` of `width` bits. False where
/// a read has another width than the value, or an operation would take its sign from
/// another bit; `expr` is then of no use.
pub(crate) fn substitute_in(expr: &mut Expr, dest: u16, width: u8, value: &Expr) -> bool {
    let bits = |width: u8| vlk_ir::ir::semantics::mask(u32::from(width));
    let within = |operand: &mut Expr| substitute_in(operand, dest, width, value);
    match expr {
        Expr::Reg { index, width: read } => {
            if *index != dest {
                return true;
            }
            // A narrower read of a value that fits it reads the whole value, and a wider
            // one of a 32-bit value its extension.
            let fits = *read < width && crate::ssa::ranges::of(value).hi <= bits(*read);
            let extended = *read > 32 && width <= 32 && expr_width(value) == Some(32);
            if *read != width && !fits && !extended {
                return false;
            }
            *expr = truncated(value, *read);
            true
        }
        // The mask and the width of the read decide which bits are read.
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if matches!((lhs.as_ref(), rhs.as_ref()),
            (Expr::Reg { index, .. }, Expr::Const(_))
                if *index == dest) =>
        {
            let (Expr::Reg { width: read, .. }, Expr::Const(mask)) = (lhs.as_ref(), rhs.as_ref())
            else {
                return false;
            };
            *expr = Expr::bin(BinOp::And, value.clone(), Expr::Const(mask & bits(*read)));
            true
        }
        Expr::Bin { op, lhs, rhs } => {
            let before = vlk_ir::ir::semantics::operand_width(lhs, rhs);
            within(lhs)
                && within(rhs)
                && (!matches!(op, BinOp::Sar | BinOp::DivS | BinOp::ModS)
                    || before == vlk_ir::ir::semantics::operand_width(lhs, rhs))
        }
        Expr::Select {
            cond,
            lhs,
            rhs,
            then,
            els,
        } => {
            let before = vlk_ir::ir::semantics::operand_width(lhs, rhs);
            within(lhs)
                && within(rhs)
                && within(then)
                && within(els)
                && comparison_preserved(*cond, before, lhs, rhs)
        }
        _ => children_mut(expr).into_iter().all(within),
    }
}

pub fn left_by_call(stmts: &[Stmt], register: u16) -> bool {
    stmts
        .iter()
        .rev()
        .find(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register))
        .is_some_and(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
}

/// Number of expression nodes, used to keep inlining from exploding.
pub fn expr_size(expr: &Expr) -> usize {
    1 + children(expr).into_iter().map(expr_size).sum::<usize>()
}

#[cfg(test)]
mod tests;
