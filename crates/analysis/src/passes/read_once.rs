use std::sync::Arc;

use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::cfg::{Cfg, Liveness, opaque};

use crate::passes::copies::{left_by_call, substitute, truncated, volatile_registers};
use crate::passes::memory::Moves;
use vlk_ir::ir::memory::split_offset;
use vlk_ir::ir::visit::{
    children, collect_reads, count_register, faults, for_each_write, reads_memory,
    statement_reads_register, statement_writes_register,
};
use vlk_ir::ir::{
    BinOp, Call, Expr, FunctionIr, MachineInstruction, Operation, Stmt, StmtKind, TEMP_BASE,
    VALUE_BASE, VARIABLE_BASE,
};
use vlk_types::types::CType;

const VALUE_NODES: usize = 10;
const OPERAND_NODES: usize = 16;
const CONDITION_NODES: usize = 10;
const ARGUMENT_NODES: usize = 28;
const OPERAND_DEPTH: usize = 5;

/// `v5 = *(p + 8); f(v5);` reads `f(*(p + 8))`. A value that reads memory or may fault
/// moves past nothing that could be seen to run before it; floats and
/// structure pointers that do stay.
pub fn fold_values_read_once(ir: &mut FunctionIr) {
    fold_values_read_once_except(ir, &FxHashSet::default());
}

/// `fold_values_read_once` for the variables outside `declared`, whose values the
/// printed declarations give.
pub fn fold_values_read_once_except(ir: &mut FunctionIr, declared: &FxHashSet<RegisterIndex>) {
    crate::observer::checked("passes::read_once::fold_values_read_once", ir, |ir| {
        fold(ir, FrameLoads::Ordered, declared);
    });
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FrameLoads {
    Ordered,
    Disjoint,
}

fn allocated_frame_load(value: &Expr, ir: &FunctionIr, sp: RegisterIndex) -> bool {
    matches!(value, Expr::Load { addr, width, .. }
        if ir.frame.debug_locals.is_empty()
            && matches!(width, 1 | 2 | 4 | 8)
            && super::memory::private_address(addr, *width, sp)
            && vlk_ir::ir::frame::frame_slot(addr, 0, sp)
                .is_some_and(|offset| ir.frame.bottom < 0 && offset >= ir.frame.bottom))
}

/// Move single-use frame loads past independent memory accesses for the renderer
/// to compare with its existing block transfers and aggregate assignments.
pub fn frame_load_candidate(ir: &FunctionIr) -> Option<FunctionIr> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    if !ir.code.blocks.iter().flat_map(|block| &block.stmts).any(
        |stmt| matches!(&stmt.kind, StmtKind::Assign { value, .. } if allocated_frame_load(value, ir, sp)),
    ) {
        return None;
    }
    let statements: usize = ir.code.blocks.iter().map(|block| block.stmts.len()).sum();
    let mut candidate = ir.clone();
    crate::observer::checked(
        "passes::read_once::frame_load_candidate",
        &mut candidate,
        |candidate| fold(candidate, FrameLoads::Disjoint, &FxHashSet::default()),
    );
    let remaining: usize = candidate
        .code
        .blocks
        .iter()
        .map(|block| block.stmts.len())
        .sum();
    (remaining < statements).then_some(candidate)
}

fn fold(ir: &mut FunctionIr, frame_loads: FrameLoads, declared: &FxHashSet<RegisterIndex>) {
    // Typed as the function was before anything is folded.
    let types = std::cell::OnceCell::new();
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let volatile = volatile_registers(ir);
    let mut paths = Paths {
        cfg: Cfg::of(ir),
        liveness: Liveness::of(ir),
        moved: FxHashSet::default(),
        moves: Moves::of(ir),
    };
    let kept = |ty: &CType, value: &Expr| match ty {
        CType::Pointer(_) => {
            ty.pointee_struct().is_some() && (reads_memory(value) || faults(value))
        }
        _ => ty.integer().is_none(),
    };
    for block in 0..ir.code.blocks.len() {
        if opaque(&ir.code.blocks[block]) {
            continue;
        }
        let mut index = ir.code.blocks[block].stmts.len();
        while index > 0 {
            index -= 1;
            let StmtKind::Assign { dest, value, .. } = &ir.code.blocks[block].stmts[index].kind
            else {
                continue;
            };
            if declared.contains(&dest.index)
                || volatile.contains(&dest.index)
                || !(VARIABLE_BASE..VALUE_BASE).contains(&dest.index)
            {
                continue;
            }
            let (dest, assigned) = (*dest, value);
            let value = truncated(value, dest.width);
            let Some((at, reader)) =
                reader(ir, &paths, (block, index), dest.index, &value, frame_loads)
            else {
                continue;
            };
            let types = types.get_or_init(|| crate::types::variables::types(ir));
            if types.get(&dest.index).is_none_or(|ty| kept(ty, assigned)) {
                continue;
            }
            if (at, reader) != (block, index + 1) {
                let mut sources = FxHashSet::default();
                collect_reads(&value, &mut sources);
                if !volatile.is_disjoint(&sources) {
                    continue;
                }
            }
            let mut folded = ir.code.blocks[at].stmts[reader].clone();
            if !substitute(&mut folded, dest, &value) {
                continue;
            }
            super::simplify::cancel_in_comparisons(&mut folded);
            // A size taken in two steps may be one again.
            if let StmtKind::Machine {
                instruction: MachineInstruction::Allocate,
                inputs,
                ..
            } = &mut folded.kind
            {
                for size in inputs {
                    *size = super::simplify::algebraic(size.clone());
                }
            }
            // A register or constant in place of a variable is as short as that.
            let longer = !matches!(value, Expr::Reg { .. } | Expr::Const(..));
            if longer && !readable(&folded, sp) {
                continue;
            }
            ir.code.blocks[at].stmts[reader] = folded;
            ir.code.blocks[block].stmts.remove(index);
            // What the value reads is now read in the later block.
            let mut sources = FxHashSet::default();
            collect_reads(&value, &mut sources);
            let mut later = at;
            while later != block {
                paths
                    .moved
                    .extend(sources.iter().map(|source| (later, *source)));
                later = paths.cfg.predecessors[later][0];
            }
        }
    }
}

struct Paths {
    cfg: Arc<Cfg>,
    /// As the function was before anything is folded.
    liveness: Arc<Liveness>,
    /// The registers that values folded since read in blocks they were not live into.
    moved: FxHashSet<(usize, RegisterIndex)>,
    moves: Moves,
}

impl Paths {
    /// Whether anything reads what `register` holds as `block` is entered.
    fn enters(&self, block: usize, register: RegisterIndex) -> bool {
        self.liveness.enters(block, register) || self.moved.contains(&(block, register))
    }

    /// The one block after `block` where `register` still counts, when only
    /// `block` leads there.
    fn next(&self, ir: &FunctionIr, block: usize, register: RegisterIndex) -> Option<usize> {
        let mut live = self.cfg.successors[block]
            .iter()
            .filter(|next| self.enters(**next, register));
        let next = *live.next()?;
        (live.next().is_none()
            && next != block
            && next != 0
            && self.cfg.predecessors[next].len() == 1
            && !opaque(&ir.code.blocks[next]))
        .then_some(next)
    }
}

/// No later statement reads `dest` before it is assigned again, nor a later block when
/// the last block searched leaves it as it is.
fn reader(
    ir: &FunctionIr,
    paths: &Paths,
    def: (usize, usize),
    dest: RegisterIndex,
    value: &Expr,
    frame_loads: FrameLoads,
) -> Option<(usize, usize)> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    if size(value, sp) > VALUE_NODES || floats(value) {
        return None;
    }
    let (mut block, index) = def;
    let mut sources = FxHashSet::default();
    collect_reads(value, &mut sources);
    // A register a call before left a further result in reads better as
    // the variable it was copied to.
    if sources.contains(&dest)
        || sources.iter().any(|source| {
            *source < TEMP_BASE && left_by_call(&ir.code.blocks[block].stmts[..index], *source)
        })
    {
        return None;
    }
    let loads = reads_memory(value);
    let ordered = loads || paths.moves.faults(value);
    let frame_load = frame_loads == FrameLoads::Disjoint && allocated_frame_load(value, ir, sp);
    let mut found = None;
    let mut start = index + 1;
    loop {
        let later_statements = ir.code.blocks[block].stmts.iter().enumerate().skip(start);
        for (position, stmt) in later_statements {
            if statement_reads_register(stmt, dest) {
                if found.is_some() || count_operands(stmt, dest) != 1 {
                    return None;
                }
                found = Some((block, position));
            }
            if statement_writes_register(stmt, dest) {
                let mut unwinds = paths.cfg.unwinds[block].iter();
                return found.filter(|_| !unwinds.any(|unwind| paths.enters(unwind.pad, dest)));
            }
            if found.is_some() {
                continue;
            }
            let mut changed = false;
            for_each_write(stmt, |written| changed |= sources.contains(&written));
            if changed {
                return None;
            }
            let quiet = match &stmt.kind {
                StmtKind::Assign { value, .. } => !loads || !reads_memory(value) || frame_load,
                StmtKind::Store { .. } => !loads || frame_load,
                StmtKind::Br { .. } => true,
                _ => false,
            };
            if ordered && !(quiet && paths.moves.past(value, stmt)) {
                return None;
            }
        }
        match paths.next(ir, block, dest) {
            Some(next) if next != def.0 => {
                block = next;
                start = 0;
            }
            _ => break,
        }
    }
    let mut after = paths.cfg.successors[block].iter();
    found.filter(|_| !after.any(|next| paths.enters(*next, dest)))
}

/// How many times the expressions of `stmt` that a value may move into read
/// `dest`: not the address an indirect call goes through.
fn count_operands(stmt: &Stmt, dest: RegisterIndex) -> usize {
    if stmt
        .preserved_output_sources()
        .any(|(_, source)| source == dest)
    {
        return 0;
    }
    match &stmt.kind {
        StmtKind::Call(call)
            if let Call {
                args: Some(args),
                through,
                ..
            } = &**call =>
        {
            let through = through
                .as_ref()
                .map_or(0, |through| count_register(through, dest));
            if through > 0 {
                return 0;
            }
            args.iter().map(|arg| count_register(arg, dest)).sum()
        }
        // What else a function returns reads as a note after the return.
        StmtKind::Call(_)
        | StmtKind::Ret {
            value:
                Expr::Apply {
                    op: Operation::Results,
                    ..
                },
            ..
        } => 0,
        _ => stmt
            .operands()
            .into_iter()
            .map(|operand| count_register(operand, dest))
            .sum(),
    }
}

fn readable(stmt: &Stmt, sp: RegisterIndex) -> bool {
    let operands = || stmt.operands().into_iter();
    let fits = operands()
        .all(|operand| size(operand, sp) <= OPERAND_NODES && depth(operand, sp) <= OPERAND_DEPTH);
    let total: usize = operands().map(|operand| size(operand, sp)).sum();
    fits && match &stmt.kind {
        StmtKind::Brif { .. } => total <= CONDITION_NODES,
        StmtKind::Call(_) => total <= ARGUMENT_NODES,
        _ => true,
    }
}

/// The nodes of an expression as the output spells it: a stack slot reads
/// as one name, and an address wrapped to 32 bits as the field it names.
fn size(expr: &Expr, sp: RegisterIndex) -> usize {
    if slot(expr, sp) {
        return 1;
    }
    if let Some(addr) = wrapped_address(expr) {
        return 1 + size(addr, sp);
    }
    1 + children(expr)
        .into_iter()
        .map(|child| size(child, sp))
        .sum::<usize>()
}

fn depth(expr: &Expr, sp: RegisterIndex) -> usize {
    match expr {
        Expr::Reg { .. } | Expr::Const(..) => 0,
        _ if slot(expr, sp) => 0,
        _ if let Some(addr) = wrapped_address(expr) => 1 + depth(addr, sp),
        _ => {
            1 + children(expr)
                .into_iter()
                .map(|child| depth(child, sp))
                .max()
                .unwrap_or(0)
        }
    }
}

pub(crate) fn floats(expr: &Expr) -> bool {
    matches!(expr, Expr::Apply { op, .. } if op.result_precision().is_some() || op.argument_precision().is_some())
        || children(expr).into_iter().any(floats)
}

/// The address a load reads, wrapped to 32 bits.
fn wrapped_address(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Load { addr, .. } => match addr.as_ref() {
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => Some(lhs),
            _ => None,
        },
        _ => None,
    }
}

fn slot(expr: &Expr, sp: RegisterIndex) -> bool {
    matches!(expr, Expr::Load { addr, .. }
        if matches!(split_offset(addr).0, Expr::Reg { index, .. } if *index == sp))
}

#[cfg(test)]
mod tests;
