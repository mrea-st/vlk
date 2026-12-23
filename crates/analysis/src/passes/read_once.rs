use rustc_hash::FxHashSet;

use vlk_ir::ir::cfg::{Cfg, live_in_and_out, opaque};

use crate::passes::copies::{left_by_call, substitute, truncated, volatile_registers};
use vlk_ir::ir::visit::{
    children, collect_reads, count_register, expr_width, faults, reads_memory, statement_registers,
};
use vlk_ir::ir::{
    BinOp, Call, Expr, FunctionIr, Operation, Stmt, StmtKind, TEMP_BASE, VALUE_BASE, VARIABLE_BASE,
};
use vlk_types::types::CType;

const VALUE_NODES: usize = 10;
const OPERAND_NODES: usize = 16;
const CONDITION_NODES: usize = 10;
const ARGUMENT_NODES: usize = 28;
const OPERAND_DEPTH: usize = 5;

/// `v5 = *(p + 8); f(v5);` reads `f(*(p + 8))`. A value that reads memory or may fault
/// moves past no other memory access, call or unmodeled instruction; floats and
/// structure pointers that do stay.
pub fn fold_values_read_once(ir: &mut FunctionIr) {
    fold_values_read_once_except(ir, &FxHashSet::default());
}

/// `fold_values_read_once` for the variables outside `declared`, whose values the
/// printed declarations give.
pub fn fold_values_read_once_except(ir: &mut FunctionIr, declared: &FxHashSet<u16>) {
    crate::passes::checked("passes::read_once::fold_values_read_once", ir, |ir| {
        fold(ir, FrameLoads::Ordered, declared);
    });
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FrameLoads {
    Ordered,
    Disjoint,
}

fn allocated_frame_load(value: &Expr, ir: &FunctionIr, sp: u16) -> bool {
    matches!(value, Expr::Load { addr, width, .. }
        if ir.debug_locals.is_empty()
            && matches!(width, 1 | 2 | 4 | 8)
            && super::memory::private_address(addr, *width, sp)
            && crate::passes::frame_slots::frame_slot(addr, 0, sp)
                .is_some_and(|offset| ir.frame_bottom < 0 && offset >= ir.frame_bottom))
}

/// Move single-use frame loads past independent memory accesses for the renderer
/// to compare with its existing block transfers and aggregate assignments.
pub fn frame_load_candidate(ir: &FunctionIr) -> Option<FunctionIr> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    if !ir.blocks.iter().flat_map(|block| &block.stmts).any(
        |stmt| matches!(&stmt.kind, StmtKind::Assign { value, .. } if allocated_frame_load(value, ir, sp)),
    ) {
        return None;
    }
    let statements: usize = ir.blocks.iter().map(|block| block.stmts.len()).sum();
    let mut candidate = ir.clone();
    super::checked(
        "passes::read_once::frame_load_candidate",
        &mut candidate,
        |candidate| fold(candidate, FrameLoads::Disjoint, &FxHashSet::default()),
    );
    let remaining: usize = candidate.blocks.iter().map(|block| block.stmts.len()).sum();
    (remaining < statements).then_some(candidate)
}

fn fold(ir: &mut FunctionIr, frame_loads: FrameLoads, declared: &FxHashSet<u16>) {
    let types = crate::analysis::variables::types(ir);
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let (mut live_in, mut live_out) = live_in_and_out(ir);
    let volatile = volatile_registers(ir);
    let cfg = Cfg::of(ir);
    let definitions = vlk_ir::ir::def_use::Definitions::new(&ir.blocks);
    let kept = |index: u16, value: &Expr, ir: &FunctionIr| {
        !(VARIABLE_BASE..VALUE_BASE).contains(&index)
            || types.get(&index).is_none_or(|ty| match ty {
                CType::Int { .. } => false,
                CType::Named(_)
                    if unsigned_integer(ty)
                        && integer_value(value, ir, &types, ty)
                        && !faults(value) =>
                {
                    false
                }
                CType::Pointer(_) => {
                    ty.pointee_struct().is_some() && (reads_memory(value) || faults(value))
                }
                _ => true,
            })
    };
    for block in 0..ir.blocks.len() {
        if opaque(&ir.blocks[block]) {
            continue;
        }
        let mut index = ir.blocks[block].stmts.len();
        while index > 0 {
            index -= 1;
            let StmtKind::Assign { dest, value, .. } = &ir.blocks[block].stmts[index].kind else {
                continue;
            };
            if declared.contains(&dest.index)
                || volatile.contains(&dest.index)
                || kept(dest.index, value, ir)
            {
                continue;
            }
            let (dest, value) = (*dest, truncated(value, dest.width));
            let Some((at, reader)) = reader(
                ir,
                &Paths {
                    cfg: &cfg,
                    live_in: &live_in,
                    live_out: &live_out,
                },
                (block, index),
                dest.index,
                &value,
                frame_loads,
            ) else {
                continue;
            };
            if (at, reader) != (block, index + 1) {
                let mut sources = FxHashSet::default();
                collect_reads(&value, &mut sources);
                if !volatile.is_disjoint(&sources) {
                    continue;
                }
            }
            let mut folded = ir.blocks[at].stmts[reader].clone();
            if !substitute(&mut folded, dest, &value) {
                if definitions.of(dest.index).len() != 1
                    || !matches!(value, Expr::Load { .. } | Expr::Select { .. })
                    || expr_width(&value) == Some(32)
                    || crate::ssa::ranges::of(&value).hi
                        > vlk_ir::ir::semantics::mask(u32::from(dest.width.min(32)))
                {
                    continue;
                }
                folded = ir.blocks[at].stmts[reader].clone();
                let extended = Expr::bin(BinOp::And, value.clone(), Expr::Const(0xffff_ffff));
                if !substitute(&mut folded, dest, &extended) {
                    continue;
                }
            }
            if !readable(&folded, sp) {
                continue;
            }
            ir.blocks[at].stmts[reader] = folded;
            ir.blocks[block].stmts.remove(index);
            // What the value reads is now read in the later block.
            let mut sources = FxHashSet::default();
            collect_reads(&value, &mut sources);
            let mut later = at;
            while later != block {
                live_in[later].extend(&sources);
                later = cfg.predecessors[later][0];
                live_out[later].extend(&sources);
            }
        }
    }
}

fn unsigned_integer(ty: &CType) -> bool {
    matches!(ty.integer(), Some((32 | 64, false))) && !ty.is_volatile()
}

fn integer_value(
    expr: &Expr,
    ir: &FunctionIr,
    types: &std::collections::BTreeMap<u16, CType>,
    expected: &CType,
) -> bool {
    match expr {
        Expr::Reg { index, .. } => ir
            .params
            .iter()
            .find(|param| param.index == *index)
            .map(|param| &param.ty)
            .or_else(|| types.get(index))
            .is_some_and(|ty| unsigned_integer(ty) && ty.integer() == expected.integer()),
        Expr::Load { .. } => false,
        _ => children(expr)
            .into_iter()
            .all(|child| integer_value(child, ir, types, expected)),
    }
}

struct Paths<'a> {
    cfg: &'a Cfg,
    live_in: &'a [FxHashSet<u16>],
    live_out: &'a [FxHashSet<u16>],
}

impl Paths<'_> {
    /// The one block after `block` where `register` still counts, when only
    /// `block` leads there.
    fn next(&self, ir: &FunctionIr, block: usize, register: u16) -> Option<usize> {
        let mut live = self.cfg.successors[block]
            .iter()
            .filter(|next| self.live_in[**next].contains(&register));
        let next = *live.next()?;
        (live.next().is_none()
            && next != block
            && next != 0
            && self.cfg.predecessors[next].len() == 1
            && !opaque(&ir.blocks[next]))
        .then_some(next)
    }
}

/// No later statement reads `dest` before it is assigned again, nor a later block when
/// the last block searched leaves it as it is.
fn reader(
    ir: &FunctionIr,
    paths: &Paths<'_>,
    def: (usize, usize),
    dest: u16,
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
    if expr_width(value).is_none()
        && !(matches!(value, Expr::Select { then, els, .. }
            if matches!(then.as_ref(), Expr::Const(0 | 1))
                && matches!(els.as_ref(), Expr::Const(0 | 1))))
    {
        return None;
    }
    // A register a call before left a further result in reads better as
    // the variable it was copied to.
    if sources.contains(&dest)
        || sources.iter().any(|source| {
            *source < TEMP_BASE && left_by_call(&ir.blocks[block].stmts[..index], *source)
        })
    {
        return None;
    }
    let ordered = reads_memory(value) || faults(value);
    let frame_load = frame_loads == FrameLoads::Disjoint && allocated_frame_load(value, ir, sp);
    let mut found = None;
    let mut start = index + 1;
    loop {
        let later_statements = ir.blocks[block].stmts.iter().enumerate().skip(start);
        for (position, stmt) in later_statements {
            let (writes, read) = statement_registers(stmt);
            if read.contains(&dest) {
                if found.is_some() || count_operands(stmt, dest) != 1 {
                    return None;
                }
                found = Some((block, position));
            }
            if writes.contains(&dest) {
                return found;
            }
            if found.is_some() {
                continue;
            }
            if writes.iter().any(|written| sources.contains(written)) {
                return None;
            }
            let quiet = match &stmt.kind {
                StmtKind::Assign { value, .. } => !reads_memory(value) || frame_load,
                StmtKind::Store { addr, width, .. } if frame_load => {
                    super::memory::loads_avoid(value, addr, *width, None)
                }
                StmtKind::Br { .. } => true,
                _ => false,
            };
            if ordered && !quiet {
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
    found.filter(|_| !paths.live_out[block].contains(&dest))
}

/// How many times the expressions of `stmt` that a value may move into read
/// `dest`: not the address an indirect call goes through.
fn count_operands(stmt: &Stmt, dest: u16) -> usize {
    if stmt
        .preserved_output_sources()
        .iter()
        .any(|(_, source)| *source == dest)
    {
        return 0;
    }
    match &stmt.kind {
        StmtKind::Call(Call {
            args: Some(args),
            through,
            ..
        }) => {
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

fn readable(stmt: &Stmt, sp: u16) -> bool {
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
fn size(expr: &Expr, sp: u16) -> usize {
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

fn depth(expr: &Expr, sp: u16) -> usize {
    match expr {
        Expr::Reg { .. } | Expr::Const(_) => 0,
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
            } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) => Some(lhs),
            _ => None,
        },
        _ => None,
    }
}

fn slot(expr: &Expr, sp: u16) -> bool {
    let Expr::Load { addr, .. } = expr else {
        return false;
    };
    match addr.as_ref() {
        Expr::Reg { index, .. } => *index == sp,
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == sp)
                && matches!(rhs.as_ref(), Expr::Const(_))
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests;
