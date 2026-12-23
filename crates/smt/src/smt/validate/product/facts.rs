//! Facts the whole-function check takes of the original function, found from its blocks
//! and the convention tables alone rather than from the analyses of the passes it
//! checks, so that a mistake in one of those is not made and approved together.

use std::collections::{BTreeMap, BTreeSet};

use vlk_ir::ir::{Block, Call, Expr, Operation, Stmt, StmtKind};

#[cfg(test)]
mod tests;

/// Whether `expr` computes with a register of `held` other than in the address of a load.
fn computes_with(expr: &Expr, held: &BTreeSet<u16>) -> bool {
    match expr {
        Expr::Reg { index, .. } => held.contains(index),
        Expr::Load { .. } => false,
        other => vlk_ir::ir::visit::children(other)
            .into_iter()
            .any(|child| computes_with(child, held)),
    }
}

/// The blocks a statement may branch to.
fn targets(stmt: &Stmt) -> Vec<u64> {
    match &stmt.kind {
        StmtKind::Br { target, .. } | StmtKind::Brif { target, .. } => vec![*target],
        StmtKind::Switch { cases, default, .. } => cases
            .iter()
            .map(|(_, target)| *target)
            .chain(*default)
            .collect(),
        _ => Vec::new(),
    }
}

/// The landing pads a call at `at` in the block from `start` to `end` may unwind to: those
/// whose code ranges hold the call's address, or, where that is not known, meet the block.
pub(super) fn unwinds(
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    (start, end): (u64, u64),
    at: Option<u64>,
) -> Vec<u64> {
    landing_pads
        .iter()
        .filter(|(_, sites)| {
            sites.iter().any(|&(from, to)| match at {
                Some(at) => from <= at && at < to,
                None => from < to && start < to && from < end,
            })
        })
        .map(|(pad, _)| *pad)
        .collect()
}

/// Whether control never goes on past the statement.
fn ends(stmt: &Stmt) -> bool {
    matches!(
        &stmt.kind,
        StmtKind::Br { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Ret { .. }
            | StmtKind::Trap
            | StmtKind::ExceptionReturn
    )
}

/// The registers a call reads besides its operands, as its convention names them.
fn implicit_reads(stmt: &Stmt) -> Vec<u16> {
    let mut reads = stmt.unnamed_call_reads();
    reads.extend(
        stmt.preserved_output_sources()
            .into_iter()
            .map(|(_, register)| register),
    );
    reads
}

/// Whether the function hands out no address in its frame.
///
/// A register may hold a frame address on entry to a block when it may on some way
/// into it; the stack pointer always may, and another register once an assignment
/// computes it from one that may, outside the address of a load, until something else
/// is written to it. The frame escapes where such a value is stored, returned, or handed
/// to a callee or a machine instruction; where a call reads such a register besides its
/// arguments; where a declared call passes memory; and wherever control goes where the
/// blocks do not say, or a statement is not modeled. A call that may throw goes on to the
/// landing pads it unwinds to as well. A callee's own stack pointer is no escape: what a
/// callee reaches from it is what the convention places there.
#[must_use]
pub fn frame_private(blocks: &[Block], landing_pads: &[(u64, Vec<(u64, u64)>)], sp: u16) -> bool {
    let Some(first) = blocks.first() else {
        return true;
    };
    let index = vlk_ir::ir::cfg::index(blocks);
    let mut entries: BTreeMap<usize, BTreeSet<u16>> = BTreeMap::new();
    entries.insert(index[&first.start], BTreeSet::from([sp]));
    let mut pending = vec![0];
    let join = |entries: &mut BTreeMap<usize, BTreeSet<u16>>,
                pending: &mut Vec<usize>,
                target: usize,
                held: &BTreeSet<u16>| {
        let fresh = !entries.contains_key(&target);
        let entry = entries.entry(target).or_default();
        let known = entry.len();
        entry.extend(held);
        if fresh || entry.len() != known {
            pending.push(target);
        }
    };
    while let Some(current) = pending.pop() {
        let mut held = entries[&current].clone();
        let mut falls = true;
        for stmt in &blocks[current].stmts {
            let escapes = match &stmt.kind {
                StmtKind::Unsupported { .. }
                | StmtKind::BrIndirect { .. }
                | StmtKind::BrifFlags { .. } => true,
                StmtKind::Assign { dest, value, .. } => {
                    if dest.index != sp {
                        let computed = computes_with(value, &held);
                        held.remove(&dest.index);
                        if computed {
                            held.insert(dest.index);
                        }
                    }
                    false
                }
                StmtKind::Store { value, .. } | StmtKind::Ret { value, .. } => {
                    computes_with(value, &held)
                }
                StmtKind::Call(_) | StmtKind::Machine { .. } => {
                    let escapes = stmt
                        .operands()
                        .into_iter()
                        .any(|operand| computes_with(operand, &held))
                        || implicit_reads(stmt)
                            .into_iter()
                            .any(|register| register != sp && held.contains(&register));
                    vlk_ir::ir::visit::for_each_write(stmt, |register| {
                        if register != sp {
                            held.remove(&register);
                        }
                    });
                    if let Stmt {
                        at,
                        kind: StmtKind::Call(_),
                    } = stmt
                    {
                        let end = blocks.get(current + 1).map_or(u64::MAX, |next| next.start);
                        for pad in unwinds(landing_pads, (blocks[current].start, end), *at) {
                            let Some(&pad) = index.get(&pad) else {
                                return false;
                            };
                            join(&mut entries, &mut pending, pad, &held);
                        }
                    }
                    escapes
                }
                StmtKind::Brif { .. }
                | StmtKind::Switch { .. }
                | StmtKind::Br { .. }
                | StmtKind::Trap
                | StmtKind::ExceptionReturn => false,
            };
            if escapes {
                return false;
            }
            for target in targets(stmt) {
                let Some(&target) = index.get(&target) else {
                    return false;
                };
                join(&mut entries, &mut pending, target, &held);
            }
            if ends(stmt) {
                falls = false;
                break;
            }
        }
        if falls && current + 1 < blocks.len() {
            join(&mut entries, &mut pending, current + 1, &held);
        }
    }
    true
}

/// Whether `expr` computes lanes of vector data, with no scalar floating-point
/// operation.
fn vector_data(expr: &Expr) -> bool {
    fn visit(expr: &Expr, lanes: &mut bool, scalar: &mut bool) {
        if let Expr::Apply { op, .. } = expr {
            match op {
                Operation::Lanes(..)
                | Operation::InterleaveLow(_)
                | Operation::InterleaveHigh(_)
                | Operation::Permute { .. }
                | Operation::Lookup { .. }
                | Operation::Pack { .. }
                | Operation::Widen { .. }
                | Operation::Narrow(_)
                | Operation::SumLanes(_)
                | Operation::SumLanesLong { .. }
                | Operation::Compress { .. }
                | Operation::LaneMask(_)
                | Operation::SumAbsoluteDifferences => *lanes = true,
                Operation::FloatAdd(_)
                | Operation::FloatSub(_)
                | Operation::FloatMul(_)
                | Operation::FloatDiv(_)
                | Operation::FloatSqrt(_)
                | Operation::FloatNegate(_)
                | Operation::FloatAbs(_)
                | Operation::FloatMulAdd(_)
                | Operation::FloatExtreme { .. }
                | Operation::FloatEqual(_)
                | Operation::FloatLess(_)
                | Operation::FloatLessEqual(_)
                | Operation::FloatUnordered(_)
                | Operation::IntToFloat { .. }
                | Operation::FloatToInt { .. }
                | Operation::FloatRound(..)
                | Operation::FloatConvert { .. }
                | Operation::ExtendSignificand(_)
                | Operation::ExtendTop(_)
                | Operation::RoundExtended(_)
                | Operation::FloatQuiet(_)
                | Operation::Extended(_) => *scalar = true,
                _ => {}
            }
        }
        for child in vlk_ir::ir::visit::children(expr) {
            visit(child, lanes, scalar);
        }
    }
    let (mut lanes, mut scalar) = (false, false);
    visit(expr, &mut lanes, &mut scalar);
    lanes && !scalar
}

/// The blocks each block is entered from, by the branches its statements take and by
/// falling through; none when control may go where the blocks do not say.
fn entered_from(blocks: &[Block]) -> Option<Vec<Vec<usize>>> {
    let index = vlk_ir::ir::cfg::index(blocks);
    let mut from = vec![Vec::new(); blocks.len()];
    for (current, block) in blocks.iter().enumerate() {
        let mut falls = true;
        for stmt in &block.stmts {
            if matches!(
                &stmt.kind,
                StmtKind::Unsupported { .. }
                    | StmtKind::BrIndirect { .. }
                    | StmtKind::BrifFlags { .. }
            ) {
                return None;
            }
            for target in targets(stmt) {
                if let Some(&target) = index.get(&target) {
                    from[target].push(current);
                }
            }
            if ends(stmt) {
                falls = false;
                break;
            }
        }
        if falls && current + 1 < blocks.len() {
            from[current + 1].push(current);
        }
    }
    Some(from)
}

/// Whether `stmt` is a call that changes `register` without an output taking it, leaving a
/// value no code may rely on.
fn left_by_call(stmt: &Stmt, register: u16) -> bool {
    matches!(&stmt.kind, StmtKind::Call(_))
        && stmt.call_clobbers().contains(&register)
        && !stmt
            .call_outputs()
            .iter()
            .any(|output| output.register == register || output.dest.index == register)
}

/// The assignments, by block and position, that may last write `register` before
/// `position` in block `block`, past those of calls that leave it without a value; none
/// where the value the function or a landing pad enters with may reach there instead, or
/// another statement writes it.
fn reaching(
    blocks: &[Block],
    from: Option<&[Vec<usize>]>,
    pads: &BTreeSet<u64>,
    (block, position): (usize, usize),
    register: u16,
) -> Option<Vec<(usize, usize)>> {
    let mut found = Vec::new();
    let mut seen = BTreeSet::new();
    let mut pending = vec![(block, position)];
    while let Some((current, end)) = pending.pop() {
        let stmts = &blocks[current].stmts[..end];
        match stmts
            .iter()
            .rposition(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register))
        {
            Some(at) if matches!(&stmts[at].kind, StmtKind::Assign { .. }) => {
                found.push((current, at))
            }
            Some(at) if left_by_call(&stmts[at], register) => {}
            Some(_) => return None,
            None => {
                let from = from?;
                if current == 0 || pads.contains(&blocks[current].start) || from[current].is_empty()
                {
                    return None;
                }
                for &previous in &from[current] {
                    if seen.insert(previous) {
                        pending.push((previous, blocks[previous].stmts.len()));
                    }
                }
            }
        }
    }
    Some(found)
}

/// The base and constant an address adds.
fn split_address(addr: &Expr) -> (Option<&Expr>, i64) {
    match addr {
        Expr::Const(offset) => (None, *offset as i64),
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Add,
            lhs,
            rhs,
        } => match rhs.as_ref() {
            Expr::Const(offset) => (Some(lhs), *offset as i64),
            _ => (Some(addr), 0),
        },
        _ => (Some(addr), 0),
    }
}

/// Whether the assignment at `position` of `stmts` loads one half of a vector register
/// next to the assignment that loads its other half from the adjacent eight bytes: the
/// two move sixteen bytes of vector data, where a scalar float fills the low half alone.
fn half_of_a_vector_load(stmts: &[Stmt], position: usize, isa: vlk_base::target::Isa) -> bool {
    let StmtKind::Assign {
        dest,
        value: Expr::Load { addr, width: 8, .. },
        ..
    } = &stmts[position].kind
    else {
        return false;
    };
    let Some(high) = vlk_arch::arch::vector_half(isa, dest.index) else {
        return false;
    };
    let other = if high { dest.index - 1 } else { dest.index + 1 };
    if vlk_arch::arch::vector_half(isa, other) != Some(!high) {
        return false;
    }
    let (base, offset) = split_address(addr);
    let expected = if high { -8 } else { 8 };
    [position.checked_sub(1), Some(position + 1)]
        .into_iter()
        .flatten()
        .filter_map(|at| stmts.get(at))
        .any(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Assign {
                    dest: next,
                    value: Expr::Load { addr: next_addr, width: 8, .. },
                    ..
                } if next.index == other && {
                    let (next_base, next_offset) = split_address(next_addr);
                    next_base == base && next_offset.wrapping_sub(offset) == expected
                }
            )
        })
}

/// Registers each call of `blocks`, by block start and position, reads unnamed that
/// hold no argument of it, as the convention tables allow: a floating-point argument
/// register of a call whose floating-point arguments are not named, holding vector data
/// on every way to the call that leaves it a value: each assignment that may last write it
/// computes lanes of vector data or loads a half of a vector register with the other, as
/// no code may rely on what a call leaves in a register without an output; and a register the
/// convention lets a call read besides its arguments (`AArch64`'s indirect result,
/// `SysV`'s vector count), holding a value the function computes with: each assignment that
/// may last write it is read past it in its block, or the call's block reads it up to the
/// call, which it may go through or name as an argument. A register the function or a
/// landing pad may enter with, or another statement may write, is taken to be read; so is
/// one past a block's start where control may go where the blocks do not say.
#[must_use]
pub fn scratch_reads(
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    isa: vlk_base::target::Isa,
) -> BTreeMap<(u64, usize), BTreeSet<u16>> {
    let mut scratch: BTreeMap<(u64, usize), BTreeSet<u16>> = BTreeMap::new();
    let from = entered_from(blocks);
    let pads: BTreeSet<u64> = landing_pads.iter().map(|(pad, _)| *pad).collect();
    for (index, block) in blocks.iter().enumerate() {
        for (position, stmt) in block.stmts.iter().enumerate() {
            let StmtKind::Call(Call {
                convention,
                floats_named,
                ..
            }) = &stmt.kind
            else {
                continue;
            };
            let named: BTreeSet<u16> = stmt
                .preserved_output_sources()
                .into_iter()
                .map(|(_, register)| register)
                .collect();
            for register in stmt.unnamed_call_reads() {
                let float = !floats_named && convention.float_arguments().contains(&register);
                let extra = convention.call_extra().contains(&register);
                if named.contains(&register) || !(float || extra) {
                    continue;
                }
                let Some(assigned) =
                    reaching(blocks, from.as_deref(), &pads, (index, position), register)
                else {
                    continue;
                };
                let vector = float && assigned.iter().all(|&(at_block, at)| {
                    let stmts = &blocks[at_block].stmts;
                    matches!(&stmts[at].kind, StmtKind::Assign { value, .. } if vector_data(value))
                        || half_of_a_vector_load(stmts, at, isa)
                });
                let reading = |stmts: &[Stmt]| {
                    stmts.iter().any(|stmt| {
                        stmt.operands()
                            .into_iter()
                            .any(|operand| vlk_ir::ir::visit::reads_register(operand, register))
                    })
                };
                let computed_with = extra
                    && assigned.iter().all(|&(at_block, at)| {
                        let end = if at_block == index && at < position {
                            position + 1
                        } else {
                            blocks[at_block].stmts.len()
                        };
                        reading(&blocks[at_block].stmts[at + 1..end])
                            || reading(&block.stmts[..=position])
                    });
                if vector || computed_with {
                    scratch
                        .entry((block.start, position))
                        .or_default()
                        .insert(register);
                }
            }
        }
    }
    scratch
}
