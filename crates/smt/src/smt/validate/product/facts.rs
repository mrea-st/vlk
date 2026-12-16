//! Facts the whole-function check takes of the original function, found from its blocks
//! and the convention tables alone rather than from the analyses of the passes it
//! checks, so that a mistake in one of those is not made and approved together.

use std::collections::{BTreeMap, BTreeSet};

use vlk_ir::ir::{Block, Expr, Operation, Stmt};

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
    match stmt {
        Stmt::Br {
            target: Some(target),
            ..
        }
        | Stmt::Brif { target, .. } => vec![*target],
        Stmt::Switch { cases, default, .. } => cases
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
        stmt,
        Stmt::Br { .. } | Stmt::Switch { .. } | Stmt::Ret { .. } | Stmt::Trap { .. }
    )
}

/// The registers a call reads besides its operands, as its convention and declaration
/// name them.
fn implicit_reads(stmt: &Stmt) -> Vec<u16> {
    let mut reads = stmt.unnamed_call_reads();
    reads.extend(stmt.declared_call_reads());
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
    let index: BTreeMap<u64, usize> = blocks
        .iter()
        .enumerate()
        .map(|(index, block)| (block.start, index))
        .collect();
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
            let escapes = match stmt {
                Stmt::Unsupported { .. }
                | Stmt::BrIndirect { .. }
                | Stmt::BrifFlags { .. }
                | Stmt::Br { target: None, .. } => true,
                Stmt::Assign { dest, value, .. } => {
                    if dest.index != sp {
                        let computed = computes_with(value, &held);
                        held.remove(&dest.index);
                        if computed {
                            held.insert(dest.index);
                        }
                    }
                    false
                }
                Stmt::Store { value, .. } | Stmt::Ret { value, .. } => computes_with(value, &held),
                Stmt::Call { .. } | Stmt::Machine { .. } => {
                    let escapes = stmt.has_deferred_call_memory()
                        || stmt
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
                    if let Stmt::Call { at, .. } = stmt {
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
                Stmt::Brif { .. } | Stmt::Switch { .. } | Stmt::Br { .. } | Stmt::Trap { .. } => {
                    false
                }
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
                | Operation::FloatEqual(_)
                | Operation::FloatLess(_)
                | Operation::FloatLessEqual(_)
                | Operation::FloatUnordered(_)
                | Operation::IntToFloat { .. }
                | Operation::FloatToInt { .. }
                | Operation::FloatRound(..)
                | Operation::FloatConvert { .. } => *scalar = true,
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

/// Registers each call of `blocks`, by block start and position, reads unnamed that
/// hold no argument of it, as the convention tables allow: a floating-point argument
/// register of a call whose floating-point arguments are not named, holding vector data
/// the block computes into it; and a register the convention lets a call read besides
/// its arguments (`AArch64`'s indirect result, `SysV`'s vector count), holding a value
/// the block computes with before the call. Each is found from the assignment in the
/// call's block that last writes the register before it; a register the block does not
/// assign before the call is taken to be read.
#[must_use]
pub fn scratch_reads(blocks: &[Block]) -> BTreeMap<(u64, usize), BTreeSet<u16>> {
    let mut scratch: BTreeMap<(u64, usize), BTreeSet<u16>> = BTreeMap::new();
    for block in blocks {
        for (position, stmt) in block.stmts.iter().enumerate() {
            let Stmt::Call {
                convention,
                floats_named,
                ..
            } = stmt
            else {
                continue;
            };
            let named: BTreeSet<u16> = stmt
                .declared_call_reads()
                .iter()
                .copied()
                .chain(
                    stmt.preserved_output_sources()
                        .into_iter()
                        .map(|(_, register)| register),
                )
                .collect();
            for register in stmt.unnamed_call_reads() {
                let float = !floats_named && convention.float_arguments().contains(&register);
                let extra = convention.call_extra().contains(&register);
                if named.contains(&register) || !(float || extra) {
                    continue;
                }
                let earlier = &block.stmts[..position];
                let Some(at) = earlier.iter().rposition(|earlier| {
                    vlk_ir::ir::visit::statement_writes_register(earlier, register)
                }) else {
                    continue;
                };
                let Stmt::Assign { value, .. } = &earlier[at] else {
                    continue;
                };
                let between = &earlier[at + 1..];
                let computed_with = between.iter().any(|stmt| {
                    stmt.operands()
                        .into_iter()
                        .any(|operand| reads(operand, register))
                });
                if (float && vector_data(value)) || (extra && computed_with) {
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

fn reads(expr: &Expr, register: u16) -> bool {
    matches!(expr, Expr::Reg { index, .. } if *index == register)
        || vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|child| reads(child, register))
}
