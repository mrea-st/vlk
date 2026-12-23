//! A branch out of the function is a tail call only when the stack is back at its
//! entry height and the target is a function's start; otherwise the code it reaches is
//! lifted as part of this function.

use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;

use crate::lift::{Summaries, tail_call};
use vlk_ir::ir::{BinOp, Block, Expr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::Program;

pub(super) type ContinuedCode = BTreeMap<u64, u64>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Leaving {
    TailCall,
    Continues(u64, u64),
}

/// Conditional branches get a block of their own holding the tail call, so its
/// arguments stay visible. With an estimated extent only a branch to another known
/// function is a tail call, since one past the extent may mean the estimate is short;
/// a branch into another function's body takes in the code there.
pub(super) fn resolve_exits(
    program: &Program,
    summaries: Summaries<'_>,
    function: u64,
    blocks: &mut Vec<Block>,
    ends: &FxHashMap<u64, u64>,
) -> ContinuedCode {
    let image = program.image();
    let own = image.functions.get(&function);
    let exact = own.is_some_and(|function| function.size.is_some() && !function.size_estimated);
    let extent = own.and_then(|function| function.size).unwrap_or(0);
    let starts: FxHashSet<u64> = blocks.iter().map(|block| block.start).collect();
    let heights = stack_heights(blocks, image.isa);
    // The place each is reached from first.
    let mut exits: BTreeMap<u64, Option<u64>> = BTreeMap::new();
    let mut continued_code = ContinuedCode::new();
    let mut jumps: Vec<usize> = Vec::new();
    for (index, block) in blocks.iter().enumerate() {
        let (target, jump) = match block.stmts.last() {
            Some(
                Stmt {
                    kind: StmtKind::Brif { target, .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::BrifFlags { target, .. },
                    ..
                },
            ) => (*target, false),
            Some(Stmt {
                kind: StmtKind::Br { target, .. },
                ..
            }) => (*target, true),
            _ => continue,
        };
        if starts.contains(&target) {
            continue;
        }
        if !(exact || image.functions.contains_key(&target)) {
            // Past an estimated extent the code goes on in the body of the
            // function that holds the target; without one the branch stays.
            if ends.contains_key(&block.start)
                && let Leaving::Continues(start, size) = leaving(image, function, target, None)
            {
                continued_code.insert(start, size);
            }
            continue;
        }
        // Code running off the end of a part of the function into the next
        // is no branch the code makes, and is taken for a tail call.
        if let Some(pc) = ends.get(&block.start) {
            // The unwind table speaks for this function's own code and the
            // fragments split off it, not for code it continues in elsewhere.
            // A table may leave out that the epilogue takes the frame down.
            let height = heights[index].map(|height| height == 0);
            let at_entry = height.filter(|at_entry| *at_entry).or_else(|| {
                Some(*pc)
                    .filter(|pc| {
                        (function..function.saturating_add(extent)).contains(pc)
                            || image.fragment_at(*pc).is_some()
                    })
                    .and_then(|pc| image.stack_at_entry(pc))
                    .or(height)
            });
            if let Leaving::Continues(start, size) = leaving(image, function, target, at_entry) {
                continued_code.insert(start, size);
            }
        }
        if jump {
            jumps.push(index);
        } else {
            exits
                .entry(target)
                .or_insert_with(|| block.stmts.last().and_then(Stmt::origin));
        }
    }
    for index in jumps {
        let stmts = &mut blocks[index].stmts;
        let Some(Stmt {
            at,
            kind: StmtKind::Br { target },
        }) = stmts.pop()
        else {
            unreachable!("a jump ends the block")
        };
        let [call, result] = tail_call(program, summaries, Some(target), function);
        stmts.push(call.with_origin(at));
        stmts.push(result);
    }
    if exits.is_empty() {
        return continued_code;
    }
    // The last block must not fall through into the exits; past its end
    // is code that a call which does not return never reaches.
    if let Some(last) = blocks.last_mut()
        && !matches!(
            last.stmts.last(),
            Some(
                Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::Br { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::BrIndirect { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::Switch { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::Trap,
                    ..
                } | Stmt {
                    kind: StmtKind::ExceptionReturn,
                    ..
                }
            )
        )
    {
        last.stmts.push(Stmt::trap());
    }
    for (target, at) in exits {
        let [call, result] = tail_call(program, summaries, Some(target), function);
        blocks.push(Block {
            start: target,
            stmts: vec![call.with_origin(at), result],
        });
    }
    continued_code
}

/// Into another function's body, or to a start with a frame still set up, the code
/// goes on there, as far as that function extends.
fn leaving(image: &Image, function: u64, target: u64, at_entry: Option<bool>) -> Leaving {
    if let Some(callee) = image.functions.get(&target) {
        return match (at_entry, callee.size) {
            (Some(false), Some(size)) => Leaving::Continues(target, size),
            _ => Leaving::TailCall,
        };
    }
    image
        .functions
        .range(..target)
        .next_back()
        .filter(|(start, _)| **start != function)
        .and_then(|(start, function)| {
            let Some(size) = function.size else {
                return None;
            };
            Some(start + size)
        })
        .filter(|end| target < *end)
        .map_or(Leaving::TailCall, |end| {
            Leaving::Continues(target, end - target)
        })
}

type Offsets = rustc_hash::FxHashMap<u16, i64>;

/// The stack pointer's offset from entry at the end of each block, where every path
/// agrees. Registers holding such an offset, as a frame pointer does, carry it back.
pub(crate) fn stack_heights(blocks: &[Block], isa: vlk_base::target::Isa) -> Vec<Option<i64>> {
    let sp = vlk_arch::arch::stack_pointer(isa);
    let count = blocks.len();
    if count == 0 {
        return Vec::new();
    }
    let successors = vlk_ir::ir::cfg::Cfg::normal(blocks).successors;
    let mut entry: Vec<Option<Offsets>> = vec![None; count];
    let mut exit: Vec<Option<Offsets>> = vec![None; count];
    entry[0] = Some([(sp, 0)].into_iter().collect());
    // A block's exit only loses registers as its entry does, so meeting
    // the new exit with what its successor had is meeting them all, and
    // the work ends.
    let mut pending = std::collections::BTreeSet::from([0]);
    while let Some(index) = pending.pop_first() {
        let Some(mut state) = entry[index].clone() else {
            continue;
        };
        for stmt in &blocks[index].stmts {
            step(stmt, &mut state);
        }
        if exit[index].as_ref() == Some(&state) {
            continue;
        }
        for &successor in &successors[index] {
            let met = match &entry[successor] {
                None => state.clone(),
                Some(known) => known
                    .iter()
                    .filter(|(register, offset)| state.get(register) == Some(offset))
                    .map(|(register, offset)| (*register, *offset))
                    .collect(),
            };
            if entry[successor].as_ref() != Some(&met) {
                entry[successor] = Some(met);
                pending.insert(successor);
            }
        }
        exit[index] = Some(state);
    }
    exit.into_iter()
        .map(|state| state.and_then(|state| state.get(&sp).copied()))
        .collect()
}

fn step(stmt: &Stmt, state: &mut Offsets) {
    if let StmtKind::Assign { dest, value, .. } = &stmt.kind
        && dest.width == 64
    {
        match offset_of(value, state) {
            Some(offset) => state.insert(dest.index, offset),
            None => state.remove(&dest.index),
        };
        return;
    }
    // The state holds a few registers and a call writes many.
    state.retain(|register, _| !vlk_ir::ir::visit::statement_writes_register(stmt, *register));
}

/// The offset from the entry stack pointer `value` computes, when it is
/// `r`, `r + k` or `r - k` for a register holding one.
fn offset_of(value: &Expr, state: &Offsets) -> Option<i64> {
    match value {
        Expr::Reg { index, width: 64 } => state.get(index).copied(),
        Expr::Bin { op, lhs, rhs } => {
            let Expr::Const(by) = rhs.as_ref() else {
                return None;
            };
            let Some(base) = offset_of(lhs, state) else {
                return None;
            };
            match op {
                BinOp::Add => Some(base.wrapping_add(*by as i64)),
                BinOp::Sub => Some(base.wrapping_sub(*by as i64)),
                _ => None,
            }
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests;
