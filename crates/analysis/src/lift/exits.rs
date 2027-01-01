//! A branch out of the function is a tail call only when the stack is back at its
//! entry height and the target is a function's start; otherwise the code it reaches is
//! lifted as part of this function.

use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;

use crate::lift::{Summaries, WholeProgram, tail_call};
use vlk_ir::ir::cfg::Cfg;
use vlk_ir::ir::frame::{Frame, Rules};
use vlk_ir::ir::{Block, Stmt, StmtKind};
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
/// a branch into another function's body takes in the code there. The code listed last ends
/// at `past`.
pub(super) fn resolve_exits(
    program: &Program,
    summaries: Summaries<'_>,
    function: u64,
    blocks: &mut Vec<Block>,
    ends: &FxHashMap<u64, u64>,
    past: u64,
) -> ContinuedCode {
    let image = program.image();
    let own = image.functions.get(&function);
    let exact = own.is_some_and(|function| function.size.is_some() && !function.size_estimated);
    let extent = own.and_then(|function| function.size).unwrap_or(0);
    let starts: FxHashSet<u64> = blocks.iter().map(|block| block.start).collect();
    let known = program.constant_branch_targets(blocks);
    let leaves = |block: &Block| {
        let mut targets = block.stmts.last().into_iter().flat_map(Stmt::targets);
        targets.any(|target| !starts.contains(target))
    };
    // A branch at the end goes on past it when it is not taken.
    let open = blocks
        .last()
        .and_then(|block| block.stmts.last())
        .filter(|stmt| vlk_ir::ir::cfg::runs_on(Some(stmt)) && stmt.targets().next().is_some())
        .map(|stmt| stmt.at);
    if open.is_none() && known.is_empty() && !blocks.iter().any(leaves) {
        return ContinuedCode::new();
    }
    let heights = stack_heights(blocks, image, function);
    direct_jumps(image, blocks, &starts, &known, &heights);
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
                .or_insert_with(|| block.stmts.last().and_then(|stmt| stmt.at));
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
        stmts.extend(tail_call(program, summaries, target, function, at));
    }
    let leave = |target, at| Block {
        start: target,
        stmts: tail_call(program, summaries, target, function, at),
    };
    // The last block must not fall through into the exits.
    if let Some(at) = open {
        let begins = image.functions.contains_key(&past);
        let reached = exits.remove(&past).or(begins.then_some(at));
        blocks.push(reached.map_or_else(
            || Block {
                start: past,
                stmts: vec![Stmt::trap()],
            },
            |at| leave(past, at),
        ));
    } else if !exits.is_empty()
        && let Some(last) = blocks.last_mut()
        && vlk_ir::ir::cfg::runs_on(last.stmts.last())
    {
        // Past the end is code that a call which does not return never reaches.
        last.stmts.push(Stmt::trap());
    }
    blocks.extend(exits.into_iter().map(|(target, at)| leave(target, at)));
    continued_code
}

/// Makes a branch of each jump through a register that the block itself gives the address of
/// another function, as the code has it that a linker adds to reach one that is too far away or
/// in the other mode.
fn direct_jumps(
    image: &Image,
    blocks: &mut [Block],
    starts: &FxHashSet<u64>,
    known: &FxHashMap<u64, u64>,
    heights: &[Option<i64>],
) {
    for (block, height) in blocks.iter_mut().zip(heights) {
        let Some(target) = known.get(&block.start).map(|at| image.code_address(*at)) else {
            continue;
        };
        if height.is_none_or(|height| height == 0)
            && !starts.contains(&target)
            && image.functions.contains_key(&target)
            && let Some(last) = block.stmts.last_mut()
        {
            last.kind = StmtKind::Br { target };
        }
    }
}

/// The code a branch to `target` may go on in, whatever the stack is there.
pub(super) fn code_after(image: &Image, target: u64) -> Option<(u64, u64)> {
    match leaving(image, target, target, Some(false)) {
        Leaving::Continues(start, size) => Some((start, size)),
        Leaving::TailCall => None,
    }
}

/// The code a jump to `target`, no function's start, goes on in from the function at `function`.
pub(super) fn continued(image: &Image, function: u64, target: u64) -> Option<(u64, u64)> {
    match leaving(image, function, target, None) {
        Leaving::Continues(start, size) => Some((start, size)),
        Leaving::TailCall => None,
    }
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
            let size = function.size?;
            Some(start + size)
        })
        .filter(|end| target < *end)
        .map_or(Leaving::TailCall, |end| {
            Leaving::Continues(target, end - target)
        })
}

/// The stack pointer's distance from its value on entry at the end of each block
/// of `function`, where every path agrees.
pub(crate) fn stack_heights(blocks: &[Block], image: &Image, function: u64) -> Vec<Option<i64>> {
    let convention = super::language_convention(image, function);
    let rules = Rules::new(image.isa, convention, None);
    Frame::new(blocks, &Cfg::normal(blocks), rules).heights(blocks)
}

#[cfg(test)]
mod tests;
