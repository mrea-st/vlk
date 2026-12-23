//! The walk forward along control flow that the checker's own analyses make. It takes the
//! ways of every statement, where the graph the passes use has those of the last one alone,
//! and it may give up, or start and end within a block.

use std::collections::BTreeSet;

use rustc_hash::FxHashMap;
use vlk_ir::ir::{Block, Call, Stmt, StmtKind, cfg};
use vlk_types::types::CallKind;

/// The blocks a walk goes through, with the places their starts have among them.
#[derive(Clone, Copy)]
pub(crate) struct Graph<'a> {
    pub(crate) blocks: &'a [Block],
    pub(crate) landing_pads: &'a [(u64, Vec<(u64, u64)>)],
    pub(crate) index: &'a FxHashMap<u64, usize>,
}

/// Whether the walk goes on past a statement.
pub(crate) enum Way {
    On,
    Ends,
}

/// How control leaves the blocks.
#[derive(Clone, Copy)]
pub(crate) enum Outside {
    Branch,
    Unwinding,
    /// Past the end of the last block.
    End,
}

/// What an analysis finds along the ways from where it starts. A state only ever weakens
/// where ways meet, and only so many times.
pub(crate) trait Walk {
    type State: Clone + PartialEq;
    /// Why the walk gives up.
    type Stop;

    /// Goes from before `stmt`, the statement at the block and position `at`, to after it.
    fn step(
        &mut self,
        state: &mut Self::State,
        at: (usize, usize),
        stmt: &Stmt,
    ) -> Result<Way, Self::Stop>;

    /// What holds where ways that bring `known` and `other` meet.
    fn join(&self, known: &Self::State, other: &Self::State) -> Result<Self::State, Self::Stop>;

    /// What a landing pad `call` unwinds into is entered with, of what holds before the
    /// call and after it.
    fn unwind(&self, _before: &Self::State, after: &Self::State, _call: &Stmt) -> Self::State {
        after.clone()
    }

    /// Whether control may go from `stmt` to `target`, one of those it names.
    fn takes(&self, _stmt: &Stmt, _target: u64) -> bool {
        true
    }

    fn outside(&self, _: Outside) -> Result<(), Self::Stop> {
        Ok(())
    }
}

/// The landing pads `stmt` of `block` may unwind to: none but for a call, and none for a
/// tail call, whose callee unwinds into the caller.
pub(crate) fn unwinds<'a>(
    blocks: &'a [Block],
    landing_pads: &'a [(u64, Vec<(u64, u64)>)],
    block: usize,
    stmt: &Stmt,
) -> impl Iterator<Item = u64> + use<'a> {
    let at = stmt.at;
    let calls = matches!(&stmt.kind, StmtKind::Call(Call { kind, .. }) if *kind != CallKind::Tail);
    landing_pads
        .iter()
        .filter(move |(_, sites)| calls && cfg::unwinds_into(blocks, block, at, sites))
        .map(|(pad, _)| *pad)
}

/// Walks `graph` from before the statement at `start`, where `state` holds. The state on
/// entry to each block; none for one no way enters at its first statement.
pub(crate) fn walk<W: Walk>(
    walk: &mut W,
    graph: Graph,
    start: (usize, usize),
    state: W::State,
) -> Result<Vec<Option<W::State>>, W::Stop> {
    let blocks = graph.blocks;
    let mut entries: Vec<Option<W::State>> = vec![None; blocks.len()];
    if blocks.is_empty() {
        return Ok(entries);
    }
    if start.1 == 0 {
        entries[start.0] = Some(state.clone());
    }
    let mut pending = BTreeSet::new();
    let mut next = Some((start, state));
    while let Some(((block, from), mut state)) = next {
        let mut ways: Vec<(usize, W::State)> = Vec::new();
        let mut falls = true;
        for (position, stmt) in blocks[block].stmts.iter().enumerate().skip(from) {
            let pads: Vec<u64> = unwinds(blocks, graph.landing_pads, block, stmt).collect();
            let before = (!pads.is_empty()).then(|| state.clone());
            if matches!(walk.step(&mut state, (block, position), stmt)?, Way::Ends) {
                falls = false;
                break;
            }
            if let Some(before) = before {
                let thrown = walk.unwind(&before, &state, stmt);
                for pad in pads {
                    match graph.index.get(&pad) {
                        Some(&pad) => ways.push((pad, thrown.clone())),
                        None => walk.outside(Outside::Unwinding)?,
                    }
                }
            }
            for target in stmt.targets().filter(|&&target| walk.takes(stmt, target)) {
                match graph.index.get(target) {
                    Some(&target) => ways.push((target, state.clone())),
                    None => walk.outside(Outside::Branch)?,
                }
            }
            if !cfg::runs_on(Some(stmt)) {
                falls = false;
                break;
            }
        }
        if falls {
            if block + 1 < blocks.len() {
                ways.push((block + 1, state));
            } else {
                walk.outside(Outside::End)?;
            }
        }
        for (target, state) in ways {
            let joined = match &entries[target] {
                Some(known) => walk.join(known, &state)?,
                None => state,
            };
            if entries[target].as_ref() != Some(&joined) {
                entries[target] = Some(joined);
                pending.insert(target);
            }
        }
        next = pending.pop_first().map(|block| {
            let state = entries[block].clone();
            ((block, 0), state.expect("a pending block was entered"))
        });
    }
    Ok(entries)
}

#[cfg(test)]
mod tests;
