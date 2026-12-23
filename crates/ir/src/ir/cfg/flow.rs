use std::collections::BTreeSet;
use std::hash::Hash;

use rustc_hash::{FxHashMap, FxHashSet};

use super::Cfg;
use crate::ir::{Block, Stmt, StmtKind};

/// A statement by the index of its block and its position there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Place {
    pub block: usize,
    pub position: usize,
}

/// What an analysis knows before each statement, whichever way led there. A
/// state only ever weakens where ways meet, so the analysis ends when each
/// state can weaken only so many times.
pub trait Forward {
    type State: Clone;

    /// Goes from before `stmt`, the statement at `at`, to after it.
    fn step(&mut self, state: &mut Self::State, at: Place, stmt: &Stmt);

    /// Weakens `known`, which holds at the entry of `block`, to what `other`
    /// knows as well, and tells whether that changed it.
    fn join(&self, known: &mut Self::State, other: &Self::State, block: usize) -> bool;

    /// Goes from before `call`, the statement at `at`, to the entry of a
    /// landing pad it unwinds into: as after the call, which holds where the
    /// analysis forgets what a call writes and learns nothing from its results.
    fn unwind(&mut self, state: &mut Self::State, at: Place, call: &Stmt) {
        self.step(state, at, call);
    }

    /// Whether a case that a table does not show may lead from a switch left
    /// with `state` to `block`.
    fn may_enter(&self, _state: &Self::State, _block: usize) -> bool {
        true
    }
}

/// The analysis of these two functions, where the block of a join and what an
/// unwinding call does are nothing special.
pub fn analysis<S: Clone>(
    step: impl FnMut(&mut S, Place, &Stmt),
    join: impl Fn(&mut S, &S) -> bool,
) -> impl Forward<State = S> {
    struct Analysis<S, F, J> {
        step: F,
        join: J,
        state: std::marker::PhantomData<S>,
    }
    impl<S: Clone, F: FnMut(&mut S, Place, &Stmt), J: Fn(&mut S, &S) -> bool> Forward
        for Analysis<S, F, J>
    {
        type State = S;

        fn step(&mut self, state: &mut S, at: Place, stmt: &Stmt) {
            (self.step)(state, at, stmt);
        }

        fn join(&self, known: &mut S, other: &S, _: usize) -> bool {
            (self.join)(known, other)
        }
    }
    Analysis {
        step,
        join,
        state: std::marker::PhantomData,
    }
}

/// What holds as each block is entered, none for a block no edge of `cfg`
/// leads to from `starts`, the blocks entered from outside with what holds
/// there. A switch with cases its table does not show may go to any block the
/// known ones lead to, and to any that no edge leads to.
pub fn forward<A: Forward>(
    analysis: &mut A,
    blocks: &[Block],
    cfg: &Cfg,
    starts: impl IntoIterator<Item = (usize, A::State)>,
) -> Vec<Option<A::State>> {
    solve(analysis, blocks, cfg, starts, true)
}

/// [`forward`] on the ways known to exist, which leaves out the cases a table does
/// not show: for what one such way proves, as that a register is read as it came in.
pub fn forward_on_known_ways<A: Forward>(
    analysis: &mut A,
    blocks: &[Block],
    cfg: &Cfg,
    starts: impl IntoIterator<Item = (usize, A::State)>,
) -> Vec<Option<A::State>> {
    solve(analysis, blocks, cfg, starts, false)
}

fn solve<A: Forward>(
    analysis: &mut A,
    blocks: &[Block],
    cfg: &Cfg,
    starts: impl IntoIterator<Item = (usize, A::State)>,
    unknown_cases: bool,
) -> Vec<Option<A::State>> {
    if blocks.is_empty() {
        return Vec::new();
    }
    let mut rank = vec![usize::MAX; cfg.len()];
    for (position, block) in cfg.order().iter().enumerate() {
        rank[*block] = position;
    }
    let mut entries: Vec<Option<A::State>> = vec![None; cfg.len()];
    let mut pending = BTreeSet::new();
    let enter = |analysis: &A,
                 entries: &mut Vec<Option<A::State>>,
                 pending: &mut BTreeSet<(usize, usize)>,
                 block: usize,
                 state: &A::State| {
        let changed = match &mut entries[block] {
            entry @ None => {
                *entry = Some(state.clone());
                true
            }
            Some(known) => analysis.join(known, state, block),
        };
        if changed {
            pending.insert((rank[block], block));
        }
    };
    let mut unentered: Vec<bool> = cfg.predecessors.iter().map(Vec::is_empty).collect();
    for (block, state) in starts {
        unentered[block] = false;
        enter(analysis, &mut entries, &mut pending, block, &state);
    }
    while let Some((_, block)) = pending.pop_first() {
        let mut state = entries[block].clone().expect("a pending block was entered");
        let stmts = blocks
            .get(block)
            .map_or(&[][..], |block| block.stmts.as_slice());
        let mut unwinds = cfg.unwinds[block].iter().peekable();
        for (position, stmt) in stmts.iter().enumerate() {
            let at = Place { block, position };
            if unwinds
                .peek()
                .is_some_and(|unwind| unwind.position == position)
            {
                let mut unwound = state.clone();
                analysis.unwind(&mut unwound, at, stmt);
                while let Some(unwind) = unwinds.next_if(|unwind| unwind.position == position) {
                    enter(analysis, &mut entries, &mut pending, unwind.pad, &unwound);
                }
            }
            analysis.step(&mut state, at, stmt);
        }
        for &next in cfg.branches(block) {
            enter(analysis, &mut entries, &mut pending, next, &state);
        }
        if unknown_cases
            && matches!(
                stmts.last(),
                Some(Stmt {
                    kind: StmtKind::Switch { open: true, .. },
                    ..
                })
            )
        {
            for (next, after) in cfg.after([block]).into_iter().enumerate() {
                if (after || unentered[next]) && analysis.may_enter(&state, next) {
                    enter(analysis, &mut entries, &mut pending, next, &state);
                }
            }
        }
    }
    entries.truncate(blocks.len());
    entries
}

/// Gives `see` each statement of the blocks with an entry, in block order,
/// and what holds before it.
pub fn visit<A: Forward>(
    analysis: &mut A,
    blocks: &[Block],
    entries: &[Option<A::State>],
    mut see: impl FnMut(&A::State, Place, &Stmt),
) {
    for (block, entry) in entries.iter().enumerate() {
        let Some(mut state) = entry.clone() else {
            continue;
        };
        for (position, stmt) in blocks[block].stmts.iter().enumerate() {
            let at = Place { block, position };
            see(&state, at, stmt);
            analysis.step(&mut state, at, stmt);
        }
    }
}

/// What holds at the end of each block with an entry.
pub fn leaving<A: Forward>(
    analysis: &mut A,
    blocks: &[Block],
    mut entries: Vec<Option<A::State>>,
) -> Vec<Option<A::State>> {
    for (block, entry) in entries.iter_mut().enumerate() {
        let Some(state) = entry else { continue };
        for (position, stmt) in blocks[block].stmts.iter().enumerate() {
            analysis.step(state, Place { block, position }, stmt);
        }
    }
    entries
}

/// Replaces `known` by `joined`, and tells whether that changed it.
pub fn replace<S: PartialEq>(known: &mut S, joined: S) -> bool {
    let changed = *known != joined;
    *known = joined;
    changed
}

/// Keeps in `known` what `other` knows alike: the join of an analysis whose
/// state is a map that lacks what is unknown.
pub fn agree<K: Eq + Hash, V: PartialEq>(
    known: &mut FxHashMap<K, V>,
    other: &FxHashMap<K, V>,
) -> bool {
    let before = known.len();
    known.retain(|key, value| other.get(key) == Some(value));
    known.len() != before
}

/// [`agree`] for a set of what is known.
pub fn common<K: Eq + Hash>(known: &mut FxHashSet<K>, other: &FxHashSet<K>) -> bool {
    let before = known.len();
    known.retain(|key| other.contains(key));
    known.len() != before
}

/// What holds as each block is entered, to the least fixed point above
/// `bottom`. `enter` puts it in place of what the state holds, given the block
/// and what is known so far of every entry.
pub fn backward<S: Clone + PartialEq>(
    cfg: &Cfg,
    bottom: &S,
    mut enter: impl FnMut(usize, &[S], &mut S),
) -> Vec<S> {
    let mut entries = vec![bottom.clone(); cfg.len()];
    // A block is read by those that lead to it, so the last in order goes first.
    let mut rank = vec![usize::MAX; cfg.len()];
    for (position, block) in cfg.order().iter().rev().enumerate() {
        rank[*block] = position;
    }
    let mut pending: BTreeSet<(usize, usize)> =
        (0..cfg.len()).map(|block| (rank[block], block)).collect();
    let mut state = bottom.clone();
    while let Some((_, block)) = pending.pop_first() {
        state.clone_from(bottom);
        enter(block, &entries, &mut state);
        if state != entries[block] {
            entries[block].clone_from(&state);
            pending.extend(
                cfg.predecessors[block]
                    .iter()
                    .map(|before| (rank[*before], *before)),
            );
        }
    }
    entries
}

#[cfg(test)]
mod tests;
