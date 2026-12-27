use std::borrow::Cow;
use std::hash::Hash;

use rustc_hash::{FxHashMap, FxHashSet};

use super::Cfg;
use crate::ir::{Block, Stmt};

/// A statement by the index of its block and its position there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Place {
    pub block: usize,
    pub position: usize,
}

/// The blocks an analysis has still to go through, each once. It takes them by their rank.
pub(super) struct Pending {
    /// The blocks by rank: those the entry reaches, and then the others in block order.
    order: Vec<usize>,
    rank: Vec<usize>,
    /// One bit for each rank.
    pending: Vec<u64>,
    /// No word before it has a bit set.
    first: usize,
}

impl Pending {
    /// None of the blocks, to be taken in the order of `cfg`.
    pub(super) fn forward(cfg: &Cfg) -> Self {
        Self::new(cfg, cfg.order().to_vec())
    }

    /// Every block, to be taken against the order of `cfg`: a block is read by those that
    /// lead to it.
    pub(super) fn backward(cfg: &Cfg) -> Self {
        let mut pending = Self::new(cfg, cfg.order().iter().rev().copied().collect());
        (0..cfg.len()).for_each(|block| pending.insert(block));
        pending
    }

    fn new(cfg: &Cfg, mut order: Vec<usize>) -> Self {
        let reached = cfg.reached();
        order.extend((0..cfg.len()).filter(|block| !reached[*block]));
        let mut rank = vec![0; order.len()];
        for (position, block) in order.iter().enumerate() {
            rank[*block] = position;
        }
        Self {
            pending: vec![0; order.len().div_ceil(64)],
            first: 0,
            order,
            rank,
        }
    }

    pub(super) fn insert(&mut self, block: usize) {
        let rank = self.rank[block];
        self.pending[rank / 64] |= 1 << (rank % 64);
        self.first = self.first.min(rank / 64);
    }

    pub(super) fn pop(&mut self) -> Option<usize> {
        loop {
            let word = self.pending.get_mut(self.first)?;
            if *word != 0 {
                let bit = word.trailing_zeros() as usize;
                *word &= *word - 1;
                return Some(self.order[self.first * 64 + bit]);
            }
            self.first += 1;
        }
    }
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
/// there. A switch with cases its table does not show may go where
/// [`Cfg::unknown_cases`] says.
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
    let mut entries: Vec<Option<A::State>> = vec![None; cfg.len()];
    let mut pending = Pending::forward(cfg);
    let enter = |analysis: &A,
                 entries: &mut Vec<Option<A::State>>,
                 pending: &mut Pending,
                 block: usize,
                 state: Cow<'_, A::State>| {
        let changed = match &mut entries[block] {
            entry @ None => {
                *entry = Some(state.into_owned());
                true
            }
            Some(known) => analysis.join(known, &state, block),
        };
        if changed {
            pending.insert(block);
        }
    };
    for (block, state) in starts {
        enter(
            analysis,
            &mut entries,
            &mut pending,
            block,
            Cow::Owned(state),
        );
    }
    // States left over, which those of the next block and call take the place of.
    let mut spare: Option<A::State> = None;
    let mut spare_unwound: Option<A::State> = None;
    while let Some(block) = pending.pop() {
        let entry = entries[block]
            .as_ref()
            .expect("a pending block was entered");
        let mut state = renewed(&mut spare, entry);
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
                let mut unwound = renewed(&mut spare_unwound, &state);
                analysis.unwind(&mut unwound, at, stmt);
                while let Some(unwind) = unwinds.next_if(|unwind| unwind.position == position) {
                    enter(
                        analysis,
                        &mut entries,
                        &mut pending,
                        unwind.pad,
                        Cow::Borrowed(&unwound),
                    );
                }
                spare_unwound = Some(unwound);
            }
            analysis.step(&mut state, at, stmt);
        }
        if unknown_cases && blocks.get(block).is_some_and(super::has_unknown_cases) {
            for next in cfg.unknown_cases(block) {
                if analysis.may_enter(&state, next) {
                    enter(
                        analysis,
                        &mut entries,
                        &mut pending,
                        next,
                        Cow::Borrowed(&state),
                    );
                }
            }
        }
        if let Some((last, others)) = cfg.branches(block).split_last() {
            for next in others {
                enter(
                    analysis,
                    &mut entries,
                    &mut pending,
                    *next,
                    Cow::Borrowed(&state),
                );
            }
            if entries[*last].is_none() {
                entries[*last] = Some(state);
                pending.insert(*last);
                continue;
            }
            enter(
                analysis,
                &mut entries,
                &mut pending,
                *last,
                Cow::Borrowed(&state),
            );
        }
        spare = Some(state);
    }
    entries.truncate(blocks.len());
    entries
}

/// A copy of `state`, in the place of `spare` where there is one.
fn renewed<S: Clone>(spare: &mut Option<S>, state: &S) -> S {
    match spare.take() {
        Some(mut spare) => {
            spare.clone_from(state);
            spare
        }
        None => state.clone(),
    }
}

/// Gives `see` each statement of the blocks with an entry, in block order,
/// and what holds before it.
pub fn visit<A: Forward>(
    analysis: &mut A,
    blocks: &[Block],
    entries: &[Option<A::State>],
    mut see: impl FnMut(&A::State, Place, &Stmt),
) {
    let mut spare = None;
    for (block, entry) in entries.iter().enumerate() {
        let Some(entry) = entry else { continue };
        let mut state = renewed(&mut spare, entry);
        for (position, stmt) in blocks[block].stmts.iter().enumerate() {
            let at = Place { block, position };
            see(&state, at, stmt);
            analysis.step(&mut state, at, stmt);
        }
        spare = Some(state);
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
    let mut pending = Pending::backward(cfg);
    let mut state = bottom.clone();
    while let Some(block) = pending.pop() {
        state.clone_from(bottom);
        enter(block, &entries, &mut state);
        if state != entries[block] {
            entries[block].clone_from(&state);
            for before in &cfg.predecessors[block] {
                pending.insert(*before);
            }
        }
    }
    entries
}

#[cfg(test)]
mod tests;
