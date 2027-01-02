//! Pairs the functions of two versions that are more like each other than like any other.

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use super::{Pair, Snapshot};
use crate::deadline::passed;
use crate::error::Result;
use crate::similar::Joined;

/// The least similarity of a pair.
const LEAST: f64 = 0.2;
/// The least that the two have in common, in names that no other function has.
const COMMON: f64 = 1.5;
/// How much nearer the two are than any other, of what they differ in: clear pairs come first,
/// since they help to tell the others.
const MARGINS: [f64; 3] = [0.5, 0.3, 0.2];
const MARGIN: f64 = 0.02;
/// A paired function that two functions call, or that calls both, counts like this many names.
const NEIGHBOUR: f64 = 2.0;
/// Tokens that more functions have do not make two functions candidates.
const HOLDERS: usize = 64;
/// How many candidates a function has at first.
const CANDIDATES: usize = 32;

/// The functions of one version, by their positions.
struct Side {
    /// The tokens of each function, and how much there is of each.
    amounts: Vec<Vec<(u32, f32)>>,
    /// What the tokens of each function weigh.
    totals: Vec<f64>,
    callees: Vec<Vec<usize>>,
    callers: Vec<Vec<usize>>,
    open: Vec<bool>,
}

impl Side {
    fn of(snapshot: &Snapshot, joined: &mut Joined, side: usize) -> Self {
        let entries = &snapshot.entries;
        let mut callers = vec![Vec::new(); entries.len()];
        let mut callees = Vec::with_capacity(entries.len());
        for (caller, entry) in entries.iter().enumerate() {
            let called = entry.calls.iter().filter(|to| **to != entry.function.addr);
            let called: Vec<usize> = called
                .filter_map(|to| {
                    let found = entries.binary_search_by_key(to, |entry| entry.function.addr);
                    found.ok()
                })
                .collect();
            for callee in &called {
                callers[*callee].push(caller);
            }
            callees.push(called);
        }
        let amounts: Vec<Vec<(u32, f32)>> = entries
            .iter()
            .map(|entry| joined.amounts[side].remove(&entry.function.addr))
            .map(Option::unwrap_or_default)
            .collect();
        let weigh = |amounts: &Vec<(u32, f32)>| {
            let weights = amounts
                .iter()
                .map(|(token, amount)| joined.weights[*token as usize] * f64::from(*amount));
            weights.sum()
        };
        Self {
            totals: amounts.iter().map(weigh).collect(),
            open: amounts.iter().map(|amounts| !amounts.is_empty()).collect(),
            amounts,
            callees,
            callers,
        }
    }

    /// The functions that `function` calls, or those that call it.
    fn neighbours(&self, function: usize, called: bool) -> &[usize] {
        match called {
            true => &self.callees[function],
            false => &self.callers[function],
        }
    }

    fn add(&mut self, functions: &[usize], token: u32, weight: f64) {
        for function in functions {
            self.amounts[*function].push((token, 1.0));
            self.totals[*function] += weight;
        }
    }
}

/// A function that may be that of another version, and what the two have in common.
#[derive(Clone, Copy)]
struct Candidate {
    function: usize,
    common: f64,
}

/// The most similar function, and how similar it and the next are.
#[derive(Clone, Copy, Default)]
struct Best {
    function: usize,
    common: f64,
    similarity: f64,
    next: f64,
}

impl Best {
    fn add(&mut self, function: usize, common: f64, similarity: f64) {
        if similarity > self.similarity {
            *self = Self {
                function,
                common,
                similarity,
                next: self.similarity,
            };
        } else {
            self.next = self.next.max(similarity);
        }
    }

    fn clear(&self, margin: f64) -> bool {
        self.similarity - self.next >= margin * (1.0 - self.similarity) + MARGIN
    }
}

struct Search {
    left: Side,
    right: Side,
    /// What each token counts.
    weights: Vec<f64>,
    /// How much of each token the function has that is being compared.
    wanted: Vec<f32>,
    /// For each function on the left.
    candidates: Vec<Vec<Candidate>>,
    /// What one name that no other function has counts.
    name: f64,
}

pub(super) fn similar_pairs(
    first: &Snapshot,
    second: &Snapshot,
    pairs: &mut Vec<Pair>,
    deadline: Option<Instant>,
) -> Result<()> {
    let mut joined = Joined::of(&first.index, &second.index);
    let left = Side::of(first, &mut joined, 0);
    let right = Side::of(second, &mut joined, 1);
    let mut search = Search {
        name: rarity(&left, &right, 2),
        wanted: vec![0.0; joined.weights.len()],
        weights: joined.weights,
        candidates: vec![Vec::new(); left.amounts.len()],
        left,
        right,
    };
    search.close(pairs);
    search.find_candidates(deadline)?;
    search.follow(pairs, deadline)?;
    for margin in MARGINS {
        loop {
            passed(deadline)?;
            let found = search.clear_pairs(margin);
            if found.is_empty() {
                break;
            }
            search.close(&found);
            search.follow(&found, deadline)?;
            pairs.extend(found);
        }
    }
    Ok(())
}

/// What something counts that `having` functions have.
fn rarity(left: &Side, right: &Side, having: usize) -> f64 {
    let functions = (left.amounts.len() + right.amounts.len()) as f64;
    (functions / (having as f64 + 0.5)).ln_1p()
}

impl Search {
    fn close(&mut self, pairs: &[Pair]) {
        for pair in pairs {
            self.left.open[pair.first] = false;
            self.right.open[pair.second] = false;
        }
    }

    /// Finds for each function those that share the most of what few functions have.
    fn find_candidates(&mut self, deadline: Option<Instant>) -> Result<()> {
        let mut holders = vec![Vec::new(); self.weights.len()];
        for (function, amounts) in self.right.amounts.iter().enumerate() {
            if self.right.open[function] {
                for (token, amount) in amounts {
                    holders[*token as usize].push((function, *amount));
                }
            }
        }
        let mut shared = vec![0.0; self.right.amounts.len()];
        for function in 0..self.left.amounts.len() {
            passed(deadline)?;
            if !self.left.open[function] {
                continue;
            }
            let mut found = Vec::new();
            for (token, amount) in &self.left.amounts[function] {
                let (holders, weight) = (&holders[*token as usize], self.weights[*token as usize]);
                if holders.len() > HOLDERS {
                    continue;
                }
                for (holder, other) in holders {
                    if shared[*holder] == 0.0 {
                        found.push(*holder);
                    }
                    shared[*holder] += weight * f64::from(amount.min(*other));
                }
            }
            found.sort_by(|a, b| shared[*b].total_cmp(&shared[*a]).then(a.cmp(b)));
            for function in &found {
                shared[*function] = 0.0;
            }
            found.truncate(CANDIDATES);
            self.compare(function, found);
        }
        Ok(())
    }

    /// Computes what a function has in common with each of `others`.
    fn compare(&mut self, function: usize, others: impl IntoIterator<Item = usize>) {
        for (token, amount) in &self.left.amounts[function] {
            self.wanted[*token as usize] = *amount;
        }
        self.candidates[function] = others
            .into_iter()
            .map(|other| {
                let common = self.right.amounts[other].iter().map(|(token, amount)| {
                    let token = *token as usize;
                    self.weights[token] * f64::from(amount.min(self.wanted[token]))
                });
                Candidate {
                    function: other,
                    common: common.sum(),
                }
            })
            .collect();
        for (token, _) in &self.left.amounts[function] {
            self.wanted[*token as usize] = 0.0;
        }
    }

    /// Takes the functions around those of each pair for more alike.
    fn follow(&mut self, pairs: &[Pair], deadline: Option<Instant>) -> Result<()> {
        let mut changed = BTreeMap::<usize, BTreeSet<usize>>::new();
        for (pair, called) in pairs.iter().flat_map(|pair| [(pair, true), (pair, false)]) {
            let first = self.left.neighbours(pair.first, called).to_vec();
            let second = self.right.neighbours(pair.second, called).to_vec();
            let token = self.weights.len() as u32;
            let weight = NEIGHBOUR * rarity(&self.left, &self.right, first.len() + second.len());
            self.weights.push(weight);
            self.wanted.push(0.0);
            self.left.add(&first, token, weight);
            self.right.add(&second, token, weight);
            let near = second.iter().filter(|other| self.right.open[**other]);
            let near: Vec<usize> = match second.len() <= HOLDERS {
                true => near.copied().collect(),
                false => Vec::new(),
            };
            for function in first {
                if self.left.open[function] {
                    changed.entry(function).or_default().extend(&near);
                }
            }
        }
        for (function, mut others) in changed {
            passed(deadline)?;
            let before = self.candidates[function].iter();
            others.extend(before.map(|candidate| candidate.function));
            others.retain(|other| self.right.open[*other]);
            self.compare(function, others);
        }
        Ok(())
    }

    /// The functions that are each other's most similar, and clearly so.
    fn clear_pairs(&self, margin: f64) -> Vec<Pair> {
        let mut left = vec![Best::default(); self.left.amounts.len()];
        let mut right = vec![Best::default(); self.right.amounts.len()];
        for (function, candidates) in self.candidates.iter().enumerate() {
            if !self.left.open[function] {
                continue;
            }
            for candidate in candidates {
                let (other, common) = (candidate.function, candidate.common);
                if self.right.open[other] {
                    let whole = self.left.totals[function] + self.right.totals[other] - common;
                    let similarity = common / whole;
                    left[function].add(other, common, similarity);
                    right[other].add(function, common, similarity);
                }
            }
        }
        let clear = |(function, best): (usize, &Best)| {
            let other = right.get(best.function)?;
            (best.similarity >= LEAST
                && best.common >= COMMON * self.name
                && other.function == function
                && best.clear(margin)
                && other.clear(margin))
            .then_some(Pair {
                first: function,
                second: best.function,
                rule: "similarity",
                similarity: best.similarity,
            })
        };
        left.iter().enumerate().filter_map(clear).collect()
    }
}
