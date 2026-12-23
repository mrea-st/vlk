//! The entry points [`Cfg`], [`forward`](super::forward) and
//! [`backward`](super::backward) replace, until their users are converted.

use std::hash::Hash;

use rustc_hash::{FxHashMap, FxHashSet};

use super::{Cfg, LandingPads};
use crate::ir::{Block, FunctionIr, Stmt};

pub struct BlockSuccessors {
    pub normal: Vec<usize>,
    pub exceptional: Vec<usize>,
    pub unknown_normal: bool,
    pub unknown_exceptional: bool,
}

pub fn all_edges(blocks: &[Block], landing_pads: &LandingPads) -> Vec<BlockSuccessors> {
    let cfg = Cfg::new(blocks, landing_pads);
    let normal = Cfg::normal(blocks);
    (0..blocks.len())
        .map(|block| BlockSuccessors {
            normal: cfg.branches(block).to_vec(),
            exceptional: cfg.landing_pads(block).to_vec(),
            unknown_normal: normal.leaves(block),
            unknown_exceptional: cfg.leaves(block) && !normal.leaves(block),
        })
        .collect()
}

pub fn all_successors(ir: &FunctionIr) -> Vec<Vec<usize>> {
    Cfg::of(ir).successors
}

pub fn block_successors(blocks: &[Block]) -> Vec<Vec<usize>> {
    Cfg::normal(blocks).successors
}

pub fn known_successors(blocks: &[Block]) -> Vec<Vec<usize>> {
    Cfg::normal(blocks).successors
}

pub fn reach(successors: &[Vec<usize>]) -> Vec<bool> {
    let mut seen = vec![false; successors.len()];
    let mut pending = vec![0];
    while let Some(at) = pending.pop() {
        if at < seen.len() && !std::mem::replace(&mut seen[at], true) {
            pending.extend(&successors[at]);
        }
    }
    seen
}

pub fn predecessor_counts(ir: &FunctionIr) -> FxHashMap<u64, usize> {
    let cfg = Cfg::of(ir);
    cfg.index
        .iter()
        .map(|(start, block)| (*start, cfg.predecessors[*block].len()))
        .filter(|(_, count)| *count != 0)
        .collect()
}

pub fn reachable(blocks: &[Block], landing_pads: &LandingPads) -> Option<Vec<bool>> {
    Cfg::new(blocks, landing_pads)
        .reached_within()
        .map(<[bool]>::to_vec)
}

pub fn reached(ir: &FunctionIr) -> FxHashSet<u64> {
    let cfg = Cfg::of(ir);
    ir.blocks
        .iter()
        .zip(cfg.reached())
        .filter(|(_, seen)| **seen)
        .map(|(block, _)| block.start)
        .collect()
}

pub fn cyclic_blocks(ir: &FunctionIr) -> FxHashSet<usize> {
    let cfg = Cfg::normal(&ir.blocks);
    (0..cfg.len())
        .filter(|block| cfg.loops()[*block].is_some())
        .collect()
}

pub fn unwinds_into(blocks: &[Block], block: usize, at: Option<u64>, sites: &[(u64, u64)]) -> bool {
    let start = blocks[block].start;
    let end = blocks.get(block + 1).map_or(u64::MAX, |next| next.start);
    sites.iter().any(|&(from, to)| match at {
        Some(at) => from <= at && at < to,
        None => from < to && start < to && from < end,
    })
}

pub fn forward_meet<K: Copy + Eq + Hash, V: Clone + Eq>(
    blocks: &[Block],
    successors: &[Vec<usize>],
    starts: impl IntoIterator<Item = (usize, FxHashMap<K, V>)>,
    mut step: impl FnMut(usize, usize, &Stmt, &mut FxHashMap<K, V>),
) -> Vec<Option<FxHashMap<K, V>>> {
    let mut entry: Vec<Option<FxHashMap<K, V>>> = vec![None; blocks.len()];
    let mut work = Vec::new();
    for (block, state) in starts {
        entry[block] = Some(state);
        work.push(block);
    }
    while let Some(index) = work.pop() {
        let Some(mut state) = entry[index].clone() else {
            continue;
        };
        for (position, stmt) in blocks[index].stmts.iter().enumerate() {
            step(index, position, stmt, &mut state);
        }
        for &next in &successors[index] {
            let merged = match &entry[next] {
                None => state.clone(),
                Some(old) => old
                    .iter()
                    .filter(|(key, value)| state.get(key) == Some(value))
                    .map(|(key, value)| (*key, value.clone()))
                    .collect(),
            };
            if entry[next].as_ref() != Some(&merged) {
                entry[next] = Some(merged);
                work.push(next);
            }
        }
    }
    entry
}

pub fn visit_forward<S: Clone>(
    blocks: &[Block],
    entry: &[Option<S>],
    mut step: impl FnMut(usize, usize, &Stmt, &mut S),
    mut visit: impl FnMut(usize, usize, &Stmt, &S),
) {
    for (index, block) in blocks.iter().enumerate() {
        let Some(mut state) = entry[index].clone() else {
            continue;
        };
        for (position, stmt) in block.stmts.iter().enumerate() {
            visit(index, position, stmt, &state);
            step(index, position, stmt, &mut state);
        }
    }
}
