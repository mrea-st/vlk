use std::hash::Hash;

use rustc_hash::FxHashMap;

use crate::ir::{Block, Stmt};

/// What holds on entry to each block the starts reach, carried through each
/// statement by `step`, which is given the statement's block and position.
/// Where paths join, only what every one of them agrees on is kept.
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

/// Visits each statement of the blocks that have an entry state, in block
/// order, with what holds before it.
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

#[cfg(test)]
mod tests;
