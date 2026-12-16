use rustc_hash::{FxHashMap, FxHashSet};

use crate::ir::Block;
use crate::ir::visit::collect_statement_reads;

/// How many statements of each block, and of all the blocks, read each
/// register.
pub struct Reads {
    blocks: Vec<FxHashMap<u16, usize>>,
    total: FxHashMap<u16, usize>,
}

impl Reads {
    pub fn new(blocks: &[Block]) -> Reads {
        let mut counts = vec![FxHashMap::default(); blocks.len()];
        let mut total: FxHashMap<u16, usize> = FxHashMap::default();
        let mut read = FxHashSet::default();
        for (block, counted) in blocks.iter().zip(&mut counts) {
            for stmt in &block.stmts {
                read.clear();
                collect_statement_reads(stmt, &mut read);
                for &register in &read {
                    *counted.entry(register).or_default() += 1;
                    *total.entry(register).or_default() += 1;
                }
            }
        }
        Reads {
            blocks: counts,
            total,
        }
    }

    /// How many statements read `register`.
    pub fn count(&self, register: u16) -> usize {
        self.total.get(&register).copied().unwrap_or(0)
    }

    /// How many statements of `block` read `register`.
    pub fn in_block(&self, block: usize, register: u16) -> usize {
        self.blocks[block].get(&register).copied().unwrap_or(0)
    }

    /// Whether a statement outside `block` reads `register`.
    pub fn elsewhere(&self, block: usize, register: u16) -> bool {
        self.count(register) > self.in_block(block, register)
    }
}

#[cfg(test)]
mod tests;
