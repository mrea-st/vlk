use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use crate::ir::Block;
use crate::ir::visit::{collect_statement_reads, for_each_write};

/// How many statements of each block, and of all the blocks, read each
/// register.
pub struct Reads {
    blocks: Vec<FxHashMap<RegisterIndex, usize>>,
    total: FxHashMap<RegisterIndex, usize>,
}

impl Reads {
    pub fn new(blocks: &[Block]) -> Reads {
        let mut counts = vec![FxHashMap::default(); blocks.len()];
        let mut total: FxHashMap<RegisterIndex, usize> = FxHashMap::default();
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
    pub fn count(&self, register: RegisterIndex) -> usize {
        self.total.get(&register).copied().unwrap_or(0)
    }

    /// How many statements of `block` read `register`.
    pub fn in_block(&self, block: usize, register: RegisterIndex) -> usize {
        self.blocks[block].get(&register).copied().unwrap_or(0)
    }

    /// Whether a statement outside `block` reads `register`.
    pub fn elsewhere(&self, block: usize, register: RegisterIndex) -> bool {
        self.count(register) > self.in_block(block, register)
    }
}

/// The statements that write each register, by block and position.
pub struct Definitions(FxHashMap<RegisterIndex, Vec<(usize, usize)>>);

impl Definitions {
    pub fn new(blocks: &[Block]) -> Definitions {
        let mut definitions: FxHashMap<RegisterIndex, Vec<(usize, usize)>> = FxHashMap::default();
        for (index, block) in blocks.iter().enumerate() {
            for (position, stmt) in block.stmts.iter().enumerate() {
                for_each_write(stmt, |register| {
                    let points = definitions.entry(register).or_default();
                    if points.last() != Some(&(index, position)) {
                        points.push((index, position));
                    }
                });
            }
        }
        Definitions(definitions)
    }

    pub fn of(&self, register: RegisterIndex) -> &[(usize, usize)] {
        self.0.get(&register).map_or(&[], Vec::as_slice)
    }
}

#[cfg(test)]
mod tests;
