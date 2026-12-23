//! Lifted code as both engines run it.

use rustc_hash::FxHashMap;

use vlk_ir::ir::Block;

pub(super) struct Code {
    pub(super) blocks: Vec<Block>,
    starts: FxHashMap<u64, usize>,
}

impl Code {
    pub(super) fn new(blocks: Vec<Block>) -> Self {
        let starts = blocks
            .iter()
            .enumerate()
            .map(|(index, block)| (block.start, index))
            .collect();
        Self { blocks, starts }
    }

    /// The block that begins at `address`.
    pub(super) fn block_at(&self, address: u64) -> Option<usize> {
        self.starts.get(&address).copied()
    }
}
