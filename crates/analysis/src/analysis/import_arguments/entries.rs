//! Where the values in the argument registers come from as each block of a function starts.

use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::cfg::{Cfg, Place, analysis, forward};
use vlk_ir::ir::{Block, Stmt};
use vlk_loader::loader::Image;
use vlk_types::types::Convention;

use super::{Source, Sources, for_each_source};

/// Whether the places of the calls and the writes a value comes from are told apart.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Places {
    Each,
    One,
}

/// What a register holds as some block starts, one bit for each of its sources.
struct Known {
    sources: Vec<Source>,
    /// The first of its words in a state.
    start: usize,
}

impl Known {
    fn new(mut sources: Vec<Source>, start: usize) -> Self {
        sources.sort_unstable();
        sources.dedup();
        Self { sources, start }
    }

    fn end(&self) -> usize {
        self.start + self.sources.len().div_ceil(64)
    }

    fn insert(&self, state: &mut [u64], source: Source) {
        let bit = self
            .sources
            .binary_search(&source)
            .expect("a source of the register");
        state[self.start + bit / 64] |= 1 << (bit % 64);
    }

    fn read(&self, state: &[u64], held: &mut Vec<Source>) {
        held.clear();
        let words = state[self.start..self.end()].iter();
        for (sources, &word) in self.sources.chunks(64).zip(words) {
            let holds = |(bit, _): &(usize, &Source)| word >> bit & 1 != 0;
            if word != 0 {
                held.extend(
                    sources
                        .iter()
                        .enumerate()
                        .filter(holds)
                        .map(|(_, source)| *source),
                );
            }
        }
    }
}

pub(super) struct Entries {
    registers: Vec<Known>,
    /// None where no path is seen to reach the block.
    states: Vec<Option<Vec<u64>>>,
}

impl Entries {
    /// A landing pad starts with the exception and its selector, and nothing else that was
    /// in the argument registers before.
    pub(super) fn of(
        image: &Image,
        blocks: &[Block],
        registers: &[RegisterIndex],
        places: Places,
    ) -> Self {
        // Only the last change of a register in a block leaves it.
        let count = registers.len();
        let mut left: Vec<Option<Source>> = vec![None; blocks.len() * count];
        for (index, block) in blocks.iter().enumerate() {
            let left = &mut left[index * count..][..count];
            for (position, stmt) in block.stmts.iter().enumerate() {
                let at = match places {
                    Places::Each => (index, position),
                    Places::One => (0, 0),
                };
                for_each_source(image, registers, stmt, at, |register, source| {
                    left[register] = Some(source);
                });
            }
        }
        let set = Convention::of(image.isa, image.format, image.go).landing_pad_registers();
        let thrown = |register: &RegisterIndex| {
            let given =
                set.is_some_and(|(exception, selector)| [exception, selector].contains(register));
            if given {
                Source::Given(None)
            } else {
                Source::Lost
            }
        };
        let mut words = 0;
        let known: Vec<Known> = registers
            .iter()
            .enumerate()
            .map(|(index, register)| {
                let mut sources = vec![Source::Entered, thrown(register)];
                sources.extend(left.iter().skip(index).step_by(count).flatten());
                let known = Known::new(sources, words);
                words = known.end();
                known
            })
            .collect();
        let start = |source: &dyn Fn(&RegisterIndex) -> Source| {
            let mut state = vec![0; words];
            for (known, register) in known.iter().zip(registers) {
                known.insert(&mut state, source(register));
            }
            state
        };
        let pads = blocks
            .iter()
            .enumerate()
            .filter(|(_, block)| image.landing_pads.contains_key(&block.start))
            .map(|(index, _)| (index, start(&thrown)));
        let seeds = std::iter::once((0, start(&|_| Source::Entered))).chain(pads);
        let step = |state: &mut Vec<u64>, at: Place, _: &Stmt| {
            if at.position + 1 != blocks[at.block].stmts.len() {
                return;
            }
            for (known, left) in known.iter().zip(&left[at.block * count..]) {
                if let Some(source) = left {
                    state[known.start..known.end()].fill(0);
                    known.insert(state, *source);
                }
            }
        };
        let join = |known: &mut Vec<u64>, other: &Vec<u64>| {
            let mut changed = false;
            for (known, other) in known.iter_mut().zip(other) {
                changed |= other & !*known != 0;
                *known |= other;
            }
            changed
        };
        let states = forward(
            &mut analysis(step, join),
            blocks,
            &Cfg::normal(blocks),
            seeds,
        );
        Self {
            registers: known,
            states,
        }
    }

    /// What `block` starts with, or none where no path is seen to reach it.
    pub(super) fn sources(&self, block: usize) -> Option<Sources> {
        let mut sources = Sources::new();
        self.enter(block, &mut sources).then_some(sources)
    }

    /// Makes `sources` what `block` starts with; false where no path is seen to reach it.
    pub(super) fn enter(&self, block: usize, sources: &mut Sources) -> bool {
        let Some(state) = &self.states[block] else {
            return false;
        };
        sources.resize_with(self.registers.len(), Vec::new);
        for (known, held) in self.registers.iter().zip(sources) {
            known.read(state, held);
        }
        true
    }
}
