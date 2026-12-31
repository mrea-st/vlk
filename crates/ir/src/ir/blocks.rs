//! The blocks of a function, and what was made from them since they were last changed.

use std::ops::{Deref, DerefMut};
use std::sync::{Arc, OnceLock};

use vlk_base::target::Isa;
use vlk_types::types::Convention;

use super::cfg::{Cfg, LandingPads, Liveness};
use super::frame::{Frame, Rules};
use super::{Block, FunctionIr};

/// The blocks of a function. They keep their graph, liveness and frame for whoever asks next;
/// whoever may change them has them forget these, but for the graph, which holds on where the
/// edges are the same afterwards.
#[derive(Default)]
pub struct Blocks {
    list: Vec<Block>,
    /// None within where nothing is kept.
    made: OnceLock<Option<Box<Made>>>,
    /// The last graph made before the blocks could be changed.
    before: Option<Graph>,
}

/// A graph and the landing pads it was made with.
type Graph = (Box<LandingPads>, Arc<Cfg>);

#[derive(Clone)]
struct Made {
    landing_pads: Box<LandingPads>,
    graph: Kept<(), Cfg>,
    liveness: Kept<(Isa, Convention, bool), Liveness>,
    frame: Kept<Rules, Frame>,
}

/// What was made, and what else than the code it was made from.
type Kept<I, T> = OnceLock<(I, Arc<T>)>;

/// What `kept` holds if it was made from `inputs`, or else what `make` gives.
fn keep<I: Copy + PartialEq, T: PartialEq>(
    ir: &FunctionIr,
    kept: impl Fn(&Made) -> &Kept<I, T>,
    inputs: I,
    make: impl Fn() -> Arc<T>,
) -> Arc<T> {
    let code = &ir.code;
    let made = code.blocks.made.get_or_init(|| {
        Some(Box::new(Made {
            landing_pads: code.landing_pads.as_slice().into(),
            graph: OnceLock::new(),
            liveness: OnceLock::new(),
            frame: OnceLock::new(),
        }))
    });
    let Some(made) = made
        .as_deref()
        .filter(|made| *made.landing_pads == *code.landing_pads)
    else {
        return make();
    };
    let (from, made) = kept(made).get_or_init(|| (inputs, make()));
    if *from != inputs {
        return make();
    }
    debug_assert!(*made == make(), "what was made is not of these blocks");
    made.clone()
}

pub(super) fn graph(ir: &FunctionIr) -> Arc<Cfg> {
    let (blocks, landing_pads) = (&ir.code.blocks, &ir.code.landing_pads);
    let make = || {
        if let Some((pads, graph)) = &blocks.before
            && **pads == **landing_pads
            && graph.is_of(blocks, landing_pads)
        {
            debug_assert!(**graph == Cfg::new(blocks, landing_pads), "other edges");
            return Arc::clone(graph);
        }
        Arc::new(Cfg::new(blocks, landing_pads))
    };
    keep(ir, |made| &made.graph, (), make)
}

pub(super) fn liveness(ir: &FunctionIr) -> Arc<Liveness> {
    let inputs = (ir.isa, ir.declaration.convention, ir.frame.returns_moved);
    keep(
        ir,
        |made| &made.liveness,
        inputs,
        || Arc::new(Liveness::new(ir)),
    )
}

pub(super) fn frame(ir: &FunctionIr) -> Arc<Frame> {
    let rules = Rules::of(ir);
    let make = || Arc::new(Frame::new(&ir.code.blocks, &Cfg::of(ir), rules));
    keep(ir, |made| &made.frame, rules, make)
}

impl Blocks {
    /// Lets go of what was made from the blocks.
    pub fn forget(&mut self) {
        self.made = OnceLock::new();
        self.before = None;
    }

    /// Has the blocks keep nothing until they are changed or cloned, for a function that is
    /// held while much else is.
    pub fn keep_nothing(&mut self) {
        self.made = OnceLock::from(None);
        self.before = None;
    }
}

impl Clone for Blocks {
    fn clone(&self) -> Self {
        let kept = self.made.get().filter(|made| made.is_some());
        Self {
            list: self.list.clone(),
            made: kept.cloned().map_or_else(OnceLock::new, OnceLock::from),
            before: self.before.clone(),
        }
    }
}

impl Deref for Blocks {
    type Target = Vec<Block>;

    fn deref(&self) -> &Vec<Block> {
        &self.list
    }
}

impl DerefMut for Blocks {
    fn deref_mut(&mut self) -> &mut Vec<Block> {
        if let Some(Some(made)) = self.made.take()
            && let Some((_, graph)) = made.graph.into_inner()
        {
            self.before = Some((made.landing_pads, graph));
        }
        &mut self.list
    }
}

impl From<Vec<Block>> for Blocks {
    fn from(list: Vec<Block>) -> Self {
        Self {
            list,
            made: OnceLock::new(),
            before: None,
        }
    }
}

impl From<Blocks> for Vec<Block> {
    fn from(blocks: Blocks) -> Self {
        blocks.list
    }
}

impl FromIterator<Block> for Blocks {
    fn from_iter<T: IntoIterator<Item = Block>>(blocks: T) -> Self {
        Vec::from_iter(blocks).into()
    }
}

impl IntoIterator for Blocks {
    type Item = Block;
    type IntoIter = std::vec::IntoIter<Block>;

    fn into_iter(self) -> Self::IntoIter {
        self.list.into_iter()
    }
}

impl<'a> IntoIterator for &'a Blocks {
    type Item = &'a Block;
    type IntoIter = std::slice::Iter<'a, Block>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a> IntoIterator for &'a mut Blocks {
    type Item = &'a mut Block;
    type IntoIter = std::slice::IterMut<'a, Block>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

impl std::fmt::Debug for Blocks {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.list.fmt(f)
    }
}

impl serde::Serialize for Blocks {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.list.serialize(serializer)
    }
}

impl<'de> serde::Deserialize<'de> for Blocks {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Vec::deserialize(deserializer).map(Self::from)
    }
}

#[cfg(test)]
mod tests;
