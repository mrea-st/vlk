mod arguments;
mod body_shown;
mod facts;
mod lifts;
mod memo;
pub mod pairs32;
mod summary;

use vlk_loader::loader::Image;

pub use arguments::{Arguments, Further, Source};
pub use body_shown::{
    BodyShown, ByCallee, Callees, EnteredFirst, FirstRegister, FloatHeld, FloatOfCall, FloatsShown,
    ReadAfterCalls, ResultFate, ResultUse, Written,
};
pub use facts::{
    CallState, CallStates, EntryReads, Facts, FloatLeft, FloatReads, I386, I386Inputs, I386Scan,
    ImportArguments, ImportCallers, IntegersShown, Outlined, Paired, PointerCall, RegisterCalls,
    RegisterState, RegistersGiven, ReturnedArguments, Undecided, UsedFloats, VirtualTables,
    WholeArguments,
};
pub use lifts::{Answers, Body, Code, FLAGS, JumpTable, JumpTables, Lifts};
pub use memo::Memo;
pub use summary::{ParameterKinds, Returned, Summary, UpperUse, WideValues};

/// An image and what is derived from it. The derived facts hold for the image as it is,
/// so changing it drops them all.
#[derive(Debug)]
pub struct Program {
    image: Image,
    facts: Facts,
}

impl Program {
    #[must_use]
    pub fn new(image: Image) -> Self {
        Self::with_facts(image, Facts::default())
    }

    /// `facts` were found from the same image before.
    #[must_use]
    pub fn with_facts(image: Image, facts: Facts) -> Self {
        Self { image, facts }
    }

    #[must_use]
    #[inline]
    pub fn image(&self) -> &Image {
        &self.image
    }

    #[must_use]
    pub fn facts(&self) -> &Facts {
        &self.facts
    }

    /// The image, to be changed: every fact found so far is dropped.
    pub fn image_mut(&mut self) -> &mut Image {
        self.facts = Facts::default();
        // The debug information of a function is found by its name.
        self.image.function_types = Default::default();
        &mut self.image
    }

    /// Lets `change` name functions or add some. The facts are dropped, and the second
    /// result says so, only where a name or the set of functions differs afterwards.
    pub fn rename<T>(&mut self, change: impl FnOnce(&mut Image) -> T) -> (T, bool) {
        let names = |image: &Image| -> Vec<(u64, Option<String>)> {
            let functions = image.functions.values();
            functions
                .map(|function| (function.addr, function.name.clone()))
                .collect()
        };
        let before = names(&self.image);
        let result = change(&mut self.image);
        let renamed = names(&self.image) != before;
        if renamed {
            self.image_mut();
        }
        (result, renamed)
    }
}

#[cfg(test)]
mod tests;
