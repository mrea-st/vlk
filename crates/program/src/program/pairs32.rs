use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::sync::Arc;

use super::{EnteredFirst, Memo, ResultFate};
use vlk_types::types::{CType, Precision};

#[derive(Debug, Clone)]
pub struct Declaration {
    pub params: Vec<CType>,
    pub ret: Option<CType>,
    /// A result of two to four floats or doubles, which the VFP variant of
    /// the ARM standard returns in s0 to s3 or d0 to d3 as a structure.
    pub homogeneous: Option<(Precision, u8)>,
    /// Whether it saves the registers past its named parameters below the arguments on the
    /// stack, for a list of further ones.
    pub list: bool,
}

/// What the code after calls of a function does with the single registers
/// s0 to s7 the call leaves, one bit each.
#[derive(Debug, Default, Serialize, Deserialize)]
pub struct FloatReads {
    /// Read alone.
    pub singles: u8,
    /// Read as halves of a double register.
    pub doubles: u8,
    /// Passed on to a call of another function before anything reads them.
    pub passed: Vec<(u64, u8)>,
    /// Returned by the caller before anything reads them.
    pub returned: Vec<(u64, u8)>,
}

#[derive(Debug, Default, Serialize, Deserialize)]
pub struct CallEvidence {
    pub pairs: u64,
    pub high_result: bool,
    pub sources: [Vec<u64>; 16],
    pub floats: FloatReads,
}

/// What the calls in one function show of the functions they call.
#[derive(Debug, Default)]
pub struct Calls {
    /// By the function called.
    pub calls: FxHashMap<u64, CallEvidence>,
    /// The functions whose second result word the code after a call reads.
    pub high_results: FxHashSet<u64>,
    /// The functions whose first result word the code after a call may read or return.
    pub results: FxHashSet<u64>,
    /// The functions whose second result word this function returns with.
    pub returned: FxHashSet<u64>,
    /// The functions it returns both result words of as their call left them.
    pub handed_on: FxHashSet<u64>,
    /// Whether the body was lifted whole, with no jump to an unknown place.
    pub complete: bool,
    pub first: FirstShown,
}

/// What a function does with the register of its first argument and result.
#[derive(Debug, Default)]
pub struct FirstShown {
    /// With what it holds on entry; none where no result comes back in it.
    pub entered: Option<EnteredFirst>,
    pub returns_value: bool,
    /// With what each function it calls leaves there.
    pub results: FxHashMap<u64, ResultFate>,
}

#[derive(Debug, Default, Serialize, Deserialize)]
pub struct Cache {
    /// By function start, size and depth of inference.
    #[serde(skip)]
    pub types: Memo<(u64, u64, u8), Option<Declaration>>,
    /// What all calls of a function show, by the function called, or None
    /// where no call of it was read.
    pub callers: Memo<u64, Option<Arc<CallEvidence>>>,
    /// By the function that makes the calls.
    #[serde(skip)]
    pub calls: Memo<u64, Arc<Calls>>,
    /// Whether code reads the second result word of a function, or of one that returns
    /// its result.
    #[serde(skip)]
    pub high_results: Memo<u64, bool>,
}
