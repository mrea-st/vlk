use rustc_hash::{FxHashMap, FxHashSet};
use std::fmt;
use std::sync::{Arc, Mutex};

use vlk_types::types::{CType, Precision};

#[derive(Clone)]
pub struct Declaration {
    pub params: Vec<CType>,
    pub ret: Option<CType>,
    /// A result of two to four floats or doubles, which the VFP variant of
    /// the ARM standard returns in s0 to s3 or d0 to d3 as a structure.
    pub homogeneous: Option<(Precision, u8)>,
}

impl fmt::Debug for Declaration {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Preserve the tuple formatting exposed by Image's debug output.
        match self.homogeneous {
            None => fmt::Debug::fmt(&(&self.params, &self.ret), f),
            Some(homogeneous) => fmt::Debug::fmt(&(&self.params, &self.ret, homogeneous), f),
        }
    }
}

/// What the code after calls of a function does with the single registers
/// s0 to s7 the call leaves, one bit each.
#[derive(Debug, Default)]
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

#[derive(Debug, Default)]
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
    /// The functions whose result this function returns unchanged.
    pub returned: FxHashSet<u64>,
    /// Whether the body was lifted whole, with no jump to an unknown place.
    pub complete: bool,
}

#[derive(Debug, Default)]
pub struct Cache {
    /// By function start, size and depth of inference.
    pub types: Mutex<FxHashMap<(u64, u64, u8), Option<Declaration>>>,
    /// What all calls of a function show, by the function called, or None
    /// where no call of it was read.
    pub callers: Mutex<FxHashMap<u64, Option<Arc<CallEvidence>>>>,
    /// By the function that makes the calls.
    pub calls: Mutex<FxHashMap<u64, Arc<Calls>>>,
}
