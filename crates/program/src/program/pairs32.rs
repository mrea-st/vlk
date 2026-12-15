use rustc_hash::FxHashMap;
use std::fmt;
use std::sync::{Mutex, OnceLock};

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

#[derive(Debug, Default)]
pub struct Cache {
    /// By function start, size and depth of inference.
    pub types: Mutex<FxHashMap<(u64, u64, u8), Option<Declaration>>>,
    pub callers: OnceLock<FxHashMap<u64, CallEvidence>>,
}
