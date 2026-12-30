use std::sync::Arc;
use vlk_arch::arch::RegisterIndex;

use serde::{Deserialize, Serialize};
use vlk_types::types::Registers;

use super::Arguments;

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Summary {
    /// The arguments it takes, where anything tells them.
    pub arguments: Option<Arc<Arguments>>,
    /// Nothing tells whether it takes a first one, which `arguments` leaves out: its code
    /// leaves alone what is there, and its callers have there what they were entered with.
    pub first_unsettled: bool,
    /// The results it writes past its stack arguments under Go's assembly
    /// ABI, in order: offset from the first argument, and width in bytes.
    /// A zero width ends them.
    pub stack_results: [(u16, u8); 9],
    /// The bytes those arguments and results take, where its code shows every access to
    /// its caller's frame.
    pub stack_bytes: Option<u32>,
    /// The word of the stack arguments from which on it may read more than `arguments` lists,
    /// as it keeps the address or hands it on.
    #[serde(default)]
    pub stack_reached: Option<u8>,
    /// It reads `AArch64`'s indirect result register: it returns through
    /// memory the caller points it at.
    pub indirect_result: bool,
    /// Every value it returns is 32 bits wide: a call to it writes only
    /// the low half of the return register.
    pub narrow_return: bool,
    /// The bytes of the float it returns in the float return register: 4
    /// or 8, or 0 when it returns none there or that is not known. On x86, 10
    /// for a `long double` on the x87 stack.
    #[serde(default)]
    pub float_return: u8,
    /// The registers it may return with changed, when every way out of it
    /// is known; the ones it saves and restores are not among them.
    pub clobbers: Option<Registers>,
    pub noreturn: bool,
    pub returned: Returned,
    /// It writes no memory but its own frame, calls nothing and always returns.
    pub writes_only_frame: bool,
}

/// What a call of a function leaves in the return register, as far as its code shows.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum Returned {
    /// It never returns.
    Never,
    Nothing,
    /// An integer of so many bytes.
    Integer(u8),
    Pointer,
    #[default]
    Unknown,
}

impl Returned {
    /// What a function returning either leaves, where a pointer has `word` bytes: a
    /// pointer and an integer of its size are as wide as either.
    #[must_use]
    pub fn join(self, other: Self, word: u8) -> Self {
        match (self, other) {
            (one, other) if one == other => one,
            (Self::Never, one) | (one, Self::Never) => one,
            (Self::Pointer, Self::Integer(bytes)) | (Self::Integer(bytes), Self::Pointer)
                if bytes == word =>
            {
                Self::Integer(word)
            }
            _ => Self::Unknown,
        }
    }
}

/// The vectors and the other values of 16 bytes a function takes and returns in vector
/// registers, each by the register of its low half and its type.
#[derive(Debug, Clone, Default)]
pub struct WideValues {
    pub params: Vec<(RegisterIndex, vlk_types::types::CType)>,
    /// More than one only of assembly that keeps to no convention.
    pub results: Vec<(RegisterIndex, vlk_types::types::CType)>,
    /// The first integer argument register where the function returns such a value and
    /// otherwise leaves the register alone, which is then no argument.
    pub unread: Option<RegisterIndex>,
    /// Where the function leaves something in the upper half of the xmm register of its
    /// result and nothing tells whether the result has it: the registers of the arguments
    /// whose upper halves that is made of.
    pub open: Option<Vec<RegisterIndex>>,
}

/// What a function does with the halves of the xmm result register after a call.
#[derive(Debug, Clone, Copy)]
pub struct UpperUse {
    /// The address of the call.
    pub at: u64,
    /// The function called, where that is known.
    pub target: Option<u64>,
    pub low: bool,
    pub high: bool,
}

/// What the types of a function's parameters tell the analysis of a caller
/// about the arguments it passes. Unlike a summary, nothing lifted or
/// summarized reads these.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParameterKinds {
    /// Whether recovered parameter types may change under C's default argument promotions.
    pub promoted: Option<bool>,
    /// The integer arguments it takes as pointers, one bit for each.
    pub pointers: u32,
    /// The integer arguments it reads as C strings, one bit for each.
    pub strings: u32,
    /// The integer arguments it takes as 64-bit integers, one bit for each.
    #[serde(default)]
    pub wide: u32,
}
