use serde::{Deserialize, Serialize};
use vlk_types::types::Registers;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Summary {
    /// How many integer argument registers it reads, when known.
    pub arity: Option<usize>,
    /// How many floating-point argument registers it reads, when known.
    pub floats: Option<usize>,
    /// The incoming registers the body uses, excluding unused argument positions.
    pub inputs: Option<Registers>,
    /// The registers its declaration places parameters in, whether or not
    /// the body uses them, where one is known that takes no structure.
    #[serde(default)]
    pub declared: Option<Registers>,
    /// How many 8-byte arguments it reads past the registers.
    pub stack: usize,
    /// Whether the function is declared to take a structure in them.
    pub stack_structure: bool,
    /// How many bytes it reads of each of its first stack arguments, where
    /// fewer than eight; zero where it reads all eight.
    pub stack_widths: [u8; 16],
    /// The results it writes past its stack arguments under Go's assembly
    /// ABI, in order: offset from the first argument, and width in bytes.
    /// A zero width ends them.
    pub stack_results: [(u16, u8); 9],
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
    /// How many integer arguments it names before the further ones it
    /// takes, when its code shows that it takes further ones; else zero. Of
    /// an import nothing declares, how many every call of it passes.
    #[serde(default)]
    pub further_from: u8,
    /// Whether it takes no further integer argument in a register, as its
    /// code shows where its list keeps the kinds apart.
    #[serde(default)]
    pub skips_further_integers: bool,
    /// The same of the floats, of which it names none.
    #[serde(default)]
    pub skips_further_floats: bool,
    /// The argument positions, from the lowest bit, an import nothing declares takes
    /// floats at, under a convention that counts both kinds together.
    #[serde(default)]
    pub float_positions: u16,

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
