//! What is known of the registers and variables the body names.

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_types::types::{CType, Precision};

use super::expr::Declared;

#[derive(Clone, Debug, Default)]
pub(crate) struct Register {
    pub(super) declared: Option<Declared>,
    /// The type it is declared with, where that is a pointer.
    pub(super) pointer: Option<CType>,
    /// The type of its values, where a project declares it with another that C does not read
    /// them from: a read wider than the declared type, and arithmetic on a pointer that is no
    /// address, go through this one.
    pub(super) held: Option<CType>,
    /// What it points at, where that may be read through it.
    pub(super) element: Option<CType>,
    /// Whether C scales what is added to it by more than a byte.
    pub(super) scaled: bool,
    pub(super) float: Option<Precision>,
    /// The parameter declared `float` that it holds as a double.
    pub(super) single: Option<String>,
    /// The parameter it holds wherever the body reads it, where that is a float.
    pub(super) constant: Option<(String, Precision)>,
    /// The type it had before it became a field of a value of Go.
    pub(super) go_word: Option<CType>,
    /// The parameter it is for its whole life: its setting from the parameter's
    /// register is the parameter itself.
    pub(super) parameter: Option<RegisterIndex>,
    /// Whether the declarations set it, to storage they stand for.
    pub(super) bound: bool,
    /// Whether it is written by the name of its low 32 bits, all that is read of it.
    pub(super) low: bool,
    /// Whether it is declared `uintptr_t` though it holds a 32-bit address.
    pub(super) address: bool,
    /// Whether an update leaves above its low 32 bits what C computes there, as nothing
    /// reads those bits.
    pub(super) wraps: bool,
    /// The constant it adds, as an index, to the rest of its value.
    pub(super) index_constant: Option<u64>,
}

#[derive(Default)]
pub(crate) struct Registers {
    known: FxHashMap<RegisterIndex, Register>,
    unknown: Register,
}

impl Registers {
    pub(super) fn at(&mut self, index: RegisterIndex) -> &mut Register {
        self.known.entry(index).or_default()
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = (RegisterIndex, &Register)> {
        self.known.iter().map(|(index, known)| (*index, known))
    }
}

impl super::Ctx<'_> {
    pub(super) fn known(&self, index: RegisterIndex) -> &Register {
        self.registers
            .known
            .get(&index)
            .unwrap_or(&self.registers.unknown)
    }
}
