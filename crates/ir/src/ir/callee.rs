use std::collections::BTreeSet;
use vlk_arch::arch::RegisterIndex;

use vlk_types::types::{CType, DeclaredSignature, Precision};

/// What a function is printed with of one it calls or takes the address of.
#[derive(Debug, Clone, Default, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Callee {
    /// Its declaration in the debug information, where every parameter and the result is
    /// an integer or a pointer passed whole as the convention orders.
    pub signature: Option<DeclaredSignature>,
    /// Its declaration, where it takes or returns a structure or union whose words the
    /// calls pass.
    pub composite: Option<DeclaredSignature>,
    /// `composite` has the pointers its code shows, of which only its definition tells what
    /// they point to.
    pub shown_pointers: bool,
    /// Its declaration, where it is a method in a virtual table.
    pub method: Option<DeclaredSignature>,
    /// The parameters it declares as pointers to void.
    pub untyped: BTreeSet<usize>,
    /// The parameters it takes as 64-bit integers.
    pub wide: BTreeSet<usize>,
    /// The values a function returns, where its callers read more than one.
    pub results: Option<Vec<ResultRegister>>,
    /// How many arguments it names before the ones it reads as its last named argument, a
    /// format, asks for.
    pub named_arguments: Option<u8>,
    /// The types of the parameters a function of the program names before the further
    /// arguments it takes, without the address of the result memory.
    pub named_parameters: Option<Vec<CType>>,
    /// Its calls pass the address of the result memory in a register of its own, as their
    /// last argument, unless `composite` returns a structure by value.
    pub result_address: bool,
    /// The type of the float it returns in the float return register.
    pub float_return: Option<CType>,
    /// The function data of a Go function lists the registers of its arguments: a call
    /// passes no more.
    pub lists_arguments: bool,
    /// The positions of the arguments a Go function takes in floating-point registers.
    pub floats: Vec<usize>,
    pub float_bits: Option<FloatBits>,
    /// The types of the arguments a call passes, in its order.
    pub arguments: Option<Vec<CType>>,
    /// What each parameter takes of them, where that is not one by one in the order they
    /// are declared.
    pub order: Option<Vec<Passed>>,
    /// What its definition returns, where that is nothing or an integer.
    pub returns: Option<CType>,
    /// Its code returns 32 bits, and the convention does not say what is above them.
    pub word: bool,
    /// The types all calls of an import that nothing declares pass it.
    pub import_arguments: Option<Vec<CType>>,
    /// No call to it returns.
    pub noreturn: bool,
    /// The convention it is declared to follow, where that is not the platform's.
    pub convention: Option<vlk_types::types::Convention>,
    pub unread: Option<Unread>,
}

impl Callee {
    /// Whether its declaration in C, with further arguments, has a parameter for the address
    /// of the result memory.
    fn declares_result_address(&self) -> bool {
        self.result_address && self.composite.is_none()
    }

    /// The types its declaration in C has before the further arguments, the address of the
    /// result memory last.
    #[must_use]
    pub fn declared_before_further(&self) -> Option<Vec<CType>> {
        let mut types = self.named_parameters.clone()?;
        if self.declares_result_address() {
            types.push(CType::pointer_to(CType::Void));
        }
        Some(types)
    }

    /// Where its declaration in C has the argument a call passes at `position` of `count`.
    #[must_use]
    pub fn declared_position(&self, position: usize, count: usize) -> usize {
        match &self.named_parameters {
            Some(named) if self.declares_result_address() && position >= named.len() => {
                if position + 1 == count {
                    named.len()
                } else {
                    position + 1
                }
            }
            _ => position,
        }
    }
}

/// A register a function returns a value of the type `ty` in.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ResultRegister {
    pub register: RegisterIndex,
    pub ty: CType,
}

impl ResultRegister {
    #[must_use]
    pub fn integers(registers: &[RegisterIndex]) -> Vec<Self> {
        let integer = |&register| Self {
            register,
            ty: CType::I64,
        };
        registers.iter().map(integer).collect()
    }

    /// The slots that hold the value: one, but for a vector, whose first is `register`.
    #[must_use]
    pub fn slots(&self, isa: vlk_base::target::Isa) -> Vec<RegisterIndex> {
        match self.ty.vector_bytes() {
            Some(bytes) => vlk_arch::arch::vector_slots(isa, self.register, bytes),
            None => vec![self.register],
        }
    }

    /// The slots as the function returns them.
    #[must_use]
    pub fn values(&self, isa: vlk_base::target::Isa) -> Vec<super::Expr> {
        let bits = match (self.ty.precision(), self.ty.integer()) {
            (Some(precision), _) => precision.bits(),
            (None, Some((bits, _))) => bits as u8,
            (None, None) => 64,
        };
        let slots = self.slots(isa).into_iter();
        slots.map(|slot| super::Expr::reg(slot, bits)).collect()
    }
}

/// The precision of the arguments and of the result that are floats passed as their bits,
/// in integer registers or in ARM's float registers; for an import nothing declares, of
/// its arguments in floating-point registers.
#[derive(Debug, Clone, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct FloatBits {
    pub arguments: Vec<Option<Precision>>,
    pub result: Option<Precision>,
}

/// What the calls of a function that reads no parameter pass it, and what it returns.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Unread {
    pub params: Vec<CType>,
    pub ret: CType,
}

/// What a call passes for one parameter its callee declares: an argument, by
/// its position in the call, or the words of a structure passed by value.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Passed {
    Argument(usize),
    Structure(CType, std::ops::Range<usize>),
}

impl Passed {
    #[must_use]
    pub fn arguments(&self) -> std::ops::Range<usize> {
        match self {
            Self::Argument(at) => *at..at + 1,
            Self::Structure(_, words) => words.clone(),
        }
    }

    /// Whether `passed` takes each of the `count` arguments of a call once.
    #[must_use]
    pub fn cover(passed: &[Self], count: usize) -> bool {
        let mut taken: Vec<usize> = passed.iter().flat_map(Self::arguments).collect();
        taken.sort_unstable();
        taken.into_iter().eq(0..count)
    }
}
