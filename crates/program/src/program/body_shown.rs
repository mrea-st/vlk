use std::collections::BTreeMap;
use std::ops::Range;

use serde::{Deserialize, Serialize};
use vlk_arch::arch::RegisterIndex;
use vlk_types::types::{Convention, Precision, Registers};

/// What the body of a function shows without the summaries of the functions it calls.
#[derive(Debug, Default, Serialize, Deserialize)]
pub struct BodyShown {
    pub callees: Callees,
    /// The machine registers its statements read.
    pub read: Registers,
    /// The machine registers it writes, calls included.
    pub written: Registers,
    /// Whether it returns a value of its own.
    pub returns_value: bool,
    /// Whether an instruction that does nothing else puts a value in the return register that
    /// a return finds there, no constant.
    pub sets_result: bool,
    /// Whether it assigns the return register or calls anything.
    pub writes_result: bool,
    /// Whether it leaves a value in the second integer result register for nothing but its
    /// return, and whether it leaves a constant so.
    pub leaves_second: [bool; 2],
    /// What it does with the result of each function it calls, apart from handing it to another
    /// function, and whether it does that.
    pub results: ByCallee<(ResultFate, bool)>,
    /// What it does with the first argument register as it was on entry, where the first
    /// result comes back in it and it does not use that.
    pub first: Option<EnteredFirst>,
    /// What it does with the results past the first integer one of the functions it calls,
    /// by their addresses.
    pub further_results: ByCallee<ResultUse>,
    /// The registers of arguments and results some return finds as they were on entry.
    pub untouched: Registers,
    /// The argument registers no result comes back in that it reads after a call of a function,
    /// before anything else is there, each with that function.
    pub read_over_calls: Box<[(u64, RegisterIndex)]>,
    /// The integer argument registers it writes right before a call and for that alone, by
    /// their place from the lowest bit.
    pub written_for: ByCallee<Written>,
    pub after_calls: ReadAfterCalls,
    pub floats: FloatsShown,
    /// Whether it may use a vector in a register, apart from what the functions it calls take
    /// and return.
    pub vectors: bool,
}

/// The integer argument registers, by their place from the lowest bit, that a function writes
/// for its calls of another and nothing else.
#[derive(Debug, Default, Clone, Copy, Serialize, Deserialize)]
pub struct Written {
    /// For one of the calls.
    pub some: u16,
    /// For each of them, by an instruction with no other result.
    pub each: u16,
    /// Those it reads after one of them before it writes them.
    pub kept: u16,
    /// Whether one of them gets a count of vector registers, as only one of a function with
    /// further arguments or without a prototype does.
    pub counted: bool,
    /// Whether one of them has something else where the count would be.
    pub uncounted: bool,
}

/// Something for each of some functions called, by ascending address.
#[derive(Debug, Default, Serialize, Deserialize)]
pub struct ByCallee<T>(Box<[(u64, T)]>);

impl<T> ByCallee<T> {
    #[must_use]
    pub fn get(&self, callee: u64) -> Option<&T> {
        let found = self.0.binary_search_by_key(&callee, |(callee, _)| *callee);
        found.ok().map(|at| &self.0[at].1)
    }

    pub fn iter(&self) -> impl Iterator<Item = &(u64, T)> {
        self.0.iter()
    }
}

impl<T> From<BTreeMap<u64, T>> for ByCallee<T> {
    fn from(found: BTreeMap<u64, T>) -> Self {
        Self(found.into_iter().collect())
    }
}

/// The functions a function calls, ascending.
#[derive(Debug, Default, Serialize, Deserialize)]
pub struct Callees {
    pub others: Box<[u64]>,
    pub itself: bool,
    /// Where it calls into the middle of a function.
    pub interior: Box<[u64]>,
    /// Whether it calls an import through the place its address is in.
    pub imports: bool,
    /// The others its own summary asks about: where its jumps lead, and what the variables
    /// it calls through hold first.
    pub further: Box<[u64]>,
}

impl Callees {
    /// All of them for the function at `addr`, itself included.
    pub fn functions(&self, addr: u64) -> impl Iterator<Item = u64> {
        let itself = self.itself.then_some(addr);
        self.others.iter().copied().chain(itself)
    }

    /// Every other function whose summary that of the function depends on.
    pub fn asked(&self) -> impl Iterator<Item = u64> {
        self.others.iter().chain(&self.further).copied()
    }

    #[must_use]
    pub fn contains(&self, target: u64) -> bool {
        [&self.others, &self.further, &self.interior]
            .iter()
            .any(|callees| callees.binary_search(&target).is_ok())
    }
}

/// What a function does on its paths with a register as it was on entry.
#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnteredFirst {
    /// It returns with it, or calls a function that is not known while it holds that.
    pub returned: bool,
    /// The functions it calls while the register still holds that.
    pub handed: Box<[u64]>,
}

/// What a function takes and returns in the register of its first argument and result.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FirstRegister {
    /// Neither, although it leaves the register alone.
    pub nothing: bool,
    /// Whether a caller computes with what is there after a call.
    pub read: bool,
    /// Whether the function takes an argument there.
    pub taken: bool,
}

/// What becomes of a value a call leaves in the return register, the most of all paths.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum ResultFate {
    #[default]
    Unused,
    Returned,
    Read,
}

/// A bit for each result register past the first integer one, from the lowest up, and
/// outside Go one more for that.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResultUse {
    pub read: u32,
    /// Those it returns with as the call left them.
    pub returned: u32,
    /// Those another call finds as this one left them, with its callee and convention.
    pub handed: Vec<(u64, Convention, u32)>,
}

/// What a function does right after its calls with the registers that may hold a result, by
/// callee and register, ascending.
#[derive(Debug, Default, Serialize, Deserialize)]
pub struct ReadAfterCalls {
    pub read: Box<[(u64, RegisterIndex)]>,
    /// The function ends in the call, or returns after it before it writes the register.
    pub handed_on: Box<[(u64, RegisterIndex)]>,
}

/// What a function leaves in the registers that return floats, each as every return finds it,
/// up to the first that some path leaves without one.
#[derive(Debug, Default, Serialize, Deserialize)]
pub struct FloatsShown {
    returned: Box<[FloatReturned]>,
    calls: Box<[FloatOfCall]>,
}

#[derive(Debug, Serialize, Deserialize)]
struct FloatReturned {
    /// The place of the register among those that return floats.
    register: u8,
    held: FloatHeld,
    /// Where the calls that may have left it are listed.
    calls: Range<u32>,
}

impl FloatsShown {
    /// For each register, what every return finds in it: what it holds on the paths where no
    /// call left it, and what the calls return there that may have.
    pub fn registers(
        &self,
    ) -> impl Iterator<Item = impl Iterator<Item = (FloatHeld, &[FloatOfCall])>> {
        let registers = self
            .returned
            .chunk_by(|one, next| one.register == next.register);
        registers.map(|returns| {
            returns.iter().map(|returned| {
                let calls = returned.calls.start as usize..returned.calls.end as usize;
                (returned.held, &self.calls[calls])
            })
        })
    }
}

impl FromIterator<Vec<(FloatHeld, Vec<FloatOfCall>)>> for FloatsShown {
    fn from_iter<T: IntoIterator<Item = Vec<(FloatHeld, Vec<FloatOfCall>)>>>(registers: T) -> Self {
        let mut returned = Vec::new();
        let mut listed: Vec<FloatOfCall> = Vec::new();
        for (register, returns) in registers.into_iter().enumerate() {
            for (held, calls) in returns {
                // The calls that left one register mostly left the next as well.
                if !listed.ends_with(&calls) {
                    listed.extend(&calls);
                }
                let end = listed.len();
                returned.push(FloatReturned {
                    register: register as u8,
                    held,
                    calls: (end - calls.len()) as u32..end as u32,
                });
            }
        }
        Self {
            returned: returned.into(),
            calls: listed.into(),
        }
    }
}

/// What a register that returns a float holds.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum FloatHeld {
    #[default]
    Unknown,
    /// Zero, or what the caller passed: a value of either precision.
    Either,
    /// The upper half was written by itself, as only a double is.
    Upper,
    Float(Precision),
}

impl FloatHeld {
    #[must_use]
    pub fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Either, held) | (held, Self::Either) => held,
            _ if self == other => self,
            _ => Self::Unknown,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub enum FloatOfCall {
    /// What the prototype of the function states.
    Stated(Option<Precision>),
    /// What the function at this address leaves.
    Of(u64),
}
