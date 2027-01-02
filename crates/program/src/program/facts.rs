use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use vlk_types::types::{Precision, Registers};

use super::memo::{Memo, whole};
use super::{Arguments, BodyShown, FirstRegister, Lifts, ParameterKinds, Summary, pairs32};

/// The bits observed of what each callee returns, for two ways the function's own is read.
pub type ObservedResults = FxHashMap<u64, [u64; 2]>;

/// Result registers in which a function returns arguments as it got them, with the precision of
/// a float where its callers tell it.
pub type ReturnedArguments = Arc<[(RegisterIndex, Option<Precision>)]>;

/// The function or the slot of the import that each call through a register in a function
/// reaches, by the block and the position of the call.
pub type RegisterCalls = FxHashMap<(usize, usize), u64>;

/// What the code of a function tells of its argument registers.
#[derive(Debug, Default, Serialize, Deserialize)]
pub struct EntryReads {
    /// Those it reads a parameter from.
    pub parameters: FxHashSet<RegisterIndex>,
    /// Those that hold arguments past the named ones, which it only saves.
    pub further: FxHashSet<RegisterIndex>,
    /// Those of them it does save: a compiler may leave out what nothing reads.
    pub saved: FxHashSet<RegisterIndex>,
}

/// What a call has in one of the registers that pass arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum RegisterState {
    /// Written for this call alone.
    Set,
    /// Written for this call and stored to the frame as well: an argument
    /// kept for later, or a variable whose value the register still holds.
    Kept,
    /// Written for this call, though the function also loads through it, reaches the local
    /// through it whose address it is, or copies it to another argument register of the call.
    Shared,
    Held,
    /// Still what the function was entered with, whether or not that is a parameter of it.
    Entered,
    /// Still a parameter of the function.
    Handed,
    /// Still the result of another call, whether or not this one takes it.
    Given,
    /// Left changed by another call on some path, or never a parameter of the function.
    Lost,
}

impl RegisterState {
    /// Whether it holds something the call may well pass, which the function did not put
    /// there for the call alone.
    #[must_use]
    pub fn in_place(self) -> bool {
        matches!(self, Self::Handed | Self::Shared)
    }
}

/// What the calls in a function have in the argument registers, in the order of the functions
/// they call.
#[derive(Debug, Default)]
pub struct CallStates {
    /// The function called, where these are not the calls of all.
    pub only: Option<u64>,
    pub calls: Box<[CallState]>,
    /// The states of the registers for integers, then of those for floats, for one call after
    /// the other.
    pub states: Box<[RegisterState]>,
    /// The argument registers the function reads a parameter from.
    pub parameters: Registers,
}

#[derive(Debug, Clone, Copy)]
pub struct CallState {
    pub target: u64,
    /// The registers for integers, by their place from the lowest bit, that another call may
    /// have returned a value in.
    pub results: u16,
}

impl CallState {
    /// Whether another call may have returned what the register for integers at `place` holds.
    #[must_use]
    pub fn holds_result(self, place: usize) -> bool {
        place < 16 && self.results >> place & 1 != 0
    }
}

impl CallStates {
    /// The calls of the function at `target`, each with the states it has.
    pub fn of(&self, target: u64) -> impl Iterator<Item = (CallState, &[RegisterState])> {
        let width = self.states.len() / self.calls.len().max(1);
        let first = self.calls.partition_point(|call| call.target < target);
        let calls = self.calls[first..].iter().enumerate();
        calls
            .take_while(move |(_, call)| call.target == target)
            .map(move |(at, call)| (*call, &self.states[(first + at) * width..][..width]))
    }
}

/// What the calls of a function have in its argument registers.
#[derive(Debug, Clone, Copy, Default)]
pub struct RegistersGiven {
    /// Those written for one of them.
    pub set: Registers,
    /// Those another call left changed before one.
    pub lost: Registers,
    /// Those that hold a parameter of the caller at one.
    pub handed: Registers,
}

/// What is derived from an image, each part on first use. The parts that are not saved
/// are cheap to find again, or are needed only while a whole image is analyzed.
#[derive(Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Facts {
    pub summaries: Memo<u64, Summary>,
    pub parameter_kinds: Memo<u64, ParameterKinds>,
    /// What each function does with the upper halves of its arguments.
    #[serde(skip)]
    pub whole_arguments: Memo<u64, Arc<WholeArguments>>,
    /// The types of the parameters a variadic function of the program names.
    #[serde(skip)]
    pub named_parameters: Memo<u64, Option<Vec<vlk_types::types::CType>>>,
    /// The direct calls and jumps the code makes, by target: the address of
    /// each instruction.
    #[serde(with = "whole")]
    pub branches_to: OnceLock<FxHashMap<u64, Vec<u64>>>,
    /// The functions `branches_to` lies in for each target.
    #[serde(skip)]
    pub callers: Memo<u64, Arc<[u64]>>,
    /// The addresses the code computes relative to the program counter, as
    /// where a table begins.
    #[serde(with = "whole")]
    pub addressed: OnceLock<BTreeSet<u64>>,
    /// What the body of each function shows by itself; none where it has no body to lift.
    #[serde(skip)]
    pub bodies: Memo<u64, Option<Arc<BodyShown>>>,
    /// The same of a body before 64-bit values are found in pairs of registers.
    #[serde(skip)]
    pub unpaired_bodies: Memo<u64, Option<Arc<BodyShown>>>,
    /// Whether the code of a function repeats.
    #[serde(skip)]
    pub loops: Memo<u64, bool>,
    /// Whether some caller reads what the function returns.
    pub result_reads: Memo<(u64, RegisterIndex), bool>,
    /// What each function takes and returns in the register of its first argument and result.
    #[serde(skip)]
    pub first_registers: Memo<u64, FirstRegister>,
    /// The bits each function observes of what each callee returns, where all of its own
    /// result is read and where only the bits of the mask are; none where its code does not
    /// tell.
    #[serde(skip)]
    pub results_observed: Memo<(u64, u64), Option<Arc<ObservedResults>>>,
    /// How many integer results past the first the callers of each Go
    /// function read, themselves or by returning them to theirs.
    pub further_results: Memo<u64, usize>,
    /// What each function returns past its first result as it got it.
    pub returned_arguments: Memo<u64, ReturnedArguments>,
    /// Whether each function uses what it finds in a register on entry.
    #[serde(skip)]
    pub takes: Memo<(u64, RegisterIndex), bool>,
    /// What each function reads of its argument registers, by its code alone.
    #[serde(skip)]
    pub entry_reads: Memo<u64, Arc<EntryReads>>,
    /// What the calls of each function have in its argument registers.
    #[serde(skip)]
    pub registers_given: Memo<u64, RegistersGiven>,
    /// Where the calls through registers in each function go.
    #[serde(skip)]
    pub register_calls: Memo<u64, Arc<RegisterCalls>>,
    /// Whether the name of each function called tells that it does not return.
    #[serde(skip)]
    pub noreturn_names: Memo<u64, bool>,
    /// Whether the code of each function never returns, by that of what it calls up to some
    /// levels of calls.
    #[serde(skip)]
    pub never_return: Memo<(u64, u8), bool>,
    /// Whether the calls of each function show a register to pass it nothing, where it only
    /// hands the register on, or else only stores it.
    #[serde(skip)]
    pub unset: Memo<(u64, RegisterIndex, bool), bool>,
    /// The functions the program gives to library functions to be called back, as these
    /// declare them.
    #[serde(skip)]
    pub callbacks: OnceLock<FxHashMap<u64, vlk_prototypes::prototypes::Prototype>>,
    /// The functions that the processor itself enters.
    #[serde(skip)]
    pub handlers: OnceLock<FxHashSet<u64>>,
    /// Whether callers keep values in registers they know a function to leave alone.
    #[serde(skip)]
    pub values_stay_over_calls: OnceLock<bool>,
    /// How many result registers each function sets on every path to its
    /// returns, by its own code and what its callees return; none where its
    /// code does not tell.
    #[serde(skip)]
    pub results_set: Memo<u64, Option<usize>>,
    /// The floats each function leaves in the float result registers on every path to its
    /// returns, with the precision where the code tells it, for each number of calls in a
    /// row whose floats it may return.
    #[serde(skip)]
    pub floats_left: Memo<(u64, u8), Vec<Option<Precision>>>,
    /// How many floats the code of each function shows it to return in a structure, for
    /// each such number of calls.
    #[serde(skip)]
    pub floats_made: Memo<(u64, u8), usize>,
    /// Whether the code of each function leaves its second integer result for nothing but
    /// its return, for each such number of calls, and whether its body before pairs of
    /// registers are found was asked.
    #[serde(skip)]
    pub second_left: Memo<(u64, u8, bool), bool>,
    /// What each function leaves in the register that passes the first float, for each number
    /// of calls in a row that may leave one there.
    #[serde(skip)]
    pub float_left: Memo<(u64, u8), FloatLeft>,
    /// What the callers of each function do with the float it returns.
    #[serde(skip)]
    pub float_reads: Memo<u64, Arc<FloatReads>>,
    /// What each function does with the floats its calls return.
    #[serde(skip)]
    pub used_floats: Memo<u64, Arc<UsedFloats>>,
    /// How many floats each function returns.
    #[serde(skip)]
    pub float_results: Memo<u64, usize>,
    /// The declaration of each function called that is declared to take or return a
    /// value of several words, with where its convention places each word.
    #[serde(skip)]
    pub composite_calls: Memo<u64, Option<Arc<vlk_types::types::DeclaredSignature>>>,
    /// The vectors each function shows it passes in registers, for each
    /// number of calls in a row that may pass one on.
    #[serde(skip)]
    pub wide_values: Memo<(u64, u8), Option<Arc<super::WideValues>>>,
    /// How each function uses the xmm register its calls return a value in.
    #[serde(skip)]
    pub upper_uses: Memo<u64, Arc<[super::UpperUse]>>,
    /// What the calls through pointers in each function pass in registers, by the address of
    /// each call.
    #[serde(skip)]
    pub pointer_calls: Memo<u64, Arc<FxHashMap<u64, PointerCall>>>,
    /// What the calls in each function through variables show, by the variable.
    #[serde(skip)]
    pub variable_calls: Memo<u64, Arc<[(u64, IntegersShown)]>>,
    /// What the calls through each variable show in all functions but one, for each function
    /// that reaches the variable in turn, and last in all of them.
    #[serde(skip)]
    pub others_calls: Memo<u64, Arc<[IntegersShown]>>,
    /// The functions whose code reaches each variable that may hold an address.
    #[serde(skip)]
    pub reaching: OnceLock<FxHashMap<u64, Vec<u64>>>,
    /// Whether the known declaration of a runtime function holds for the
    /// function of its name at each address.
    #[serde(skip)]
    pub runtime_declarations: Memo<u64, bool>,
    /// Whether an `AArch64` function is a piece of its callers.
    #[serde(skip)]
    pub outlined: Memo<u64, Outlined>,
    #[serde(skip)]
    pub lifts: Lifts,
    pub word_pairs: pairs32::Cache,
    /// The table each function leaves at the start of the object its first
    /// argument points to, as a constructor does.
    #[serde(skip)]
    pub installs: Memo<u64, Option<u64>>,
    #[serde(skip)]
    pub import_callers: OnceLock<ImportCallers>,
    #[serde(with = "whole")]
    pub import_arguments: OnceLock<ImportArguments>,
    /// Go functions called through the assembly ABI.
    #[serde(with = "whole")]
    pub go_assembly: OnceLock<FxHashSet<u64>>,
    /// The write barriers of Go.
    #[serde(skip)]
    pub go_write_barriers: OnceLock<FxHashSet<u64>>,
    /// Functions the debug information declares to follow another convention than the platform's.
    #[serde(skip)]
    pub named_conventions: OnceLock<FxHashMap<u64, vlk_types::types::Convention>>,
    /// The tables the code of a WebAssembly module writes; none where some of it does not
    /// decode.
    #[serde(skip)]
    pub written_tables: OnceLock<Option<BTreeSet<u32>>>,
    /// The functions each function computes with what they leave in a register after its
    /// calls of them.
    #[serde(skip)]
    pub read_after_calls: Memo<(u64, RegisterIndex), Arc<FxHashSet<u64>>>,
    /// Where the image has the function that probes the stack for a large frame.
    #[serde(skip)]
    pub stack_probes: OnceLock<FxHashSet<u64>>,
    #[serde(skip)]
    pub i386: I386,
    pub virtual_tables: VirtualTables,
}

/// The integer arguments whose upper halves a function reads, and those it hands on whole:
/// each with the function called and the place it takes there.
#[derive(Debug, Default)]
pub struct WholeArguments {
    pub read: BTreeSet<usize>,
    pub handed: BTreeSet<(usize, u64, usize)>,
}

/// What a function leaves in the register that passes the first float.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FloatLeft {
    /// A float it returns.
    Float,
    /// A float it may return: nothing tells what it does.
    Open,
    /// What was there before.
    Unchanged,
    Nothing,
}

#[derive(Debug, Default)]
pub struct FloatReads {
    /// The sizes a function is declared to return or its callers read.
    pub sizes: BTreeSet<u8>,
    /// The callers that return it in turn.
    pub returned_by: Vec<u64>,
}

#[derive(Debug, Default, Serialize, Deserialize)]
pub struct UsedFloats {
    /// The functions whose float results it reads, with their sizes.
    pub read: BTreeSet<(u64, u8)>,
    /// Those whose result it returns.
    pub returned: BTreeSet<u64>,
}

/// Whether a call of a function runs its code as a part of the caller.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outlined {
    Never,
    /// Only a caller that then reads the flags the function sets.
    WhereFlagsAreRead,
    Always,
}

impl Facts {
    /// How many answers the parts that are saved hold. Answers are only added, so an equal
    /// count means equal answers.
    #[must_use]
    pub fn found(&self) -> usize {
        self.summaries.len()
            + self.parameter_kinds.len()
            + self.result_reads.len()
            + self.further_results.len()
            + self.returned_arguments.len()
            + self.word_pairs.callers.len()
            + usize::from(self.branches_to.get().is_some())
            + usize::from(self.addressed.get().is_some())
            + usize::from(self.import_arguments.get().is_some())
            + usize::from(self.go_assembly.get().is_some())
            + usize::from(self.virtual_tables.points.get().is_some())
    }

    /// Lets go of what hardly anything but the analysis of the functions asks for, once
    /// all of them are analyzed.
    pub fn drop_analyzed(&self) {
        self.whole_arguments.clear();
        self.results_observed.clear();
        self.results_set.clear();
        self.floats_left.clear();
        self.floats_made.clear();
        self.second_left.clear();
        self.unpaired_bodies.clear();
        self.float_left.clear();
        self.float_reads.clear();
        self.takes.clear();
        self.unset.clear();
        self.noreturn_names.clear();
        self.register_calls.clear();
        self.entry_reads.clear();
        self.registers_given.clear();
        self.used_floats.clear();
        self.upper_uses.clear();
        self.read_after_calls.clear();
    }
}

/// What tells the conventions of i386 functions.
#[derive(Debug, Default)]
pub struct I386 {
    /// By address and size; none where the code cannot be read.
    pub scans: Memo<(u64, u64), Option<I386Scan>>,
    /// The bytes the returns of a function pop, by its address.
    pub removed: Memo<u64, Option<u16>>,
    /// For the functions whose code is known.
    pub inputs: OnceLock<FxHashMap<u64, I386Inputs>>,
    /// The registers debug information has the parameters in on entry.
    pub declared_registers: OnceLock<FxHashMap<u64, u32>>,
}

/// What the code of an i386 function shows of its convention.
#[derive(Debug, Clone, Copy, Default)]
pub struct I386Scan {
    /// The bytes of ecx, in the low four bits, and of edx whose value on entry
    /// it reads.
    pub inputs: u8,
    /// The bytes its returns pop, when they all agree.
    pub cleanup: Option<u16>,
}

/// What an i386 function does with the values eax, ecx and edx hold on entry.
#[derive(Debug, Clone, Copy, Default)]
pub struct I386Inputs {
    /// Whether its first argument is in eax.
    pub first_in_eax: bool,
    /// The bytes it reads, four bits for each register in that order.
    pub read: u16,
    /// Those it only stores.
    pub stored: u16,
}

/// The C++ virtual tables.
#[derive(Debug, Default, Serialize, Deserialize)]
pub struct VirtualTables {
    /// The address points that symbols or type information name.
    #[serde(skip)]
    pub named: OnceLock<BTreeSet<u64>>,
    /// The address points of the tables, guessed from the code where nothing names one.
    #[serde(with = "whole")]
    pub points: OnceLock<BTreeSet<u64>>,
    /// The address points in order, each with the end of the functions and null words that
    /// follow it.
    #[serde(skip)]
    pub extents: OnceLock<Vec<(u64, u64)>>,
    /// The functions each slot holds in the tables, the smallest first.
    #[serde(skip)]
    pub slots: Memo<u64, Arc<[u64]>>,
}

/// Whose calls tell the arguments of the imports that nothing declares.
#[derive(Debug, Default)]
pub struct ImportCallers {
    pub imports: FxHashSet<u64>,
    pub callers: BTreeSet<u64>,
    /// Both: the calls of the callers tell which registers hold their parameters.
    pub targets: FxHashSet<u64>,
}

/// What the calls of the imports that nothing declares show, by the address of the
/// import's linkage stub or else of the slot that holds its address.
#[derive(Debug, Default, Clone, Serialize, Deserialize)]
pub struct ImportArguments {
    /// Those that may return their result in memory, where their calls do not agree.
    pub may_return_in_memory: FxHashSet<u64>,
    /// The arguments each import takes, and its result.
    pub shown: BTreeMap<u64, Summary>,
    /// The calls, by address, whose next argument register may be one more argument.
    pub undecided: BTreeMap<u64, Undecided>,
    /// What each call of an import passes, by address, where they differ in it and floats are
    /// among it.
    pub passed: BTreeMap<u64, Arc<Arguments>>,
    /// How many integer registers a call passes, by address, as far as it is known.
    pub integers: BTreeMap<u64, usize>,
    /// The calls, by address, that pass values of two words in pairs of integer registers.
    pub paired: BTreeMap<u64, Paired>,
    /// The imports whose calls show that they are variadic, and how many of their arguments are
    /// named: a call passes a double in such a pair, where a parameter would take a
    /// floating-point register, or passes on the stack what a parameter would have in one.
    pub variadic: BTreeMap<u64, usize>,
    /// The floating-point argument registers in which the calls of an import pass a `float`, one
    /// bit each, on ARM s0 to s15.
    pub singles: BTreeMap<u64, u16>,
}

/// The integer argument registers of a call that take values of two words, one bit for each from
/// the first.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Paired {
    /// The first of the two of each double.
    pub doubles: u16,
    /// The first of the two of each integer of two words.
    pub integers: u16,
    /// Those before a pair that pass nothing.
    pub skipped: u16,
}

impl Paired {
    /// How many registers more it takes than arguments it passes.
    #[must_use]
    pub fn saved(self) -> usize {
        ((self.doubles | self.integers).count_ones() + self.skipped.count_ones()) as usize
    }

    /// Whether the call leaves the argument register at `position` out before a pair.
    #[must_use]
    pub fn skips(self, position: usize) -> bool {
        position < 16 && self.skipped >> position & 1 != 0
    }

    /// Whether the register at `position` is the first of two that take one value.
    #[must_use]
    pub fn starts(self, position: usize) -> bool {
        position < 16 && (self.doubles | self.integers) >> position & 1 != 0
    }

    /// The positions of the doubles among the arguments.
    pub fn positions(self) -> impl Iterator<Item = usize> {
        (0..16)
            .filter(move |word| self.doubles >> word & 1 != 0)
            .map(move |word| {
                let before = (1u16 << word) - 1;
                let before = Self {
                    doubles: self.doubles & before,
                    integers: self.integers & before,
                    skipped: self.skipped & before,
                };
                word - before.saved()
            })
    }
}

/// What the code before a call through a pointer shows of its arguments.
#[derive(Clone, Debug)]
pub struct PointerCall {
    /// The registers it passes them in, where one takes a float.
    pub registers: Option<Vec<RegisterIndex>>,
    pub undecided: bool,
    /// Whether it may pass the float another call returned.
    pub given: bool,
    /// How many integer registers it passes, and whether it may pass more.
    pub integers: usize,
    pub open: bool,
    /// Whether a parameter of the function is one of them, still in its register.
    pub handed: bool,
}

/// What calls of one callee tell of how many integers it takes.
#[derive(Clone, Copy, Debug)]
pub struct IntegersShown {
    /// The most that one of them sets for nothing else.
    pub set: usize,
    /// The first register after those a call sets that holds nothing for the callee.
    pub empty: usize,
    /// Whether each tells how many vector registers it uses, as the calls of a function with
    /// further arguments do and those of one without a prototype.
    pub further: bool,
}

impl Default for IntegersShown {
    fn default() -> Self {
        Self {
            set: 0,
            empty: usize::MAX,
            further: true,
        }
    }
}

impl IntegersShown {
    #[must_use]
    pub fn with(self, other: Self) -> Self {
        Self {
            set: self.set.max(other.set),
            empty: self.empty.min(other.empty),
            further: self.further && other.further,
        }
    }
}

/// A call that may pass more than it is known to.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Undecided {
    pub known: usize,
    /// The argument registers after the known ones that still hold parameters of the
    /// calling function, or what it keeps in its frame.
    pub handed: Vec<RegisterIndex>,
    /// Whether it may pass a float as well, which another call returned, that nothing lists.
    pub float: bool,
}
