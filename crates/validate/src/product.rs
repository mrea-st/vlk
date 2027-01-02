//! Checks a pass application as a whole, for rewrites a statement-by-statement
//! comparison cannot justify. Both sides run block by block from entry states related
//! by inferred invariants (Houdini); the rest goes to z3's Horn engine. What a proof takes on
//! trust is recorded with it as an [`Assumption`]. The model itself has it that:
//! - A callee changes registers and memory as a function of what the IR says it reads.
//! - Bits from undefined values (`poison`) are not compared where a value leaves the
//!   function, and an unmodeled operation is the same unknown function on both sides.
//! - A function's callers see the result it returns, the registers in
//!   [`Application::compared`] and memory.

mod abstraction;
mod assumption;
mod block_sets;
mod candidates;
mod dead_stores;
mod entry;
mod facts;
pub mod frame;
mod hints;
mod horn;
mod loops;
mod poison;
mod reads;
mod run;
mod samples;
mod side;
pub mod slots;
mod solver;
#[cfg(test)]
mod tests;
mod undefined;
pub(crate) mod walk;

use candidates::{candidates, read};
use dead_stores::Reread;
use horn::horn;
use run::{Run, Start, left_on_entry, run, start, starting};
use solver::Stats;
pub(super) use solver::{Reply, Solver, recalled};
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};

use super::{Applied, Script, Strategy};
use vlk_ir::ir::semantics::fold;
use vlk_ir::ir::{Block, Expr, Operation};
use vlk_smt::smt::term::{Term, Terms};

/// How far each statement of each side finds the stack pointer from its
/// value on entry; none in a block no edge from the entry reaches.
#[derive(Debug, Clone)]
pub struct Frames {
    pub before: Vec<Vec<Option<i64>>>,
    pub after: Vec<Vec<Option<i64>>>,
}

/// Why a register is compared at a return.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Compared {
    /// The function does not give it back as it found it, though its convention has it do so.
    Changed,
    /// Whether the function gives it back is not followed.
    Unfollowed,
    /// Go's frame pointer, which the function does not surely give back.
    FramePointer,
    /// A caller reads it as a further result.
    Read,
    /// A caller reads it, or what other code set there.
    MayRead,
}

/// A result of which the rewritten side returns fewer bits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Narrowed {
    /// The low bits the original returns.
    pub bits: u32,
    /// Whether a caller that reads more of the rewritten side's result finds it sign-extended.
    pub signed: bool,
    /// Whether the function's declaration gives it the rewritten side's type.
    pub declared: bool,
    /// The most low bits a caller in the binary reads; none without a caller that reads the
    /// result.
    pub read: Option<u32>,
}

#[derive(Debug, Clone)]
pub struct Application {
    pub site: &'static str,
    pub tag: String,
    /// The function the application rewrote and its place among the passes the
    /// function's own analysis applied.
    pub index: super::ApplicationKey,
    pub before: Vec<Block>,
    pub after: Vec<Block>,
    /// What the pass changed besides the blocks that the check takes as one fact of
    /// both sides.
    pub unmodeled: Option<&'static str>,
    /// Whether a call of the rewritten side passes an argument in another number of words,
    /// which the values do not tell.
    pub other_words: bool,
    /// How the rewritten side returns less than the original, where its type does.
    pub narrowed: Option<Narrowed>,
    /// The registers compared at each return, with the low bits compared.
    pub compared: BTreeMap<RegisterIndex, (u32, Compared)>,
    /// Whether a side divides by a value that may be zero, where such a division faults.
    pub faulting_division: bool,
    /// Whether a register is taken to come back from a slot of the frame past a store or a
    /// call that may reach it.
    pub addressed_saves: bool,
    /// The instructions that set the stack pointer from memory to where it is taken to come
    /// back, with how far from its value on entry that is.
    pub own_return: BTreeMap<u64, i64>,
    /// Whether both sides read the guard of the stack as a value that nothing changes.
    pub stack_guard: bool,
    /// Whether the passes' own analysis finds the frame private where
    /// [`private_frame`] does not.
    pub frame_disputed: bool,
    /// The blocks exceptions unwind into, each with the code ranges whose calls throw
    /// them there.
    pub landing_pads: Vec<(u64, Vec<(u64, u64)>)>,
    /// The stack pointer, on an architecture with 32-bit addresses.
    pub narrow_stack: Option<RegisterIndex>,
    pub big_endian: bool,
    /// The stack pointer, and how far each side's is from its value on entry when each block
    /// starts, original side first, as [`frame::stack_entries`] has it.
    pub stack_entries: (RegisterIndex, [Vec<Option<i64>>; 2]),
    /// The stack pointer, when the function hands out no address of its
    /// frame.
    pub private_frame: Option<RegisterIndex>,
    /// The stack pointer, when the function hands out an address of its frame, but none that a
    /// callee gets.
    pub unseen_frame: Option<RegisterIndex>,
    /// Whether a function that hands out an address of its frame makes a call or orders its
    /// memory accesses before it does, which leaves the frame as a private one.
    pub private_first: bool,
    /// What each side's registers and memory hold of the frame on entry to each
    /// block, where [`frame::partly_followed`] follows them.
    pub frame_addresses: [Option<Vec<Option<frame::FrameAddresses>>>; 2],
    /// Only when constants alone move each side's stack pointer and no atomic or barrier
    /// can write the frame below the entry stack pointer.
    pub frames: Option<Frames>,
    pub convention: vlk_types::types::Convention,
    /// The stack pointer and what the function knows of it on entry.
    pub entry_alignment: Option<(RegisterIndex, vlk_types::types::EntryAlignment)>,
    /// The low bits of the returned value the rewritten side's return type keeps; none when
    /// it returns nothing.
    pub returned: Option<u32>,
    /// Callees the pass takes to return 32-bit values, as their summaries
    /// find them.
    pub narrow_results: BTreeSet<u64>,
    /// The arguments, by position and the vector register that holds each, of which a
    /// callee takes a single-precision float.
    pub single_arguments: BTreeMap<u64, BTreeSet<(usize, RegisterIndex)>>,
    /// The calls of the original side, by address, that pass what the type declared for their
    /// pointer takes.
    pub declared_calls: BTreeSet<u64>,
    /// The calls that leave out a register before a value of two words.
    pub passing_by: BTreeSet<u64>,
    /// Registers each call of the original side, by block start and
    /// position, reads unnamed that hold only scratch it passes by, as
    /// `split_variables` takes them.
    pub scratch_reads: BTreeMap<(u64, usize), BTreeSet<RegisterIndex>>,
    /// Machine registers whose values on entry fit in 32 bits.
    pub narrow_registers: BTreeSet<RegisterIndex>,
    /// Parameters the function enters with in two registers, low half first.
    pub entry_pairs: BTreeMap<RegisterIndex, (RegisterIndex, RegisterIndex)>,
    /// Parameters the function enters with in one half of a register: the
    /// register and the shift of that half.
    pub entry_halves: BTreeMap<RegisterIndex, (RegisterIndex, u32)>,
    /// Registers the function enters with extended from their low bits,
    /// as the ABI has callers extend the narrow integers its declaration
    /// takes.
    pub entry_extensions: BTreeMap<RegisterIndex, vlk_types::types::Extension>,
    /// Those among them that only the parameter's type extends: the function as printed has
    /// no more of it than that.
    pub typed_parameters: BTreeSet<RegisterIndex>,
    /// The calls whose callees are declared to return narrow integers the
    /// ABI has them extend.
    pub result_extensions: vlk_ir::ir::ResultExtensions,
    /// Bytes of the binary's constant data that loads of constant addresses read.
    pub constant_reads: BTreeMap<u64, u8>,
    /// The address ranges of the binary's loaded sections, each its start and end.
    pub loaded: Vec<(u64, u64)>,
    /// Argument registers of the convention in which the declaration takes
    /// no parameter: the caller leaves nothing the function may rely on in
    /// them.
    pub unset_on_entry: BTreeSet<RegisterIndex>,
    /// The registers `va_arg` gives the rewritten side for the arguments it reads: those the
    /// original has nowhere.
    pub variable_arguments: BTreeSet<RegisterIndex>,
    /// The address and width of each field of an argument list a `va_arg` of either side
    /// reads.
    pub list_fields: Vec<(Expr, u8)>,
    /// The bytes past the stack pointer on entry the convention gives the function to
    /// keep its register arguments in, which nothing of its caller is in.
    pub spills: Option<(i64, i64)>,
    /// The bytes past the stack pointer on entry that hold the function's own stack
    /// arguments, when it hands out no address of its frame.
    pub own_arguments: Option<(i64, i64)>,
    /// Blocks to be shown never reached, which [`paired`] gives.
    pub unreached: BTreeSet<u64>,
    /// The slots of the private frame the blocks read and write as registers, which
    /// [`slots::separated`] gives; none in an application as a pass made it.
    pub separated: Option<slots::Separated>,
    /// The removal of the stores to the frame the rewritten side lacks from
    /// the function the pass was given, where `before` is what it leaves, as [`thinned`]
    /// gives it.
    pub first: Option<Box<Application>>,
}

impl Application {
    /// A digest of all the check reads of the application, which leaves out
    /// where it was recorded: equal digests make equal checks.
    #[must_use]
    pub fn key(&self) -> super::Digest {
        use sha2::Digest as _;
        use std::fmt::Write as _;
        struct Hashing(sha2::Sha256);
        impl std::fmt::Write for Hashing {
            fn write_str(&mut self, text: &str) -> std::fmt::Result {
                self.0.update(text.as_bytes());
                Ok(())
            }
        }
        // Naming every field makes a field added later fail to compile here
        // until it is hashed or shown to say where, not what, is checked.
        let Self {
            site,
            tag: _,
            index: _,
            before,
            after,
            unmodeled,
            other_words,
            narrowed,
            compared,
            faulting_division,
            addressed_saves,
            own_return,
            stack_guard,
            frame_disputed,
            landing_pads,
            narrow_stack,
            big_endian,
            stack_entries,
            private_frame,
            unseen_frame,
            private_first,
            frame_addresses,
            frames,
            convention,
            entry_alignment,
            returned,
            narrow_results,
            single_arguments,
            declared_calls,
            passing_by,
            scratch_reads,
            narrow_registers,
            entry_pairs,
            entry_halves,
            entry_extensions,
            typed_parameters,
            result_extensions,
            constant_reads,
            loaded,
            unset_on_entry,
            variable_arguments,
            list_fields,
            spills,
            own_arguments,
            unreached,
            separated,
            first,
        } = self;
        let mut hashing = Hashing(sha2::Sha256::new());
        // Debug output escapes line breaks inside values, so each field ends
        // where its line does.
        write!(
            hashing,
            "site {site:?}\nbefore {before:?}\nafter {after:?}\n\
             unmodeled {unmodeled:?}\nother_words {other_words:?}\nnarrowed {narrowed:?}\ncompared {compared:?}\nfaulting_division {faulting_division:?}\n\
             addressed_saves {addressed_saves:?}\nown_return {own_return:?}\n\
             frame_disputed {frame_disputed:?}\nlanding_pads {landing_pads:?}\nnarrow_stack {narrow_stack:?}\n\
             big_endian {big_endian:?}\n\
             stack_entries {stack_entries:?}\nprivate_frame {private_frame:?}\nunseen_frame {unseen_frame:?}\n\
             calls_first {private_first:?}\n\
             frame_addresses {frame_addresses:?}\n\
             frames {frames:?}\nconvention {convention:?}\n\
             entry_alignment {entry_alignment:?}\nreturned {returned:?}\n\
             narrow_results {narrow_results:?}\n\
             single_arguments {single_arguments:?}\ndeclared_calls {declared_calls:?}\n\
             passing_by {passing_by:?}\n\
             scratch_reads {scratch_reads:?}\nnarrow_registers {narrow_registers:?}\n\
             entry_pairs {entry_pairs:?}\nentry_halves {entry_halves:?}\n\
             entry_extensions {entry_extensions:?}\ntyped_parameters {typed_parameters:?}\nresult_extensions {result_extensions:?}\n\
             constant_reads {constant_reads:?}\nloaded {loaded:?}\nunset_on_entry {unset_on_entry:?}\n\
             variable_arguments {variable_arguments:?}\n\
             list_fields {list_fields:?}\n\
             separated {separated:?}\n"
        )
        .expect("hashing does not fail");
        if let Some(spills) = spills {
            writeln!(hashing, "spills {spills:?}").expect("hashing does not fail");
        }
        if let Some(own) = own_arguments {
            writeln!(hashing, "own_arguments {own:?}").expect("hashing does not fail");
        }
        if !unreached.is_empty() {
            writeln!(hashing, "unreached {unreached:?}").expect("hashing does not fail");
        }
        if *stack_guard {
            writeln!(hashing, "stack_guard").expect("hashing does not fail");
        }
        if let Some(first) = first {
            writeln!(hashing, "first {:?}", first.key()).expect("hashing does not fail");
        }
        hashing.0.finalize().into()
    }

    /// What takes `alignment` for the stack pointer's on entry.
    fn alignment_assumed(&self, alignment: vlk_types::types::EntryAlignment) -> Assumption {
        let promised = self.convention.entry_alignment();
        if promised.is_some_and(|promised| alignment.modulus > promised.modulus) {
            Assumption::AnyAlignment
        } else {
            Assumption::AlignedStack
        }
    }
}

impl Application {
    fn pointer_bits(&self) -> u32 {
        if self.narrow_stack.is_some() { 32 } else { 64 }
    }

    /// What `side` holds of the frame on entry to each block, where it is followed throughout.
    fn followed(&self, side: usize) -> Option<Vec<frame::FrameAddresses>> {
        let entries = self.frame_addresses[side].clone()?;
        let blocks = match side {
            0 => frame::with_named_calls(&self.before, &self.after),
            _ => self.after.as_slice().into(),
        };
        frame::throughout(&blocks, self.stack_entries.0, entries)
    }
}

/// Where a 32-bit architecture's stack pointer is when a function starts:
/// clear of address zero and of the top of the address space by more than
/// any frame, so frame addresses computed in 32 bits do not wrap.
const NARROW_STACK: (u64, u64) = (
    vlk_ir::ir::memory::NARROW_FRAME as u64,
    (1 << 32) - vlk_ir::ir::memory::NARROW_FRAME as u64,
);

pub(crate) const OTHER_WORDS: &str = "a call passes an argument in another number of words";

/// A verdict with what it rests on and what it took.
pub struct Check {
    pub verdict: Verdict,
    /// What a proof takes on trust; of another verdict, what the last attempt took.
    pub assumed: BTreeSet<Assumption>,
    pub stats: Stats,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    /// The rewritten function does what the original did.
    Proved,
    /// An obligation the inferred invariants do not discharge, and a state
    /// that breaks it. Either the pass changed what the function does, or
    /// it relies on a fact the invariants cannot express.
    NotProved { what: String, state: String },
    /// A state that breaks an obligation, of a kind the check may find where the rewritten
    /// function does what the original did, for `reason`.
    Unsure {
        reason: &'static str,
        what: String,
        state: String,
    },
    /// The application has something the check does not model.
    Unchecked(&'static str),
    /// The solver gave up on an obligation.
    Unknown { what: String, reason: String },
}

impl Verdict {
    /// A refutation as one the check may find of a right rewrite too.
    fn unsure(self, reason: &'static str) -> Self {
        match self {
            Self::NotProved { what, state } => Self::Unsure {
                reason,
                what,
                state,
            },
            verdict => verdict,
        }
    }
}

/// Equations between an expression of the original function, evaluated by
/// its side, and one of the rewritten function, evaluated by the other.
type Candidate = (Expr, Expr);

/// For the original side and then the rewritten one, the symbol each register enters as
/// where both sides read one symbol.
type Shared = [BTreeMap<RegisterIndex, String>; 2];

#[must_use]
pub fn check(application: &Application, rlimit: u64, bounded_rlimit: u64) -> Verdict {
    let Some(mut solver) = Solver::start() else {
        return Verdict::Unknown {
            what: String::new(),
            reason: "z3 unavailable".to_owned(),
        };
    };
    check_with(application, &mut solver, rlimit, bounded_rlimit)
}

/// The stack pointer, when the function hands out no address of its frame, as
/// [`facts::frame_private`] finds it apart from the passes' analyses.
#[must_use]
pub fn private_frame(
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    sp: RegisterIndex,
) -> Option<RegisterIndex> {
    facts::frame_private(blocks, landing_pads, sp).then_some(sp)
}

pub use assumption::Assumption;
pub use block_sets::paired;
pub use dead_stores::{separable, thinned};
pub use facts::frame_unseen;
pub use facts::scratch_reads;

/// An application the time runs out on is undecided unless proved or refuted by then: a
/// query cut short says nothing about the rewrite. The solver's replies are taken from
/// `replies` where kept there, and kept there otherwise.
#[must_use]
pub fn check_measured(
    application: &Application,
    rlimit: u64,
    bounded_rlimit: u64,
    seconds: Option<u64>,
    replies: Option<&std::sync::Arc<dyn super::Replies>>,
) -> Check {
    let deadline =
        seconds.map(|seconds| std::time::Instant::now() + std::time::Duration::from_secs(seconds));
    let Some(mut solver) =
        Solver::start_until(deadline).map(|solver| solver.keeping(replies.cloned()))
    else {
        return Check {
            verdict: Verdict::Unknown {
                what: String::new(),
                reason: "z3 unavailable".to_owned(),
            },
            assumed: BTreeSet::new(),
            stats: Stats::default(),
        };
    };
    let verdict = check_with(application, &mut solver, rlimit, bounded_rlimit);
    let verdict = in_time(verdict, &solver, seconds);
    Check {
        verdict,
        assumed: std::mem::take(&mut solver.assumed),
        stats: std::mem::take(&mut solver.stats),
    }
}

/// `verdict` as undecided where the time limit of `seconds` kept the check from its end.
fn in_time(verdict: Verdict, solver: &Solver, seconds: Option<u64>) -> Verdict {
    let late = match &verdict {
        Verdict::Unknown { .. } => solver.expired(),
        Verdict::NotProved { .. } => solver.cut_short,
        _ => false,
    };
    match verdict {
        Verdict::Unknown { what, .. } | Verdict::NotProved { what, .. } if late => {
            Verdict::Unknown {
                what,
                reason: format!("time limit of {} s", seconds.unwrap_or_default()),
            }
        }
        verdict => verdict,
    }
}

fn check_with(
    application: &Application,
    solver: &mut Solver,
    rlimit: u64,
    bounded_rlimit: u64,
) -> Verdict {
    if application.other_words {
        return Verdict::NotProved {
            what: OTHER_WORDS.to_owned(),
            state: String::new(),
        };
    }
    let read = reads::more(application)
        // A value read back from a slot of the frame is the one stored there.
        .and_then(|more| match slots::separated(application) {
            Some(separated) => reads::more(&separated),
            None => Some(more),
        });
    if let Some(refuted @ Verdict::NotProved { .. }) = read {
        return refuted;
    }
    let verdict = crate::constants::with(&application.constant_reads, || {
        check_result(application, solver, rlimit, bounded_rlimit)
    });
    let verdict = match verdict {
        Verdict::Proved => read.unwrap_or(Verdict::Proved),
        verdict => verdict,
    };
    // A pass may rely on a frame its own analysis finds private, which the check takes from
    // none but its own.
    if application.frame_disputed {
        return verdict.unsure("only the passes' own analysis finds the frame private");
    }
    verdict
}

/// A result the rewritten side returns less of is compared as far as that goes, and then
/// whole, as a caller that reads more finds it extended. Where it differs there, the
/// declaration or what the callers read says whether that part counts.
fn check_result(
    application: &Application,
    solver: &mut Solver,
    rlimit: u64,
    bounded_rlimit: u64,
) -> Verdict {
    let verdict = check_reading(application, solver, rlimit, bounded_rlimit);
    let Some(narrowed) = application.narrowed else {
        return verdict;
    };
    if verdict != Verdict::Proved || narrowed.declared {
        return verdict;
    }
    let read_past = narrowed
        .read
        .filter(|read| *read > application.returned.unwrap_or(0));
    if let Some(kept) = application.returned {
        let assumed = std::mem::take(&mut solver.assumed);
        let whole = extended_result(application, kept, narrowed);
        let verdict = check_reading(&whole, solver, rlimit / 10, bounded_rlimit / 10);
        if verdict == Verdict::Proved || read_past.is_some() {
            return verdict;
        }
        solver.assumed = assumed;
    } else if let Some(read) = read_past {
        return Verdict::NotProved {
            what: format!("the {read} bits of the result that a caller reads"),
            state: String::new(),
        };
    } else if run::returns_leftover(application) {
        solver.assumed.insert(Assumption::MeaninglessScratch);
        return verdict;
    }
    solver.assumed.insert(match narrowed.read {
        Some(_) => Assumption::UnreadResult,
        None => Assumption::UnseenCallers,
    });
    verdict
}

/// `application` with each value the rewritten side returns as a caller finds it that reads
/// all the original returns.
fn extended_result(application: &Application, kept: u32, narrowed: Narrowed) -> Application {
    let mut whole = application.clone();
    let stmts = whole.after.iter_mut().flat_map(|block| &mut block.stmts);
    for stmt in stmts {
        if let vlk_ir::ir::StmtKind::Ret { value, .. } = &mut stmt.kind {
            let returned = std::mem::replace(value, Expr::number(0));
            *value = if narrowed.signed {
                Expr::SignExtend {
                    value: Box::new(returned),
                    width: kept.div_ceil(8) as u8,
                }
            } else {
                Expr::bin(
                    vlk_ir::ir::BinOp::And,
                    returned,
                    Expr::number(vlk_ir::ir::semantics::mask(kept)),
                )
            };
        }
    }
    whole.returned = Some(narrowed.bits);
    whole.narrowed = None;
    whole
}

fn check_reading(
    application: &Application,
    solver: &mut Solver,
    rlimit: u64,
    bounded_rlimit: u64,
) -> Verdict {
    if let Some(reason) = application.unmodeled {
        return Verdict::Unchecked(reason);
    }
    let mut trusted = BTreeSet::new();
    if let Some(first) = &application.first {
        match dead_stores::check(first) {
            Some(Ok(assumed)) => trusted = assumed,
            Some(Err(reason)) => return Verdict::Unchecked(reason),
            None => {
                return Verdict::Unchecked(
                    "more than dead stores was removed before the other changes",
                );
            }
        }
    }
    // What the walk over removed stores does not show is for the solver, which keeps each
    // side's private frame apart where it can; where it cannot either, the walk says why.
    let walked = dead_stores::check(application);
    if let Some(Ok(assumed)) = walked {
        trusted.extend(assumed);
        solver.assumed = trusted;
        return Verdict::Proved;
    }
    let assigned = undefined::assigned(application);
    let read = assigned.as_ref().unwrap_or(application);
    let mut verdict = solved(read, solver, rlimit, bounded_rlimit);
    solver.assumed.extend(trusted);
    // The rewrite may have chosen a value for the undefined one, which the comparison does
    // not follow.
    if undefined::handed_on(&application.before) {
        verdict = verdict.unsure(undefined::HANDED_ON);
    }
    if matches!(&verdict, Verdict::NotProved { what, .. } if what.ends_with(run::UNFOLLOWED_RETURN))
    {
        verdict =
            verdict.unsure("the walk does not follow whether the function gives a register back");
    }
    if matches!(&verdict, Verdict::NotProved { what, .. } if what.ends_with(run::MAY_BE_READ)) {
        verdict =
            verdict.unsure("a caller reads a register that the call or other code may have set");
    }
    if matches!(&verdict, Verdict::NotProved { what, .. } if what.ends_with(run::FREE_VALUE)) {
        verdict = verdict.unsure("the state gives an unmodeled operation a value it may not have");
    }
    // Bytes of the frame that differ may be ones no path reads again.
    for (left, reason) in [
        (
            run::FRAME_LEFT,
            "bytes of the frame that differ may not be read again",
        ),
        (
            run::UNRELATED_STACK,
            "the walk does not relate the two sides' stack pointers at a call",
        ),
    ] {
        if matches!(&verdict, Verdict::NotProved { what, .. } if what.ends_with(left)) {
            verdict = match walked {
                Some(Err(reason)) => Verdict::Unchecked(reason),
                _ => verdict.unsure(reason),
            };
        }
    }
    match (verdict, walked) {
        // Nothing but the removed stores tells the two sides apart, and only an address memory
        // held may reach them. The state found may start with that address in memory, where
        // none of a frame that is new is.
        (Verdict::NotProved { .. }, Some(Err(dead_stores::REACHED))) => {
            Verdict::Unchecked(dead_stores::REACHED)
        }
        (Verdict::Unchecked(_), Some(Err(reason))) => Verdict::Unchecked(reason),
        (verdict, _) => verdict,
    }
}

fn solved(
    application: &Application,
    solver: &mut Solver,
    rlimit: u64,
    bounded_rlimit: u64,
) -> Verdict {
    let verdict = check_models(application, solver, rlimit, bounded_rlimit);
    // Candidates dropped by a model of an abstracted query that is not one
    // of the query may have been needed.
    if let Verdict::NotProved { what, .. } = &verdict
        && solver.guessed
    {
        if solver.expired() {
            return Verdict::Unknown {
                what: what.clone(),
                reason: "no time to check again without guesses".to_owned(),
            };
        }
        solver.exact = true;
        solver.enter("exact");
        let again = check_models(application, solver, rlimit, bounded_rlimit);
        if matches!(again, Verdict::Proved) {
            solver.horn_dropped();
            return again;
        }
        if solver.horn_awaited() {
            return Verdict::Proved;
        }
        return again;
    }
    verdict
}

/// The equations that proved the application in an earlier run are tried first, in the
/// model they proved it in.
fn check_models(
    application: &Application,
    solver: &mut Solver,
    rlimit: u64,
    bounded_rlimit: u64,
) -> Verdict {
    let keys = solver
        .keeps()
        .then(|| (hints::key(application), hints::places(application)));
    if let Some((key, places)) = &keys
        && !solver.exact
        && let Some(hint) = solver.recalled_hint(key, places)
    {
        solver.enter("hint");
        if proved_by(&hint, application, solver, rlimit, bounded_rlimit).is_some() {
            solver.keep_hint(key, places, &hint);
            return Verdict::Proved;
        }
    }
    let (verdict, model) = check_each_model(application, solver, rlimit, bounded_rlimit);
    if let Some((key, places)) = &keys
        && matches!(verdict, Verdict::Proved)
        && let Some(proof) = solver.proof.take()
        // One round that breaks no equation is all a hint could save.
        && solver.stats.rounds > 1
    {
        solver.keep_hint(key, places, &format!("{} {proof}", model as u8));
    }
    verdict
}

/// How an application's memory is modelled, each for what those before it leave.
#[derive(Clone, Copy)]
enum Model {
    /// A callee may write any memory, which makes queries the solver decides quickly.
    Coarse,
    /// The frame's bytes are kept across the calls made while nothing outside the function
    /// holds an address of it.
    Framed,
    /// Each side's private frame is kept apart from the other's.
    Separated,
}

impl Model {
    fn of(self, application: &Application) -> Option<Application> {
        match self {
            Self::Coarse => Some(Application {
                private_frame: None,
                unseen_frame: None,
                private_first: false,
                ..application.clone()
            }),
            Self::Framed => (application.private_frame.is_some()
                || application.unseen_frame.is_some()
                || application.private_first)
                .then(|| application.clone()),
            Self::Separated => slots::separated(application),
        }
    }
}

/// Whether the equations `hint` names prove the application.
fn proved_by(
    hint: &str,
    application: &Application,
    solver: &mut Solver,
    rlimit: u64,
    bounded_rlimit: u64,
) -> Option<()> {
    let (model, equations) = hint.split_once(' ')?;
    let application = [Model::Coarse, Model::Framed, Model::Separated]
        .into_iter()
        .find(|&known| (known as u8).to_string() == model)?
        .of(application)?;
    let mut product = Product::new(&application).ok()?;
    solver.assumed = product.trusted(&application);
    let blocks = product.runs.len();
    let (mut hinted, found) = hints::read(equations, &product.candidates, blocks)?;
    // Those not found may be of the candidates left out at first.
    if !found && product.relate_every(&application) {
        (hinted, _) = hints::read(equations, &product.candidates, blocks)?;
    }
    product.kept = hinted
        .iter()
        .zip(&product.broken)
        .map(|(hinted, broken)| hinted.difference(broken).copied().collect())
        .collect();
    solver.stats.blocks = product.runs.len();
    solver.stats.candidates = product.candidates.len();
    solver.wholly = false;
    product
        .equations(&application, solver, &tenth(rlimit, bounded_rlimit), false)
        .failed
        .is_none()
        .then_some(())
}

fn check_each_model(
    application: &Application,
    solver: &mut Solver,
    rlimit: u64,
    bounded_rlimit: u64,
) -> (Verdict, Model) {
    let open =
        |verdict: &Verdict| matches!(verdict, Verdict::NotProved { .. } | Verdict::Unknown { .. });
    let framed = Model::Framed.of(application);
    let separated = Model::Separated.of(application);
    // The clauses may take all the time there is, so every model is tried without them first.
    let last = separated.is_none();
    let mut model = Model::Coarse;
    let coarse = model.of(application).expect("a model of any application");
    solver.enter("coarse");
    let clauses = last && framed.is_none();
    let mut verdict = check_model(&coarse, solver, rlimit, bounded_rlimit, clauses);
    if let Some(framed) = &framed
        && open(&verdict)
    {
        model = Model::Framed;
        solver.enter("framed");
        verdict = check_model(framed, solver, rlimit, bounded_rlimit, last);
    }
    if !matches!(verdict, Verdict::Proved)
        && let Some(separated) = separated
    {
        solver.enter("separated");
        let mut again = check_model(&separated, solver, rlimit, bounded_rlimit, false);
        if open(&again) {
            if open(&verdict) {
                solver.enter("framed again");
                let whole = framed.as_ref().unwrap_or(&coarse);
                verdict = check_model(whole, solver, rlimit, bounded_rlimit, true);
                if matches!(verdict, Verdict::Proved) {
                    return (verdict, model);
                }
            }
            solver.enter("separated again");
            again = check_model(&separated, solver, rlimit, bounded_rlimit, true);
        }
        // A callee whose arguments are not known may read any slot at or above its stack
        // pointer as a stack argument, or none: the model cannot tell which.
        if let Verdict::NotProved { what, .. } = &again
            && what.ends_with(slots::UNSEEN_STACK_READ)
        {
            let reason = "a callee of unknown arguments may read the frame as stack arguments";
            return (again.unsure(reason), Model::Separated);
        }
        if !matches!(again, Verdict::Unchecked(_)) || matches!(verdict, Verdict::Unchecked(_)) {
            return (again, Model::Separated);
        }
    }
    (verdict, model)
}

/// Each stronger strategy is for what the ones before leave undecided. Replies
/// are kept, so a stage asks again only what was undecided.
fn strategies(rlimit: u64, bounded_rlimit: u64) -> [(Strategy, u64); 4] {
    [
        (Strategy::WordLevel, rlimit),
        (Strategy::Bits, rlimit),
        (Strategy::Integer, rlimit),
        (Strategy::Bounded, bounded_rlimit),
    ]
}

/// Most applications are proved with a tenth of the limits, and a query undecided
/// with them mostly stays so with all; only an application left unproved gets the
/// whole limits.
fn tenth(rlimit: u64, bounded_rlimit: u64) -> [(Strategy, u64); 4] {
    strategies(rlimit, bounded_rlimit).map(|(strategy, limit)| (strategy, limit / 10))
}

fn check_model(
    application: &Application,
    solver: &mut Solver,
    rlimit: u64,
    bounded_rlimit: u64,
    clauses: bool,
) -> Verdict {
    solver.proof = None;
    solver.cut_short = false;
    let mut product = match Product::new(application) {
        Ok(product) => product,
        Err(reason) => return Verdict::Unchecked(reason),
    };
    solver.assumed = product.trusted(application);
    solver.stats.blocks = product.runs.len();
    solver.stats.candidates = product.candidates.len();

    let tenth = tenth(rlimit, bounded_rlimit);
    let strategies = strategies(rlimit, bounded_rlimit);
    let quickly_proved = |product: &mut Product, solver: &mut Solver, stage| {
        solver.enter(stage);
        solver.wholly = false;
        let quick = product.equations(application, solver, &tenth, false);
        product.settle(quick.settled);
        let proved = quick.failed.is_none();
        if proved {
            solver.proof = Some(product.proof());
        }
        proved
    };
    product.leave_turned(application);
    if quickly_proved(&mut product, solver, "turned") {
        return Verdict::Proved;
    }
    // The turned runs may have broken a candidate that a branch keeps.
    if product.keep_read() && quickly_proved(&mut product, solver, "read") {
        return Verdict::Proved;
    }
    // The candidates left out may have related those kept.
    let related = product.relate_every(application);
    if (product.keep_unbroken() || related) && quickly_proved(&mut product, solver, "every") {
        return Verdict::Proved;
    }
    solver.wholly = true;
    solver.enter("full");
    let mut first = product.equations(application, solver, &strategies, false);
    product.settle(first.settled.take());
    if first.failed.is_some() && first.undecided && !solver.expired() {
        solver.enter("thorough");
        first = product.equations(application, solver, &strategies, true);
        product.settle(first.settled.take());
    }
    let Some(failed) = first.failed else {
        solver.proof = Some(product.proof());
        return Verdict::Proved;
    };
    // An equation left out may be the one the state found breaks. Where that state came of a
    // guess, the check made again without them says so.
    let failed = match failed {
        Verdict::NotProved { what, .. } if !product.whole && (solver.exact || !solver.guessed) => {
            Verdict::Unknown {
                what,
                reason: "more candidate equations than the check takes".to_owned(),
            }
        }
        failed => failed,
    };
    let reached = |failed| match failed {
        Verdict::NotProved { what, state } => Verdict::NotProved {
            what,
            state: format!("{state}, on a path from the function's start"),
        },
        other => other,
    };
    // The clauses ask whether the function reaches the state that fails.
    if first.at_start
        && matches!(failed, Verdict::NotProved { .. })
        && (solver.exact || !solver.guessed)
    {
        solver.horn_dropped();
        return reached(failed);
    }
    // Equations cut short by the deadline leave no blocks for the clauses.
    if !clauses || solver.expired() {
        solver.cut_short = solver.expired();
        return failed;
    }
    // The check is made again taking no guesses, which mostly proves it; the clauses, which
    // prove others sooner, are solved meanwhile.
    let ahead = matches!(failed, Verdict::NotProved { .. }) && solver.guessed && !solver.exact;
    if !ahead && solver.horn_awaited() {
        return Verdict::Proved;
    }
    solver.enter("clauses");
    let (text, exact) = horn(application, &first.checked, &product.registers);
    if ahead {
        solver.horn_ahead(&text, bounded_rlimit);
        return failed;
    }
    match solver.horn(&text, bounded_rlimit) {
        Reply::Sat(_) => Verdict::Proved,
        Reply::Unsat if exact => match failed {
            Verdict::Unknown { what, .. } => Verdict::NotProved {
                what,
                state: "on a path from the function's start".to_owned(),
            },
            failed => reached(failed),
        },
        Reply::Unsat => failed,
        Reply::Unknown(_) => {
            solver.cut_short = solver.expired();
            failed
        }
    }
}

/// How many loads each block makes.
fn loads(blocks: &[Block]) -> Vec<usize> {
    let of = |stmt| vlk_ir::ir::visit::statement_loads(stmt).len();
    blocks
        .iter()
        .map(|block| block.stmts.iter().map(of).sum())
        .collect()
}

/// Both sides of every block, run from the entry states, with the
/// candidate invariants and what holds when the function starts.
struct Product {
    blocks: FxHashMap<u64, usize>,
    /// What the rewritten side reads of its frame, once two stores need it.
    reread: OnceCell<Option<Reread>>,
    candidates: Vec<Candidate>,
    /// The registers a candidate makes equal on the two sides.
    registers: Vec<RegisterIndex>,
    runs: Vec<Run>,
    start: Start,
    reached: Vec<bool>,
    entered_again: bool,
    /// The registers each block enters holding what a call left, on the
    /// original side.
    left: Vec<BTreeSet<RegisterIndex>>,
    constants: run::Constants,
    /// The candidates each block starts with: not those a concrete run breaks on
    /// entering it, nor, until the quick inference without them fails, those it need not keep
    /// and those `samples::turned` finds.
    kept: Vec<BTreeSet<usize>>,
    read: Vec<BTreeSet<usize>>,
    broken: Vec<BTreeSet<usize>>,
    /// The candidates an inference has proved each block to start with, which prove one
    /// another and so stay proved whatever else the blocks start with.
    settled: Vec<BTreeSet<usize>>,
    /// Whether every candidate is among these.
    all: bool,
    /// Whether the blocks start with every candidate no run of the function breaks.
    whole: bool,
    /// Whether concrete runs follow both sides, and the candidates they follow.
    runnable: bool,
    followed: Vec<bool>,
    /// Where the frame's accesses start, past the stack pointer on entry.
    lowest: i64,
}

/// The fewest candidates on an edge that are sampled before they are asked
/// about, and the most samples an edge takes in a round: a small group is
/// decided quicker by the solver alone.
const SAMPLED: usize = 16;
const SAMPLES: u64 = 3;

/// Each block's run states each candidate it keeps on entry and on each way out, a
/// kilobyte or two apiece: this many is about half a gigabyte.
const SIZE: usize = 300_000;

/// The most candidates times blocks whose candidates are sorted into those each block
/// keeps and samples follow.
const LOOKED_AT: usize = 30_000_000;

/// The most pairs of assignments of a block that are shown to meet one at a time, each
/// with a query and, where they do, a new run of the block.
const STEPS: usize = 200;

/// The most of them left undecided before the rest are not asked.
const LEFT: usize = 8;

struct Equations {
    failed: Option<Verdict>,
    /// Whether what failed is in a first block no edge leads back to, which every state it
    /// is checked in enters as the function starts.
    at_start: bool,
    checked: Vec<Checked>,
    /// Whether every strategy left some query undecided.
    undecided: bool,
    /// The candidates each block is proved to start with, where the inference was not cut short.
    settled: Option<Vec<BTreeSet<usize>>>,
}

impl Product {
    fn new(application: &Application) -> Result<Self, &'static str> {
        Self::relating(application, false)
    }

    /// The product with the candidates of the registers read together, or of `every` pair
    /// of renamed registers.
    fn relating(application: &Application, every: bool) -> Result<Self, &'static str> {
        let (before, after) = (&application.before, &application.after);
        if before.len() != after.len()
            || before
                .iter()
                .zip(after)
                .any(|(old, new)| old.start != new.start)
        {
            return Err("blocks were added, removed or reordered");
        }
        let blocks = vlk_ir::ir::cfg::index(before);
        let reread = OnceCell::new();
        let masked = poison::registers(application)
            .ok_or("a register whose number the check gives to a mask")?;
        let (mut candidates, all) = candidates(application, every);
        candidates.extend(masked.iter().map(|&register| poison::candidate(register)));
        let too_many = "more candidate equations and blocks than the check takes";
        // Even the candidates a block does without are looked at for each block.
        if candidates.len().saturating_mul(before.len()) > LOOKED_AT {
            return Err(too_many);
        }
        let mut registers: Vec<RegisterIndex> = candidates
            .iter()
            .filter_map(|candidate| match candidate {
                (
                    Expr::Reg {
                        index: a,
                        width: 64,
                    },
                    Expr::Reg {
                        index: b,
                        width: 64,
                    },
                ) if a == b => Some(*a),
                _ => None,
            })
            .collect();
        registers.extend(masked.iter().map(|&register| poison::of(register)));
        let left = left_on_entry(
            before,
            &application.landing_pads,
            &application.unset_on_entry,
        );
        let constants = [before, after]
            .map(|blocks| run::constants_on_entry(blocks, &application.landing_pads));
        // The blocks' edges, which the candidates each keeps follow from.
        let none = vec![BTreeSet::new(); before.len()];
        let runs = (0..before.len())
            .map(|index| {
                run(
                    application,
                    index,
                    (&blocks, &reread),
                    (&candidates, &none),
                    &registers,
                    &Shared::default(),
                    (&left[index], &constants, &BTreeSet::new()),
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        let start = start(application, &candidates);
        // The function starts in its first block; one no path from there, a way a
        // call unwinds by included, reaches never runs, as the function has no
        // indirect branches.
        let mut reached = vec![false; before.len()];
        let mut work = vec![0];
        while let Some(block) = work.pop() {
            if !std::mem::replace(&mut reached[block], true) {
                work.extend(runs[block].edges.iter().map(|edge| edge.target));
            }
        }
        let broken = samples::broken(application, &candidates);
        let followed = samples::followed(&candidates);
        let read: Vec<BTreeSet<usize>> = read(application, &candidates)
            .into_iter()
            .zip(&broken)
            .map(|(read, broken)| read.difference(broken).copied().collect())
            .collect();
        if read.iter().map(BTreeSet::len).sum::<usize>() > SIZE {
            return Err(too_many);
        }
        let entered_again = runs
            .iter()
            .enumerate()
            .any(|(block, run)| reached[block] && run.edges.iter().any(|edge| edge.target == 0));
        Ok(Self {
            blocks,
            reread,
            candidates,
            registers,
            runs,
            start,
            reached,
            entered_again,
            left,
            constants,
            kept: read.clone(),
            read,
            settled: vec![BTreeSet::new(); broken.len()],
            all,
            whole: false,
            broken,
            runnable: samples::runnable(application),
            followed,
            lowest: samples::lowest(application),
        })
    }

    /// What the blocks' runs and the application take on trust.
    fn trusted(&self, application: &Application) -> BTreeSet<Assumption> {
        let mut assumed = self.start.script.assumed.clone();
        let entered = self.registers.iter().copied().collect();
        assumed.extend(
            entry::facts(application, &entered)
                .iter()
                .filter_map(|fact| fact.assumption(application)),
        );
        for (run, _) in self
            .runs
            .iter()
            .zip(&self.reached)
            .filter(|(_, reached)| **reached)
        {
            assumed.extend(&run.script.assumed);
        }
        if application.faulting_division {
            assumed.insert(Assumption::FaultingDivision);
        }
        if !application.constant_reads.is_empty() {
            assumed.insert(Assumption::ConstantData);
        }
        if loads(&application.before) != loads(&application.after) {
            assumed.insert(Assumption::PlainLoads);
        }
        assumed
    }

    fn proof(&self) -> String {
        hints::written(&self.candidates, &self.settled)
    }

    fn settle(&mut self, settled: Option<Vec<BTreeSet<usize>>>) {
        if let Some(settled) = settled {
            self.settled = settled;
        }
    }

    /// Starts the blocks without the candidates `samples::turned` finds.
    fn leave_turned(&mut self, application: &Application) {
        let turned = samples::turned(application, &self.candidates, &self.broken);
        for (kept, turned) in self.kept.iter_mut().zip(&turned) {
            kept.retain(|candidate| !turned.contains(candidate));
        }
    }

    /// Starts the blocks with the candidates they read that no run of the function breaks, and
    /// tells whether any were left out before.
    fn keep_read(&mut self) -> bool {
        let more = self.kept != self.read;
        self.kept.clone_from(&self.read);
        more
    }

    /// Takes in the candidates left out of these, unless all are too many.
    fn relate_every(&mut self, application: &Application) -> bool {
        if self.all {
            return false;
        }
        let Ok(mut every) = Self::relating(application, true) else {
            return false;
        };
        if !every.all {
            return false;
        }
        let numbers: FxHashMap<&Candidate, usize> = every
            .candidates
            .iter()
            .enumerate()
            .map(|(number, candidate)| (candidate, number))
            .collect();
        let number = |old: &usize| numbers.get(&self.candidates[*old]).copied();
        // Those settled prove one another only all together.
        let settled: Option<Vec<BTreeSet<usize>>> = self
            .settled
            .iter()
            .map(|settled| settled.iter().map(number).collect())
            .collect();
        every.settle(settled);
        *self = every;
        true
    }

    /// Starts the blocks with every candidate no run of the function breaks, or with those
    /// they read where all are too many, and tells whether any were left out before.
    fn keep_unbroken(&mut self) -> bool {
        let all: Vec<BTreeSet<usize>> = self
            .broken
            .iter()
            .map(|broken| {
                (0..self.candidates.len())
                    .filter(|candidate| !broken.contains(candidate))
                    .collect()
            })
            .collect();
        let fits = all.iter().map(BTreeSet::len).sum::<usize>() <= SIZE;
        self.whole = self.all && fits;
        let kept = if fits { all } else { self.read.clone() };
        let more = kept != self.kept;
        self.kept = kept;
        more
    }

    /// The part of an undecided group of candidates is asked with the first strategy only,
    /// and so is a single candidate unless `thorough`.
    fn equations(
        &self,
        application: &Application,
        solver: &mut Solver,
        strategies: &[(Strategy, u64)],
        thorough: bool,
    ) -> Equations {
        let before = &application.before;
        let mut invariants = self.kept.clone();
        // An invariant the solver leaves undecided on an edge is dropped
        // without a counterexample, so an obligation that fails later proves
        // nothing about the rewrite.
        let mut undecided = None;
        let mut left = false;
        // How many replies in a row the bounded strategy left undecided:
        // after so many it is asked no more, as on some functions it decides
        // nothing for hours at its large limit.
        const GIVE_UP: usize = 16;
        let mut streak = 0;
        // `all` asks with every strategy rather than the first; `split`
        // says an undecided reply is asked again in parts, and `share` how many
        // such parts have one limit together.
        let mut ask = |solver: &mut Solver,
                       query: &str,
                       names: &[&str],
                       all: bool,
                       split: bool,
                       share: u64| {
            let mut reply = Reply::Unknown("no strategy".to_owned());
            for &(strategy, rlimit) in &strategies[..if all { strategies.len() } else { 1 }] {
                if !matches!(reply, Reply::Unknown(_)) {
                    break;
                }
                let bounded = strategy == Strategy::Bounded;
                // A group the other strategies leave undecided is split rather than given the
                // bounded strategy's large limit, which one hard member uses up for all.
                if bounded && (streak >= GIVE_UP || split) {
                    continue;
                }
                reply = match solver.values(query, (rlimit / share).max(1), strategy, names) {
                    // The query says that a candidate is broken: a model that names none
                    // leaves the group as it was.
                    Reply::Sat(kept) if !kept.is_empty() && kept.iter().all(|&kept| kept) => {
                        Reply::Unknown("a model that breaks no candidate".to_owned())
                    }
                    reply => reply,
                };
                if bounded {
                    streak = if matches!(reply, Reply::Unknown(_)) {
                        streak + 1
                    } else {
                        0
                    };
                }
            }
            left |= !split && matches!(reply, Reply::Unknown(_));
            reply
        };

        // Each source block's run, with the registers its invariants make equal read as
        // one symbol on both sides: a value both sides compute alike is then one term,
        // and an equation of it holds without asking.
        let mut sharing: Vec<Option<(Shared, Run)>> = std::iter::repeat_with(|| None)
            .take(self.runs.len())
            .collect();
        // Edges a sample left every candidate standing on, which are not
        // sampled again.
        let mut barren: FxHashSet<(Option<usize>, usize)> = FxHashSet::default();
        // The models run on, each run choosing its own values where the model has none.
        let mut models = 1u64 << 32;
        loop {
            solver.stats.rounds += 1;
            let mut weakened = false;
            let mut edges: Vec<(Option<usize>, usize)> = vec![(None, 0)];
            for (source, run) in self.runs.iter().enumerate() {
                if self.reached[source] {
                    edges.extend((0..run.edges.len()).map(|edge| (Some(source), edge)));
                }
            }
            for (source, edge) in edges {
                let (script, assumed, path, holds, target) = match source {
                    None => (
                        &self.start.script,
                        self.start.assumed,
                        self.start.script.terms.boolean(true),
                        &self.start.holds,
                        0,
                    ),
                    Some(source) => {
                        let shared = self.shared(&invariants[source]);
                        if sharing[source]
                            .as_ref()
                            .is_none_or(|(current, _)| *current != shared)
                        {
                            let run = self.run(application, source, &shared);
                            sharing[source] = Some((shared, run));
                        }
                        let (_, run) = sharing[source].as_ref().expect("built above");
                        let edge = &run.edges[edge];
                        (
                            &run.script,
                            run.assuming(&invariants[source]),
                            edge.path,
                            &edge.holds,
                            edge.target,
                        )
                    }
                };
                let t = &script.terms;
                let named = |group: &BTreeSet<usize>| -> Vec<String> {
                    let holds = group.iter().filter_map(|&candidate| holds[candidate]);
                    holds.map(|holds| t.text(holds)).collect()
                };
                let open = |invariant: &BTreeSet<usize>| -> BTreeSet<usize> {
                    invariant
                        .iter()
                        .copied()
                        .filter(|candidate| !self.settled[target].contains(candidate))
                        .filter(|&candidate| {
                            holds[candidate].is_some_and(|it| it != t.boolean(true))
                        })
                        .collect()
                };
                // Most candidates in a large group fail in states cheap to find by guessing,
                // while z3 can take seconds to find one: a few such states take them out first.
                // Where the models are run on, those of the queries do as much.
                if !self.runnable
                    && open(&invariants[target]).len() >= SAMPLED
                    && !barren.contains(&(source, edge))
                {
                    let all = conjunction(t, &open(&invariants[target]), holds);
                    let any = t.test("or", &[t.boolean(true), all]);
                    let (query, _) = script.query(t.test("and", &[assumed, path, any]));
                    for seed in 0..SAMPLES {
                        let group = open(&invariants[target]);
                        let names = named(&group);
                        let names: Vec<&str> = names.iter().map(String::as_str).collect();
                        let edge_seed =
                            (source.map_or(0, |source| source + 1) as u64) << 32 | edge as u64;
                        let Some(values) = solver.sample(
                            &query,
                            strategies[0].1 / 10,
                            &names,
                            edge_seed.wrapping_mul(SAMPLES) + seed,
                        ) else {
                            barren.insert((source, edge));
                            break;
                        };
                        if values.iter().all(|&value| value) {
                            barren.insert((source, edge));
                            break;
                        }
                        for (candidate, value) in group.iter().zip(values) {
                            if !value {
                                invariants[target].remove(candidate);
                            }
                        }
                        weakened = true;
                    }
                }
                // Candidates the solver leaves undecided together are asked
                // about in halves, so only those undecided alone are dropped. The halves share
                // the limit of the whole, as one hard member would use up as much again in
                // each group it is in; alone, a candidate has all of it.
                let first = open(&invariants[target]);
                let mut whole = first.len();
                let mut groups: Vec<(BTreeSet<usize>, u64)> = vec![(first, 1)];
                while let Some((group, share)) = groups.pop() {
                    if group.is_empty() {
                        continue;
                    }
                    // Past the deadline every reply is undecided: going on
                    // would build each remaining query to learn nothing.
                    if solver.expired() || solver.horn_settled() {
                        return Equations {
                            failed: Some(Verdict::Unknown {
                                what: String::new(),
                                reason: "time limit".to_owned(),
                            }),
                            at_start: false,
                            checked: Vec::new(),
                            undecided: false,
                            settled: None,
                        };
                    }
                    let broken = t.not(conjunction(t, &group, holds));
                    let (query, _) = script.query(t.test("and", &[assumed, path, broken]));
                    let names = named(&group);
                    let names: Vec<&str> = names.iter().map(String::as_str).collect();
                    let all = group.len() == whole || (group.len() == 1 && thorough);
                    let share = if group.len() > 1 { share } else { 1 };
                    match ask(solver, &query, &names, all, group.len() > 1, share) {
                        Reply::Unsat => {}
                        Reply::Sat(values) => {
                            let mut rest: BTreeSet<usize> = group
                                .iter()
                                .zip(values)
                                .filter_map(|(&candidate, value)| value.then_some(candidate))
                                .collect();
                            invariants[target].retain(|candidate| {
                                !group.contains(candidate) || rest.contains(candidate)
                            });
                            // The model's state, run on from the edge's source, breaks the
                            // candidates it breaks farther on without asking the solver again.
                            if self.runnable
                                && let Some(source) = source
                                && let Some(values) = solver.held_model(&query, &declared(&query))
                            {
                                self.run_on(
                                    application,
                                    &sharing,
                                    &values,
                                    &mut models,
                                    source,
                                    &mut invariants,
                                );
                                for (kept, settled) in invariants.iter_mut().zip(&self.settled) {
                                    kept.extend(settled);
                                }
                                rest.retain(|candidate| invariants[target].contains(candidate));
                            }
                            weakened = true;
                            // The rest are asked again on this edge rather than after a pass over every
                            // other edge: a model that breaks a few at a time takes as many passes otherwise.
                            if rest.len() < group.len() {
                                if group.len() == whole {
                                    whole = rest.len();
                                }
                                groups.push((rest, share));
                            }
                        }
                        Reply::Unknown(_) if group.len() > 1 => {
                            let mut first = group;
                            let second = first.split_off(
                                &first
                                    .iter()
                                    .nth(first.len() / 2)
                                    .copied()
                                    .expect("two or more"),
                            );
                            groups.push((first, share * 2));
                            groups.push((second, share * 2));
                        }
                        Reply::Unknown(reason) => {
                            undecided.get_or_insert(format!(
                                "invariants at block {:#x} dropped: {reason}",
                                before[target].start
                            ));
                            invariants[target].retain(|candidate| !group.contains(candidate));
                            weakened = true;
                        }
                    }
                }
            }
            if !weakened {
                break;
            }
        }

        let mut checked: Vec<Checked> = Vec::new();
        let mut failed = None;
        let mut at_start = false;
        for (index, invariant) in invariants.iter().enumerate() {
            if !self.reached[index] {
                continue;
            }
            let shared = self.shared(invariant);
            let mut run = match sharing[index].take() {
                Some((current, run)) if current == shared => run,
                _ => self.run(application, index, &shared),
            };
            let assumed = self.assumed(application, (index, &shared, invariant), &mut run);
            let mut open = Vec::new();
            let mut stepped = false;
            for (number, (what, mismatch)) in run.obligations.iter().enumerate() {
                if failed.is_some() {
                    open.push(number);
                    continue;
                }
                let assertion = run.script.terms.test("and", &[assumed, *mismatch]);
                let (query, symbols) = run.script.query(assertion);
                // The steps take less than the bounded strategy's limit.
                let (last, quicker) = strategies.split_last().expect("a strategy");
                if last.0 == Strategy::Bounded
                    && !stepped
                    && quicker.iter().all(|&(strategy, rlimit)| {
                        matches!(
                            solver.values(&query, rlimit, strategy, &[]),
                            Reply::Unknown(_)
                        )
                    })
                {
                    stepped = true;
                    let block = (index, &shared, invariant);
                    if self.proved_in_steps(application, block, solver, strategies) {
                        open.clear();
                        break;
                    }
                }
                let reply = ask(solver, &query, &[], true, false, 1);
                let what = format!("block {:#x}: {what}", before[index].start);
                failed = match reply {
                    Reply::Unsat => continue,
                    Reply::Sat(_) => Some(match undecided.take() {
                        Some(reason) => Verdict::Unknown { what, reason },
                        None => {
                            let state = solver.model(&query, &symbols);
                            let real = !solver.wholly
                                || happens(&run.script, assertion, solver, strategies);
                            Verdict::NotProved {
                                state,
                                what: if real {
                                    what
                                } else {
                                    format!("{what}, {}", run::FREE_VALUE)
                                },
                            }
                        }
                    }),
                    Reply::Unknown(reason) => Some(Verdict::Unknown { what, reason }),
                };
                at_start = self.starts(index);
                open.push(number);
            }
            checked.push(Checked {
                index,
                shared,
                invariant: invariant
                    .iter()
                    .filter_map(|&candidate| run.assumed[candidate])
                    .collect(),
                open,
                run,
            });
        }
        Equations {
            failed,
            at_start,
            checked,
            undecided: left,
            settled: Some(invariants),
        }
    }
}

impl Product {
    /// Runs on the state of a model of a query on an edge from `source`, z3's `values` of
    /// the query's constants, dropping the candidates it breaks.
    fn run_on(
        &self,
        application: &Application,
        sharing: &[Option<(Shared, Run)>],
        values: &str,
        models: &mut u64,
        source: usize,
        invariants: &mut [BTreeSet<usize>],
    ) {
        let Some((shared, _)) = sharing[source].as_ref() else {
            return;
        };
        let Some(states) = samples::modelled(application, shared, values, *models) else {
            return;
        };
        *models += 1;
        samples::propagate(
            application,
            &self.candidates,
            &self.followed,
            states,
            source,
            invariants,
            self.lowest,
        );
    }
}

/// Whether a state satisfies `assertion` in which each operation the solver does not model
/// gives the value it has. Each is given that value for the arguments a model has, one after
/// another, as an argument may hold the result of one before.
fn happens(
    script: &Script,
    mut assertion: Term,
    solver: &mut Solver,
    strategies: &[(Strategy, u64)],
) -> bool {
    use crate::integer::{Sexp, parse};
    let t = &script.terms;
    let applied: Vec<(Term, &Applied)> = script
        .reached(&[assertion], false)
        .definitions
        .into_iter()
        .filter_map(|index| {
            let applied = script.applied.get(&index)?;
            Some((script.definitions[index].name, applied))
        })
        // These only hold their arguments together, so other arguments are another value.
        .filter(|(_, applied)| {
            !matches!(
                applied.op,
                Operation::Results
                    | Operation::LongDouble
                    | Operation::VaList
                    | Operation::VaListAddress
            )
        })
        .collect();
    if applied.is_empty() {
        return true;
    }
    let satisfied = |query: &str, solver: &mut Solver| {
        strategies
            .iter()
            .map(|&(strategy, rlimit)| solver.values(query, rlimit, strategy, &[]))
            .find(|reply| !matches!(reply, Reply::Unknown(_)))
            .is_some_and(|reply| matches!(reply, Reply::Sat(_)))
    };
    for (name, Applied { op, args }) in applied {
        let named: Vec<String> = args.iter().map(|&arg| t.text(arg)).collect();
        let (query, _) = script.query(assertion);
        if !satisfied(&query, solver) {
            return false;
        }
        let model = parse(&solver.model(&query, &named));
        let Some([Sexp::List(pairs)]) = model.as_deref() else {
            return false;
        };
        let values: Option<Vec<u64>> = pairs
            .iter()
            .map(|pair| match pair {
                Sexp::List(pair) => samples::number(pair.last()?),
                Sexp::Atom(_) => None,
            })
            .collect();
        let Some((values, result)) =
            values.and_then(|values| fold(*op, &values).map(|result| (values, result)))
        else {
            return false;
        };
        let mut held = vec![assertion, t.equal(name, t.constant(result))];
        let values = args.iter().zip(values);
        held.extend(values.map(|(&arg, value)| t.equal(arg, t.constant(value))));
        assertion = t.test("and", &held);
    }
    let (query, _) = script.query(assertion);
    satisfied(&query, solver)
}

/// The constants `query` declares.
fn declared(query: &str) -> Vec<&str> {
    query
        .lines()
        .filter_map(|line| Some(line.strip_prefix("(declare-const ")?.split_once(' ')?.0))
        .collect()
}

impl Product {
    /// The symbols each side reads registers as that `invariant` makes equal across the
    /// two sides, with the undefined-bit masks: registers equal through a chain of its
    /// equations are one symbol, named after the least original register among them.
    fn shared(&self, invariant: &BTreeSet<usize>) -> Shared {
        let mut class: BTreeMap<(usize, RegisterIndex), usize> = BTreeMap::new();
        let mut classes = 0;
        let mut join = |class: &mut BTreeMap<(usize, RegisterIndex), usize>,
                        a: RegisterIndex,
                        b: RegisterIndex| {
            let (a, b) = ((0, a), (1, b));
            let joined = match (class.get(&a).copied(), class.get(&b).copied()) {
                (Some(first), Some(second)) => {
                    for value in class.values_mut() {
                        if *value == second {
                            *value = first;
                        }
                    }
                    first
                }
                (Some(found), None) | (None, Some(found)) => found,
                (None, None) => {
                    classes += 1;
                    classes
                }
            };
            class.insert(a, joined);
            class.insert(b, joined);
        };
        let equal = invariant
            .iter()
            .filter_map(|&candidate| match &self.candidates[candidate] {
                (
                    Expr::Reg {
                        index: a,
                        width: 64,
                    },
                    Expr::Reg {
                        index: b,
                        width: 64,
                    },
                ) => Some((*a, *b)),
                _ => None,
            })
            .chain(
                self.registers
                    .iter()
                    .filter(|&&register| poison::is(register))
                    .map(|&register| (register, register)),
            );
        for (a, b) in equal {
            join(&mut class, a, b);
        }
        // A register of each side equal to one expression of the other side's registers,
        // as a frame pointer is to the stack pointer plus its offset, when the two sides
        // read each register of the expression as one symbol: the two registers are equal.
        let mut through: [FxHashMap<&Expr, Vec<RegisterIndex>>; 2] = Default::default();
        for &candidate in invariant {
            let (side, register, value) = match &self.candidates[candidate] {
                (Expr::Reg { .. }, Expr::Reg { .. }) => continue,
                (Expr::Reg { index, width: 64 }, value) => (0, *index, value),
                (value, Expr::Reg { index, width: 64 }) => (1, *index, value),
                _ => continue,
            };
            through[side].entry(value).or_default().push(register);
        }
        for (value, firsts) in &through[0] {
            let Some(seconds) = through[1].get(value) else {
                continue;
            };
            let mut read = BTreeSet::new();
            super::registers_read(value, &mut read);
            let alike = !vlk_ir::ir::visit::reads_memory(value)
                && read.iter().all(|&register| {
                    class.contains_key(&(0, register))
                        && class.get(&(0, register)) == class.get(&(1, register))
                });
            if alike {
                for &a in firsts {
                    for &b in seconds {
                        join(&mut class, a, b);
                    }
                }
            }
        }
        let mut names: BTreeMap<usize, RegisterIndex> = BTreeMap::new();
        for (&(side, register), &joined) in &class {
            if side == 0 {
                names.entry(joined).or_insert(register);
            }
        }
        let mut shared = Shared::default();
        for ((side, register), joined) in class {
            shared[side].insert(register, format!("s{}", names[&joined]));
        }
        shared
    }

    fn run(&self, application: &Application, index: usize, shared: &Shared) -> Run {
        self.run_meeting(application, index, shared, &BTreeSet::new())
    }

    /// The block run with the pairs of assignments `met` holds making one value.
    fn run_meeting(
        &self,
        application: &Application,
        index: usize,
        shared: &Shared,
        met: &BTreeSet<usize>,
    ) -> Run {
        run(
            application,
            index,
            (&self.blocks, &self.reread),
            (&self.candidates, &self.kept),
            &self.registers,
            shared,
            (&self.left[index], &self.constants, met),
        )
        .expect("a block that ran once runs again")
    }

    /// Whether every obligation of the block holds, shown a pair of assignments at a time:
    /// where both sides assign a place one value, the rewritten side goes on with the
    /// original's term, so that what both compute from it is one term again. Each step is
    /// then about the statements between two such places rather than all before it.
    fn proved_in_steps(
        &self,
        application: &Application,
        (index, shared, invariant): (usize, &Shared, &BTreeSet<usize>),
        solver: &mut Solver,
        strategies: &[(Strategy, u64)],
    ) -> bool {
        let build = |met: &BTreeSet<usize>| {
            let mut run = self.run_meeting(application, index, shared, met);
            let assumed = self.assumed(application, (index, shared, invariant), &mut run);
            (run, assumed)
        };
        let mut met = BTreeSet::new();
        let (mut run, mut assumed) = build(&met);
        if run.meetings.len() > STEPS {
            return false;
        }
        let (strategy, rlimit) = strategies[0];
        let mut left = 0;
        let mut next = 0;
        while let Some(meeting) = run.meetings.iter().find(|meeting| meeting.number >= next) {
            if solver.expired() || solver.horn_settled() {
                return false;
            }
            next = meeting.number + 1;
            let assertion = run.script.terms.test("and", &[assumed, meeting.mismatch]);
            let query = abstraction::shifting(&run.script.query(assertion).0);
            match solver.values(&query, rlimit / 10, strategy, &[]) {
                Reply::Unsat => {
                    met.insert(meeting.number);
                    (run, assumed) = build(&met);
                }
                Reply::Sat(_) => {}
                Reply::Unknown(_) => left += 1,
            }
            if left > LEFT {
                return false;
            }
        }
        !met.is_empty()
            && run.obligations.iter().all(|(_, mismatch)| {
                let assertion = run.script.terms.test("and", &[assumed, *mismatch]);
                let query = abstraction::shifting(&run.script.query(assertion).0);
                strategies.iter().any(|&(strategy, rlimit)| {
                    !solver.expired()
                        && matches!(solver.values(&query, rlimit, strategy, &[]), Reply::Unsat)
                })
            })
    }

    /// Whether the block `index` is a first block no edge leads back to.
    fn starts(&self, index: usize) -> bool {
        index == 0 && !self.entered_again
    }

    /// What `run`, of the block `index`, may assume where the block starts.
    fn assumed(
        &self,
        application: &Application,
        (index, shared, invariant): (usize, &Shared, &BTreeSet<usize>),
        run: &mut Run,
    ) -> Term {
        let assumed = run.assuming(invariant);
        // A first block no edge leads back to starts as the function does.
        if self.starts(index) {
            let facts = starting(application, &self.registers, shared, &mut run.script);
            return run.script.terms.test("and", &[assumed, facts]);
        }
        assumed
    }
}

impl Run {
    /// That the candidates `invariant` and the facts of the entry states hold.
    fn assuming(&self, invariant: &BTreeSet<usize>) -> Term {
        let t = &self.script.terms;
        t.test(
            "and",
            &[conjunction(t, invariant, &self.assumed), self.facts],
        )
    }
}

/// A reached block run from entry states its inferred invariants relate.
struct Checked {
    index: usize,
    /// The registers the invariants make equal, one symbol on both sides.
    shared: Shared,
    invariant: Vec<Term>,
    /// The obligations the equations do not prove, by their place in the run: the
    /// first that failed and those after it, which were not asked.
    open: Vec<usize>,
    run: Run,
}

fn conjunction(t: &Terms, chosen: &BTreeSet<usize>, terms: &[Option<Term>]) -> Term {
    let chosen: Vec<Term> = chosen.iter().filter_map(|&index| terms[index]).collect();
    if chosen.is_empty() {
        return t.boolean(true);
    }
    t.test("and", &chosen)
}
