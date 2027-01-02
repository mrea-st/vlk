//! Checks each rewrite as decompilation applies it: the rewritten statement must mean
//! what the original meant, given the statements before it in its block. Nothing is
//! recorded until [`begin`] is called.

#![cfg(feature = "validate")]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use vlk_analysis::observer::PointerArguments;
use vlk_arch::arch::RegisterIndex;

mod argument_words;
pub mod boundary;
mod constants;
mod integer;
mod narrow;
pub mod objects;
mod observer;
pub use observer::{Seen, seen};
pub mod product;
mod stack_guard;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Cond, Expr, ExtendedOp, FunctionIr, Operation, Stmt, StmtKind, WordPair};
use vlk_smt::smt::term::{Op, Sort, Term, Terms};
use vlk_smt::smt::{self, COUNT8, memory_meaning};

static ENABLED: AtomicBool = AtomicBool::new(false);
static STATE: Mutex<State> = Mutex::new(State {
    tag: String::new(),
    obligations: Vec::new(),
    seen: BTreeSet::new(),
    repeats: Vec::new(),
    skipped: BTreeMap::new(),
    unchanged: 0,
    unchecked: BTreeSet::new(),
    fingerprints: BTreeMap::new(),
    facts: Vec::new(),
    returns: BTreeMap::new(),
    results_read: BTreeMap::new(),
    words: BTreeSet::new(),
    result_places: BTreeMap::new(),
    revisit: None,
    checked: None,
});

struct State {
    tag: String,
    obligations: Vec<Obligation>,
    /// Digests of the queries recorded since the last [`take`].
    seen: BTreeSet<Digest>,
    repeats: Vec<Repeat>,
    skipped: BTreeMap<(&'static str, String), usize>,
    unchanged: usize,
    unchecked: BTreeSet<ApplicationKey>,
    fingerprints: BTreeMap<ApplicationKey, u64>,
    facts: Vec<Fact>,
    /// The registers each function does not give back, and what the binary's functions read
    /// of the results of each they call, as their pipelines were given them since [`begin`].
    returns: BTreeMap<u64, boundary::Returned>,
    results_read: BTreeMap<u64, boundary::Wanted>,
    /// The functions whose calls print their result as a word below zeros.
    words: BTreeSet<u64>,
    /// The register each place of the value a function returns stands for.
    result_places: BTreeMap<u64, Vec<Option<RegisterIndex>>>,
    /// Applications to hand over whole instead of checking statements: keeping each
    /// application's function before and after until a large function is done would take
    /// gigabytes.
    revisit: Option<(BTreeSet<ApplicationKey>, Sink)>,
    /// The functions whose statements are checked; all where there is none.
    checked: Option<Box<dyn Fn(u64) -> bool + Send>>,
}

/// A pass application: the entry of the function whose own analysis made it, and its
/// place among the applications of that analysis. Each function is analyzed for itself
/// once per opening of a binary, by the same passes whatever was analyzed before it, so
/// a key names one application in every process and every opening.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ApplicationKey {
    pub function: u64,
    pub index: usize,
}

impl std::fmt::Display for ApplicationKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:#x}:{}", self.function, self.index)
    }
}

impl std::str::FromStr for ApplicationKey {
    type Err = String;

    /// A key as [`ApplicationKey`] prints it: the function's entry in hexadecimal, a
    /// colon and the place.
    fn from_str(text: &str) -> Result<Self, String> {
        let invalid = || format!("{text:?} is not a function entry and a place, as 0x1f00:12");
        let (function, index) = text.trim().split_once(':').ok_or_else(invalid)?;
        let function = function
            .strip_prefix("0x")
            .and_then(|hex| u64::from_str_radix(hex, 16).ok())
            .ok_or_else(invalid)?;
        let index = index.parse().map_err(|_| invalid())?;
        Ok(Self { function, index })
    }
}

type Sink = Box<dyn FnMut(product::Application) + Send>;

/// One rewritten statement and the query whose satisfiability would show
/// that the rewrite changed what the statement does.
#[derive(Debug, Clone)]
pub struct Obligation {
    pub site: &'static str,
    /// What the caller of [`begin`] named the work being decompiled.
    pub tag: String,
    pub before: String,
    pub after: String,
    /// The SMT-LIB declarations, definitions and assertion; [`solve`]
    /// adds the satisfiability check.
    pub query: String,
    /// The free bit-vector symbols of the query, for a counterexample.
    pub symbols: Vec<String>,
    /// The pass application that made the rewrite, as [`revisit`] takes it.
    pub application: ApplicationKey,
    /// The query's digest, which its repeats carry.
    pub key: Digest,
}

pub type Digest = [u8; 32];

/// A digest of the source the checks are built from and read the IR through. A whole
/// check's verdict depends on that code, so a verdict is reused only by a build of the
/// same source; the solver's replies, which do not, are kept by [`Replies`].
pub const SOURCE: &str = env!("VLK_CHECK_SOURCE");

/// Replies of the solver kept across runs, each under a digest of everything that was
/// asked: the request as z3 is sent it, with the query, the strategy's tactics and the
/// work limit, and the values asked of a model. Only z3 itself is not in the key, so a
/// store holds the replies of one z3 version. The checks run whole every time and take
/// no verdict of their own from the store, so a change to them can only change what
/// they ask, never what a reply they get means. The equations that proved an application
/// are kept beside them, for its next check to try first and prove again.
pub trait Replies: Send + Sync {
    fn recall(&self, key: &Digest) -> Option<String>;
    fn keep(&self, key: &Digest, reply: &str);
}

/// Whether `obligation` is proved, as [`solve`] would find it from `replies`
/// alone; none when one it would ask is not kept.
#[must_use]
pub fn recalled(
    replies: &dyn Replies,
    obligation: &Obligation,
    rlimit: u64,
    strategies: &[Strategy],
) -> Option<bool> {
    for &strategy in strategies {
        match product::recalled(replies, &obligation.query, rlimit, strategy)? {
            product::Reply::Unsat => return Some(true),
            product::Reply::Sat(_) => return Some(false),
            product::Reply::Unknown(_) => {}
        }
    }
    Some(false)
}

/// A rewritten statement whose query is one recorded before since the last
/// [`take`]: its application is proved or deferred as that query is.
#[derive(Debug, Clone)]
pub struct Repeat {
    pub site: &'static str,
    pub application: ApplicationKey,
    pub key: Digest,
}

#[derive(Debug, Default)]
pub struct Recorded {
    pub obligations: Vec<Obligation>,
    pub skipped: BTreeMap<(&'static str, String), usize>,
    pub repeats: Vec<Repeat>,
    pub unchanged: usize,
    /// Applications with a rewrite the statement checks could not take.
    pub unchecked: BTreeSet<ApplicationKey>,
    /// A hash of each changing application's function before and after.
    pub fingerprints: BTreeMap<ApplicationKey, u64>,
    pub facts: Vec<Fact>,
}

/// What a pass records of a function besides its meaning, checked on the
/// function as the pass leaves it.
#[derive(Debug, Clone)]
pub struct Fact {
    pub site: &'static str,
    pub function: u64,
    pub outcome: objects::Outcome,
}

fn placed(site: &'static str, ir: &FunctionIr, objects: &vlk_analysis::observer::FrameObjects) {
    let fact = Fact {
        site,
        function: ir.addr,
        outcome: objects::check(ir, objects),
    };
    STATE.lock().expect("validation state").facts.push(fact);
}

static CONSTANT_DATA: std::sync::RwLock<Vec<(u64, Vec<u8>)>> = std::sync::RwLock::new(Vec::new());

/// Sets the bytes of the binary decompiled next that are taken never to
/// change, by start address, as [`vlk_loader::loader::Image::fixed_data`]
/// gives them. A load of a constant address within them reads them in every
/// check of a pass that replaces such loads by what they read.
///
/// # Panics
///
/// When a thread setting them before panicked.
pub fn constant_data(ranges: Vec<(u64, Vec<u8>)>) {
    *CONSTANT_DATA.write().expect("constant data") = ranges;
}

static LOADED: std::sync::RwLock<Vec<(u64, u64)>> = std::sync::RwLock::new(Vec::new());

/// Sets the address ranges the sections of the binary decompiled next are
/// loaded at, each its start and end, which no stack lies in.
///
/// # Panics
///
/// When a thread setting them before panicked.
pub fn loaded_sections(mut ranges: Vec<(u64, u64)>) {
    ranges.sort_unstable();
    let mut merged: Vec<(u64, u64)> = Vec::new();
    for (start, end) in ranges {
        match merged.last_mut() {
            Some((_, last)) if start <= *last => *last = (*last).max(end),
            _ if start < end => merged.push((start, end)),
            _ => {}
        }
    }
    *LOADED.write().expect("loaded sections") = merged;
}

/// The bytes of the constant data that loads of constant addresses in
/// `blocks` read.
fn constant_reads<'b>(
    blocks: impl IntoIterator<Item = &'b vlk_ir::ir::Block>,
) -> BTreeMap<u64, u8> {
    fn visit(expr: &Expr, reads: &mut BTreeMap<u64, u8>) {
        if let Expr::Load { addr, width, .. } = expr
            && let Expr::Const(address, _) = addr.as_ref()
            && let Some(bytes) = constant_bytes(*address, *width)
        {
            reads.extend((*address..).zip(bytes));
        }
        for child in vlk_ir::ir::visit::children(expr) {
            visit(child, reads);
        }
    }
    let mut reads = BTreeMap::new();
    for stmt in blocks.into_iter().flat_map(|block| &block.stmts) {
        for expr in stmt.operands() {
            visit(expr, &mut reads);
        }
    }
    // Filling short gaps keeps the ranges a store is tested against few.
    let addresses: Vec<u64> = reads.keys().copied().collect();
    for pair in addresses.windows(2) {
        if let Ok(gap @ 1..=64) = u8::try_from(pair[1] - pair[0] - 1)
            && let Some(bytes) = constant_bytes(pair[0] + 1, gap)
        {
            reads.extend((pair[0] + 1..).zip(bytes));
        }
    }
    reads
}

fn constant_bytes(address: u64, width: u8) -> Option<Vec<u8>> {
    let end = address.checked_add(u64::from(width))?;
    let ranges = CONSTANT_DATA.read().expect("constant data");
    ranges.iter().find_map(|(start, bytes)| {
        let offset = usize::try_from(address.checked_sub(*start)?).ok()?;
        (end - start <= bytes.len() as u64)
            .then(|| bytes[offset..offset + usize::from(width)].to_vec())
    })
}

/// Starts recording, naming what is decompiled next in each obligation. Of the functions
/// that are not `checked` only what the checks of others rely on is recorded.
///
/// # Panics
///
/// When a thread recording before panicked.
pub fn begin(tag: &str, checked: impl Fn(u64) -> bool + Send + 'static) {
    install();
    observer::forget();
    let mut state = STATE.lock().expect("validation state");
    tag.clone_into(&mut state.tag);
    state.revisit = None;
    state.checked = Some(Box::new(checked));
    state.returns.clear();
    state.results_read.clear();
    state.words.clear();
    state.result_places.clear();
    ENABLED.store(true, Ordering::SeqCst);
}

/// Starts handing the pass applications `wanted` whole to `each`, for the
/// whole-function check, when what is decompiled next repeats what was
/// decompiled after [`begin`] with the same tag. `each` runs on the thread
/// decompiling, which waits for it; [`take`] drops it.
///
/// # Panics
///
/// When a thread recording before panicked.
pub fn revisit(
    tag: &str,
    wanted: BTreeSet<ApplicationKey>,
    each: impl FnMut(product::Application) + Send + 'static,
) {
    install();
    observer::forget();
    let mut state = STATE.lock().expect("validation state");
    tag.clone_into(&mut state.tag);
    state.revisit = Some((wanted, Box::new(each)));
    ENABLED.store(true, Ordering::SeqCst);
}

/// Where past the stack pointer on entry the caller leaves the function room: for its
/// register arguments the home slots of Windows x64 and MIPS O32, unless the debug info
/// places a parameter in the caller's frame there, and what Go's function data gives; on
/// 64-bit PowerPC for the condition and link registers and for the table pointer, which the
/// stub of a call to another module saves.
fn spills(ir: &FunctionIr) -> Option<(i64, i64)> {
    use vlk_types::types::Convention;
    match ir.declaration.convention {
        Convention::Win64 => Some((8, 40)),
        Convention::Elfv2 => Some((8, 32)),
        Convention::O32 if ir.declaration.stack_params.is_empty() => Some((0, 16)),
        _ => ir.frame.stack_spills,
    }
}

/// The bytes past the stack pointer on entry that hold the function's stack arguments.
fn own_arguments(ir: &FunctionIr) -> Option<(i64, i64)> {
    let start = ir
        .declaration
        .stack_params
        .iter()
        .map(|param| param.offset)
        .min()?;
    let end = ir.declaration.stack_params.iter().map(|param| {
        param
            .offset
            .saturating_add(i64::try_from(param.size).unwrap_or(i64::MAX))
    });
    end.max().filter(|&end| start < end).map(|end| (start, end))
}

/// The low bits of the returned value the return type keeps, and whether it is a signed
/// integer; none for `void`.
fn returned(ir: &FunctionIr) -> Option<(u32, bool)> {
    match &ir.declaration.ret_type {
        vlk_types::types::CType::Void => None,
        other => Some(
            other
                .integer()
                .map_or((64, false), |(bits, signed)| (bits.min(64), signed)),
        ),
    }
}

/// Stops recording and returns what was recorded.
///
/// # Panics
///
/// When a thread recording before panicked.
pub fn take() -> Recorded {
    ENABLED.store(false, Ordering::SeqCst);
    let recorded = collect();
    let mut state = STATE.lock().expect("validation state");
    state.seen.clear();
    state.revisit = None;
    recorded
}

/// What was recorded since the last [`take`] or call of this, while
/// recording goes on: for checking a large binary a function at a time
/// rather than holding every query of it.
///
/// # Panics
///
/// When a thread recording before panicked.
pub fn collect() -> Recorded {
    let mut state = STATE.lock().expect("validation state");
    Recorded {
        obligations: std::mem::take(&mut state.obligations),
        skipped: std::mem::take(&mut state.skipped),
        repeats: std::mem::take(&mut state.repeats),
        unchanged: std::mem::take(&mut state.unchanged),
        unchecked: std::mem::take(&mut state.unchecked),
        fingerprints: std::mem::take(&mut state.fingerprints),
        facts: std::mem::take(&mut state.facts),
    }
}

fn install() {
    let _ = vlk_analysis::observer::OBSERVER.set(&observer::Observer);
}

pub(crate) fn enabled() -> bool {
    ENABLED.load(Ordering::Relaxed)
}

fn skip(site: &'static str, application: ApplicationKey, reason: String) {
    let mut state = STATE.lock().expect("validation state");
    *state.skipped.entry((site, reason)).or_default() += 1;
    state.unchecked.insert(application);
}

/// What the whole-function check reads of a function besides its blocks, each side
/// from its own function.
#[derive(PartialEq, Hash)]
struct Meaning<'f> {
    isa: vlk_base::target::Isa,
    big_endian: bool,
    convention: vlk_types::types::Convention,
    landing_pads: &'f [(u64, Vec<(u64, u64)>)],
    entry_alignment: Option<vlk_types::types::EntryAlignment>,
    entry_extensions: &'f BTreeMap<RegisterIndex, vlk_types::types::Extension>,
    result_extensions: &'f vlk_ir::ir::ResultExtensions,
    parameters: BTreeSet<RegisterIndex>,
    variadic: bool,
    spills: Option<(i64, i64)>,
    own_arguments: Option<(i64, i64)>,
    returned: Option<(u32, bool)>,
}

impl<'f> Meaning<'f> {
    fn of(ir: &'f FunctionIr) -> Self {
        Self {
            isa: ir.isa,
            big_endian: ir.big_endian,
            convention: ir.declaration.convention,
            landing_pads: &ir.code.landing_pads,
            entry_alignment: ir.frame.entry_alignment,
            entry_extensions: &ir.declaration.entry_extensions,
            result_extensions: &ir.calls.result_extensions,
            parameters: ir
                .declaration
                .params
                .iter()
                .map(|param| param.index)
                .collect(),
            variadic: ir.declaration.variadic,
            spills: spills(ir),
            own_arguments: own_arguments(ir),
            returned: returned(ir),
        }
    }

    /// What a pass changed that the check takes as one fact of both sides.
    fn unmodeled(&self, after: &Self) -> Option<&'static str> {
        if (self.isa, self.big_endian) != (after.isa, after.big_endian) {
            Some("the pass changed the function's architecture or byte order")
        } else if self.convention != after.convention {
            Some("the pass changed the function's convention")
        } else if self.landing_pads != after.landing_pads {
            Some("the pass changed where exceptions unwind to")
        } else if (
            self.entry_alignment,
            self.entry_extensions,
            self.result_extensions,
            self.spills,
        ) != (
            after.entry_alignment,
            after.entry_extensions,
            after.result_extensions,
            after.spills,
        ) {
            Some("the pass changed what the function takes of its callers or callees")
        } else {
            None
        }
    }
}

fn fingerprint(before: &FunctionIr, after: &FunctionIr) -> u64 {
    let mut hasher = std::hash::DefaultHasher::new();
    for ir in [before, after] {
        for block in &ir.code.blocks {
            (block.start, &block.stmts).hash(&mut hasher);
        }
        Meaning::of(ir).hash(&mut hasher);
    }
    hasher.finish()
}

fn same_blocks(before: &[vlk_ir::ir::Block], after: &[vlk_ir::ir::Block]) -> bool {
    before.len() == after.len()
        && before
            .iter()
            .zip(after)
            .all(|(before, after)| before.start == after.start && before.stmts == after.stmts)
}

/// `ir` with each operation on an argument list in the statements it stands for, when it
/// has one.
fn plain(ir: &FunctionIr) -> Option<FunctionIr> {
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    if !stmts.any(|stmt| vlk_ir::ir::va_list::expansion(stmt, ir.big_endian).is_some()) {
        return None;
    }
    let mut plain = ir.clone();
    vlk_ir::ir::va_list::expand(&mut plain.code.blocks, ir.big_endian);
    Some(plain)
}

fn changed(before: &FunctionIr, after: &FunctionIr) -> bool {
    let (expanded_before, expanded_after) = (plain(before), plain(after));
    differ(
        expanded_before.as_ref().unwrap_or(before),
        expanded_after.as_ref().unwrap_or(after),
    )
}

fn differ(before: &FunctionIr, after: &FunctionIr) -> bool {
    !same_blocks(&before.code.blocks, &after.code.blocks)
        || Meaning::of(before) != Meaning::of(after)
}

/// Of the arguments `positions` gives for each callee, those that calls in `ir` read from a
/// vector register, with that register.
fn single_arguments(
    ir: &FunctionIr,
    positions: &BTreeMap<u64, Vec<usize>>,
) -> BTreeMap<u64, BTreeSet<(usize, RegisterIndex)>> {
    let mut found: BTreeMap<u64, BTreeSet<(usize, RegisterIndex)>> = BTreeMap::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let Some(vlk_ir::ir::Call {
            target: Some(target),
            args: Some(args),
            ..
        }) = stmt.call()
        else {
            continue;
        };
        for &position in positions.get(target).into_iter().flatten() {
            if let Some(&Expr::Reg { index, width: 64 }) = args.get(position)
                && vlk_arch::arch::vector_half(ir.isa, index) == Some(false)
            {
                found.entry(*target).or_default().insert((position, index));
            }
        }
    }
    found
}

/// What the `va_arg` instructions of a rewrite read and give, which the statements they stand
/// for no longer tell.
struct VariableArguments {
    /// The registers `va_arg` gives the rewritten side for the arguments it reads: those the
    /// original has nowhere.
    registers: BTreeSet<RegisterIndex>,
    list_fields: Vec<(Expr, u8)>,
}

impl VariableArguments {
    fn of(before: &FunctionIr, after: &FunctionIr) -> Self {
        let mut list_fields = Vec::new();
        for stmt in [before, after]
            .into_iter()
            .flat_map(|ir| &ir.code.blocks)
            .flat_map(|block| &block.stmts)
        {
            if let StmtKind::Machine {
                instruction: vlk_ir::ir::MachineInstruction::VaArg(arg),
                inputs,
                ..
            } = &stmt.kind
                && let Some(list) = inputs.first()
            {
                for field in arg.fields(list) {
                    if !list_fields.contains(&field) {
                        list_fields.push(field);
                    }
                }
            }
        }
        Self {
            registers: argument_registers(before, after),
            list_fields,
        }
    }
}

fn argument_registers(before: &FunctionIr, after: &FunctionIr) -> BTreeSet<RegisterIndex> {
    let mut taken: BTreeSet<RegisterIndex> = after
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Machine {
                instruction: vlk_ir::ir::MachineInstruction::VaArg(_),
                outputs,
                ..
            } => Some(outputs),
            _ => None,
        })
        .flatten()
        .map(|output| output.index)
        .collect();
    for stmt in before.code.blocks.iter().flat_map(|block| &block.stmts) {
        for written in vlk_ir::ir::visit::statement_writes(stmt) {
            taken.remove(&written);
        }
    }
    taken
}

/// Records an obligation for each statement the pass `site` rewrote in
/// place: `before` is the function it was given, `ir` what it left.
fn applied(
    site: &'static str,
    index: usize,
    before: FunctionIr,
    ir: &FunctionIr,
    callees: &vlk_analysis::observer::Callees,
) {
    let variable_arguments = VariableArguments::of(&before, ir);
    let before = plain(&before).unwrap_or(before);
    let expanded = plain(ir);
    let ir = expanded.as_ref().unwrap_or(ir);
    let reads = constant_reads(before.code.blocks.iter().chain(&ir.code.blocks));
    constants::with(&reads, || {
        let application = ApplicationKey {
            function: before.addr,
            index,
        };
        record(
            site,
            application,
            before,
            ir,
            callees,
            variable_arguments,
            &reads,
        );
    });
}

/// What a function's callers may see of its registers where it returns, as [`boundary`] finds
/// it over the binary.
#[derive(Default)]
struct Boundary {
    returns: boundary::Returned,
    /// The low bits its callers read of its result registers; none without a caller that
    /// reads one.
    read: Option<boundary::Wanted>,
    /// Its calls print its result as a word below zeros.
    word: bool,
    /// The register each place of the value it returns stands for.
    places: Vec<Option<RegisterIndex>>,
}

/// The registers of the result every return of `ir` hands back, which are compared by their
/// place in it: a pass may name them anew.
fn result_registers(ir: &FunctionIr, places: &[Option<RegisterIndex>]) -> BTreeSet<RegisterIndex> {
    let returned = ir
        .code
        .blocks
        .iter()
        .filter_map(|block| match &block.stmts.last()?.kind {
            StmtKind::Ret { value, .. } => Some(boundary::returned_values(value).len()),
            _ => None,
        })
        .min()
        .unwrap_or(0);
    places
        .iter()
        .take(returned)
        .flatten()
        .copied()
        .chain(ir.declaration.convention.results().first().copied())
        .collect()
}

/// The registers compared at each return, with the low bits compared.
fn compared(
    original: &FunctionIr,
    boundary: &Boundary,
) -> BTreeMap<RegisterIndex, (u32, product::Compared)> {
    let results = result_registers(original, &boundary.places);
    let left = boundary.returns.left.iter();
    let unnamed = left.filter(|(register, _)| !results.contains(register));
    let returns = unnamed.map(|(&register, left)| {
        let compared = match left {
            _ if original.declaration.convention.go_frame_pointer() == Some(register) => {
                product::Compared::FramePointer
            }
            boundary::Return::Changed => product::Compared::Changed,
            boundary::Return::Unfollowed => product::Compared::Unfollowed,
        };
        (register, (64, compared))
    });
    boundary
        .read
        .iter()
        .flatten()
        .filter(|(register, _)| !results.contains(register))
        .map(|(&register, read)| {
            let compared = if read.sure {
                product::Compared::Read
            } else {
                product::Compared::MayRead
            };
            (register, (read.bits, compared))
        })
        .chain(returns)
        .collect()
}

/// What the rewritten side returns: as much as its type keeps, or less where the pass at
/// `site` finds that every return sets only the low part of the register, and clears the rest.
fn kept(site: &str, ir: &FunctionIr) -> Option<(u32, bool)> {
    let whole = returned(ir)?;
    if site != "analysis::typing::apply_partial_return" {
        return Some(whole);
    }
    let returns = ir
        .code
        .blocks
        .iter()
        .filter_map(|block| match &block.stmts.last()?.kind {
            StmtKind::Ret { value, .. } => Some(value),
            _ => None,
        });
    let low = |value: &Expr| match value {
        Expr::Bin {
            op: BinOp::And,
            rhs,
            ..
        } => match **rhs {
            Expr::Const(mask, _) if mask & mask.wrapping_add(1) == 0 => Some(mask.count_ones()),
            _ => None,
        },
        _ => None,
    };
    let bits: Option<Vec<u32>> = returns.map(low).collect();
    let bits = bits.and_then(|bits| bits.into_iter().max());
    // The parts of a register that x86 writes alone.
    let part = bits.filter(|bits| matches!(bits, 8 | 16) && *bits < whole.0);
    Some(part.map_or(whole, |bits| (bits, false)))
}

/// The parameters the convention leaves the high bits of open, by their registers, which the
/// pass at `site` takes to hold what the parameter's type does.
fn typed_parameters(
    site: &str,
    original: &FunctionIr,
) -> BTreeMap<RegisterIndex, vlk_types::types::Extension> {
    if site != "passes::parameters::fold_parameter_copies" {
        return BTreeMap::new();
    }
    let width = vlk_arch::arch::pointer_bits(original.isa);
    let params = original.declaration.params.iter().filter(|param| {
        param.index < vlk_ir::ir::TEMP_BASE
            && !original
                .declaration
                .entry_extensions
                .contains_key(&param.index)
    });
    params
        .filter_map(|param| {
            let (bits, signed) = param.ty.integer()?;
            let bits = u8::try_from(bits).ok().filter(|bits| *bits < width)?;
            let extension = vlk_types::types::Extension {
                bits,
                width,
                signed,
            };
            Some((param.index, extension))
        })
        .collect()
}

/// How the rewritten side returns less than the original, of which it has the bits `kept`.
fn narrowed(
    original: &FunctionIr,
    ir: &FunctionIr,
    kept: Option<(u32, bool)>,
    boundary: &Boundary,
) -> Option<product::Narrowed> {
    let (bits, _) = returned(original)?;
    if kept.is_some_and(|(kept, _)| kept >= bits) {
        return None;
    }
    let declared = [original, ir]
        .into_iter()
        .filter_map(|function| function.declaration.signature.as_ref())
        .any(|declared| declared.ret == ir.declaration.ret_type);
    let primary = original.declaration.convention.results().first();
    // Where the convention has the function extend its result, a caller may read past it.
    let extended = original
        .declaration
        .convention
        .result_extension(&ir.declaration.ret_type)
        .map_or(0, |extension| u32::from(extension.width));
    Some(product::Narrowed {
        bits,
        signed: kept.is_some_and(|(bits, signed)| signed && !(bits == 32 && boundary.word)),
        declared,
        read: boundary.read.as_ref().map(|read| {
            primary
                .and_then(|primary| read.get(primary))
                .map(|read| read.bits)
                .filter(|bits| *bits > extended)
                .unwrap_or(0)
        }),
    })
}

/// Whether `expr` divides by a value not known to be other than zero.
fn may_divide_by_zero(expr: &Expr) -> bool {
    matches!(expr, Expr::Bin { op: BinOp::DivS | BinOp::DivU | BinOp::ModS | BinOp::ModU, rhs, .. }
        if !matches!(rhs.as_ref(), Expr::Const(divisor, _) if *divisor != 0))
        || matches!(expr, Expr::Apply { op: Operation::WideDivide { .. }, args }
            if !matches!(args.last(), Some(Expr::Const(divisor, _)) if *divisor != 0))
        || vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(may_divide_by_zero)
}

/// What the whole-function check reads of the application that made `ir` of `original`.
fn whole(
    (site, application, tag): (&'static str, ApplicationKey, &String),
    (original, ir): (&FunctionIr, &FunctionIr),
    unmodeled: Option<&'static str>,
    callees: &vlk_analysis::observer::Callees,
    constant_reads: &BTreeMap<u64, u8>,
    boundary: &Boundary,
) -> product::Application {
    let (meaning, after_meaning) = (Meaning::of(original), Meaning::of(ir));
    let kept = kept(site, ir);
    let typed = typed_parameters(site, original);
    let entry_extensions = original.declaration.entry_extensions.iter().chain(&typed);
    let entry_extensions = entry_extensions
        .map(|(&register, &extension)| (register, extension))
        .collect();
    let before = &original.code.blocks;
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let named = product::frame::with_named_calls(before, &ir.code.blocks);
    let private_frame = product::private_frame(&named, &original.code.landing_pads, sp);
    let exclusive = before.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(
            &stmt.kind,
            vlk_ir::ir::StmtKind::Machine {
                instruction: vlk_ir::ir::MachineInstruction::ArmCacheZero
                    | vlk_ir::ir::MachineInstruction::ArmExclusive { .. },
                ..
            }
        )
    });
    // A function that never moves its stack pointer has it on entry
    // everywhere, in a landing pad too; one that moves it is followed
    // along its edges, on an architecture with 64-bit addresses and
    // without unwinding.
    let offsets = |function: &FunctionIr| {
        let blocks = &function.code.blocks;
        let moved = blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, sp));
        if !moved {
            Some(
                blocks
                    .iter()
                    .map(|block| vec![Some(0); block.stmts.len()])
                    .collect(),
            )
        } else if vlk_arch::arch::pointer_bytes(function.isa) == 8
            && function.code.landing_pads.is_empty()
        {
            product::frame::stack_offsets(blocks, sp, &[])
        } else {
            None
        }
    };
    let frames = (private_frame.is_some() && !exclusive)
        .then(|| {
            Some(product::Frames {
                before: offsets(original)?,
                after: offsets(ir)?,
            })
        })
        .flatten();
    let stack_entries = [
        (before, &original.code.landing_pads),
        (&ir.code.blocks, &ir.code.landing_pads),
    ]
    .map(|(blocks, landing_pads)| product::frame::stack_entries(blocks, sp, landing_pads));
    let narrow = vlk_arch::arch::pointer_bytes(ir.isa) == 4;
    let frame_addresses = [
        (&*named, &original.code.landing_pads),
        (&ir.code.blocks, &ir.code.landing_pads),
    ]
    .map(|(blocks, landing_pads)| {
        product::frame::partly_followed(blocks, sp, narrow, landing_pads)
    });
    let private_first = private_frame.is_none()
        && frame_addresses[0]
            .as_ref()
            .is_some_and(|entries| product::frame::private_first(&named, entries, sp));
    let scratch_reads = product::scratch_reads(before, &original.code.landing_pads, original.isa);
    let frame_disputed = private_frame.is_none()
        && (!vlk_ir::ir::memory::frame_addresses_escape(before, sp)
            || product::frame::frame_kept(before, sp, narrow));
    // A parameter's index says which registers it enters in, so both sides
    // read one meaning of it.
    let parameters: BTreeSet<RegisterIndex> = meaning
        .parameters
        .union(&after_meaning.parameters)
        .copied()
        .collect();
    let entry_pairs: BTreeMap<RegisterIndex, (RegisterIndex, RegisterIndex)> = parameters
        .iter()
        .filter_map(|&index| {
            let first = index
                .checked_sub(vlk_ir::ir::PARAMETER_BASE)
                .filter(|first| *first < 16)?;
            // The first register holds the high word where
            // memory holds a value's high bytes first.
            let after = original.declaration.convention.register_after(first);
            Some((
                index,
                if original.big_endian {
                    (after, first)
                } else {
                    (first, after)
                },
            ))
        })
        .collect();
    let entry_halves: BTreeMap<RegisterIndex, (RegisterIndex, u32)> = parameters
        .iter()
        .filter_map(|&index| {
            // Two floats share an ARM double register, the even
            // one in its low half.
            use vlk_arch::arch::arm32::D0;
            let single = index
                .checked_sub(vlk_ir::ir::SINGLE_PARAMETER_BASE)
                .filter(|single| *single < 16 && original.isa == vlk_base::target::Isa::Arm32)?;
            Some((index, (D0 + single / 2, 32 * (single % 2))))
        })
        .collect();
    // A caller passes nothing in an argument register the declaration
    // takes no parameter in, unless further arguments go unnamed.
    let taken: BTreeSet<RegisterIndex> = parameters
        .iter()
        .copied()
        .chain(entry_pairs.values().flat_map(|&(low, high)| [low, high]))
        .chain(entry_halves.values().map(|&(register, _)| register))
        .collect();
    let unset_on_entry: BTreeSet<RegisterIndex> =
        if original.declaration.variadic || ir.declaration.variadic {
            BTreeSet::new()
        } else {
            original
                .declaration
                .convention
                .arguments()
                .iter()
                .copied()
                .filter(|register| !taken.contains(register))
                .collect()
        };
    product::Application {
        site,
        tag: tag.clone(),
        index: application,
        before: before.clone().into(),
        after: ir.code.blocks.to_vec(),
        unmodeled,
        other_words: false,
        frame_disputed,
        landing_pads: original.code.landing_pads.clone(),
        spills: spills(original),
        own_arguments: private_frame.and_then(|_| own_arguments(original)),
        unreached: BTreeSet::new(),
        first: None,
        separated: None,
        narrow_stack: (vlk_arch::arch::pointer_bits(original.isa) == 32).then_some(sp),
        big_endian: original.big_endian,
        stack_entries: (sp, stack_entries),
        private_frame,
        unseen_frame: (private_frame.is_none()
            && product::frame_unseen(
                &named,
                &original.code.landing_pads,
                sp,
                original.declaration.convention,
            ))
        .then_some(sp),
        private_first,
        frame_addresses,
        frames,
        convention: original.declaration.convention,
        entry_alignment: original
            .frame
            .entry_alignment
            .map(|alignment| (sp, alignment)),
        narrow_results: callees.narrow_results.iter().copied().collect(),
        single_arguments: single_arguments(original, &callees.single_arguments),
        declared_calls: declared_calls(original, &callees.pointer_arguments),
        passing_by: (callees.joined_arguments.iter())
            .filter(|(_, pairs)| pairs.iter().any(|pair| pair.left_out))
            .map(|((_, at), _)| *at)
            .collect(),
        scratch_reads,
        narrow_registers: vlk_arch::arch::narrow_registers(original.isa)
            .chain(vlk_arch::arch::word_registers(original.isa))
            .filter(|register| !vlk_arch::arch::frame_registers(original.isa).contains(register))
            .collect(),
        entry_pairs,
        entry_halves,
        entry_extensions,
        typed_parameters: typed.into_keys().collect(),
        result_extensions: original.calls.result_extensions.clone(),
        returned: kept.map(|(bits, _)| bits),
        narrowed: narrowed(original, ir, kept, boundary),
        compared: compared(original, boundary),
        addressed_saves: boundary.returns.addressed_saves,
        own_return: boundary.returns.own_return.clone(),
        stack_guard: false,
        faulting_division: ZeroDivisor::of(original.isa) == ZeroDivisor::Faults
            && before
                .iter()
                .chain(&ir.code.blocks)
                .flat_map(|block| &block.stmts)
                .any(|stmt| stmt.operands().into_iter().any(may_divide_by_zero)),
        constant_reads: constant_reads.clone(),
        loaded: LOADED.read().expect("loaded sections").clone(),
        unset_on_entry,
        variable_arguments: BTreeSet::new(),
        list_fields: Vec::new(),
    }
}

/// Has each call of `before` that is declared to pass what `declared` lists pass that and
/// nothing more, which is true of it before the pass too.
fn declare_pointer_calls(before: &mut FunctionIr, declared: &BTreeMap<u64, PointerArguments>) {
    for stmt in (before.code.blocks.iter_mut()).flat_map(|block| &mut block.stmts) {
        let Some(passed) = stmt.at.and_then(|at| declared.get(&at)) else {
            continue;
        };
        let Some(call) = stmt.call_mut() else {
            continue;
        };
        match &mut call.args {
            Some(args) if passed.renamed && args.len() < passed.values.len() => continue,
            Some(args) if passed.renamed => args.truncate(passed.values.len()),
            args => *args = Some(passed.values.clone()),
        }
        call.convention = passed.convention;
        call.floats_named = true;
        call.undecided = false;
        call.result_address_known = call.convention.indirect_result().is_some();
    }
}

/// Whether a call of `convention` may pass nothing in the register before the value of two
/// words that `args` lists at `first`: the value starts at an even word, and the register is
/// the odd one before it. RISC-V aligns only the further arguments of a variadic function,
/// which `args` does not tell from the others.
fn may_leave_out(convention: vlk_types::types::Convention, args: &[Expr], first: usize) -> bool {
    use vlk_types::types::Convention;
    let aligns = matches!(
        convention,
        Convention::Aapcs32 | Convention::O32 | Convention::PowerPc | Convention::Ilp32
    );
    let Some(before) = args.get(..first).filter(|_| aligns) else {
        return false;
    };
    let start = vlk_ir::ir::semantics::aligned_words(before);
    start >= 2 && start.is_multiple_of(2) && start <= convention.arguments().len()
}

/// Has each call of `before` pass the pairs of words that `joined` lists for it as one value,
/// without what is left out before them where its convention may leave that out. Gives where
/// the calls list those values.
fn join_arguments(
    before: &mut FunctionIr,
    joined: &BTreeMap<(u64, u64), Vec<WordPair>>,
) -> argument_words::Joined {
    let high_first = before.big_endian;
    let mut values = argument_words::Joined::new();
    for block in &mut before.code.blocks {
        for stmt in &mut block.stmts {
            let Some(at) = stmt.at else {
                continue;
            };
            let pairs = joined.get(&(block.start, at));
            let Some((pairs, call)) = pairs.zip(stmt.call_mut()) else {
                continue;
            };
            let mut listed = BTreeSet::new();
            let convention = call.convention;
            let Some(args) = &mut call.args else {
                continue;
            };
            for pair in pairs.iter().rev() {
                if pair.left_out && !may_leave_out(convention, args, pair.first) {
                    continue;
                }
                let [Some(first), Some(second)] =
                    [pair.first, pair.first + 1].map(|at| args.get(at).cloned())
                else {
                    continue;
                };
                let value = if high_first {
                    vlk_ir::ir::semantics::join(second, first)
                } else {
                    vlk_ir::ir::semantics::join(first, second)
                };
                let start = pair.first - usize::from(pair.left_out);
                args.splice(start..pair.first + 2, [value]);
                let gone = 1 + usize::from(pair.left_out);
                listed = listed
                    .into_iter()
                    .map(|later: usize| later - gone)
                    .collect();
                listed.insert(start);
            }
            values.insert(at, listed);
        }
    }
    values
}

/// The calls of `ir` that [`declare_pointer_calls`] has pass what `declared` lists.
fn declared_calls(ir: &FunctionIr, declared: &BTreeMap<u64, PointerArguments>) -> BTreeSet<u64> {
    (ir.code.blocks.iter().flat_map(|block| &block.stmts))
        .filter_map(|stmt| {
            let (at, call) = (stmt.at?, stmt.call()?);
            let passed = declared.get(&at)?;
            let listed = call.args.as_ref()?.len() == passed.values.len();
            (listed && !call.undecided).then_some(at)
        })
        .collect()
}

fn record(
    site: &'static str,
    application: ApplicationKey,
    mut before: FunctionIr,
    ir: &FunctionIr,
    callees: &vlk_analysis::observer::Callees,
    variable_arguments: VariableArguments,
    constant_reads: &BTreeMap<u64, u8>,
) {
    let changed = differ(&before, ir);
    let mut other_words = false;
    if changed {
        declare_pointer_calls(&mut before, &callees.pointer_arguments);
        let joined = join_arguments(&mut before, &callees.joined_arguments);
        other_words = argument_words::differ(&before, ir, &joined);
    }
    let guard = (changed && site == stack_guard::SITE)
        .then(|| stack_guard::of(&before, ir))
        .flatten();
    let guarded;
    let ir = if let Some(guard) = &guard {
        stack_guard::keep(&mut before, guard);
        let mut after = ir.clone();
        stack_guard::keep(&mut after, guard);
        guarded = after;
        &guarded
    } else {
        ir
    };
    // The checks see what the architecture does where the IR leaves it
    // open.
    let checked;
    let (original, ir) = if changed && ZeroDivisor::of(ir.isa) != ZeroDivisor::Faults {
        let divided = |mut ir: FunctionIr| {
            ir.code.blocks = zero_divisors(ir.code.blocks.into(), ir.isa).into();
            ir
        };
        checked = divided(ir.clone());
        (divided(before), &checked)
    } else {
        (before, ir)
    };
    let (meaning, after_meaning) = (Meaning::of(&original), Meaning::of(ir));
    let unmodeled = (site == observer::UNREPORTED)
        .then_some("rewritten to print outside a reported pass")
        .or_else(|| meaning.unmodeled(&after_meaning));
    let before = &original.code.blocks;
    let recorded = {
        let mut state = STATE.lock().expect("validation state");
        if changed {
            state
                .fingerprints
                .insert(application, fingerprint(&original, ir));
        }
        let revisiting = state.revisit.is_some();
        let function = application.function;
        boundary::result_places(&original, state.result_places.entry(function).or_default());
        if !revisiting {
            let words = original
                .calls
                .callees
                .iter()
                .filter(|(_, callee)| callee.word);
            state.words.extend(words.map(|(callee, _)| *callee));
        }
        if application.index == 0 && !revisiting {
            state.returns.insert(function, boundary::changed(&original));
            for (callee, read) in boundary::results_read(&original) {
                let known = state.results_read.entry(callee).or_default();
                for (register, read) in read {
                    known.entry(register).or_default().join(read);
                }
            }
        }
        if changed
            && state
                .revisit
                .as_ref()
                .is_some_and(|(wanted, _)| wanted.contains(&application))
        {
            let tag = state.tag.clone();
            let boundary = Boundary {
                returns: state.returns.get(&function).cloned().unwrap_or_default(),
                read: state.results_read.get(&function).cloned(),
                word: state.words.contains(&function),
                places: state
                    .result_places
                    .get(&function)
                    .cloned()
                    .unwrap_or_default(),
            };
            let paired = product::paired(before, &ir.code.blocks, &original.code.landing_pads);
            let sides = paired.map(|paired| {
                let with = |function: &FunctionIr, blocks: Vec<vlk_ir::ir::Block>| {
                    let mut function = function.clone();
                    function.code.blocks = blocks.into();
                    function
                };
                let sides = (with(&original, paired.before), with(ir, paired.after));
                (sides, paired.unreached)
            });
            let (original, ir, unreached) = match &sides {
                Some(((original, ir), unreached)) => (original, ir, unreached.clone()),
                None => (&original, ir, BTreeSet::new()),
            };
            let of = |original: &FunctionIr, ir: &FunctionIr| {
                whole(
                    (site, application, &tag),
                    (original, ir),
                    unmodeled,
                    callees,
                    constant_reads,
                    &boundary,
                )
            };
            let mut whole = of(original, ir);
            // A pass that drops stores to its frame among other changes is
            // checked as one that drops them and one that makes the others.
            let thinned = unreached
                .is_empty()
                .then(|| product::thinned(&whole))
                .flatten();
            if let Some(blocks) = thinned {
                let mut middle = original.clone();
                middle.code.blocks = blocks.into();
                let first = of(original, &middle);
                if product::separable(&first, &ir.code.blocks) {
                    whole = product::Application {
                        first: Some(Box::new(first)),
                        ..of(&middle, ir)
                    };
                }
            }
            whole.other_words = other_words;
            whole.stack_guard = guard.is_some();
            whole.unreached = unreached;
            whole.variable_arguments = variable_arguments.registers;
            whole.list_fields = variable_arguments.list_fields;
            if let Some((_, each)) = &mut state.revisit {
                each(whole);
            }
            return;
        }
        let checked = state.checked.as_ref();
        revisiting || checked.is_some_and(|checked| !checked(function))
    };
    if !changed || recorded {
        return;
    }
    if let Some(reason) = unmodeled {
        skip(site, application, reason.to_owned());
        return;
    }
    if other_words {
        skip(site, application, product::OTHER_WORDS.to_owned());
        return;
    }
    if meaning.returned != after_meaning.returned || same_blocks(before, &ir.code.blocks) {
        skip(
            site,
            application,
            "the function's parameters or result changed".to_owned(),
        );
        return;
    }
    let originals: BTreeMap<u64, &vlk_ir::ir::Block> =
        before.iter().map(|block| (block.start, block)).collect();
    let mut kept = BTreeSet::new();
    for block in &ir.code.blocks {
        let Some(original) = originals.get(&block.start) else {
            skip(site, application, "a block was added".to_owned());
            continue;
        };
        kept.insert(block.start);
        if original.stmts.len() != block.stmts.len()
            || original
                .stmts
                .iter()
                .zip(&block.stmts)
                .any(|(old, new)| shape(old) != shape(new))
        {
            // Statements dropped, added, moved or changed in kind: a
            // statement-by-statement comparison does not apply.
            if original.stmts != block.stmts {
                skip(
                    site,
                    application,
                    "statements were added, removed or changed in kind".to_owned(),
                );
            }
            continue;
        }
        // Each statement may give the value it gave and the block still read a place again.
        let loads = |stmts: &[Stmt]| -> usize {
            let of = |stmt| vlk_ir::ir::visit::statement_loads(stmt).len();
            stmts.iter().map(of).sum()
        };
        if loads(&block.stmts) > loads(&original.stmts) {
            skip(site, application, "loads were added".to_owned());
        }
        let mut state = Block::new((
            u32::from(vlk_arch::arch::pointer_bits(ir.isa)),
            ir.big_endian,
        ));
        for (old, new) in original.stmts.iter().zip(&block.stmts) {
            state.rewrite(site, application, old, new);
            state.advance(new);
        }
    }
    if before.iter().any(|block| !kept.contains(&block.start)) {
        skip(site, application, "a block was removed".to_owned());
    }
    // A block without a branch at its end falls into the next one, so the
    // order of the blocks is part of what the function does.
    let order = |blocks: &[vlk_ir::ir::Block], other: &BTreeSet<u64>| -> Vec<u64> {
        blocks
            .iter()
            .map(|block| block.start)
            .filter(|start| other.contains(start))
            .collect()
    };
    let starts: BTreeSet<u64> = originals.keys().copied().collect();
    if order(before, &kept) != order(&ir.code.blocks, &starts) {
        skip(site, application, "blocks were reordered".to_owned());
    }
}

/// What a division by zero does.
#[derive(Clone, Copy, PartialEq)]
enum ZeroDivisor {
    Faults,
    /// The quotient is zero and the remainder the dividend.
    Zero,
    /// The quotient is all ones and the remainder the dividend.
    AllOnes,
    Undefined,
}

impl ZeroDivisor {
    fn of(isa: vlk_base::target::Isa) -> Self {
        use vlk_base::target::Isa;
        match isa {
            Isa::X86_64 | Isa::I386 | Isa::Wasm32 | Isa::Unsupported => Self::Faults,
            Isa::AArch64 | Isa::Arm32 => Self::Zero,
            Isa::RiscV32 | Isa::RiscV64 => Self::AllOnes,
            Isa::Mips32 | Isa::Mips64 | Isa::PowerPc | Isa::PowerPc64 => Self::Undefined,
        }
    }
}

/// The blocks with what `isa` gives for a zero divisor written out, unless it faults.
fn zero_divisors(
    mut blocks: Vec<vlk_ir::ir::Block>,
    isa: vlk_base::target::Isa,
) -> Vec<vlk_ir::ir::Block> {
    let zero = ZeroDivisor::of(isa);
    if zero != ZeroDivisor::Faults {
        for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            for expr in stmt.operands_mut() {
                guard_divisions(expr, zero);
            }
        }
    }
    blocks
}

fn guard_divisions(expr: &mut Expr, zero: ZeroDivisor) {
    for child in vlk_ir::ir::visit::children_mut(expr) {
        guard_divisions(child, zero);
    }
    let Expr::Bin {
        op,
        width,
        lhs,
        rhs,
        ..
    } = expr
    else {
        return;
    };
    if !matches!(op, BinOp::DivS | BinOp::DivU | BinOp::ModS | BinOp::ModU)
        || matches!(rhs.as_ref(), Expr::Const(divisor, _) if *divisor != 0)
    {
        return;
    }
    // An unsigned division stands whole whatever the width of its instruction, which
    // its operands keep within.
    let width = if op.reads_sign() {
        *width
    } else {
        vlk_ir::ir::semantics::operand_width(lhs, rhs) as u8
    };
    let quotient = matches!(op, BinOp::DivS | BinOp::DivU);
    let value = match zero {
        ZeroDivisor::Faults => return,
        ZeroDivisor::Undefined => Expr::apply(Operation::Undefined, Vec::new()),
        ZeroDivisor::Zero | ZeroDivisor::AllOnes if !quotient => lhs.as_ref().clone().low(width),
        ZeroDivisor::Zero => Expr::number(0),
        ZeroDivisor::AllOnes => Expr::number(mask(u32::from(width))),
    };
    let divisor = rhs.as_ref().clone();
    let division = std::mem::replace(expr, Expr::number(0));
    *expr = Expr::select(Cond::Eq, width, divisor, Expr::number(0), value, division);
}

/// What a statement does, with its expressions taken out: two statements of
/// the same shape differ only in the values they compute.
fn shape(stmt: &Stmt) -> Stmt {
    let mut shaped = stmt.clone();
    for expr in shaped.operands_mut() {
        *expr = Expr::number(0);
    }
    if let StmtKind::Brif { cond, width, .. } = &mut shaped.kind {
        (*cond, *width) = (Cond::Eq, 64);
    }
    shaped.with_origin(None)
}

/// The size in bytes up to which the term of an expression is written without naming
/// parts of it. A load writes its address once for each byte, so that the term of a
/// load from a loaded address grows by that factor with each level.
const WRITTEN_WHOLE: usize = 1 << 16;

/// About how many bytes the term of `expr` takes.
fn written_size(expr: &Expr) -> usize {
    let parts: Vec<usize> = vlk_ir::ir::visit::children(expr)
        .into_iter()
        .map(written_size)
        .collect();
    size_from_parts(expr, &parts)
}

/// About how many bytes the term of `expr` takes when those of its children take `parts`.
fn size_from_parts(expr: &Expr, parts: &[usize]) -> usize {
    let sum = parts
        .iter()
        .fold(32usize, |sum, part| sum.saturating_add(*part));
    match expr {
        Expr::Load { width, .. } => sum.saturating_mul(usize::from(*width)),
        // The comparison is written again in the condition of being defined.
        Expr::Select(_) | Expr::Apply { .. } => sum.saturating_mul(2),
        _ => sum,
    }
}

/// Whether `expr` divides, and so may be undefined.
fn divides(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Bin {
            op: BinOp::DivU | BinOp::DivS | BinOp::ModU | BinOp::ModS,
            ..
        }
    ) || vlk_ir::ir::visit::children(expr).into_iter().any(divides)
}

/// What a statement makes observable: values at the bits it keeps, or the
/// truth of the condition it branches on.
enum Effect<'s> {
    Bits(&'s Expr, u32),
    Truth((Cond, u8), &'s Expr, &'s Expr),
}

fn effects(stmt: &Stmt, pointer_bits: u32) -> Vec<Effect<'_>> {
    match &stmt.kind {
        StmtKind::Assign { dest, value, .. } => vec![Effect::Bits(value, u32::from(dest.width))],
        StmtKind::Store {
            addr, value, width, ..
        } => vec![
            Effect::Bits(addr, pointer_bits),
            Effect::Bits(value, u32::from(*width) * 8),
        ],
        StmtKind::Brif {
            cond,
            width,
            lhs,
            rhs,
            ..
        } => vec![Effect::Truth((*cond, *width), lhs, rhs)],
        _ => stmt
            .operands()
            .into_iter()
            .map(|expr| Effect::Bits(expr, 64))
            .collect(),
    }
}

fn unmodeled(expr: &Expr) -> Option<Operation> {
    if let Expr::Apply { op, .. } = expr
        && !modeled(*op)
    {
        return Some(*op);
    }
    vlk_ir::ir::visit::children(expr)
        .into_iter()
        .find_map(unmodeled)
}

/// Whether equal registers and memory give `expr` one value: it applies no undefined value,
/// and no operation that reads memory its operands do not say.
fn determined(expr: &Expr) -> bool {
    !matches!(
        expr,
        Expr::Apply {
            op: Operation::Undefined | Operation::String(_),
            ..
        }
    ) && vlk_ir::ir::visit::children(expr)
        .into_iter()
        .all(determined)
}

pub(crate) fn modeled(op: Operation) -> bool {
    match op {
        Operation::Lanes(..)
        | Operation::FloatAdd(_)
        | Operation::FloatSub(_)
        | Operation::FloatMul(_)
        | Operation::FloatDiv(_)
        | Operation::FloatSqrt(_)
        | Operation::FloatNegate(_)
        | Operation::FloatNegateNumber(_)
        | Operation::FloatAbs(_)
        | Operation::FloatMulAdd(_)
        | Operation::FloatScale(_)
        | Operation::FloatExtreme { .. }
        | Operation::FloatChoice { .. }
        | Operation::FloatExponent(_)
        | Operation::FloatSignificand { .. }
        | Operation::FloatFixup(_)
        | Operation::ReciprocalStep { .. }
        | Operation::FloatEqual(_)
        | Operation::FloatLess(_)
        | Operation::FloatLessEqual(_)
        | Operation::FloatUnordered(_)
        | Operation::IntToFloat { .. }
        | Operation::FloatToInt { .. }
        | Operation::FloatRound(..)
        | Operation::Rounded { .. }
        | Operation::FloatConvert { .. }
        | Operation::InterleaveLow(_)
        | Operation::InterleaveHigh(_)
        | Operation::Widen { .. }
        | Operation::Narrow(_)
        | Operation::SignBits(_)
        | Operation::SumLanes(_)
        | Operation::Pack { .. }
        | Operation::SumLanesLong { .. }
        | Operation::CountLeadingZeros(_)
        | Operation::CountTrailingZeros(_)
        | Operation::PopCount(_)
        | Operation::ReverseBits(_)
        | Operation::Permute { .. }
        | Operation::Lookup { .. }
        | Operation::Gf2Affine(_)
        | Operation::Compress { .. }
        | Operation::Expand { .. }
        | Operation::LaneMask(_)
        | Operation::SumAbsoluteDifferences
        | Operation::HalfToFloat { .. }
        | Operation::FloatToHalf(_)
        | Operation::ExtendSignificand { .. }
        | Operation::ExtendTop(_)
        | Operation::RoundExtended(_)
        | Operation::FloatQuiet(_)
        | Operation::ReciprocalEstimate { .. } => true,
        Operation::Extended(op) => !matches!(
            op,
            ExtendedOp::Significand(_) | ExtendedOp::Top(_) | ExtendedOp::RemainderStatus { .. }
        ),
        Operation::MultiplyAddPairs
        | Operation::Results
        | Operation::LongDouble
        | Operation::VaList
        | Operation::VaListAddress
        | Operation::String(_)
        | Operation::Undefined
        | Operation::Crc32 { .. }
        | Operation::GatherBits
        | Operation::ScatterBits
        | Operation::FromDecimal
        | Operation::ToDecimal
        | Operation::Aes { .. }
        | Operation::Sha1 { .. }
        | Operation::Sha256 { .. }
        | Operation::CompareStrings(_)
        | Operation::QuadAdd { .. }
        | Operation::WideDivide { .. } => false,
    }
}

pub(crate) fn registers_read(expr: &Expr, out: &mut BTreeSet<RegisterIndex>) {
    vlk_ir::ir::visit::for_each_expr_read(expr, &mut |register| {
        out.insert(register);
    });
}

const BITS: Sort = Sort::Bits(64);
const MEMORY: Sort = Sort::Memory;

/// An operation the solver does not model, applied to its arguments.
struct Applied {
    op: Operation,
    args: Vec<Term>,
}

struct Definition {
    name: Term,
    body: Term,
}

/// What some terms refer to, through the definitions.
struct Reached {
    definitions: BTreeSet<usize>,
    /// The symbols no statement determines, by their names.
    free: BTreeMap<Rc<str>, Term>,
    /// Whether they need the bit-counting function.
    counts: bool,
}

#[derive(Default)]
struct Script {
    terms: Rc<Terms>,
    definitions: Vec<Definition>,
    named: FxHashMap<Term, usize>,
    /// The definitions by their bodies, so that a term defined again is the definition it
    /// repeats.
    bodies: FxHashMap<Term, usize>,
    /// Symbols no statement determines.
    free: FxHashSet<Term>,
    /// Functions of bit-vectors standing for operations the solver does not
    /// model, with the number of arguments each takes.
    functions: BTreeMap<String, usize>,
    /// The definitions that apply one of them.
    applied: BTreeMap<usize, Applied>,
    /// Bodies the Horn clauses take for definitions instead of theirs, each equal to the
    /// definition's own in every model.
    horn_bodies: FxHashMap<usize, Term>,
    /// Each definition and width it is read in the low bits of, with the definition
    /// written by what those bits depend on where that differs from it.
    narrowed: FxHashMap<(Term, u32), Option<Term>>,
    normal_forms: FxHashMap<Term, Term>,
    fresh: usize,
    /// What the terms written so far take on trust.
    assumed: BTreeSet<product::Assumption>,
}

impl Script {
    fn trust(&mut self, assumption: product::Assumption) {
        self.assumed.insert(assumption);
    }

    fn define(&mut self, body: Term) -> Term {
        let sort = self.terms.sort(body);
        let body = if sort == MEMORY {
            body
        } else {
            self.normalized(body)
        };
        if let Some(&index) = self.bodies.get(&body) {
            return self.definitions[index].name;
        }
        let name = self.named_anew("d", sort);
        self.bodies.insert(body, self.definitions.len());
        self.named.insert(name, self.definitions.len());
        self.definitions.push(Definition { name, body });
        name
    }

    fn named_anew(&mut self, prefix: &str, sort: Sort) -> Term {
        let name = self.terms.symbol(&format!("{prefix}{}", self.fresh), sort);
        self.fresh += 1;
        name
    }

    fn havoc(&mut self, sort: Sort) -> Term {
        let name = self.named_anew("h", sort);
        self.free.insert(name);
        name
    }

    fn declare(&mut self, name: &str, sort: Sort) -> Term {
        let name = self.terms.symbol(name, sort);
        self.free.insert(name);
        name
    }

    /// `op`, which the solver does not model, applied to `args`: one
    /// function of its arguments, whatever it is, wherever it is applied.
    fn function(&mut self, op: Operation, args: &[Term]) -> Term {
        // The name spells the operation out, so two operations never share
        // one: each character not a letter or digit is escaped.
        let mut name = format!("op{}_", args.len());
        for c in format!("{op:?}").chars() {
            if c.is_ascii_alphanumeric() {
                name.push(c);
            } else {
                write!(name, "_{:02x}", u32::from(c)).expect("writing to a String");
            }
        }
        let defined = self.define(self.terms.function(&name, args, BITS));
        self.functions.insert(name, args.len());
        let index = self.named[&defined];
        self.applied.entry(index).or_insert(Applied {
            op,
            args: args.to_vec(),
        });
        defined
    }

    fn declarations(functions: &BTreeMap<String, usize>) -> String {
        let mut text = String::new();
        for (name, arity) in functions {
            writeln!(
                text,
                "(declare-fun {name} ({}) {BITS})",
                vec![BITS.to_string(); *arity].join(" ")
            )
            .expect("writing to a String");
        }
        text
    }

    /// The address `term` as a base term plus a constant, through the definitions and what
    /// keeps its low `pointer_bits` bits: two addresses with one base are of one byte
    /// exactly when their constants are equal.
    fn offset(&self, mut term: Term, pointer_bits: u32) -> (Term, u64) {
        let mut offset = 0u64;
        loop {
            if let Some(&index) = self.named.get(&term) {
                term = self.definitions[index].body;
                continue;
            }
            if pointer_bits == 32
                && let Some(word) = extended_word(&self.terms, term)
            {
                term = word;
                continue;
            }
            let node = self.terms.node(term);
            let (sum, &[base, constant]) = (node.plain(), &*node.args) else {
                return (term, offset & mask(pointer_bits));
            };
            offset = match (sum, self.terms.word(constant)) {
                (Some("bvadd"), Some(constant)) => offset.wrapping_add(constant),
                (Some("bvsub"), Some(constant)) => offset.wrapping_sub(constant),
                _ => return (term, offset & mask(pointer_bits)),
            };
            term = base;
        }
    }

    fn text(&self, term: Term) -> String {
        self.terms.text(term)
    }

    fn query(&self, assertion: Term) -> (String, Vec<String>) {
        let reached = self.reached(&[assertion], false);
        let mut script = String::from(PREAMBLE);
        if reached.counts {
            script.push_str(COUNT8);
        }
        script.push_str(&Self::declarations(&self.functions));
        let mut symbols = Vec::new();
        for (name, &symbol) in &reached.free {
            let sort = self.terms.sort(symbol);
            writeln!(script, "(declare-const {name} {sort})").expect("writing to a String");
            if sort == BITS {
                symbols.push(name.to_string());
            }
        }
        for index in reached.definitions {
            let Definition { name, body } = self.definitions[index];
            let (sort, body) = (self.terms.sort(name), self.text(body));
            writeln!(script, "(define-fun {} () {sort} {body})", self.text(name))
                .expect("writing to a String");
        }
        let held = self.constants_held(&reached.free);
        for assertion in held.into_iter().chain([assertion]) {
            writeln!(script, "(assert {})", self.text(assertion)).expect("writing to a String");
        }
        (script, symbols)
    }

    /// That each memory among `symbols` holds the constant data.
    fn constants_held(&self, symbols: &BTreeMap<Rc<str>, Term>) -> Vec<Term> {
        symbols
            .values()
            .filter(|&&symbol| self.terms.sort(symbol) == MEMORY)
            .filter_map(|&memory| constants::holds(&self.terms, memory))
            .collect()
    }

    /// Gives the Horn clauses `body` for the definition `name`, which must equal it in
    /// every model; a definition keeps the first such body.
    fn horn_body(&mut self, name: Term, body: Term) {
        let index = self.named[&name];
        self.horn_bodies.entry(index).or_insert(body);
    }

    fn body(&self, index: usize, horn: bool) -> Term {
        match self.horn_bodies.get(&index) {
            Some(&body) if horn => body,
            _ => self.definitions[index].body,
        }
    }

    /// What `terms` refer to, through the bodies the Horn clauses take where `horn`.
    fn reached(&self, terms: &[Term], horn: bool) -> Reached {
        let mut reached = Reached {
            definitions: BTreeSet::new(),
            free: BTreeMap::new(),
            counts: false,
        };
        let mut seen = FxHashSet::default();
        let mut work = terms.to_vec();
        while let Some(term) = work.pop() {
            if !seen.insert(term) {
                continue;
            }
            let node = self.terms.node(term);
            if let Op::Symbol(name) = &node.op {
                if let Some(&index) = self.named.get(&term) {
                    reached.definitions.insert(index);
                    work.push(self.body(index, horn));
                } else if self.free.contains(&term) {
                    reached.free.insert(Rc::clone(name), term);
                }
                reached.counts |= **name == *"count8";
            }
            work.extend(&node.args);
        }
        reached
    }

    /// The Horn clause `body => head` over the free symbols, and whether it needs the
    /// bit-counting function. An unmodeled operation's applications are values of their own,
    /// equal where their arguments are, so the solver cannot choose the function; the last
    /// says whether there are any, as those of two clauses may then be of two functions.
    fn clause(&self, body: Term, head: Term) -> (String, bool, bool) {
        let terms = &self.terms;
        let reached = self.reached(&[body, head], true);
        let mut variables: Vec<Term> = reached.free.values().copied().collect();
        let mut premises = self.constants_held(&reached.free);
        let mut applications: Vec<(Term, &Applied)> = Vec::new();
        for &index in &reached.definitions {
            let name = self.definitions[index].name;
            variables.push(name);
            let Some(applied) = self.applied.get(&index) else {
                premises.push(terms.equal(name, self.body(index, true)));
                continue;
            };
            for &(other, known) in &applications {
                if (known.op, known.args.len()) == (applied.op, applied.args.len()) {
                    let same: Vec<Term> = applied
                        .args
                        .iter()
                        .zip(&known.args)
                        .map(|(&a, &b)| terms.equal(a, b))
                        .collect();
                    premises
                        .push(terms.test("=>", &[terms.every(&same), terms.equal(name, other)]));
                }
            }
            applications.push((name, applied));
        }
        premises.push(body);
        let implication = self.text(terms.test("=>", &[terms.test("and", &premises), head]));
        let variables: String = variables
            .into_iter()
            .map(|name| format!("({} {})", self.text(name), terms.sort(name)))
            .collect();
        let clause = if variables.is_empty() {
            format!("(assert {implication})\n")
        } else {
            format!("(assert (forall ({variables}) {implication}))\n")
        };
        (clause, reached.counts, !applications.is_empty())
    }
}

/// The symbolic state of a block after some of its statements: SMT
/// definitions for what they computed, and the register and memory terms
/// the next statement reads.
pub(crate) struct Block {
    script: Script,
    registers: BTreeMap<RegisterIndex, Term>,
    /// After a call, the prefix of the fresh symbols registers read as.
    clobbered: Option<String>,
    memory: Term,
    pointer_bits: u32,
    big_endian: bool,
    defined: Term,
    /// Why the state no longer describes the block, once it does not.
    lost: Option<&'static str>,
}

impl Block {
    pub(crate) fn new((pointer_bits, big_endian): (u32, bool)) -> Self {
        let mut script = Script::default();
        let memory = script.declare("memory", MEMORY);
        let defined = script.terms.boolean(true);
        Self {
            script,
            registers: BTreeMap::new(),
            clobbered: None,
            memory,
            pointer_bits,
            big_endian,
            defined,
            lost: None,
        }
    }

    /// The state after `prefix`, for a pass that rewrites a statement out
    /// of order.
    #[cfg(test)]
    pub(crate) fn after(prefix: &[Stmt]) -> Self {
        let mut block = Self::new((64, false));
        for stmt in prefix {
            block.advance(stmt);
        }
        block
    }

    fn define(&mut self, body: Term) -> Term {
        self.script.define(body)
    }

    fn havoc(&mut self, sort: Sort) -> Term {
        self.script.havoc(sort)
    }

    /// Gives every register `expr` reads a term: its entry value `r{i}`,
    /// or after a call a fresh one.
    fn prepare(&mut self, expr: &Expr) {
        let mut read = BTreeSet::new();
        registers_read(expr, &mut read);
        for index in read {
            if self.registers.contains_key(&index) {
                continue;
            }
            let name = match &self.clobbered {
                Some(prefix) => format!("{prefix}r{index}"),
                None => format!("r{index}"),
            };
            let entry = self.script.declare(&name, BITS);
            self.registers.insert(index, entry);
        }
    }

    fn read(&mut self, expr: &Expr) -> smt::Meaning {
        self.prepare(expr);
        let mut named = Vec::new();
        if written_size(expr) > WRITTEN_WHOLE {
            self.name_parts(expr, &mut named);
        }
        self.written(expr, &named)
    }

    fn written(&mut self, expr: &Expr, named: &[(&Expr, Term)]) -> smt::Meaning {
        let meaning = memory_meaning(
            &self.script.terms,
            expr,
            &self.registers,
            self.memory,
            (self.pointer_bits, self.big_endian),
            &constants::byte,
            named,
        );
        self.script.normal_meaning(meaning)
    }

    /// Gives the largest parts of `expr` that are defined on every input names of their
    /// own in `named`, and returns the size of its term with those names in it.
    fn name_parts<'e>(&mut self, expr: &'e Expr, named: &mut Vec<(&'e Expr, Term)>) -> usize {
        let parts: Vec<usize> = vlk_ir::ir::visit::children(expr)
            .into_iter()
            .map(|part| self.name_parts(part, named))
            .collect();
        let size = size_from_parts(expr, &parts);
        if size <= WRITTEN_WHOLE || divides(expr) {
            return size;
        }
        let term = self.written(expr, named).term;
        let name = self.define(term);
        let size = self.script.text(name).len();
        named.push((expr, name));
        size
    }

    fn assume_defined(&mut self, defined: Term) {
        let terms = &self.script.terms;
        if defined != terms.every(&[]) {
            self.defined = self.define(terms.test("and", &[self.defined, defined]));
        }
    }

    /// Steps past `stmt`, which the next statement of the block follows.
    pub(crate) fn advance(&mut self, stmt: &Stmt) {
        if self.lost.is_some() {
            return;
        }
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                let term = if unmodeled(value).is_some() {
                    self.havoc(BITS)
                } else {
                    let value = self.read(value);
                    self.assume_defined(value.defined);
                    self.define(value.term)
                };
                let term = self.script.terms.low(term, u32::from(dest.width));
                self.registers.insert(dest.index, term);
            }
            StmtKind::Store {
                addr, value, width, ..
            } => {
                if unmodeled(addr).is_some() || unmodeled(value).is_some() {
                    self.memory = self.havoc(MEMORY);
                    return;
                }
                let addr = self.read(addr);
                let value = self.read(value);
                self.assume_defined(addr.defined);
                self.assume_defined(value.defined);
                let address = self.define(addr.term);
                let stored = self.define(value.term);
                let terms = Rc::clone(&self.script.terms);
                let mut memory = self.memory;
                for byte in 0..*width {
                    let first = u32::from(byte) * 8;
                    let place = if self.big_endian {
                        *width - 1 - byte
                    } else {
                        byte
                    };
                    let at = terms.apply("bvadd", &[address, terms.constant(u64::from(place))]);
                    let at = terms.low(at, self.pointer_bits);
                    let value = terms.extract(stored, first + 7, first);
                    let name = terms.symbol("at", BITS);
                    memory = match constants::within(&terms, name) {
                        Some(within) => {
                            let before = self.define(memory);
                            let stored = terms.apply("store", &[before, name, value]);
                            terms.bound(&[(name, at)], terms.choose(within, before, stored))
                        }
                        None => terms.apply("store", &[memory, at, value]),
                    };
                }
                self.memory = self.define(memory);
            }
            StmtKind::Machine { outputs, .. } => {
                for output in outputs {
                    let term = self.havoc(BITS);
                    let term = self.script.terms.low(term, u32::from(output.width));
                    self.registers.insert(output.index, term);
                }
                self.memory = self.havoc(MEMORY);
            }
            StmtKind::Call(_) | StmtKind::Unsupported { .. } => {
                // Any register or memory byte may change.
                let epoch = format!("c{}", self.script.fresh);
                self.script.fresh += 1;
                self.registers.clear();
                self.clobbered = Some(epoch);
                self.memory = self.havoc(MEMORY);
            }
            // Falling through a conditional branch only narrows the states
            // that reach the next statement.
            StmtKind::Brif { .. } | StmtKind::BrifFlags { .. } => {}
            StmtKind::Br { .. }
            | StmtKind::BrIndirect { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Ret { .. }
            | StmtKind::Trap(_)
            | StmtKind::ExceptionReturn => {
                self.lost = Some("a statement after the end of its block")
            }
        }
    }

    /// Records the obligation that `after`, in place of `before` at this
    /// point of the block, does what `before` did.
    pub(crate) fn rewrite(
        &mut self,
        site: &'static str,
        application: ApplicationKey,
        before: &Stmt,
        after: &Stmt,
    ) {
        if !enabled() {
            return;
        }
        if before == after {
            STATE.lock().expect("validation state").unchanged += 1;
            return;
        }
        if let Some(reason) = self.lost {
            skip(site, application, reason.to_owned());
            return;
        }
        // What follows an unchecked rewrite may read what it changed.
        if shape(before) != shape(after) {
            skip(
                site,
                application,
                "the statement changed kind or target".to_owned(),
            );
            self.lost = Some("after a rewrite that was not checked");
            return;
        }
        if let Some(op) = before
            .operands()
            .into_iter()
            .chain(after.operands())
            .find_map(unmodeled)
        {
            skip(site, application, format!("unmodeled {op:?}"));
            self.lost = Some("after a rewrite that was not checked");
            return;
        }
        let terms = Rc::clone(&self.script.terms);
        let mut differences = Vec::new();
        let bits = self.pointer_bits;
        for (old, new) in effects(before, bits).into_iter().zip(effects(after, bits)) {
            let (old, new) = match (old, new) {
                (Effect::Bits(old, bits), Effect::Bits(new, _)) => {
                    let [old, new] = [old, new].map(|value| self.read(value));
                    (
                        smt::Meaning {
                            term: terms.low(old.term, bits),
                            ..old
                        },
                        smt::Meaning {
                            term: terms.low(new.term, bits),
                            ..new
                        },
                    )
                }
                (Effect::Truth(a, a_lhs, a_rhs), Effect::Truth(b, b_lhs, b_rhs)) => {
                    (self.truth(a, a_lhs, a_rhs), self.truth(b, b_lhs, b_rhs))
                }
                _ => unreachable!("statements of one shape have the same effects"),
            };
            if old == new {
                continue;
            }
            let other = terms.not(terms.equal(old.term, new.term));
            differences.push(terms.test(
                "or",
                &[
                    terms.not(terms.equal(old.defined, new.defined)),
                    terms.test("and", &[old.defined, other]),
                ],
            ));
        }
        if differences.is_empty() {
            STATE.lock().expect("validation state").unchanged += 1;
            return;
        }
        let mismatch = terms.test("and", &[self.defined, terms.test("or", &differences)]);
        let (query, symbols) = self.script.query(mismatch);
        let key: Digest = {
            use sha2::Digest as _;
            sha2::Sha256::digest(query.as_bytes()).into()
        };
        let mut state = STATE.lock().expect("validation state");
        if state.seen.insert(key) {
            let tag = state.tag.clone();
            state.obligations.push(Obligation {
                site,
                tag,
                before: format!("{before:?}"),
                after: format!("{after:?}"),
                query,
                symbols,
                application,
                key,
            });
        } else {
            state.repeats.push(Repeat {
                site,
                application,
                key,
            });
        }
    }

    fn truth(&mut self, (cond, width): (Cond, u8), lhs: &Expr, rhs: &Expr) -> smt::Meaning {
        let [a, b] = [lhs, rhs].map(|value| self.read(value));
        let terms = &self.script.terms;
        smt::Meaning {
            term: smt::holds(terms, cond, a.term, b.term, u32::from(width)),
            defined: terms.test("and", &[a.defined, b.defined]),
        }
    }
}

/// The term whose low 32 bits `term` extends.
fn extended_word(terms: &Terms, term: Term) -> Option<Term> {
    let mut extensions = ["zero_extend", "sign_extend"].into_iter();
    let (by, half) = extensions.find_map(|extension| terms.indexed(extension, term))?;
    let (bits, word) = terms.indexed("extract", half)?;
    (*by == [32] && *bits == [31, 0]).then_some(word)
}

const PREAMBLE: &str = "(set-option :produce-models true)\n";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Strategy {
    /// Word-level reasoning, quick for most rewrites.
    WordLevel,
    /// Bits for a SAT solver where the query needs no other theory, which settles sums of
    /// values that are put together from parts.
    Bits,
    /// Word-level reasoning after bounds propagation, which settles address
    /// arithmetic under masks that ranges keep exact.
    Bounded,
    /// Linear integer arithmetic, other operations being any function of their operands.
    /// Only its proofs are taken: a model it finds is left to the other strategies.
    Integer,
}

impl Strategy {
    #[must_use]
    pub fn check(self) -> &'static str {
        match self {
            Self::WordLevel => {
                "(check-sat-using (then simplify solve-eqs (using-params simplify :som true :sort-sums true \
                 :bv-sort-ac true :bv-extract-prop true) reduce-bv-size smt))"
            }
            Self::Bits => "(check-sat-using qfaufbv)",
            Self::Bounded => {
                "(check-sat-using (then simplify solve-eqs propagate-bv-bounds simplify \
                 reduce-bv-size smt))"
            }
            Self::Integer => {
                "(check-sat-using (then simplify solve-eqs propagate-ineqs simplify smt))"
            }
        }
    }

    pub(crate) fn query(self, query: &str) -> Option<std::borrow::Cow<'_, str>> {
        match self {
            Self::Integer => integer::translate(query).map(std::borrow::Cow::Owned),
            _ => Some(std::borrow::Cow::Borrowed(query)),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Answer {
    /// No state tells the two statements apart.
    Proved,
    /// A state that tells them apart, as the solver's model of the symbols.
    Counterexample(String),
    /// The solver gave up, with its reason.
    Unknown(String),
}

/// Answers each obligation with `workers` solver processes, each query
/// bounded by `rlimit` units of solver work rather than by elapsed time and its
/// reply taken from `replies` when kept there,
/// telling `answered` each answer and the seconds it took. Once an
/// obligation of an application is not proved, the application is checked
/// as a whole, so its later obligations are left unanswered; which ones
/// those are depends only on the obligations' order, not on the workers'.
///
/// # Panics
///
/// When the `z3` executable cannot be started or stops answering.
#[must_use]
pub fn solve(
    obligations: &[Obligation],
    workers: usize,
    rlimit: u64,
    strategies: &[Strategy],
    replies: Option<&std::sync::Arc<dyn Replies>>,
    answered: &(dyn Fn(usize, &Answer, f64) + Sync),
) -> Vec<Option<Answer>> {
    let next = AtomicUsize::new(0);
    let answers: Mutex<Vec<Option<Answer>>> = Mutex::new(vec![None; obligations.len()]);
    let first_unproved: Mutex<BTreeMap<ApplicationKey, usize>> = Mutex::new(BTreeMap::new());
    let settled_before = |obligation: &Obligation, index: usize| {
        first_unproved
            .lock()
            .expect("unproved applications")
            .get(&obligation.application)
            .is_some_and(|&first| first < index)
    };
    std::thread::scope(|scope| {
        for _ in 0..workers.max(1) {
            scope.spawn(|| {
                let mut solver = product::Solver::start()
                    .expect("start z3")
                    .keeping(replies.cloned());
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(obligation) = obligations.get(index) else {
                        break;
                    };
                    if settled_before(obligation, index) {
                        continue;
                    }
                    let started = std::time::Instant::now();
                    let mut answer = Answer::Unknown("no strategy".to_owned());
                    for &strategy in strategies {
                        answer = ask(&mut solver, obligation, rlimit, strategy);
                        if !matches!(answer, Answer::Unknown(_)) {
                            break;
                        }
                    }
                    if answer != Answer::Proved {
                        first_unproved
                            .lock()
                            .expect("unproved applications")
                            .entry(obligation.application)
                            .and_modify(|first| *first = (*first).min(index))
                            .or_insert(index);
                    }
                    answered(index, &answer, started.elapsed().as_secs_f64());
                    answers.lock().expect("answers")[index] = Some(answer);
                }
            });
        }
    });
    let mut answers = answers.into_inner().expect("answers");
    for (index, answer) in answers.iter_mut().enumerate() {
        if settled_before(&obligations[index], index) {
            *answer = None;
        }
    }
    answers
}

fn ask(
    solver: &mut product::Solver,
    obligation: &Obligation,
    rlimit: u64,
    strategy: Strategy,
) -> Answer {
    match solver.answer(&obligation.query, rlimit, strategy, &[]) {
        product::Reply::Unsat => Answer::Proved,
        product::Reply::Sat(_) => {
            Answer::Counterexample(solver.model(&obligation.query, &obligation.symbols))
        }
        product::Reply::Unknown(reason) => Answer::Unknown(reason),
    }
}

#[cfg(test)]
mod tests;
