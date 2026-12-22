//! Checks each rewrite as decompilation applies it: the rewritten statement must mean
//! what the original meant, given the statements before it in its block. Nothing is
//! recorded until [`begin`] is called.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::hash::{Hash, Hasher};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

mod integer;
mod narrow;
pub mod objects;
pub mod product;

use super::{Value, condition, constant, low};
use vlk_ir::ir::{BinOp, Cond, Expr, ExtendedOp, FunctionIr, Operation, Stmt};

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
    revisit: None,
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
    /// Applications to hand over whole instead of checking statements: keeping each
    /// application's function before and after until a large function is done would take
    /// gigabytes.
    revisit: Option<(BTreeSet<ApplicationKey>, Sink)>,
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

fn recorded(site: &'static str, ir: &FunctionIr) {
    let fact = Fact {
        site,
        function: ir.addr,
        outcome: objects::check(ir),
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
            && let Expr::Const(address) = addr.as_ref()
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
        for expr in expressions(stmt) {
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

/// Starts recording, naming what is decompiled next in each obligation.
///
/// # Panics
///
/// When a thread recording before panicked.
pub fn begin(tag: &str) {
    install();
    let mut state = STATE.lock().expect("validation state");
    tag.clone_into(&mut state.tag);
    state.revisit = None;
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
    let mut state = STATE.lock().expect("validation state");
    tag.clone_into(&mut state.tag);
    state.revisit = Some((wanted, Box::new(each)));
    ENABLED.store(true, Ordering::SeqCst);
}

/// Where past the stack pointer on entry the caller leaves the function room for its
/// register arguments: the home slots of Windows x64 and MIPS O32, unless the debug info
/// places a parameter in the caller's frame there, and what Go's function data gives.
fn spills(ir: &FunctionIr) -> Option<(i64, i64)> {
    use vlk_types::types::Convention;
    match ir.convention {
        Convention::Win64 => Some((8, 40)),
        Convention::O32 if ir.stack_params.is_empty() => Some((0, 16)),
        _ => ir.stack_spills,
    }
}

/// The low bits of a returned value the function keeps: those its return
/// type keeps, or fewer when every return reads one register at a narrower
/// width, which is the pass's choice of that type; none for `void`.
fn returned(ir: &FunctionIr) -> Option<u32> {
    let typed = match &ir.ret_type {
        vlk_types::types::CType::Void => return None,
        other => other.integer().map_or(64, |(bits, _)| bits.min(64)),
    };
    let mut widths = ir
        .blocks
        .iter()
        .filter_map(|block| match block.stmts.last() {
            Some(vlk_ir::ir::Stmt::Ret { value, .. }) => Some(match value {
                vlk_ir::ir::Expr::Reg { width, .. } => u32::from(*width),
                _ => 64,
            }),
            _ => None,
        });
    let first = widths.next();
    let narrowed = first.filter(|first| widths.all(|width| width == *first));
    Some(narrowed.map_or(typed, |narrowed| narrowed.min(typed)))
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
    let _ = vlk_analysis::passes::VALIDATION.set(vlk_analysis::passes::Validation {
        enabled,
        changed,
        applied,
        recorded,
    });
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
#[derive(Debug, PartialEq)]
struct Meaning<'f> {
    isa: vlk_base::target::Isa,
    big_endian: bool,
    convention: vlk_types::types::Convention,
    landing_pads: &'f [(u64, Vec<(u64, u64)>)],
    entry_alignment: Option<vlk_types::types::EntryAlignment>,
    entry_extensions: &'f BTreeMap<u16, vlk_types::types::Extension>,
    result_extensions: &'f vlk_ir::ir::ResultExtensions,
    parameters: BTreeSet<u16>,
    returned: Option<u32>,
}

impl<'f> Meaning<'f> {
    fn of(ir: &'f FunctionIr) -> Self {
        Self {
            isa: ir.isa,
            big_endian: ir.big_endian,
            convention: ir.convention,
            landing_pads: &ir.landing_pads,
            entry_alignment: ir.entry_alignment,
            entry_extensions: &ir.entry_extensions,
            result_extensions: &ir.result_extensions,
            parameters: ir.params.iter().map(|param| param.index).collect(),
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
        ) != (
            after.entry_alignment,
            after.entry_extensions,
            after.result_extensions,
        ) {
            Some("the pass changed what the function takes of its callers or callees")
        } else {
            None
        }
    }
}

fn fingerprint(before: &FunctionIr, after: &FunctionIr) -> u64 {
    let mut hasher = std::hash::DefaultHasher::new();
    format!(
        "{:?}{:?}{:?}{:?}",
        before.blocks,
        after.blocks,
        Meaning::of(before),
        Meaning::of(after)
    )
    .hash(&mut hasher);
    hasher.finish()
}

/// `ir` with each `va_start` and `va_arg` in the statements it stands for,
/// when it has one.
fn plain(ir: &FunctionIr) -> Option<FunctionIr> {
    let mut stmts = ir.blocks.iter().flat_map(|block| &block.stmts);
    if !stmts.any(|stmt| {
        matches!(
            stmt,
            vlk_ir::ir::Stmt::Machine {
                instruction: vlk_ir::ir::MachineInstruction::VaStart(_)
                    | vlk_ir::ir::MachineInstruction::VaArg(_),
                ..
            }
        )
    }) {
        return None;
    }
    let mut plain = ir.clone();
    vlk_ir::ir::va_list::expand(&mut plain.blocks, ir.big_endian);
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
    format!("{:?}", before.blocks) != format!("{:?}", after.blocks)
        || Meaning::of(before) != Meaning::of(after)
}

/// Why the rewrites of the passes that make a function ready to print are not checked,
/// for those the checks do not relate to the function's meaning.
fn unrelated(site: &str) -> Option<&'static str> {
    match site {
        "passes::signature::physical_float_parameters" => {
            Some("the parameters' relation to the entry state is not stated")
        }
        "passes::signature::call_pointer_types" => {
            Some("the declarations of the called functions changed")
        }
        vlk_analysis::passes::UNREPORTED => Some("rewritten to print outside a reported pass"),
        _ => None,
    }
}

/// Records an obligation for each statement the pass `site` rewrote in
/// place: `before` is the function it was given, `ir` what it left.
fn applied(
    site: &'static str,
    index: usize,
    before: FunctionIr,
    ir: &FunctionIr,
    callees: &vlk_analysis::passes::Callees,
) {
    let before = plain(&before).unwrap_or(before);
    let expanded = plain(ir);
    let ir = expanded.as_ref().unwrap_or(ir);
    let changed = differ(&before, ir);
    // Only a pass that replaces loads by the bytes they read needs them;
    // other checks stay as fast without.
    let reads = if matches!(
        site,
        "analysis::fold_constant_data" | "lift::fold_literals" | "lift::mips32::fold_fixed_entries"
    ) {
        constant_reads(before.blocks.iter().chain(&ir.blocks))
    } else {
        BTreeMap::new()
    };
    super::with_constant_reads(&reads, || {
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
            changed,
            reads.clone(),
        );
    });
}

/// What the whole-function check reads of the application that made `ir` of `original`.
fn whole(
    (site, application, tag): (&'static str, ApplicationKey, &String),
    (original, ir): (&FunctionIr, &FunctionIr),
    unmodeled: Option<&'static str>,
    callees: &vlk_analysis::passes::Callees,
    constant_reads: &BTreeMap<u64, u8>,
) -> product::Application {
    let (meaning, after_meaning) = (Meaning::of(original), Meaning::of(ir));
    let before = &original.blocks;
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let private_frame = product::private_frame(before, &original.landing_pads, sp);
    let exclusive = before.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(
            stmt,
            vlk_ir::ir::Stmt::Machine {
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
        let blocks = &function.blocks;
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
            && function.landing_pads.is_empty()
        {
            vlk_ir::ir::memory::stack_offsets(blocks, sp, &[])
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
        (before, &original.landing_pads),
        (&ir.blocks, &ir.landing_pads),
    ]
    .map(|(blocks, landing_pads)| {
        vlk_ir::ir::memory::stack_offsets(blocks, sp, landing_pads)
            .map(|offsets| {
                offsets
                    .iter()
                    .map(|block| block.first().copied().flatten())
                    .collect()
            })
            .unwrap_or_default()
    });
    let narrow = vlk_arch::arch::pointer_bytes(ir.isa) == 4;
    let frame_addresses =
        [before, &ir.blocks].map(|blocks| vlk_ir::ir::memory::frame_addresses(blocks, sp, narrow));
    let scratch_reads = product::scratch_reads(before, &original.landing_pads, original.isa);
    let frame_disputed = private_frame.is_none()
        && (!vlk_ir::ir::memory::frame_addresses_escape(before, sp)
            || vlk_ir::ir::memory::frame_kept(before, sp, narrow));
    // A parameter's index says which registers it enters in, so both sides
    // read one meaning of it.
    let parameters: BTreeSet<u16> = meaning
        .parameters
        .union(&after_meaning.parameters)
        .copied()
        .collect();
    let entry_pairs: BTreeMap<u16, (u16, u16)> = parameters
        .iter()
        .filter_map(|&index| {
            let first = index
                .checked_sub(vlk_ir::ir::PARAMETER_BASE)
                .filter(|first| *first < 16)?;
            // The first register holds the high word where
            // memory holds a value's high bytes first.
            let after = original.convention.register_after(first);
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
    let entry_halves: BTreeMap<u16, (u16, u32)> = parameters
        .iter()
        .filter_map(|&index| {
            // Two floats share an ARM double register, the even
            // one in its low half.
            use vlk_arch::arch::arm32::D0;
            let single = index
                .checked_sub(vlk_ir::ir::SINGLE_PARAMETER_BASE)
                .filter(|single| *single < 16 && original.isa == vlk_base::target::Isa::Arm32)?;
            Some((index, (D0 + single / 2, 32 * u32::from(single % 2))))
        })
        .collect();
    // A caller passes nothing in an argument register the declaration
    // takes no parameter in, unless further arguments go unnamed.
    let taken: BTreeSet<u16> = parameters
        .iter()
        .copied()
        .chain(entry_pairs.values().flat_map(|&(low, high)| [low, high]))
        .chain(entry_halves.values().map(|&(register, _)| register))
        .collect();
    let unset_on_entry: BTreeSet<u16> = if original.variadic || ir.variadic {
        BTreeSet::new()
    } else {
        original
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
        before: before.clone(),
        after: ir.blocks.clone(),
        unmodeled,
        result_narrowed: after_meaning.returned < meaning.returned,
        frame_disputed,
        landing_pads: original.landing_pads.clone(),
        spills: spills(original),
        unreached: BTreeSet::new(),
        first: None,
        separated: None,
        narrow_stack: (pointer_bits(original.isa) == 32).then_some(sp),
        big_endian: original.big_endian,
        stack_entries: (sp, stack_entries),
        private_frame,
        frame_addresses,
        frames,
        convention: original.convention,
        entry_alignment: original.entry_alignment.map(|alignment| (sp, alignment)),
        narrow_results: callees.narrow_results.iter().copied().collect(),
        without_result_address: callees.without_result_address.iter().copied().collect(),
        scratch_reads,
        narrow_registers: vlk_arch::arch::narrow_registers(original.isa)
            .chain(vlk_arch::arch::word_registers(original.isa))
            .filter(|register| !vlk_arch::arch::frame_registers(original.isa).contains(register))
            .collect(),
        entry_pairs,
        entry_halves,
        entry_extensions: original.entry_extensions.clone(),
        result_extensions: original.result_extensions.clone(),
        // The bits the original returns, of those the rewritten one still
        // returns.
        returned: meaning.returned.min(after_meaning.returned),
        constant_reads: constant_reads.clone(),
        loaded: LOADED.read().expect("loaded sections").clone(),
        unset_on_entry,
    }
}

fn record(
    site: &'static str,
    application: ApplicationKey,
    before: FunctionIr,
    ir: &FunctionIr,
    callees: &vlk_analysis::passes::Callees,
    changed: bool,
    constant_reads: BTreeMap<u64, u8>,
) {
    // The checks see what the architecture does where the IR leaves it
    // open.
    let checked;
    let (original, ir) = if changed && !divisions_fault(ir.isa) {
        checked = FunctionIr {
            blocks: zero_divisors(ir.blocks.clone(), ir.isa),
            ..ir.clone()
        };
        let blocks = zero_divisors(before.blocks, before.isa);
        (FunctionIr { blocks, ..before }, &checked)
    } else {
        (before, ir)
    };
    let (meaning, after_meaning) = (Meaning::of(&original), Meaning::of(ir));
    let unmodeled = unrelated(site).or_else(|| meaning.unmodeled(&after_meaning));
    let before = &original.blocks;
    let revisiting = {
        let mut state = STATE.lock().expect("validation state");
        if changed {
            state
                .fingerprints
                .insert(application, fingerprint(&original, ir));
        }
        let revisiting = state.revisit.is_some();
        if changed
            && state
                .revisit
                .as_ref()
                .is_some_and(|(wanted, _)| wanted.contains(&application))
        {
            let tag = state.tag.clone();
            let paired = product::paired(before, &ir.blocks, &original.landing_pads);
            let sides = paired.map(|paired| {
                let with = |function: &FunctionIr, blocks| FunctionIr {
                    blocks,
                    ..function.clone()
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
                    &constant_reads,
                )
            };
            let mut whole = of(original, ir);
            // A pass that drops callee saves or overwritten stores among other changes is
            // checked as one that drops them and one that makes the others.
            let thinned = unreached
                .is_empty()
                .then(|| product::thinned(&whole))
                .flatten();
            if let Some(blocks) = thinned {
                let middle = FunctionIr {
                    blocks,
                    ..original.clone()
                };
                whole = product::Application {
                    first: Some(Box::new(of(original, &middle))),
                    ..of(&middle, ir)
                };
            }
            whole.unreached = unreached;
            if let Some((_, each)) = &mut state.revisit {
                each(whole);
            }
            return;
        }
        revisiting
    };
    if !changed || revisiting {
        return;
    }
    if let Some(reason) = unmodeled {
        skip(site, application, reason.to_owned());
        return;
    }
    if format!("{before:?}") == format!("{:?}", ir.blocks) {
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
    for block in &ir.blocks {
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
            if format!("{:?}", original.stmts) != format!("{:?}", block.stmts) {
                skip(
                    site,
                    application,
                    "statements were added, removed or changed in kind".to_owned(),
                );
            }
            continue;
        }
        let mut state = Block::new((pointer_bits(ir.isa), ir.big_endian));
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
    if order(before, &kept) != order(&ir.blocks, &starts) {
        skip(site, application, "blocks were reordered".to_owned());
    }
}

fn divisions_fault(isa: vlk_base::target::Isa) -> bool {
    matches!(
        isa,
        vlk_base::target::Isa::X86_64
            | vlk_base::target::Isa::I386
            | vlk_base::target::Isa::Unsupported
    )
}

/// A zero divisor gives zero for a quotient on `AArch64` and ARM, all ones on RISC-V,
/// the dividend for a remainder on those three, and any value on MIPS.
fn zero_divisors(
    mut blocks: Vec<vlk_ir::ir::Block>,
    isa: vlk_base::target::Isa,
) -> Vec<vlk_ir::ir::Block> {
    for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for expr in expressions_mut(stmt) {
            guard_divisions(expr, isa);
        }
    }
    blocks
}

fn guard_divisions(expr: &mut Expr, isa: vlk_base::target::Isa) {
    for child in vlk_ir::ir::visit::children_mut(expr) {
        guard_divisions(child, isa);
    }
    let Expr::Bin { op, lhs, rhs } = expr else {
        return;
    };
    if !matches!(op, BinOp::DivS | BinOp::DivU | BinOp::ModS | BinOp::ModU)
        || matches!(rhs.as_ref(), Expr::Const(divisor) if *divisor != 0)
    {
        return;
    }
    let quotient = matches!(op, BinOp::DivS | BinOp::DivU);
    let value = match isa {
        vlk_base::target::Isa::Mips32
        | vlk_base::target::Isa::Mips64
        | vlk_base::target::Isa::PowerPc
        | vlk_base::target::Isa::PowerPc64 => Expr::apply(Operation::Undefined, Vec::new()),
        _ if !quotient => lhs.as_ref().clone(),
        vlk_base::target::Isa::RiscV64 => Expr::Const(vlk_ir::ir::semantics::mask(
            vlk_ir::ir::semantics::operand_width(lhs, rhs),
        )),
        _ => Expr::Const(0),
    };
    let divisor = rhs.as_ref().clone();
    let division = std::mem::replace(expr, Expr::Const(0));
    *expr = Expr::Select {
        cond: Cond::Eq,
        lhs: Box::new(divisor),
        rhs: Box::new(Expr::Const(0)),
        then: Box::new(value),
        els: Box::new(division),
    };
}

/// What a statement does, with its expressions taken out: two statements of
/// the same shape differ only in the values they compute.
fn shape(stmt: &Stmt) -> String {
    let mut shaped = stmt.clone();
    for expr in expressions_mut(&mut shaped) {
        *expr = Expr::Const(0);
    }
    if let Stmt::Brif { cond, .. } = &mut shaped {
        *cond = Cond::Eq;
    }
    format!("{:?}", shaped.with_origin(None))
}

fn expressions_mut(stmt: &mut Stmt) -> Vec<&mut Expr> {
    match stmt {
        Stmt::Assign { value, .. } | Stmt::Ret { value, .. } => vec![value],
        Stmt::Store { addr, value, .. } => vec![addr, value],
        Stmt::Brif { lhs, rhs, .. } => vec![lhs, rhs],
        Stmt::BrIndirect { target, .. } => vec![target],
        Stmt::Switch { index, .. } => vec![index],
        Stmt::Call { through, args, .. } => through
            .iter_mut()
            .chain(args.iter_mut().flatten())
            .collect(),
        Stmt::Machine { inputs, .. } => inputs.iter_mut().collect(),
        Stmt::BrifFlags { .. }
        | Stmt::Br { .. }
        | Stmt::Unsupported { .. }
        | Stmt::Trap { .. }
        | Stmt::ExceptionReturn { .. } => Vec::new(),
    }
}

fn expressions(stmt: &Stmt) -> Vec<&Expr> {
    match stmt {
        Stmt::Assign { value, .. } | Stmt::Ret { value, .. } => vec![value],
        Stmt::Store { addr, value, .. } => vec![addr, value],
        Stmt::Brif { lhs, rhs, .. } => vec![lhs, rhs],
        Stmt::BrIndirect { target, .. } => vec![target],
        Stmt::Switch { index, .. } => vec![index],
        Stmt::Call { through, args, .. } => through.iter().chain(args.iter().flatten()).collect(),
        Stmt::Machine { inputs, .. } => inputs.iter().collect(),
        Stmt::BrifFlags { .. }
        | Stmt::Br { .. }
        | Stmt::Unsupported { .. }
        | Stmt::Trap { .. }
        | Stmt::ExceptionReturn { .. } => Vec::new(),
    }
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
        Expr::Select { .. } | Expr::Apply { .. } => sum.saturating_mul(2),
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

fn pointer_bits(isa: vlk_base::target::Isa) -> u32 {
    u32::from(vlk_arch::arch::pointer_bytes(isa)) * 8
}

/// What a statement makes observable: values at the bits it keeps, or the
/// truth of the condition it branches on.
enum Effect<'s> {
    Bits(&'s Expr, u32),
    Truth(Cond, &'s Expr, &'s Expr),
}

fn effects(stmt: &Stmt, pointer_bits: u32) -> Vec<Effect<'_>> {
    match stmt {
        Stmt::Assign { dest, value, .. } => vec![Effect::Bits(value, u32::from(dest.width))],
        Stmt::Store {
            addr, value, width, ..
        } => vec![
            Effect::Bits(addr, pointer_bits),
            Effect::Bits(value, u32::from(*width) * 8),
        ],
        Stmt::Brif { cond, lhs, rhs, .. } => vec![Effect::Truth(*cond, lhs, rhs)],
        _ => expressions(stmt)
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

pub(super) fn modeled(op: Operation) -> bool {
    match op {
        Operation::Lanes(..)
        | Operation::FloatAdd(_)
        | Operation::FloatSub(_)
        | Operation::FloatMul(_)
        | Operation::FloatDiv(_)
        | Operation::FloatSqrt(_)
        | Operation::FloatNegate(_)
        | Operation::FloatAbs(_)
        | Operation::FloatMulAdd(_)
        | Operation::FloatEqual(_)
        | Operation::FloatLess(_)
        | Operation::FloatLessEqual(_)
        | Operation::FloatUnordered(_)
        | Operation::IntToFloat { .. }
        | Operation::FloatToInt { .. }
        | Operation::FloatRound(..)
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
        | Operation::Gf2Affine(_)
        | Operation::Compress { .. }
        | Operation::LaneMask(_)
        | Operation::SumAbsoluteDifferences
        | Operation::HalfToFloat(_)
        | Operation::FloatToHalf(_)
        | Operation::ExtendSignificand(_)
        | Operation::ExtendTop(_)
        | Operation::RoundExtended(_)
        | Operation::FloatQuiet(_)
        | Operation::ReciprocalEstimate { .. } => true,
        Operation::Extended(op) => !matches!(op, ExtendedOp::Significand(_) | ExtendedOp::Top(_)),
        Operation::MultiplyAddPairs
        | Operation::Results
        | Operation::LongDouble(_)
        | Operation::VaList
        | Operation::Undefined
        | Operation::Crc32 { .. }
        | Operation::Aes { .. }
        | Operation::WideDivide { .. } => false,
    }
}

pub(super) fn registers_read(expr: &Expr, out: &mut BTreeSet<u16>) {
    if let Expr::Reg { index, .. } = expr {
        out.insert(*index);
    }
    for child in vlk_ir::ir::visit::children(expr) {
        registers_read(child, out);
    }
}

const BITS: &str = "(_ BitVec 64)";
const MEMORY: &str = "(Array (_ BitVec 64) (_ BitVec 8))";

#[derive(Default)]
struct Script {
    definitions: Vec<(String, &'static str, String)>,
    named: BTreeMap<String, usize>,
    /// Symbols no statement determines, with their sorts.
    free: BTreeMap<String, &'static str>,
    /// Functions of bit-vectors standing for operations the solver does not
    /// model, with the number of arguments each takes.
    functions: BTreeMap<String, usize>,
    /// The definitions that apply one of them, with the function and the
    /// arguments.
    applied: BTreeMap<usize, (String, Vec<String>)>,
    /// The definitions by a digest of their sort and body, so that a term
    /// defined again is the definition it repeats.
    bodies: rustc_hash::FxHashMap<u64, Vec<usize>>,
    /// Bodies the Horn clauses take for definitions instead of theirs, each equal to the
    /// definition's own in every model.
    horn_bodies: rustc_hash::FxHashMap<usize, String>,
    /// Each definition and width it is read in the low bits of, with the definition
    /// written by what those bits depend on where that differs from it.
    narrowed: rustc_hash::FxHashMap<(String, u32), Option<String>>,
    /// Each body normalized so far with its normal form, none for one already normal. The
    /// names in a body keep their definitions, so its normal form stays what it was.
    normal_forms: rustc_hash::FxHashMap<String, Option<String>>,
    fresh: usize,
}

impl Script {
    fn define(&mut self, sort: &'static str, body: String) -> String {
        let body = if sort == MEMORY {
            body
        } else {
            self.normalized(body)
        };
        let digest = {
            let mut hasher = rustc_hash::FxHasher::default();
            (sort, &body).hash(&mut hasher);
            hasher.finish()
        };
        let same = self.bodies.entry(digest).or_default();
        if let Some(&index) = same.iter().find(|&&index| {
            let (_, defined_sort, defined) = &self.definitions[index];
            *defined_sort == sort && *defined == body
        }) {
            return self.definitions[index].0.clone();
        }
        same.push(self.definitions.len());
        let name = format!("d{}", self.fresh);
        self.fresh += 1;
        self.named.insert(name.clone(), self.definitions.len());
        self.definitions.push((name.clone(), sort, body));
        name
    }

    fn havoc(&mut self, sort: &'static str) -> String {
        let name = format!("h{}", self.fresh);
        self.fresh += 1;
        self.free.insert(name.clone(), sort);
        name
    }

    fn declare(&mut self, name: &str, sort: &'static str) {
        self.free.insert(name.to_owned(), sort);
    }

    /// `op`, which the solver does not model, applied to `args`: one
    /// function of its arguments, whatever it is, wherever it is applied.
    fn function(&mut self, op: Operation, args: &[String]) -> String {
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
        self.functions.insert(name.clone(), args.len());
        let body = if args.is_empty() {
            name.clone()
        } else {
            format!("({name} {})", args.join(" "))
        };
        let defined = self.define(BITS, body);
        let index = self.named[&defined];
        self.applied.entry(index).or_insert((name, args.to_vec()));
        defined
    }

    fn declarations(functions: &BTreeMap<String, usize>) -> String {
        let mut text = String::new();
        for (name, arity) in functions {
            writeln!(
                text,
                "(declare-fun {name} ({}) {BITS})",
                vec![BITS; *arity].join(" ")
            )
            .expect("writing to a String");
        }
        text
    }

    /// The address `term` as a base term plus a constant, through the definitions and what
    /// keeps its low `pointer_bits` bits: two addresses with one base are of one byte
    /// exactly when their constants are equal.
    fn offset<'a>(&'a self, mut term: &'a str, pointer_bits: u32) -> (&'a str, u64) {
        let mut offset = 0u64;
        loop {
            if let Some(&index) = self.named.get(term)
                && self.definitions[index].1 == BITS
            {
                term = &self.definitions[index].2;
                continue;
            }
            if pointer_bits == 32
                && let Some(word) = extended_word(term)
            {
                term = word;
                continue;
            }
            let Some((op, base, constant)) = constant_operand(term) else {
                return (term, offset & vlk_ir::ir::semantics::mask(pointer_bits));
            };
            offset = match op {
                "bvadd" => offset.wrapping_add(constant),
                _ => offset.wrapping_sub(constant),
            };
            term = base;
        }
    }

    fn query(&self, assertion: &str) -> (String, Vec<String>) {
        let (needed, free) = self.needed(&[assertion]);
        let mut script = String::from(PREAMBLE);
        if self.counts(&needed, &[assertion], false) {
            script.push_str(COUNT8);
        }
        script.push_str(&Self::declarations(&self.functions));
        let mut symbols = Vec::new();
        for name in &free {
            let sort = self.free[*name];
            writeln!(script, "(declare-const {name} {sort})").expect("writing to a String");
            if sort == BITS {
                symbols.push((*name).to_owned());
            }
        }
        for index in needed {
            let (name, sort, body) = &self.definitions[index];
            writeln!(script, "(define-fun {name} () {sort} {body})").expect("writing to a String");
        }
        for name in &free {
            if self.free[*name] == MEMORY
                && let Some(held) = super::holds_constant_data(name)
            {
                writeln!(script, "(assert {held})").expect("writing to a String");
            }
        }
        writeln!(script, "(assert {assertion})").expect("writing to a String");
        (script, symbols)
    }

    /// The definitions `texts` use, directly or through other definitions,
    /// and the free symbols among what they all read.
    /// Gives the Horn clauses `body` for the definition `name`, which must equal it in
    /// every model; a definition keeps the first such body.
    fn horn_body(&mut self, name: &str, body: String) {
        let index = self.named[name];
        self.horn_bodies.entry(index).or_insert(body);
    }

    fn body(&self, index: usize, horn: bool) -> &str {
        match self.horn_bodies.get(&index) {
            Some(body) if horn => body,
            _ => &self.definitions[index].2,
        }
    }

    fn needed<'a>(&'a self, texts: &[&'a str]) -> (BTreeSet<usize>, BTreeSet<&'a str>) {
        self.reached(texts, false)
    }

    /// The definitions and free symbols `texts` refer to, through the bodies the Horn
    /// clauses take where `horn`.
    fn reached<'a>(
        &'a self,
        texts: &[&'a str],
        horn: bool,
    ) -> (BTreeSet<usize>, BTreeSet<&'a str>) {
        let mut needed = BTreeSet::new();
        let mut free = BTreeSet::new();
        let mut work = texts.to_vec();
        while let Some(text) = work.pop() {
            for token in tokens(text) {
                if let Some(&index) = self.named.get(token) {
                    if needed.insert(index) {
                        work.push(self.body(index, horn));
                    }
                } else if self.free.contains_key(token) {
                    free.insert(token);
                }
            }
        }
        (needed, free)
    }

    fn counts(&self, needed: &BTreeSet<usize>, texts: &[&str], horn: bool) -> bool {
        texts.iter().any(|text| text.contains("count8"))
            || needed
                .iter()
                .any(|&index| self.body(index, horn).contains("count8"))
    }

    /// The Horn clause `body => head` over the free symbols, and whether it needs the
    /// bit-counting function. An unmodeled operation's applications are values of their own,
    /// equal where their arguments are, so the solver cannot choose the function; the last
    /// says whether there are any, as those of two clauses may then be of two functions.
    fn clause(&self, body: &str, head: &str) -> (String, bool, bool) {
        let (needed, free) = self.reached(&[body, head], true);
        let mut variables = String::new();
        let mut premises = String::new();
        for name in &free {
            write!(variables, "({name} {})", self.free[*name]).expect("writing to a String");
            if self.free[*name] == MEMORY
                && let Some(held) = super::holds_constant_data(name)
            {
                write!(premises, "{held} ").expect("writing to a String");
            }
        }
        let mut applications: Vec<(&str, &str, &[String])> = Vec::new();
        for &index in &needed {
            let (name, sort, _) = &self.definitions[index];
            let body = self.body(index, true);
            write!(variables, "({name} {sort})").expect("writing to a String");
            if let Some((function, args)) = self.applied.get(&index) {
                for &(other, other_function, other_args) in &applications {
                    if other_function == function {
                        let same: Vec<String> = args
                            .iter()
                            .zip(other_args)
                            .map(|(a, b)| format!("(= {a} {b})"))
                            .collect();
                        write!(
                            premises,
                            "(=> (and true {}) (= {name} {other})) ",
                            same.join(" ")
                        )
                        .expect("writing to a String");
                    }
                }
                applications.push((name, function, args));
                continue;
            }
            write!(premises, "(= {name} {body}) ").expect("writing to a String");
        }
        let implication = format!("(=> (and {premises}{body}) {head})");
        let clause = if variables.is_empty() {
            format!("(assert {implication})\n")
        } else {
            format!("(assert (forall ({variables}) {implication}))\n")
        };
        let counts = self.counts(&needed, &[body, head], true);
        (clause, counts, !applications.is_empty())
    }
}

/// The symbolic state of a block after some of its statements: SMT
/// definitions for what they computed, and the register and memory terms
/// the next statement reads.
pub(crate) struct Block {
    script: Script,
    registers: BTreeMap<u16, String>,
    /// After a call, the prefix of the fresh symbols registers read as.
    clobbered: Option<String>,
    memory: String,
    pointer_bits: u32,
    big_endian: bool,
    defined: String,
    /// Why the state no longer describes the block, once it does not.
    lost: Option<&'static str>,
}

impl Block {
    pub(crate) fn new((pointer_bits, big_endian): (u32, bool)) -> Self {
        let mut script = Script::default();
        script.declare("memory", MEMORY);
        Self {
            script,
            registers: BTreeMap::new(),
            clobbered: None,
            memory: "memory".to_owned(),
            pointer_bits,
            big_endian,
            defined: "true".to_owned(),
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

    fn define(&mut self, sort: &'static str, body: String) -> String {
        self.script.define(sort, body)
    }

    fn havoc(&mut self, sort: &'static str) -> String {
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
            self.script.declare(&name, BITS);
            self.registers.insert(index, name);
        }
    }

    fn read(&mut self, expr: &Expr) -> Value {
        self.prepare(expr);
        let mut named = Vec::new();
        if written_size(expr) > WRITTEN_WHOLE {
            self.name_parts(expr, &mut named);
        }
        self.written(expr, &named)
    }

    fn written(&mut self, expr: &Expr, named: &[(&Expr, String)]) -> Value {
        let target = (self.pointer_bits, self.big_endian);
        let named: Vec<(&Expr, &str)> = named
            .iter()
            .map(|(part, name)| (*part, name.as_str()))
            .collect();
        let value =
            super::memory_value_resolved(expr, &self.registers, &self.memory, target, &named);
        self.script.normal_value(value)
    }

    /// Gives the largest parts of `expr` that are defined on every input names of their
    /// own in `named`, and returns the size of its term with those names in it.
    fn name_parts<'e>(&mut self, expr: &'e Expr, named: &mut Vec<(&'e Expr, String)>) -> usize {
        let parts: Vec<usize> = vlk_ir::ir::visit::children(expr)
            .into_iter()
            .map(|part| self.name_parts(part, named))
            .collect();
        let size = size_from_parts(expr, &parts);
        if size <= WRITTEN_WHOLE || divides(expr) {
            return size;
        }
        let term = self.written(expr, named).term;
        let name = self.define(BITS, term);
        let size = name.len();
        named.push((expr, name));
        size
    }

    fn assume_defined(&mut self, defined: &str) {
        if defined != "(and true )" {
            let conjunction = format!("(and {} {defined})", self.defined);
            self.defined = self.define("Bool", conjunction);
        }
    }

    /// Steps past `stmt`, which the next statement of the block follows.
    pub(crate) fn advance(&mut self, stmt: &Stmt) {
        if self.lost.is_some() {
            return;
        }
        match stmt {
            Stmt::Assign { dest, value, .. } => {
                let term = if unmodeled(value).is_some() {
                    self.havoc(BITS)
                } else {
                    let value = self.read(value);
                    self.assume_defined(&value.defined);
                    self.define(BITS, value.term)
                };
                self.registers
                    .insert(dest.index, low(&term, u32::from(dest.width)));
            }
            Stmt::Store {
                addr, value, width, ..
            } => {
                if unmodeled(addr).is_some() || unmodeled(value).is_some() {
                    self.memory = self.havoc(MEMORY);
                    return;
                }
                let addr = self.read(addr);
                let value = self.read(value);
                self.assume_defined(&addr.defined);
                self.assume_defined(&value.defined);
                let address = self.define(BITS, addr.term);
                let stored = self.define(BITS, value.term);
                let mut memory = self.memory.clone();
                for byte in 0..*width {
                    let first = u32::from(byte) * 8;
                    let place = if self.big_endian {
                        *width - 1 - byte
                    } else {
                        byte
                    };
                    let at = format!("(bvadd {address} {})", constant(u64::from(place)));
                    let at = super::wrapped(&at, self.pointer_bits);
                    let value = format!("((_ extract {} {first}) {stored})", first + 7);
                    memory = match super::within_constant_data("at") {
                        Some(within) => {
                            let before = self.define(MEMORY, memory);
                            format!(
                                "(let ((at {at})) (ite {within} {before} (store {before} at {value})))"
                            )
                        }
                        None => format!("(store {memory} {at} {value})"),
                    };
                }
                self.memory = self.define(MEMORY, memory);
            }
            Stmt::Machine { outputs, .. } => {
                for output in outputs {
                    let term = self.havoc(BITS);
                    self.registers
                        .insert(output.index, low(&term, u32::from(output.width)));
                }
                self.memory = self.havoc(MEMORY);
            }
            Stmt::Call { .. } | Stmt::Unsupported { .. } => {
                // Any register or memory byte may change.
                let epoch = format!("c{}", self.script.fresh);
                self.script.fresh += 1;
                self.registers.clear();
                self.clobbered = Some(epoch);
                self.memory = self.havoc(MEMORY);
            }
            // Falling through a conditional branch only narrows the states
            // that reach the next statement.
            Stmt::Brif { .. } | Stmt::BrifFlags { .. } => {}
            Stmt::Br { .. }
            | Stmt::BrIndirect { .. }
            | Stmt::Switch { .. }
            | Stmt::Ret { .. }
            | Stmt::Trap { .. }
            | Stmt::ExceptionReturn { .. } => {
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
        let before_text = format!("{before:?}");
        let after_text = format!("{after:?}");
        if before_text == after_text {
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
        if let Some(op) = expressions(before)
            .into_iter()
            .chain(expressions(after))
            .find_map(unmodeled)
        {
            skip(site, application, format!("unmodeled {op:?}"));
            self.lost = Some("after a rewrite that was not checked");
            return;
        }
        let mut differences = Vec::new();
        let bits = self.pointer_bits;
        for (old, new) in effects(before, bits).into_iter().zip(effects(after, bits)) {
            let (old, new) = match (old, new) {
                (Effect::Bits(old, bits), Effect::Bits(new, _)) => {
                    let old = self.read(old);
                    let new = self.read(new);
                    (
                        Value {
                            term: low(&old.term, bits),
                            defined: old.defined,
                        },
                        Value {
                            term: low(&new.term, bits),
                            defined: new.defined,
                        },
                    )
                }
                (Effect::Truth(a, a_lhs, a_rhs), Effect::Truth(b, b_lhs, b_rhs)) => {
                    (self.truth(a, a_lhs, a_rhs), self.truth(b, b_lhs, b_rhs))
                }
                _ => unreachable!("statements of one shape have the same effects"),
            };
            if old.term == new.term && old.defined == new.defined {
                continue;
            }
            differences.push(format!(
                "(or (not (= {} {})) (and {} (not (= {} {}))))",
                old.defined, new.defined, old.defined, old.term, new.term
            ));
        }
        if differences.is_empty() {
            STATE.lock().expect("validation state").unchanged += 1;
            return;
        }
        let mismatch = format!("(and {} (or {}))", self.defined, differences.join(" "));
        let (query, symbols) = self.query(&mismatch);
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
                before: before_text,
                after: after_text,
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

    fn truth(&mut self, cond: Cond, lhs: &Expr, rhs: &Expr) -> Value {
        let a = self.read(lhs);
        let b = self.read(rhs);
        let bits = vlk_ir::ir::semantics::operand_width(lhs, rhs);
        Value {
            term: condition(cond, &a.term, &b.term, bits),
            defined: format!("(and {} {})", a.defined, b.defined),
        }
    }

    fn query(&self, mismatch: &str) -> (String, Vec<String>) {
        self.script.query(mismatch)
    }
}

/// The term whose low 32 bits `term` extends.
fn extended_word(term: &str) -> Option<&str> {
    ["zero", "sign"].iter().find_map(|kind| {
        term.strip_prefix(&format!("((_ {kind}_extend 32) ((_ extract 31 0) "))?
            .strip_suffix("))")
    })
}

/// The operation, the other operand and the constant of `(bvadd t c)` or `(bvsub t c)`,
/// `c` a 64-bit constant and `t` one term.
fn constant_operand(term: &str) -> Option<(&str, &str, u64)> {
    let (op, rest) = term
        .strip_prefix("(bvadd ")
        .map(|rest| ("bvadd", rest))
        .or_else(|| term.strip_prefix("(bvsub ").map(|rest| ("bvsub", rest)))?;
    let (base, constant) = rest.strip_suffix(" 64))")?.rsplit_once(" (_ bv")?;
    let constant = constant.parse().ok()?;
    let mut depth = 0i32;
    for (at, c) in base.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            ' ' if depth == 0 => return None,
            _ => {}
        }
        if depth == 0 && at + 1 < base.len() && c == ')' {
            return None;
        }
    }
    (depth == 0).then_some((op, base, constant))
}

fn tokens(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| c.is_whitespace() || c == '(' || c == ')')
        .filter(|token| !token.is_empty())
}

const PREAMBLE: &str = "(set-option :produce-models true)\n";

/// The number of set bits of a byte, exactly.
const COUNT8: &str = "(define-fun count8 ((x (_ BitVec 8))) (_ BitVec 4) (bvadd \
    ((_ zero_extend 3) ((_ extract 0 0) x)) ((_ zero_extend 3) ((_ extract 1 1) x)) \
    ((_ zero_extend 3) ((_ extract 2 2) x)) ((_ zero_extend 3) ((_ extract 3 3) x)) \
    ((_ zero_extend 3) ((_ extract 4 4) x)) ((_ zero_extend 3) ((_ extract 5 5) x)) \
    ((_ zero_extend 3) ((_ extract 6 6) x)) ((_ zero_extend 3) ((_ extract 7 7) x))))\n";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Strategy {
    /// Word-level reasoning, quick for most rewrites.
    WordLevel,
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
