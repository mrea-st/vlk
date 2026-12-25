//! Summaries settle one strongly connected part of the call graph at a time, callees
//! first, so the result depends neither on query order nor on the thread count.

use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::Instant;

use super::results::left::{Left, left, of_type};
use super::signature::{self, Typing};
use super::size_of;
use crate::lift::lift_shared;
use vlk_base::deadline::passed;
use vlk_base::error::{Error, Result};
use vlk_ir::ir::{Block, Call, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::{
    Arguments, Further, Kinds, ParameterKinds, Program, Returned, Source, Summary,
};
use vlk_types::types::{
    AbiLocation, Convention, Passing, Precision, RegisterClass, Registers, ValueAbi,
};

/// Functions of the Go and Rust runtimes that never return, which the
/// analysis cannot always prove: they throw, panic or exit through code it
/// does not follow. Names match exactly, or by prefix where they end in `*`.
const NORETURN_RUNTIME: &[&str] = &[
    "runtime.throw",
    "runtime.fatal",
    "runtime.fatalthrow",
    "runtime.fatalpanic",
    "runtime.gopanic",
    "runtime.Goexit",
    "runtime.panicdivide",
    "runtime.panicshift",
    "runtime.panicmem*",
    "runtime.panicIndex*",
    "runtime.panicSlice*",
    "runtime.goPanic*",
    "runtime.panicdottype*",
    "runtime.panicnildottype",
    "runtime.panicunsafe*",
    "os.Exit",
    "core::panicking::panic*",
    "core::panicking::assert_failed*",
    "core::option::unwrap_failed",
    "core::option::expect_failed",
    "core::result::unwrap_failed",
    "core::slice::index::slice_*",
    "core::str::slice_error_fail*",
    "alloc::alloc::handle_alloc_error",
    "alloc::raw_vec::capacity_overflow",
    "alloc::raw_vec::handle_error",
    "std::process::abort",
    "std::process::exit",
    "std::panicking::begin_panic*",
    "std::panicking::rust_panic_with_hook",
    "__rustc::rust_panic",
    "std::sys::pal::unix::abort_internal",
];

/// Functions whose code never returns that the caller still sees return:
/// `runtime.mcall` leaves for another stack, and the goroutine resumes past
/// the call when it is scheduled again.
const RETURNING_RUNTIME: &[&str] = &["runtime.mcall"];

fn runtime_noreturn(name: &str) -> bool {
    NORETURN_RUNTIME
        .iter()
        .any(|known| match known.split_once('*') {
            Some((prefix, _)) => name.starts_with(prefix),
            None => name == *known,
        })
}

/// The summary of the function at `addr`, computing it and those of every
/// function it reaches on first use.
pub fn summary(program: &Program, addr: u64) -> Summary {
    let facts = &program.facts().summaries;
    facts.get(addr).unwrap_or_else(|| {
        if let Some(known) = known_runtime_summary(program, addr) {
            facts.insert(addr, known.clone());
            return known;
        }
        if !program.image().functions.contains_key(&addr) {
            let entered =
                of_slot(program, addr).unwrap_or_else(|| summary_for_interior_entry(program, addr));
            facts.insert(addr, entered.clone());
            return entered;
        }
        summarize(program, &[addr], Bodies::Kept, None).expect("no deadline to pass");
        facts.get(addr).unwrap_or_default()
    })
}

/// How many arguments the function at `addr` names where each call tells how many it
/// passes, and else zero.
pub(super) fn counted(program: &Program, addr: u64) -> usize {
    let convention = crate::lift::convention_of(program, addr);
    summary(program, addr)
        .arguments
        .map_or(0, |arguments| arguments.counted(convention))
}

/// The parameter kinds of the function at `addr`. Only the analysis of a
/// caller reads them, so a summary settled for the callers of the function
/// leaves them until asked.
pub fn parameter_kinds(program: &Program, addr: u64) -> ParameterKinds {
    summary(program, addr);
    let facts = program.facts();
    let unanswered = match facts.parameter_kinds.get(addr) {
        Some(Kinds::Known(known)) => return known,
        Some(Kinds::Unknown(unanswered)) => unanswered,
        // A summary known without the body, as of a runtime function or
        // of an entry into the middle of one, names no kinds.
        None => return ParameterKinds::default(),
    };
    let image = program.image();
    let by_name = kinds_by_name(image, addr);
    let kinds = match image.functions.get(&addr) {
        Some(function) if !function.is_import_stub() => {
            // The callees answer as they did when the summary settled.
            let initial = assumed(image, addr, /* cyclic */ false);
            let lookup = |target: u64| {
                if target == addr {
                    initial.clone()
                } else if unanswered.binary_search(&target).is_ok() {
                    Summary::default()
                } else {
                    facts.summaries.get(target).unwrap_or_default()
                }
            };
            body(program, addr, &lookup).map_or(by_name, |mut blocks| {
                name_calls(program, addr, &lookup, &mut blocks);
                let extent = addr..addr.saturating_add(size_of(image, function));
                let signature = recover_signature(
                    program,
                    function,
                    &blocks,
                    &image.landing_pads_of(extent),
                    Typing::Typed,
                    &lookup,
                    facts.summaries.get(addr).unwrap_or_default().float_return != 0,
                );
                merge_kinds(by_name, kinds_of(program, addr, &signature, &blocks))
            })
        }
        _ => by_name,
    };
    facts.parameter_kinds.insert(addr, Kinds::Known(kinds));
    kinds
}

/// Settles the summaries of `roots` and of all they call. Those settled when the
/// deadline passes are kept: each part depends only on parts settled before it.
fn summarize(
    program: &Program,
    roots: &[u64],
    bodies: Bodies,
    deadline: Option<Instant>,
) -> Result<()> {
    let mut runtime = FxHashMap::default();
    let (edges, recursive) = call_graph(program, roots, &mut runtime, bodies, deadline)?;
    let parts = strongly_connected_components(roots, &edges);
    let settled = settle_parts(
        program, &parts, &recursive, &edges, &runtime, bodies, deadline,
    );
    let complete = settled.len() == parts.iter().map(Vec::len).sum::<usize>();
    // Whoever finds a summary finds the kinds that go with it.
    let facts = program.facts();
    facts.parameter_kinds.extend(
        settled
            .iter()
            .map(|(addr, (_, kinds))| (*addr, kinds.clone())),
    );
    facts.summaries.extend(runtime);
    facts.summaries.extend(
        settled
            .into_iter()
            .map(|(addr, (summary, _))| (addr, summary)),
    );
    if complete {
        Ok(())
    } else {
        Err(Error::TimedOut)
    }
}

/// Settles the summaries the analysis of the function at `addr` asks for.
pub(super) fn prepare_callees(
    program: &Program,
    addr: u64,
    deadline: Option<Instant>,
) -> Result<()> {
    if deadline.is_none() {
        return Ok(());
    }
    let summaries = &program.facts().summaries;
    let roots: Vec<u64> = callees(program, addr)
        .0
        .into_iter()
        .filter(|callee| {
            !summaries.contains(*callee) && known_runtime_summary(program, *callee).is_none()
        })
        .collect();
    summarize(program, &roots, Bodies::Kept, deadline)
}

fn known_runtime_summary(program: &Program, addr: u64) -> Option<Summary> {
    let image = program.image();
    if !image.go_code(addr) || image.isa != vlk_base::target::Isa::X86_64 {
        return None;
    }
    let Some(function) = image.functions.get(&addr) else {
        return None;
    };
    let Some(name) = function.name.as_deref() else {
        return None;
    };
    let convention = crate::lift::convention_of(program, addr);
    // Nearly every function calls this one, and from it all of the scheduler is reached: its
    // summary is given for not walking there.
    let (integers, floats, noreturn, narrow_return, stack) = if name == "runtime.morestack_noctxt" {
        let stack = if convention == vlk_types::types::Convention::GoAbi0 {
            let Some(arg_size) = image.go_argument_sizes.get(&addr).copied() else {
                return None;
            };
            let Some(bytes) = arg_size.checked_add(7) else {
                return None;
            };
            let Ok(stack) = usize::try_from(bytes / 8) else {
                return None;
            };
            if stack != 1 {
                return None;
            }
            stack
        } else {
            1
        };
        (0, 0, true, false, stack)
    } else if convention.go_registers() {
        match name {
            "runtime.panicdivide" => (0, 0, true, false, 0),
            _ if runtime_noreturn(name) => {
                let Some(prototype) = super::runtime::declaration(program, addr) else {
                    return None;
                };
                (
                    prototype.fixed(),
                    prototype.floats(),
                    true,
                    prototype.narrow_return(),
                    0,
                )
            }
            _ if name.starts_with("runtime.") => {
                let Some(prototype) = super::runtime::declaration(program, addr) else {
                    return None;
                };
                (
                    prototype.fixed(),
                    prototype.floats(),
                    false,
                    prototype.narrow_return(),
                    0,
                )
            }
            _ => return None,
        }
    } else {
        return None;
    };
    if integers > convention.arguments().len() {
        return None;
    }
    let floats = convention.float_arguments().get(..floats)?;
    let clobbers = if name == "runtime.morestack_noctxt" {
        let mut clobbers = Registers::default();
        clobbers.insert(vlk_arch::arch::x86::RDX);
        clobbers
    } else if noreturn {
        Registers::default()
    } else {
        convention.clobbered().iter().copied().collect()
    };
    Some(Summary {
        arguments: Some(Arc::new(Arguments {
            source: Source::Declared,
            ..Arguments::leading(convention, integers, stack).with_floats(floats)
        })),
        narrow_return,
        clobbers: Some(clobbers),
        noreturn,
        ..Summary::default()
    })
}

pub fn needs_parameter_analysis(program: &Program, addr: u64) -> bool {
    let image = program.image();
    let Some(function) = image.functions.get(&addr) else {
        return false;
    };
    if function.is_import_stub() {
        return false;
    }
    let summary = summary(program, addr);
    // A float argument is printed as the float it is only when the
    // callee's parameter says which.
    if parameter_kinds(program, addr).promoted != Some(false)
        || summary
            .arguments
            .is_some_and(|arguments| takes_float_or_structure(&arguments))
    {
        return true;
    }
    vlk_loader::loader::dwarf::has_promoted_parameters(image, addr)
        || matches!(super::calls::declaration(image, addr), Ok(Some(declaration))
            if declaration.signature.params.iter().any(|(_, ty)| vlk_types::types::promoted_parameter(ty)))
}

/// Whether it takes a float in a register or more than one word at once on the stack.
fn takes_float_or_structure(arguments: &Arguments) -> bool {
    arguments.further.is_some_and(|further| further.floats)
        || arguments
            .pieces()
            .any(|piece| piece.class == Some(RegisterClass::Simd))
        || arguments.values.iter().any(|value| {
            matches!(&value.passing, Passing::Direct(pieces)
                if matches!(pieces[0].location, AbiLocation::Stack(_))
                    && (value.aggregate || pieces.len() > 1))
        })
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Bodies {
    Kept,
    /// Dropped as the summaries settle; what needs one lifts again. Every
    /// function is to be analyzed, so the parameter kinds settle too.
    Dropped,
}

/// Settles the summaries of all functions, those that do not reach each other on
/// different threads.
pub fn prepare(program: &Program, deadline: Option<Instant>, bodies: Bodies) -> Result<()> {
    const TOGETHER: usize = 512;
    let summaries = &program.facts().summaries;
    let functions: Vec<u64> = program.image().functions.keys().copied().collect();
    for chunk in functions.chunks(TOGETHER) {
        passed(deadline)?;
        let mut roots = Vec::new();
        for &addr in chunk {
            if summaries.contains(addr) {
                continue;
            }
            match known_runtime_summary(program, addr) {
                Some(known) => summaries.insert(addr, known),
                None => roots.push(addr),
            }
        }
        if !roots.is_empty() {
            summarize(program, &roots, bodies, deadline)?;
        }
    }
    passed(deadline)
}

/// What a call into the middle of a function, as Go's into its code that
/// zeroes or copies a block, knows of the code from there on: the
/// registers it changes. The rest is left unknown.
fn summary_for_interior_entry(program: &Program, addr: u64) -> Summary {
    let image = program.image();
    let Some((_, function)) = image.functions.range(..addr).next_back() else {
        return Summary::default();
    };
    let Some(end) = function.size.map(|size| function.addr + size) else {
        return Summary::default();
    };
    if addr >= end || function.is_import_stub() {
        return Summary::default();
    }
    // Its own calls are taken as the convention has them.
    let Ok(blocks) = lift_shared(program, addr, end - addr, &|_| Summary::default()) else {
        return Summary::default();
    };
    Summary {
        clobbers: super::clobbers::clobbers(
            &blocks,
            crate::lift::convention_of(program, function.addr),
            vlk_arch::arch::stack_pointer(image.isa),
        ),
        ..Summary::default()
    }
}

/// The functions the function at `addr` calls, whether it calls itself, and the calls
/// it makes into the middle of functions.
fn callees(program: &Program, addr: u64) -> (Vec<u64>, bool, Vec<u64>) {
    let image = program.image();
    let Some(blocks) = body(program, addr, &|_| Summary::default()) else {
        return (Vec::new(), false, Vec::new());
    };
    // The body is seldom kept, and what the callees return is asked of it later.
    if !image.functions[&addr].is_import_stub() {
        program.facts().results_shown.get_or(addr, || {
            Some(Arc::new(super::results::shown_by(image, &blocks)))
        });
    }
    let (mut out, mut interior): (Vec<u64>, Vec<u64>) = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Call(Call {
                target: Some(target),
                ..
            }) => Some(*target),
            _ => None,
        })
        .partition(|target| image.functions.contains_key(target));
    out.sort_unstable();
    out.dedup();
    interior.sort_unstable();
    interior.dedup();
    let calls_itself = out.contains(&addr);
    out.retain(|target| *target != addr);
    (out, calls_itself, interior)
}

#[expect(
    clippy::rc_buffer,
    reason = "Shared blocks retain Vec ownership so an unshared lift can be taken without cloning its blocks."
)]
pub(super) fn body(
    program: &Program,
    addr: u64,
    summaries: crate::lift::Summaries<'_>,
) -> Option<Arc<Vec<Block>>> {
    let image = program.image();
    let Some((size, mut starts)) = lifted_as(image, addr) else {
        return None;
    };
    let lift = |starts: &FxHashSet<u64>| {
        if starts.is_empty() {
            lift_shared(program, addr, size, summaries).ok()
        } else {
            crate::lift::lift_shared_with_targets(program, addr, size, starts, summaries).ok()
        }
    };
    let blocks = lift(&starts)?;
    if !blocks.iter().any(|block| {
        matches!(
            block.stmts.last(),
            Some(Stmt {
                kind: StmtKind::BrIndirect { .. },
                ..
            })
        )
    }) {
        return Some(blocks);
    }
    if let Some(kept) = program.facts().lifts.body(addr)
        && kept.lifts[0].0 == starts
        && kept
            .lifts
            .iter()
            .enumerate()
            .all(|(step, (starts, lifted))| {
                let current = if step == 0 {
                    Some(blocks.clone())
                } else {
                    lift(starts)
                };
                current.is_some_and(|current| std::ptr::eq(Arc::as_ptr(&current), lifted.as_ptr()))
            })
    {
        return Some(kept.blocks.clone());
    }
    // The blocks a jump table reaches read what the function reads too, as
    // its full lift finds them.
    let extent = addr..addr.saturating_add(size);
    let mut lifts = vec![(starts.clone(), Arc::downgrade(&blocks))];
    let (blocks, _) = super::lifted::tables_of(
        program,
        extent,
        &mut starts,
        blocks.as_ref().clone(),
        summaries,
        |starts| {
            let lifted = lift(starts).ok_or(())?;
            lifts.push((starts.clone(), Arc::downgrade(&lifted)));
            Ok::<_, ()>(lifted.as_ref().clone())
        },
    )
    .ok()?;
    let blocks = Arc::new(blocks);
    program.facts().lifts.keep_body(
        addr,
        vlk_program::program::Body {
            lifts,
            blocks: blocks.clone(),
        },
    );
    Some(blocks)
}

pub(super) fn lifted_as(image: &Image, addr: u64) -> Option<(u64, FxHashSet<u64>)> {
    let Some(function) = image.functions.get(&addr) else {
        return None;
    };
    let size = size_of(image, function);
    let extent = addr..addr.saturating_add(size);
    let landing_pads = image.landing_pads_of(extent.clone());
    Some((
        size,
        super::exceptions::exception_starts(&landing_pads, extent),
    ))
}

/// The callees of each function, and the functions that call themselves.
type CallGraph = (FxHashMap<u64, Vec<u64>>, FxHashSet<u64>);

fn call_graph(
    program: &Program,
    roots: &[u64],
    runtime: &mut FxHashMap<u64, Summary>,
    bodies: Bodies,
    deadline: Option<Instant>,
) -> Result<CallGraph> {
    let image = program.image();
    let known = &program.facts().summaries;
    vlk_base::timing::scope!("summary::call_graph");
    let mut edges = FxHashMap::default();
    let mut recursive = FxHashSet::default();
    let mut round = roots.to_vec();
    while !round.is_empty() {
        let found = vlk_base::parallel::map(&round, |addr| {
            passed(deadline)?;
            let found = callees(program, *addr);
            // Only the body of a function that calls nothing is kept: the others are
            // lifted again once their callees are summarized.
            if bodies == Bodies::Dropped
                && (found.1 || !found.0.is_empty())
                && let Some((size, starts)) = lifted_as(image, *addr)
            {
                program.facts().lifts.forget(*addr, size, &starts);
            }
            Ok(found)
        });
        let mut next = Vec::new();
        for (addr, found) in round.into_iter().zip(found) {
            let (callees, calls_itself, interior) = found?;
            if calls_itself {
                recursive.insert(addr);
            }
            // A call into the middle of a function is summarized here as on its own,
            // whatever asked for it before.
            for entry in interior {
                if !known.contains(entry) && !runtime.contains_key(&entry) {
                    runtime.insert(entry, summary_for_interior_entry(program, entry));
                }
            }
            for callee in &callees {
                if !known.contains(*callee)
                    && !runtime.contains_key(callee)
                    && let Some(summary) = known_runtime_summary(program, *callee)
                {
                    runtime.insert(*callee, summary);
                }
            }
            let callees: Vec<u64> = callees
                .into_iter()
                .filter(|callee| !known.contains(*callee) && !runtime.contains_key(callee))
                .collect();
            next.extend(&callees);
            edges.insert(addr, callees);
        }
        next.sort_unstable();
        next.dedup();
        next.retain(|addr| !edges.contains_key(addr));
        round = next;
    }
    Ok((edges, recursive))
}

fn strongly_connected_components(roots: &[u64], edges: &FxHashMap<u64, Vec<u64>>) -> Vec<Vec<u64>> {
    struct Node {
        index: usize,
        low: usize,
        on_stack: bool,
    }
    let mut nodes: FxHashMap<u64, Node> = FxHashMap::default();
    let mut stack: Vec<u64> = Vec::new();
    let mut parts = Vec::new();
    let mut counter = 0;
    let mut walk: Vec<(u64, usize)> = Vec::new();
    let mut enter = |addr: u64,
                     nodes: &mut FxHashMap<u64, Node>,
                     stack: &mut Vec<u64>,
                     walk: &mut Vec<(u64, usize)>| {
        nodes.insert(
            addr,
            Node {
                index: counter,
                low: counter,
                on_stack: true,
            },
        );
        counter += 1;
        stack.push(addr);
        walk.push((addr, 0));
    };
    for &root in roots {
        if nodes.contains_key(&root) {
            continue;
        }
        enter(root, &mut nodes, &mut stack, &mut walk);
        while let Some((addr, next)) = walk.last().copied() {
            if let Some(callee) = edges[&addr].get(next).copied() {
                walk.last_mut().expect("frame").1 += 1;
                match nodes.get(&callee) {
                    None => enter(callee, &mut nodes, &mut stack, &mut walk),
                    Some(node) if node.on_stack => {
                        let index = node.index;
                        let low = &mut nodes.get_mut(&addr).expect("entered").low;
                        *low = (*low).min(index);
                    }
                    Some(_) => {}
                }
                continue;
            }
            walk.pop();
            let (index, low) = {
                let node = &nodes[&addr];
                (node.index, node.low)
            };
            if let Some((parent, _)) = walk.last() {
                let parent_low = &mut nodes.get_mut(parent).expect("entered").low;
                *parent_low = (*parent_low).min(low);
            }
            if low == index {
                let mut part = Vec::new();
                while let Some(member) = stack.pop() {
                    nodes.get_mut(&member).expect("entered").on_stack = false;
                    part.push(member);
                    if member == addr {
                        break;
                    }
                }
                part.sort_unstable();
                parts.push(part);
            }
        }
    }
    parts
}

/// A part reads only its callees' summaries, final by then, so the order the parts go
/// in changes nothing.
fn settle_parts(
    program: &Program,
    parts: &[Vec<u64>],
    recursive: &FxHashSet<u64>,
    edges: &FxHashMap<u64, Vec<u64>>,
    runtime: &FxHashMap<u64, Summary>,
    bodies: Bodies,
    deadline: Option<Instant>,
) -> FxHashMap<u64, (Summary, Kinds)> {
    let image = program.image();
    vlk_base::timing::scope!("summary::settle_parts");
    let part_of: FxHashMap<u64, usize> = parts
        .iter()
        .enumerate()
        .flat_map(|(index, part)| part.iter().map(move |addr| (*addr, index)))
        .collect();
    let mut waiting = vec![0; parts.len()];
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); parts.len()];
    for (index, part) in parts.iter().enumerate() {
        let mut called: Vec<usize> = part
            .iter()
            .flat_map(|addr| &edges[addr])
            .map(|callee| part_of[callee])
            .filter(|callee| *callee != index)
            .collect();
        called.sort_unstable();
        called.dedup();
        waiting[index] = called.len();
        for callee in called {
            dependents[callee].push(index);
        }
    }
    let settled: FxHashMap<u64, OnceLock<(Summary, Kinds)>> = part_of
        .keys()
        .map(|addr| (*addr, OnceLock::new()))
        .collect();
    let outside = |target: u64| {
        settled
            .get(&target)
            .and_then(OnceLock::get)
            .map(|(summary, _)| summary.clone())
            .or_else(|| program.facts().summaries.get(target))
            .or_else(|| runtime.get(&target).cloned())
            .or_else(|| of_slot(program, target))
    };
    let work = |index: usize| {
        let part = &parts[index];
        let cyclic = part.len() > 1 || recursive.contains(&part[0]);
        // The callers of a part given up on are given up on too.
        let Ok(found) = settle(program, part, cyclic, bodies, edges, &outside, deadline) else {
            return;
        };
        for (addr, summary) in found {
            settled[&addr].set(summary).expect("settled once");
        }
        // The summaries are what is kept of a settled part: a body lifted
        // with them is needed again only to decompile the function itself.
        for &addr in part {
            if let Some((size, starts)) = lifted_as(image, addr) {
                match bodies {
                    Bodies::Kept => program.facts().lifts.forget_summarized(addr, size, &starts),
                    Bodies::Dropped => program.facts().lifts.forget(addr, size, &starts),
                }
            }
        }
    };
    let pool = if parts.len() <= 1 {
        None
    } else {
        vlk_base::parallel::pool()
    };
    match pool {
        Some(pool) => {
            let ready: Vec<usize> = (0..parts.len())
                .filter(|&index| waiting[index] == 0)
                .collect();
            let pending = PendingParts {
                waiting: waiting.into_iter().map(AtomicUsize::new).collect(),
                dependents,
                work,
            };
            pool.scope(|scope| {
                let pending = &pending;
                for index in ready {
                    scope.spawn(move |scope| pending.run(scope, index));
                }
            });
        }
        _ => {
            // strongly_connected_components puts every callee before its callers.
            for index in 0..parts.len() {
                work(index);
            }
        }
    }
    settled
        .into_iter()
        .filter_map(|(addr, summary)| Some((addr, summary.into_inner()?)))
        .collect()
}

struct PendingParts<F> {
    waiting: Vec<AtomicUsize>,
    dependents: Vec<Vec<usize>>,
    work: F,
}

impl<F: Fn(usize) + Sync> PendingParts<F> {
    fn run<'scope>(&'scope self, scope: &rayon::Scope<'scope>, mut index: usize) {
        loop {
            (self.work)(index);
            let mut next = None;
            for &dependent in &self.dependents[index] {
                if self.waiting[dependent].fetch_sub(1, Ordering::AcqRel) == 1
                    && let Some(ready) = next.replace(dependent)
                {
                    scope.spawn(move |scope| self.run(scope, ready));
                }
            }
            let Some(ready) = next else { return };
            index = ready;
        }
    }
}

/// A part that is no cycle needs one pass; in a cycle a function is summarized again
/// only when a callee changed. The parameter kinds of a cycle gather over its passes,
/// so they settle with it; elsewhere they do only when every function is summarized.
fn settle(
    program: &Program,
    part: &[u64],
    cyclic: bool,
    bodies: Bodies,
    edges: &FxHashMap<u64, Vec<u64>>,
    outside: &(dyn Fn(u64) -> Option<Summary> + Sync),
    deadline: Option<Instant>,
) -> Result<FxHashMap<u64, (Summary, Kinds)>> {
    passed(deadline)?;
    let image = program.image();
    let word = vlk_arch::arch::pointer_bytes(image.isa);
    if !cyclic {
        let addr = part[0];
        let initial = assumed(image, addr, /* cyclic */ false);
        let unanswered = std::sync::Mutex::new(Vec::new());
        let lookup = |target| {
            if target == addr {
                initial.clone()
            } else {
                outside(target).unwrap_or_else(|| {
                    unanswered.lock().expect("unanswered lock").push(target);
                    Summary::default()
                })
            }
        };
        let (mut found, kinds, seen) = compute(
            program,
            addr,
            &lookup,
            None,
            /* with_clobbers */ true,
            match bodies {
                Bodies::Kept => Typing::Untyped,
                Bodies::Dropped => Typing::Typed,
            },
        );
        let kinds = match kinds {
            Some(found) => Kinds::Known(merge_kinds(kinds_by_name(image, addr), found)),
            None => {
                let mut unanswered = unanswered.into_inner().expect("unanswered lock");
                unanswered.sort_unstable();
                unanswered.dedup();
                Kinds::Unknown(unanswered)
            }
        };
        found = merge(initial, found, crate::lift::convention_of(program, addr));
        if let Some(seen) = seen {
            found.returned = seen
                .left(program, addr, &found)
                .joined(word, |target| outside(target).unwrap_or_default().returned);
            found.writes_only_frame =
                super::constant_spills::writes_only_frame(program, addr, &seen.blocks);
        }
        return Ok(FxHashMap::from_iter([(addr, (found, kinds))]));
    }
    let members: FxHashSet<u64> = part.iter().copied().collect();
    let mut callers: FxHashMap<u64, Vec<u64>> = FxHashMap::default();
    for caller in part {
        for callee in edges.get(caller).into_iter().flatten() {
            if members.contains(callee) {
                callers.entry(*callee).or_default().push(*caller);
            }
        }
        callers.entry(*caller).or_default().push(*caller);
    }
    // Settle register changes before recovering arguments across calls in
    // the cycle, which may preserve argument registers.
    let clobbers = settle_clobbers(program, part, &callers, outside, deadline)?;
    let mut current: FxHashMap<u64, Summary> = part
        .iter()
        .map(|addr| (*addr, assumed(image, *addr, /* cyclic */ true)))
        .collect();
    let mut kinds: FxHashMap<u64, ParameterKinds> = part
        .iter()
        .map(|addr| (*addr, kinds_by_name(image, *addr)))
        .collect();
    // Start from what can only grow: no arguments, and returning unless the name says
    // otherwise. What a pass finds joins what is known, so the work ends.
    let mut pending: Vec<u64> = part.to_vec();
    let mut seen: FxHashMap<u64, CachedSignature> = FxHashMap::default();
    while !pending.is_empty() {
        let found = {
            let lookup = |target: u64| {
                let mut summary = current
                    .get(&target)
                    .cloned()
                    .or_else(|| outside(target))
                    .unwrap_or_default();
                if !image.go_code(target)
                    && image.isa != vlk_base::target::Isa::AArch64
                    && let Some(known) = clobbers.get(&target)
                {
                    summary.clobbers = *known;
                }
                summary
            };
            vlk_base::parallel::map(&pending, |addr| {
                passed(deadline)?;
                Ok(compute(
                    program,
                    *addr,
                    &lookup,
                    seen.get(addr),
                    /* with_clobbers */ false,
                    Typing::Typed,
                ))
            })
        };
        let mut next = Vec::new();
        for (addr, found) in pending.iter().zip(found) {
            let (found, found_kinds, lifted) = found?;
            if let Some(lifted) = lifted {
                seen.insert(*addr, lifted);
            }
            let gathered = kinds.get_mut(addr).expect("a member");
            *gathered = merge_kinds(*gathered, found_kinds.unwrap_or_default());
            let convention = crate::lift::convention_of(program, *addr);
            let merged = merge(current[addr].clone(), found, convention);
            if merged != current[addr] {
                next.extend(callers.get(addr).into_iter().flatten());
            }
            current.insert(*addr, merged);
        }
        next.sort_unstable();
        next.dedup();
        pending = next;
    }
    for (addr, clobbers) in clobbers {
        current.get_mut(&addr).expect("a member").clobbers = clobbers;
    }
    let left: Vec<(u64, Left)> = part
        .iter()
        .filter_map(|addr| Some((*addr, seen.get(addr)?.left(program, *addr, &current[addr]))))
        .collect();
    for (addr, _) in &left {
        current.get_mut(addr).expect("a member").returned = Returned::Never;
    }
    loop {
        let mut settled = true;
        for (addr, left) in &left {
            let known = current[addr].returned;
            let found = known.join(
                left.joined(word, |target| match current.get(&target) {
                    Some(summary) => summary.returned,
                    None => outside(target).unwrap_or_default().returned,
                }),
                word,
            );
            settled &= found == known;
            current.get_mut(addr).expect("a member").returned = found;
        }
        if settled {
            break;
        }
    }
    Ok(current
        .into_iter()
        .map(|(addr, summary)| (addr, (summary, Kinds::Known(kinds[&addr]))))
        .collect())
}

fn assumed(image: &Image, addr: u64, cyclic: bool) -> Summary {
    let named = by_name(image, addr);
    let none = || {
        Arc::new(Arguments {
            values: Vec::new(),
            source: Source::Code,
            read: Some(Registers::default()),
            further: None,
        })
    };
    Summary {
        arguments: named.arguments.clone().or_else(|| cyclic.then(none)),
        narrow_return: true,
        ..named
    }
}

/// A round can only add registers, so the work ends.
fn settle_clobbers(
    program: &Program,
    part: &[u64],
    callers: &FxHashMap<u64, Vec<u64>>,
    outside: &(dyn Fn(u64) -> Option<Summary> + Sync),
    deadline: Option<Instant>,
) -> Result<FxHashMap<u64, Option<Registers>>> {
    let image = program.image();
    // Each function is lifted once, with calls into the cycle returning and passing no
    // arguments; what those calls change is looked up each round.
    let lookup = |target: u64| match part.binary_search(&target) {
        Ok(_) => assumed(image, target, true),
        Err(_) => outside(target).unwrap_or_default(),
    };
    let bodies: FxHashMap<u64, Option<Vec<Block>>> = part
        .iter()
        .copied()
        .zip(vlk_base::parallel::map(part, |addr| {
            passed(deadline)?;
            Ok(own_body(program, *addr, &lookup))
        }))
        .map(|(addr, body)| Ok((addr, body?)))
        .collect::<Result<_>>()?;
    let convention = |addr: u64| crate::lift::convention_of(program, addr);
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    let mut current: FxHashMap<u64, Option<Registers>> = part
        .iter()
        .map(|addr| (*addr, Some(Registers::default())))
        .collect();
    let mut pending: Vec<u64> = part.to_vec();
    while !pending.is_empty() {
        passed(deadline)?;
        let found = {
            let known = |target: u64| current.get(&target).copied();
            vlk_base::parallel::map(&pending, |addr| {
                bodies[addr].as_ref().and_then(|blocks| {
                    super::clobbers::clobbers_knowing(blocks, convention(*addr), sp, &known)
                })
            })
        };
        let mut next = Vec::new();
        for (addr, found) in pending.iter().zip(found) {
            let merged = match (current[addr], found) {
                (Some(a), Some(b)) => Some(a.union(b)),
                _ => None,
            };
            if merged != current[addr] {
                next.extend(callers.get(addr).into_iter().flatten());
            }
            current.insert(*addr, merged);
        }
        next.sort_unstable();
        next.dedup();
        pending = next;
    }
    Ok(current)
}

/// A linkage stub is lifted knowing nothing of its callee, which is in another module.
fn own_body(
    program: &Program,
    addr: u64,
    summaries: crate::lift::Summaries<'_>,
) -> Option<Vec<Block>> {
    let image = program.image();
    let Some(function) = image.functions.get(&addr) else {
        return None;
    };
    if function.is_import_stub() {
        return None;
    }
    let Some(blocks) = body(program, addr, summaries) else {
        return None;
    };
    Some(without_stack_growth(image, addr, &blocks))
}

/// The blocks, less those growing a Go stack, which restart the function
/// with its registers as they came in.
fn without_stack_growth(image: &Image, addr: u64, blocks: &[Block]) -> Vec<Block> {
    let mut blocks = blocks.to_vec();
    if image.go_code(addr) {
        super::go_entry::drop_stack_growth_check(&mut blocks, image);
    }
    blocks
}

fn clobbers_of(program: &Program, addr: u64, blocks: &[Block]) -> Option<Registers> {
    let image = program.image();
    let convention = crate::lift::convention_of(program, addr);
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    if !image.go_code(addr) {
        return super::clobbers::clobbers(blocks, convention, sp);
    }
    super::clobbers::clobbers(&without_stack_growth(image, addr, blocks), convention, sp)
}

fn merge_kinds(current: ParameterKinds, next: ParameterKinds) -> ParameterKinds {
    ParameterKinds {
        promoted: match (current.promoted, next.promoted) {
            (Some(a), Some(b)) => Some(a || b),
            (a, b) => a.or(b),
        },
        pointers: current.pointers | next.pointers,
        strings: current.strings | next.strings,
        wide: current.wide | next.wide,
    }
}

/// The least that holds both: every field only grows from one pass to the next.
fn merge(current: Summary, next: Summary, convention: Convention) -> Summary {
    Summary {
        arguments: match (current.arguments, next.arguments) {
            (Some(a), Some(b)) => Some(Arc::new(
                Arc::unwrap_or_clone(a).join(Arc::unwrap_or_clone(b), convention),
            )),
            (a, b) => a.or(b),
        },
        noreturn: current.noreturn || next.noreturn,
        stack_results: current.stack_results.max(next.stack_results),
        stack_bytes: next.stack_bytes,
        indirect_result: current.indirect_result || next.indirect_result,
        narrow_return: current.narrow_return && next.narrow_return,
        float_return: current.float_return.max(next.float_return),
        clobbers: next.clobbers,
        returned: next.returned,
        writes_only_frame: next.writes_only_frame,
    }
}

pub(crate) fn by_name(image: &Image, addr: u64) -> Summary {
    let Some(function) = image.functions.get(&addr) else {
        return Summary::default();
    };
    let Some(name) = function.name.as_deref() else {
        return Summary::default();
    };
    named(image, name, function.is_import_stub())
}

pub(crate) fn import(image: &Image, name: &str) -> Summary {
    named(image, name, true)
}

/// The summary of the import whose address the slot at `addr` holds.
fn of_slot(program: &Program, addr: u64) -> Option<Summary> {
    let image = program.image();
    let name = image.imports.get(&addr)?;
    (!image.functions.contains_key(&addr))
        .then(|| super::import_arguments::shown(program, addr, import(image, name)))
}

/// Only an import's prototype tells the kinds of parameters by name.
fn kinds_by_name(image: &Image, addr: u64) -> ParameterKinds {
    let prototype = image
        .functions
        .get(&addr)
        .filter(|function| function.is_import_stub())
        .and_then(|function| function.name.as_deref())
        .and_then(|name| vlk_prototypes::prototypes::for_image(name, image));
    ParameterKinds {
        pointers: prototype.map_or(0, vlk_prototypes::prototypes::Prototype::pointers),
        ..ParameterKinds::default()
    }
}

fn named(image: &Image, name: &str, imported: bool) -> Summary {
    let unprefixed = name
        .strip_prefix('_')
        .filter(|_| image.format == vlk_base::target::Format::MachO)
        .unwrap_or(name);
    // C reserves the names that begin with an underscore, so a function of the
    // program that has one is the library's own.
    let library = imported || unprefixed.starts_with('_');
    let noreturn = library && vlk_prototypes::prototypes::never_returns(unprefixed)
        || runtime_noreturn(unprefixed);
    let prototype = imported
        .then(|| vlk_prototypes::prototypes::for_image(name, image))
        .flatten();
    // Where the float ABI has no register for a float, its bits go in an
    // integer register.
    let in_float_register = |ty: &&vlk_types::types::CType| {
        ty.is_sse_float()
            && ty.precision().is_none_or(|precision| {
                image
                    .float_abi
                    .in_registers(u64::from(precision.bits() / 8))
            })
    };
    let arguments = prototype.map(|prototype| {
        let convention = vlk_prototypes::prototypes::i386_import(image, name).map_or(
            Convention::of(image.isa, image.format, false),
            |properties| properties.0,
        );
        if let Some(values) = in_declared_order(image, convention, prototype) {
            return Arc::new(Arguments {
                values,
                source: Source::Declared,
                read: None,
                further: None,
            });
        }
        let singles: Vec<bool> = prototype
            .params
            .iter()
            .filter(in_float_register)
            .map(|ty| ty.held(image.isa, image.float_abi).precision() == Some(Precision::Single))
            .collect();
        let floats = singles.len();
        let integers = prototype.params.len() - floats;
        let float_registers = convention.float_arguments();
        // On i386 those past the registers are words on the stack.
        let i386 = image.isa == vlk_base::target::Isa::I386;
        let in_registers = if i386 {
            integers
        } else {
            integers.min(convention.arguments().len())
        };
        let mut arguments = Arguments::leading(convention, in_registers, 0);
        if !i386 {
            for (slot, width) in stacked(image, convention, prototype).iter().enumerate() {
                arguments.push_stack(convention, slot, &[*width], false);
            }
        }
        // A variadic function may read floating-point arguments its format string asks for.
        let further = prototype.variadic.then_some(Further {
            integers: true,
            floats: true,
        });
        let floats = if prototype.variadic {
            0
        } else {
            floats.min(float_registers.len())
        };
        let mut arguments = arguments.with_floats(&float_registers[..floats]);
        for (register, _) in float_registers
            .iter()
            .zip(singles)
            .filter(|(_, single)| *single)
        {
            arguments.take_single(*register);
        }
        Arc::new(Arguments {
            source: Source::Declared,
            further,
            ..arguments
        })
    });
    Summary {
        arguments,
        noreturn,
        stack_results: [(0, 0); 9],
        stack_bytes: None,
        indirect_result: false,
        narrow_return: prototype.is_some_and(vlk_prototypes::prototypes::Prototype::narrow_return),
        float_return: prototype
            .filter(|prototype| in_float_register(&&prototype.ret))
            .and_then(|prototype| prototype.ret.precision())
            .map_or(0, |precision| precision.bits() / 8),
        // The run-time ABI has it leave the other registers of arguments alone.
        clobbers: (image.isa == vlk_base::target::Isa::Arm32 && name == "__aeabi_read_tp")
            .then(|| [0, 12, 14].into_iter().collect()),
        returned: prototype.map_or(Returned::Unknown, |prototype| of_type(&prototype.ret)),
        writes_only_frame: false,
    }
}

/// The places of the parameters of `prototype` as it declares them, on a target of 64-bit
/// words: elsewhere the pairs of words are placed later.
fn in_declared_order(
    image: &Image,
    convention: Convention,
    prototype: &vlk_prototypes::prototypes::Prototype,
) -> Option<Vec<ValueAbi>> {
    if prototype.variadic || vlk_arch::arch::pointer_bytes(image.isa) != 8 {
        return None;
    }
    let params: Vec<_> = prototype.passed_params().cloned().collect();
    let abi = image.abi(convention);
    let mut values = crate::lift::pairs32::scalar_places(image.isa, abi, &params, None)?.arguments;
    for (value, ty) in values.iter_mut().zip(&params) {
        // The caller leaves the bytes past a short argument undefined. A big-endian one is
        // the last bytes of its word.
        if let Passing::Direct(pieces) = &mut value.passing
            && let [piece] = pieces.as_mut_slice()
            && matches!(piece.location, AbiLocation::Stack(_))
            && !crate::lift::pairs32::high_first(image)
            && let Some((bits, _)) = ty.integer()
        {
            piece.bytes = piece.bytes.min(u64::from(bits.div_ceil(8)));
        }
    }
    values
        .iter()
        .all(|value| matches!(value.passing, Passing::Direct(_)))
        .then_some(values)
}

/// The bytes a caller defines of each word of the stack the scalar parameters of
/// `prototype` take, or none where one word holds two of them or half of one.
fn stacked(
    image: &Image,
    convention: Convention,
    prototype: &vlk_prototypes::prototypes::Prototype,
) -> Vec<u8> {
    let Some(places) = crate::lift::pairs32::scalar_places(
        image.isa,
        image.abi(convention),
        &prototype.params,
        None,
    ) else {
        return Vec::new();
    };
    let words = places
        .stack_bytes()
        .div_ceil(u64::from(vlk_arch::arch::pointer_bytes(image.isa)));
    let pieces =
        places
            .arguments
            .iter()
            .zip(&prototype.params)
            .flat_map(|(value, ty)| match &value.passing {
                Passing::Direct(pieces) => pieces.iter().map(|piece| (piece, ty)).collect(),
                Passing::Indirect { .. } => Vec::new(),
            });
    let stacked: Vec<u8> = pieces
        .filter(|(piece, _)| matches!(piece.location, AbiLocation::Stack(_)))
        .map(|(piece, ty)| {
            let read = ty.integer().map_or(8, |(bits, _)| bits.div_ceil(8) as u8);
            // A short argument of a big-endian target is the last bytes of its word.
            if crate::lift::pairs32::high_first(image) {
                0
            } else {
                read.min(piece.bytes as u8)
            }
        })
        .collect();
    if stacked.len() as u64 == words {
        stacked
    } else {
        Vec::new()
    }
}

struct CachedSignature {
    /// The body as it was lifted and the registers its calls pass on, which decide all
    /// that follows.
    #[allow(
        clippy::rc_buffer,
        reason = "The cache retains the body allocation for pointer identity checks."
    )]
    lifted: Arc<Vec<Block>>,
    unseen: super::import_arguments::Handed,
    #[allow(
        clippy::rc_buffer,
        reason = "The body shares its allocation with the lift where nothing changed it."
    )]
    blocks: Arc<Vec<Block>>,
    signature: Arc<signature::Signature>,
    typing: Typing,
    /// Whether the function returns a float, which its callers may tell.
    float: bool,
}

impl CachedSignature {
    fn left(&self, program: &Program, addr: u64, summary: &Summary) -> Left {
        let function = &program.image().functions[&addr];
        let typed = || match self.typing {
            Typing::Typed => self.signature.params.clone(),
            Typing::Untyped => {
                let extent = addr..addr.saturating_add(size_of(program.image(), function));
                let pads = program.image().landing_pads_of(extent);
                recover_signature(
                    program,
                    function,
                    &self.blocks,
                    &pads,
                    Typing::Typed,
                    &|target| program.facts().summaries.get(target).unwrap_or_default(),
                    self.float,
                )
                .params
            }
        };
        left(
            program,
            function,
            &self.blocks,
            &self.signature,
            typed,
            summary,
        )
    }
}

/// On the 64-bit ARM and RISC-V conventions, a function that never writes the return
/// register and whose callers ignore it returns nothing.
fn recover_signature(
    program: &Program,
    function: &vlk_loader::loader::Function,
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    typing: Typing,
    summaries: crate::lift::Summaries<'_>,
    float: bool,
) -> signature::Signature {
    let recover = |blocks: &[Block]| {
        signature::recover_for(program, function, blocks, landing_pads, typing, summaries)
    };
    let may_return_nothing = matches!(
        crate::lift::convention_of(program, function.addr),
        vlk_types::types::Convention::Aapcs64
            | vlk_types::types::Convention::AppleArm64
            | vlk_types::types::Convention::WindowsArm64
            | vlk_types::types::Convention::Lp64
            | vlk_types::types::Convention::Ilp32
            | vlk_types::types::Convention::PowerPc
            | vlk_types::types::Convention::Elfv2
            | vlk_types::types::Convention::GoArm64
    ) && !blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, vlk_arch::arch::RETURN));
    if !may_return_nothing {
        return recover(blocks);
    }
    let mut returning_nothing = blocks.to_vec();
    super::lifted::set_returns(&mut returning_nothing, &vlk_ir::ir::Expr::number(0));
    let without = recover(&returning_nothing);
    // The first argument left in the integer register is no result beside a float, but
    // where both may be the members of a structure and a caller reads it.
    let convention = crate::lift::convention_of(program, function.addr);
    if float
        && !(convention.mixed_results()
            && super::results::first_integer_read(program, function.addr))
    {
        return without;
    }
    let signature = recover(blocks);
    // Whether the callers read the result is asked only where it decides the
    // signature: answering it lifts them.
    if without != signature && super::results::ignored_by_callers(program, function.addr) {
        without
    } else {
        signature
    }
}

fn argument_count(
    signature: &signature::Signature,
    convention: vlk_types::types::Convention,
    registers: &[u16],
) -> usize {
    // Under o32 a float argument takes the place of general registers, and
    // under n64, ELF v2 and Windows x64 each argument has its place in either kind, so
    // the registers a call reads run up to the last one named.
    if matches!(
        convention,
        vlk_types::types::Convention::O32
            | vlk_types::types::Convention::N64
            | vlk_types::types::Convention::Elfv2
            | vlk_types::types::Convention::Win64
    ) {
        return registers
            .iter()
            .rposition(|register| {
                signature
                    .params
                    .iter()
                    .any(|param| param.index == *register)
            })
            .map_or(0, |last| last + 1);
    }
    signature
        .params
        .iter()
        .filter(|param| registers.contains(&param.index))
        .count()
}

/// The registers and the words of the stack that the declaration of the
/// function at `addr` places its parameters in.
fn declared_places(program: &Program, addr: u64) -> Option<(Registers, usize)> {
    let image = program.image();
    let Some(types) = vlk_loader::loader::dwarf::function_types(image, addr) else {
        return super::runtime::places(program, addr);
    };
    super::typing::declared_places(
        &types,
        image.isa,
        crate::lift::convention_of(program, addr),
        crate::lift::soft_float::float_abi_at(image, addr),
    )
}

pub(crate) fn declared_registers(program: &Program, addr: u64) -> Option<Registers> {
    declared_places(program, addr).map(|(registers, _)| registers)
}

/// The registers in which the declaration of the function at `addr` places a single float
/// that leaves their upper half open.
pub(crate) fn declared_singles(program: &Program, addr: u64) -> Registers {
    let image = program.image();
    if vlk_arch::arch::register_pairs(image.isa) || image.isa.powerpc() {
        return Registers::default();
    }
    let places = vlk_loader::loader::dwarf::function_types(image, addr).and_then(|types| {
        let abi = image.abi(crate::lift::convention_of(program, addr));
        super::abi::places(&types, abi).ok()
    });
    let single = |value: ValueAbi| match value.passing {
        Passing::Direct(pieces) => match pieces.as_slice() {
            [piece] if piece.class == Some(RegisterClass::Simd) && piece.bytes == 4 => {
                match piece.location {
                    AbiLocation::Register(register) => Some(register),
                    AbiLocation::Stack(_) => None,
                }
            }
            _ => None,
        },
        Passing::Indirect { .. } => None,
    };
    let values = places.into_iter().flat_map(|places| places.arguments);
    values.filter_map(single).collect()
}

/// Makes the jumps of `blocks` through pointers calls and lists the parameters the
/// function at `addr` hands on in calls that name none. Returns the calls that show
/// nothing themselves.
#[expect(
    clippy::rc_buffer,
    reason = "Only a body with jumps to name is cloned out of the shared lift."
)]
fn name_calls(
    program: &Program,
    addr: u64,
    summaries: crate::lift::Summaries<'_>,
    blocks: &mut Arc<Vec<Block>>,
) -> super::import_arguments::Handed {
    let jumps = |stmt: &Stmt| matches!(&stmt.kind, StmtKind::BrIndirect { .. });
    if blocks.iter().flat_map(|block| &block.stmts).any(jumps) {
        super::lifted::tail_calls_through_pointers(
            Arc::make_mut(blocks).as_mut_slice(),
            program.image(),
            addr,
        );
    }
    let unseen = super::import_arguments::handed_unseen(program, summaries, blocks);
    if !unseen.is_empty() || super::import_arguments::hands_on(program, blocks) {
        super::import_arguments::hand_on(
            program,
            unseen.clone(),
            Arc::make_mut(blocks).as_mut_slice(),
        );
    }
    let through = |stmt: &Stmt| {
        stmt.call()
            .is_some_and(|call| call.through.is_some() && call.args.is_none())
    };
    if blocks.iter().flat_map(|block| &block.stmts).any(through) {
        super::import_arguments::pass_floats(program, addr, Arc::make_mut(blocks).as_mut_slice());
    }
    unseen
}

fn compute(
    program: &Program,
    addr: u64,
    summaries: crate::lift::Summaries<'_>,
    seen: Option<&CachedSignature>,
    with_clobbers: bool,
    typing: Typing,
) -> (Summary, Option<ParameterKinds>, Option<CachedSignature>) {
    let image = program.image();
    let named = by_name(image, addr);
    let named_kinds = Some(kinds_by_name(image, addr));
    // Without a prototype, only its callers tell what an import returns.
    let outside = || Summary {
        float_return: named
            .arguments
            .is_none()
            .then(|| super::x87_result::taken_by_callers(program, addr))
            .flatten()
            .map_or(named.float_return, super::x87_result::X87Result::bytes),
        ..named.clone()
    };
    let Some(function) = image.functions.get(&addr) else {
        return (outside(), named_kinds, None);
    };
    // A linkage stub only jumps on: its callee is in another module.
    if function.is_import_stub() {
        let shown = super::import_arguments::shown(program, addr, outside());
        return (shown, named_kinds, None);
    }
    let Some(mut blocks) = body(program, addr, summaries) else {
        return (named, named_kinds, None);
    };
    let lifted = blocks.clone();
    let unseen = name_calls(program, addr, summaries, &mut blocks);
    let convention = crate::lift::convention_of(program, addr);
    let extent = addr..addr.saturating_add(size_of(image, function));
    let landing_pads = image.landing_pads_of(extent);
    let float_abi = crate::lift::soft_float::float_abi_at(image, addr);
    let float_return = super::declared_result::float_result(
        program,
        addr,
        &blocks,
        super::declared_result::declared_result(program, addr).as_ref(),
        float_abi,
        &|target| summaries(target).float_return,
    )
    .map_or(0, super::x87_result::X87Result::bytes);
    let float = float_return != 0;
    let signature = match seen {
        Some(before)
            if Arc::ptr_eq(&before.lifted, &lifted)
                && before.unseen == unseen
                && before.float == float =>
        {
            before.signature.clone()
        }
        _ => Arc::new(recover_signature(
            program,
            function,
            &blocks,
            &landing_pads,
            typing,
            summaries,
            float,
        )),
    };
    let runtime = super::runtime::declaration(program, addr);
    // Go passes and returns as declared, whatever the code shows.
    let go_runtime = runtime.filter(|_| image.go_code(addr));
    let (declared, declared_stack) = declared_places(program, addr)
        .map_or((None, 0), |(registers, stack)| (Some(registers), stack));
    let complete = matches!(super::calls::declaration(image, addr), Ok(Some(declaration))
        if !declaration.signature.variadic);
    // A call passes every declared argument, also one the body never reads, and one of a
    // runtime function no others. Past a complete declaration only what the body reads is
    // an argument, not a register it may return with as it got it.
    let count = |registers: &[u16]| {
        let through = |held: Registers| {
            registers
                .iter()
                .rposition(|register| held.contains(*register))
                .map_or(0, |last| last + 1)
        };
        match declared {
            Some(declared) if runtime.is_some() => through(declared),
            Some(declared) if complete => {
                through(declared.union(signature.arguments.difference(signature.only_returned)))
            }
            _ => through(declared.unwrap_or_default())
                .max(argument_count(&signature, convention, registers)),
        }
    };
    let wide_return = vlk_arch::arch::register_pairs(image.isa)
        && crate::lift::pairs32::types(program, addr).is_some_and(|(_, ret)| {
            crate::lift::pairs32::wide(&crate::lift::pairs32::passed_as(&ret, float_abi))
        });
    // Go's function table gives the bytes of a function's arguments, among
    // them a spill slot of at least one byte for each argument a register
    // passes: no more registers carry arguments than that.
    let argument_bytes = image
        .go_argument_sizes
        .get(&addr)
        .filter(|_| image.go_code(addr))
        .map_or(usize::MAX, |&bytes| bytes as usize)
        // Its function data may list each register that passes one.
        .min(vlk_loader::loader::go::argument_registers(image, addr).unwrap_or(usize::MAX));
    let kinds = (typing == Typing::Typed).then(|| kinds_of(program, addr, &signature, &blocks));
    let further = if runtime.is_none() && !image.go_code(addr) && !complete {
        super::variadic::further_arguments(
            image.isa,
            crate::lift::pairs32::high_first(image),
            (convention == vlk_types::types::Convention::AppleArm64).then(|| {
                let registers = convention.arguments();
                let stacked = !signature.stack.is_empty();
                // Arguments on the stack give the signature every register before them.
                let read = if stacked {
                    registers
                        .iter()
                        .rposition(|register| signature.arguments.contains(*register))
                        .map_or(0, |last| last + 1)
                } else {
                    count(registers)
                };
                (read, stacked)
            }),
            convention,
            &blocks,
            &landing_pads,
        )
    } else {
        Default::default()
    };
    let unknown = signature.stack_unknown && declared.is_none() && further.from == 0;
    let arguments = {
        let integers = count(convention.arguments());
        let floats = count(convention.float_arguments()).min(argument_bytes);
        let stack = if runtime.is_some() && declared.is_some() {
            declared_stack
        } else {
            signature.stack.len().max(declared_stack)
        };
        let read = signature
            .inputs
            .filter(|_| go_runtime.is_none())
            .map(|inputs| inputs.intersection(signature.arguments))
            .map(|read| read.difference(passed_unread(image, summaries, &signature, &blocks)));
        taken(
            program,
            addr,
            &signature,
            Places {
                integers: integers.min(argument_bytes),
                floats,
                stack,
                declared: declared.map(|registers| (registers, declared_stack)),
                read,
            },
            further,
        )
    };
    let summary = Summary {
        arguments: (!unknown).then(|| Arc::new(arguments)),
        noreturn: named.noreturn
            || (!can_return(&blocks)
                && !function
                    .name
                    .as_deref()
                    .is_some_and(|name| RETURNING_RUNTIME.contains(&name))),
        stack_results: std::array::from_fn(|position| {
            match (
                signature.stack_results.get(position),
                convention.stack_arguments(),
            ) {
                (Some((at, width)), Some(start)) => ((at - start) as u16, *width),
                _ => (0, 0),
            }
        }),
        stack_bytes: signature.stack_bytes,
        indirect_result: signature.indirect_result,
        // One returning on the stack leaves nothing in the return register.
        narrow_return: go_runtime.map_or_else(
            || {
                !wide_return
                    && !vlk_arch::arch::narrow_registers(image.isa)
                        .contains(&vlk_arch::arch::RETURN)
                    && signature.stack_results.is_empty()
                    && {
                        let ir = whole(image, addr, &blocks);
                        let narrow_return = |target| summaries(target).narrow_return;
                        super::returned_width::returned_width(&ir, &narrow_return)
                            .map(|returned| {
                                super::returned_width::with_words(program, &ir, addr, returned)
                            })
                            .is_some_and(|returned| {
                                returned.width == super::returned_width::Width::Word
                                    && returned.entered.is_empty()
                            })
                    }
            },
            vlk_prototypes::prototypes::Prototype::narrow_return,
        ),
        // One returning on the stack leaves no float either.
        float_return: if signature.stack_results.is_empty() {
            float_return
        } else {
            0
        },
        clobbers: with_clobbers
            .then(|| clobbers_of(program, addr, &blocks))
            .flatten(),
        returned: Returned::Unknown,
        writes_only_frame: false,
    };
    (
        summary,
        kinds,
        Some(CachedSignature {
            lifted,
            unseen,
            blocks,
            signature,
            typing,
            float,
        }),
    )
}

/// The arguments that the function of `signature`, whose code is `blocks`, only passes on
/// to functions that do not read them.
fn passed_unread(
    image: &Image,
    summaries: crate::lift::Summaries<'_>,
    signature: &signature::Signature,
    blocks: &[Block],
) -> Registers {
    let unread = |register: u16, (block, position): (usize, usize)| {
        let call = &blocks[block].stmts[position];
        let through = matches!(&call.kind, StmtKind::Call(Call { through: Some(through), .. })
            if vlk_ir::ir::visit::reads_register(through, register));
        !through
            && crate::lift::unread_arguments(image, summaries, call)
                .any(|argument| argument.register == register)
    };
    let passed = signature.only_passed.iter();
    passed
        .filter(|(register, calls)| calls.iter().all(|call| unread(*register, *call)))
        .map(|(register, _)| *register)
        .collect()
}

/// How many places of each kind the code or the declaration of a function gives arguments.
struct Places {
    integers: usize,
    floats: usize,
    stack: usize,
    /// The registers and the words of the stack its declaration takes.
    declared: Option<(Registers, usize)>,
    read: Option<Registers>,
}

fn taken(
    program: &Program,
    addr: u64,
    signature: &signature::Signature,
    places: Places,
    further: super::variadic::Further,
) -> Arguments {
    let image = program.image();
    let convention = crate::lift::convention_of(program, addr);
    let named = usize::from(further.from);
    if named != 0 {
        return Arguments {
            read: places.read,
            further: Some(Further {
                integers: !further.skips_integers,
                floats: convention.counts_floats_apart() && !further.skips_floats,
            }),
            ..Arguments::leading(convention, named, 0)
        };
    }
    let mut arguments = Arguments::leading(convention, places.integers, 0);
    // The first words of the stack may be one argument.
    let together = if signature.stack.is_empty() {
        0
    } else if signature.aggregate {
        signature.stack.len()
    } else if signature.stack_pair {
        2
    } else {
        0
    }
    .min(places.stack);
    let width = |slot: usize| signature.stack_widths.get(slot).copied().unwrap_or(0);
    if together != 0 {
        let widths: Vec<u8> = (0..together).map(width).collect();
        arguments.push_stack(convention, 0, &widths, signature.aggregate);
    }
    for slot in together..places.stack {
        arguments.push_stack(convention, slot, &[width(slot)], false);
    }
    let mut arguments = arguments.with_floats(&convention.float_arguments()[..places.floats]);
    let single = |register: u16| {
        signature.arguments.contains(register)
            && signature.params.iter().any(|param| {
                param.index == register && param.ty.precision() == Some(Precision::Single)
            })
    };
    for register in convention.float_arguments() {
        if single(*register) {
            arguments.take_single(*register);
        }
    }
    if let Some(read) = places.read {
        let declared = places
            .declared
            .map_or_else(Registers::default, |(all, _)| all);
        arguments.choose_places(convention, read.union(declared));
        let own = image.isa == vlk_base::target::Isa::I386
            || image.functions.get(&addr).is_some_and(|function| {
                function
                    .sources
                    .contains(&vlk_loader::loader::NameSource::Call)
            });
        let stack_pointer = vlk_arch::arch::stack_pointer(image.isa);
        let others = read.iter().filter(|register| {
            own && *register < 16
                && *register != stack_pointer
                && !convention.arguments().contains(register)
                || convention.outside_arguments().contains(register)
        });
        arguments.values.extend(others.map(|register| {
            let (bytes, class) = match vlk_arch::arch::vector_half(image.isa, register) {
                Some(_) if single(register) => (4, RegisterClass::Simd),
                Some(_) => (8, RegisterClass::Simd),
                None => (convention.stack_slot_bytes() as u64, RegisterClass::Integer),
            };
            ValueAbi::scalar(AbiLocation::Register(register), bytes, Some(class))
        }));
    }
    // The assembly of Go's runtime takes an argument where a closure has its variables, a
    // parameter before those on the stack.
    if let Some(closure) = signature
        .params
        .iter()
        .find(|param| convention.closure() == Some(param.index))
    {
        let on_stack = |value: &ValueAbi| {
            matches!(&value.passing, Passing::Direct(pieces)
                if pieces.iter().any(|piece| matches!(piece.location, AbiLocation::Stack(_))))
        };
        let at = arguments.values.iter().position(on_stack);
        arguments.values.insert(
            at.unwrap_or(arguments.values.len()),
            ValueAbi::scalar(
                AbiLocation::Register(closure.index),
                convention.stack_slot_bytes() as u64,
                Some(RegisterClass::Integer),
            ),
        );
    }
    if let Some((registers, stack)) = places.declared
        && places.stack <= stack
        && arguments
            .registers()
            .all(|register| registers.contains(register))
    {
        arguments.source = Source::Declared;
    }
    arguments.read = places.read;
    arguments
}

fn kinds_of(
    program: &Program,
    addr: u64,
    signature: &signature::Signature,
    blocks: &[Block],
) -> ParameterKinds {
    let image = program.image();
    let convention = crate::lift::convention_of(program, addr);
    let runtime = super::runtime::declaration(program, addr);
    let go_runtime = runtime.is_some() && image.go_code(addr);
    ParameterKinds {
        promoted: (!image.go_code(addr)).then(|| {
            signature.params.iter().any(|param| vlk_types::types::promoted_parameter(&param.ty))
                || signature.stack_widths.iter().any(|width| *width < 4)
                // Optimization can expose a parameter passed unchanged to a prototype.
                || blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
                    vlk_prototypes::prototypes::called(image, stmt).is_some_and(|prototype| {
                        prototype.params.iter().any(vlk_types::types::promoted_parameter)
                    })
                })
        }),
        pointers: if go_runtime {
            0
        } else {
            convention
                .arguments()
                .iter()
                .enumerate()
                .take(32)
                .filter(|(_, register)| {
                    let mut params = signature.params.iter();
                    let mut accesses = signature.accesses.iter();
                    params.any(|param| param.index == **register && param.ty.is_pointer())
                        || accesses.any(|access| access.register == **register)
                })
                .fold(
                    runtime.map_or(0, vlk_prototypes::prototypes::Prototype::pointers),
                    |bits, (position, _)| bits | 1 << position,
                )
        },
        strings: if go_runtime {
            0
        } else {
            convention
                .arguments()
                .iter()
                .enumerate()
                .take(32)
                .filter(|(_, register)| {
                    signature.params.iter().any(|param| {
                        param.index == **register && signature::reads_string(&param.ty)
                    })
                })
                .fold(0, |bits, (position, _)| bits | 1 << position)
        },
        wide: wide_arguments(program, addr, signature, blocks),
    }
}

/// The first 32 integer arguments whose upper halves the code observes, one bit for each.
fn wide_arguments(
    program: &Program,
    addr: u64,
    signature: &signature::Signature,
    blocks: &[Block],
) -> u32 {
    let image = program.image();
    let mut candidates: Vec<(usize, u16)> = crate::lift::convention_of(program, addr)
        .arguments()
        .iter()
        .copied()
        .enumerate()
        .take(32)
        .filter(|(_, register)| {
            signature.params.iter().any(|param| {
                param.index == *register
                    && !param.ty.is_pointer()
                    && param.ty.integer().is_some_and(|(bits, _)| bits == 64)
            })
        })
        .collect();
    // Most narrow arguments show in how the registers are read.
    candidates.retain(|(_, register)| super::typing::reads_wide(blocks, *register));
    if candidates.is_empty() {
        return 0;
    }
    let observed = crate::ssa::entry_demands(&whole(image, addr, blocks), &[]);
    candidates
        .into_iter()
        .filter(|(_, register)| {
            observed
                .as_ref()
                .is_none_or(|bits| bits.get(register).copied().unwrap_or(0) >> 32 != 0)
        })
        .fold(0, |bits, (position, _)| bits | 1 << position)
}

/// The lifted `blocks` of the function at `addr` as a function of their own.
pub(super) fn whole(image: &Image, addr: u64, blocks: &[Block]) -> vlk_ir::ir::FunctionIr {
    let extent = image
        .functions
        .get(&addr)
        .and_then(|function| function.size)
        .map_or(addr..u64::MAX, |size| addr..addr.saturating_add(size));
    let mut ir = vlk_ir::ir::FunctionIr::single_block(image.isa, Vec::new());
    ir.blocks = blocks.to_vec();
    ir.landing_pads = image.landing_pads_of(extent);
    ir.big_endian = image.byte_order() == Some(object::Endianness::Big);
    ir
}

/// Whether some path from the entry reaches a return, an unknown jump, or
/// the end of the code; a call that does not return ends its block in a trap.
fn can_return(blocks: &[Block]) -> bool {
    let cfg = vlk_ir::ir::cfg::Cfg::normal(blocks);
    let runs_off = |block: usize| {
        block + 1 == blocks.len() && vlk_ir::ir::cfg::runs_on(blocks[block].stmts.last())
    };
    blocks.is_empty()
        || cfg.order().iter().any(|&block| {
            cfg.leaves(block)
                || runs_off(block)
                || matches!(
                    blocks[block].stmts.last(),
                    Some(Stmt {
                        kind: StmtKind::Ret { .. },
                        ..
                    })
                )
        })
}

#[cfg(test)]
mod tests;
