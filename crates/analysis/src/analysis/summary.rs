//! Summaries settle one strongly connected part of the call graph at a time, callees
//! first, so the result depends neither on query order nor on the thread count.

use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Instant;
use vlk_arch::arch::RegisterIndex;

use super::clobbers::{Indifferent, clobbers_knowing};
use super::jump_table::ends_in_jump;
use super::lifted::{Searched, apply_tables, known_tables, search_tables};
use super::results::left::{Left, left};
use super::size_of;
use super::{body_shown, signature};
use crate::analysis::lifts::{lift_shared, lift_shared_with_targets};
use crate::conventions::named::{by_name, import, runtime_noreturn};
use vlk_base::deadline::passed;
use vlk_base::error::{Error, Result};
use vlk_ir::ir::{Block, Call, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::{
    Arguments, Body, Further, ParameterKinds, Program, Returned, Source, Summary,
};
use vlk_types::types::{
    AbiLocation, Convention, Passing, Precision, RegisterClass, Registers, ValueAbi,
};

/// Functions whose code never returns that the caller still sees return:
/// `runtime.mcall` leaves for another stack, and the goroutine resumes past
/// the call when it is scheduled again.
const RETURNING_RUNTIME: &[&str] = &["runtime.mcall"];

/// Of the function at `target`, only whether its name tells that it does not return.
pub fn named_noreturn(program: &Program, target: u64) -> Summary {
    let image = program.image();
    let names = &program.facts().noreturn_names;
    Summary {
        noreturn: names.get_or(target, || match image.imports.get(&target) {
            Some(name) => import(image, name).noreturn,
            None => by_name(image, target).noreturn,
        }),
        ..Summary::default()
    }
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
        summarize(program, &[addr], None).expect("no deadline to pass");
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

/// How many floats the function at `addr` names where each call tells how many arguments it
/// passes, and else zero.
pub(super) fn named_floats(program: &Program, addr: u64) -> usize {
    let floats = crate::lift::convention_of(program, addr).float_arguments();
    let arguments = summary(program, addr).arguments;
    arguments
        .filter(|arguments| arguments.counted_by_call())
        .map_or(0, |arguments| arguments.count_in(floats))
}

/// The parameter kinds of the function at `addr`, which settle with its summary: every
/// caller that is analyzed reads them.
pub fn parameter_kinds(program: &Program, addr: u64) -> ParameterKinds {
    summary(program, addr);
    // A summary known without the body, as of a runtime function or of an entry into the
    // middle of one, names no kinds.
    program
        .facts()
        .parameter_kinds
        .get(addr)
        .unwrap_or_default()
}

/// Settles the summaries of `roots` and of all they call. Those settled when the
/// deadline passes are kept: each part depends only on parts settled before it.
fn summarize(program: &Program, roots: &[u64], deadline: Option<Instant>) -> Result<()> {
    let (edges, recursive) = call_graph(program, roots, deadline)?;
    let parts = strongly_connected_components(roots, &edges);
    settle_parts(program, &parts, &recursive, &edges, deadline)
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
    let roots: Vec<u64> = body_shown::of(program, addr)
        .iter()
        .flat_map(|shown| shown.callees.asked())
        .filter(|callee| {
            !summaries.contains(*callee) && known_runtime_summary(program, *callee).is_none()
        })
        .collect();
    summarize(program, &roots, deadline)
}

fn known_runtime_summary(program: &Program, addr: u64) -> Option<Summary> {
    let image = program.image();
    if !image.go_code(addr) || image.isa != vlk_base::target::Isa::X86_64 {
        return None;
    }
    let function = image.functions.get(&addr)?;
    let name = function.name.as_deref()?;
    let convention = crate::lift::convention_of(program, addr);
    // Nearly every function calls this one, and from it all of the scheduler is reached: its
    // summary is given for not walking there.
    let (integers, floats, noreturn, narrow_return, stack) = if name == "runtime.morestack_noctxt" {
        let stack = if convention == vlk_types::types::Convention::GoAbi0 {
            let arg_size = image.go_argument_sizes.get(&addr).copied()?;
            let bytes = arg_size.checked_add(7)?;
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
                let prototype = super::runtime::declaration(program, addr)?;
                (
                    prototype.fixed(),
                    prototype.floats(),
                    true,
                    prototype.narrow_return(),
                    0,
                )
            }
            _ if name.starts_with("runtime.") => {
                let prototype = super::runtime::declaration(program, addr)?;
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
        convention.clobbered()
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

/// Functions to find something of together.
#[derive(Default)]
pub struct Divided {
    pub functions: Vec<u64>,
    /// The places of the others that are to be done before.
    pub after: Vec<usize>,
}

/// Finds what the bodies of `functions` show, which their summaries are made from.
pub fn read_bodies(program: &Program, functions: &[u64]) {
    vlk_base::parallel::map(functions, |&addr| {
        body_shown::of(program, addr);
    });
}

/// Divides `functions` for [`prepare_some`] into lists of about `share` bytes of code, each
/// with the places of those that hold functions it calls. The list most others wait for
/// comes first.
pub fn divide(program: &Program, functions: &[u64], share: u64) -> Result<Vec<Divided>> {
    let image = program.image();
    let (edges, _) = call_graph(program, functions, None)?;
    let components = strongly_connected_components(functions, &edges);
    let size = |addr: &u64| {
        let function = image.functions.get(addr);
        function.map_or(1, |function| super::size_of(image, function).max(1))
    };
    let mut place: FxHashMap<u64, usize> = FxHashMap::default();
    let mut levels: Vec<Vec<(u64, usize)>> = Vec::new();
    let mut level_of = Vec::with_capacity(components.len());
    let callees = |component: &[u64]| -> Vec<u64> {
        let called = component.iter().filter_map(|addr| edges.get(addr));
        called.flatten().copied().collect()
    };
    for (at, component) in components.iter().enumerate() {
        let below = callees(component);
        let below = below.iter().filter_map(|callee| place.get(callee));
        let level = below.map(|below| level_of[*below] + 1).max().unwrap_or(0);
        level_of.push(level);
        place.extend(component.iter().map(|addr| (*addr, at)));
        if levels.len() == level {
            levels.push(Vec::new());
        }
        levels[level].push((component.iter().map(size).sum(), at));
    }
    // The code from each component on, along the longest way up through its callers.
    let mut above = vec![0; components.len()];
    for level in levels.iter().rev() {
        for (size, at) in level {
            above[*at] += size;
            for callee in callees(&components[*at]) {
                if let Some(callee) = place.get(&callee).filter(|callee| *callee != at) {
                    above[*callee] = above[*callee].max(above[*at]);
                }
            }
        }
    }
    // Functions of one level do not call each other, so that no two lists wait for one
    // another.
    let mut lists: Vec<(u64, Divided)> = Vec::new();
    for level in &mut levels {
        level.sort_unstable_by_key(|(_, at)| (std::cmp::Reverse(above[*at]), *at));
        let mut room = 0;
        // What most waits for goes into short lists, which hold up nothing else.
        let mut length = share / 8;
        for &(size, at) in &*level {
            if room == 0 {
                lists.push((0, Divided::default()));
                room = length;
                length = share.min(length * 2);
            }
            let (filled, list) = lists.last_mut().expect("a list was begun");
            list.functions.extend(&components[at]);
            *filled += size;
            room = room.saturating_sub(size);
        }
    }
    for (at, (_, list)) in lists.iter().enumerate() {
        place.extend(list.functions.iter().map(|addr| (*addr, at)));
    }
    let mut left: Vec<u64> = lists.iter().map(|(size, _)| *size).collect();
    for at in (0..lists.len()).rev() {
        let mut after: Vec<usize> = callees(&lists[at].1.functions)
            .iter()
            .filter_map(|callee| place.get(callee).copied())
            .filter(|callee| *callee != at)
            .collect();
        after.sort_unstable();
        after.dedup();
        for &callee in &after {
            left[callee] = left[callee].max(lists[callee].0 + left[at]);
        }
        lists[at].1.after = after;
    }
    let mut order: Vec<usize> = (0..lists.len()).collect();
    order.sort_by_key(|at| std::cmp::Reverse(left[*at]));
    let mut moved = vec![0; order.len()];
    for (to, from) in order.iter().enumerate() {
        moved[*from] = to;
    }
    let ordered = order.into_iter().map(|at| {
        let mut list = std::mem::take(&mut lists[at].1);
        for callee in &mut list.after {
            *callee = moved[*callee];
        }
        list
    });
    Ok(ordered.collect())
}

/// Settles the summaries of all functions, those that do not reach each other on
/// different threads.
pub fn prepare(program: &Program, deadline: Option<Instant>) -> Result<()> {
    let functions: Vec<u64> = program.image().functions.keys().copied().collect();
    read_all(program, &functions, deadline)?;
    prepare_some(program, &functions, deadline)
}

/// Reads the bodies of `functions`, the whole program, side by side: a summary asks for those
/// of its function's callers one after another, and once for all of them. No lift is
/// kept for what follows: those of all take much more room than what they show.
fn read_all(program: &Program, functions: &[u64], deadline: Option<Instant>) -> Result<()> {
    let facts = program.facts();
    let unread = functions.iter().copied().filter(|addr| {
        !facts.summaries.contains(*addr) && known_runtime_summary(program, *addr).is_none()
    });
    let unread: Vec<u64> = unread.collect();
    let read = vlk_base::parallel::map(&unread, |addr| {
        passed(deadline)?;
        body_shown::of(program, *addr);
        facts.lifts.forget_function(*addr);
        Ok(())
    });
    read.into_iter().collect()
}

/// Settles the summaries of `functions` and of those they reach.
pub fn prepare_some(program: &Program, functions: &[u64], deadline: Option<Instant>) -> Result<()> {
    let summaries = &program.facts().summaries;
    let mut roots = Vec::new();
    for &addr in functions {
        if summaries.contains(addr) {
            continue;
        }
        match known_runtime_summary(program, addr) {
            Some(known) => summaries.insert(addr, known),
            None => roots.push(addr),
        }
    }
    summarize(program, &roots, deadline)?;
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
    let (size, starts) = lifted_as(image, addr)?;
    let lift = |starts: &_, summaries: crate::lift::Summaries<'_>| {
        lift_shared_with_targets(program, addr, size, starts, summaries)
    };
    let searched = Searched {
        addr,
        size,
        starts: &starts,
        unpaired: false,
    };
    // The blocks a jump table reaches read what the function reads too, as
    // its full lift finds them.
    let tables = match known_tables(program, searched, summaries) {
        Some(tables) => tables,
        None => {
            let blocks = lift(&starts, summaries).ok()?;
            if !blocks.iter().any(ends_in_jump) {
                return Some(blocks);
            }
            let owned = |starts: &_, summaries: crate::lift::Summaries<'_>| {
                lift(starts, summaries).map(|blocks| blocks.as_ref().clone())
            };
            search_tables(program, searched, summaries, &owned).ok()?.1
        }
    };
    let lifted = lift(&tables.starts, summaries).ok()?;
    if tables.found.is_empty() {
        return Some(lifted);
    }
    let lifts = &program.facts().lifts;
    if let Some(kept) = lifts.body(addr)
        && Arc::ptr_eq(&kept.tables, &tables)
        && std::ptr::eq(kept.lift.as_ptr(), Arc::as_ptr(&lifted))
    {
        return Some(kept.blocks.clone());
    }
    let mut blocks = lifted.as_ref().clone();
    apply_tables(program, addr, summaries, &mut blocks, &tables.found);
    let blocks = Arc::new(blocks);
    lifts.keep_body(
        addr,
        Body {
            lift: Arc::downgrade(&lifted),
            tables,
            blocks: blocks.clone(),
        },
    );
    Some(blocks)
}

pub(super) fn lifted_as(image: &Image, addr: u64) -> Option<(u64, FxHashSet<u64>)> {
    let function = image.functions.get(&addr)?;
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

/// Those summaries that are known without what other functions show are settled on the way.
fn call_graph(program: &Program, roots: &[u64], deadline: Option<Instant>) -> Result<CallGraph> {
    let known = &program.facts().summaries;
    vlk_base::timing::scope!("summary::call_graph");
    let mut edges = FxHashMap::default();
    let mut recursive = FxHashSet::default();
    let mut round = roots.to_vec();
    while !round.is_empty() {
        let found = vlk_base::parallel::map(&round, |addr| {
            passed(deadline)?;
            Ok(body_shown::of(program, *addr).unwrap_or_default())
        });
        let mut next = Vec::new();
        for (addr, found) in round.into_iter().zip(found) {
            let found = &found?.callees;
            if found.itself {
                recursive.insert(addr);
            }
            // A call into the middle of a function is summarized here as on its own,
            // whatever asked for it before.
            for &entry in &found.interior {
                if !known.contains(entry) {
                    known.insert(entry, summary_for_interior_entry(program, entry));
                }
            }
            let unknown = |callee: &u64| {
                if known.contains(*callee) {
                    return false;
                }
                let summary = known_runtime_summary(program, *callee);
                let unknown = summary.is_none();
                if let Some(summary) = summary {
                    known.insert(*callee, summary);
                }
                unknown
            };
            let callees: Vec<u64> = found.asked().filter(unknown).collect();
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

/// How many parts are settled between drops of the lifts kept of settled functions.
const LIFTS_DROPPED_EVERY: usize = 512;

/// How many functions not yet settled stay lifted past such a drop.
const LIFTED: usize = 16384;

/// A part reads only its callees' summaries, final by then, so the order the parts go
/// in changes nothing. Each is known to all as soon as it is settled.
fn settle_parts(
    program: &Program,
    parts: &[Vec<u64>],
    recursive: &FxHashSet<u64>,
    edges: &FxHashMap<u64, Vec<u64>>,
    deadline: Option<Instant>,
) -> Result<()> {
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
    // The callers of a part given up on are given up on too.
    let given_up = AtomicBool::new(false);
    let started = AtomicUsize::new(0);
    let work = |index: usize| {
        // What others ask of a function after it is settled lifts it again.
        if started.fetch_add(1, Ordering::Relaxed) % LIFTS_DROPPED_EVERY == LIFTS_DROPPED_EVERY - 1
        {
            let facts = program.facts();
            facts
                .lifts
                .forget_all(|addr| facts.summaries.contains(addr));
            // Callers of a function often called are lifted long before they are settled.
            if facts.lifts.functions() > LIFTED {
                facts.lifts.clear();
            }
        }
        if settle_part(program, &parts[index], recursive, edges, deadline).is_err() {
            given_up.store(true, Ordering::Relaxed);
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
    if given_up.into_inner() {
        return Err(Error::TimedOut);
    }
    Ok(())
}

fn settle_part(
    program: &Program,
    part: &[u64],
    recursive: &FxHashSet<u64>,
    edges: &FxHashMap<u64, Vec<u64>>,
    deadline: Option<Instant>,
) -> Result<()> {
    let facts = program.facts();
    let outside = |target: u64| {
        let known = facts.summaries.get(target);
        known.or_else(|| of_slot(program, target))
    };
    let found = settle(program, part, recursive, edges, &outside, deadline)?;
    // Whoever finds a summary finds the kinds that go with it.
    for (addr, (summary, kinds)) in found {
        facts.parameter_kinds.insert(addr, kinds);
        facts.summaries.insert(addr, summary);
    }
    // The summaries are what is kept of a settled part: a body lifted
    // with them is needed again only to decompile the function itself.
    for &addr in part {
        facts.lifts.forget_function(addr);
        facts.lifts.forget_call_states(addr);
    }
    Ok(())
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

/// `outside` as the function at `addr` may ask it: nothing is told of one that the call graph
/// has no edge to, which may be settled by then or not.
fn told<'a>(
    program: &'a Program,
    addr: u64,
    outside: &'a (dyn Fn(u64) -> Option<Summary> + Sync),
) -> impl Fn(u64) -> Option<Summary> + 'a {
    let shown = body_shown::of(program, addr).unwrap_or_default();
    move |target| {
        if target != addr
            && !shown.callees.contains(target)
            && !program.image().imports.contains_key(&target)
        {
            return None;
        }
        outside(target)
    }
}

/// A part that is no cycle needs one pass; in a cycle a function is summarized again
/// only when a callee changed. The parameter kinds of a cycle gather over its passes.
fn settle(
    program: &Program,
    part: &[u64],
    recursive: &FxHashSet<u64>,
    edges: &FxHashMap<u64, Vec<u64>>,
    outside: &(dyn Fn(u64) -> Option<Summary> + Sync),
    deadline: Option<Instant>,
) -> Result<FxHashMap<u64, (Summary, ParameterKinds)>> {
    passed(deadline)?;
    let image = program.image();
    let word = vlk_arch::arch::pointer_bytes(image.isa);
    if part.len() == 1 && !recursive.contains(&part[0]) {
        let addr = part[0];
        let initial = assumed(image, addr, /* cyclic */ false);
        let outside = told(program, addr, outside);
        let lookup = |target| {
            if target == addr {
                initial.clone()
            } else {
                outside(target).unwrap_or_default()
            }
        };
        let (mut found, kinds, seen) =
            compute(program, addr, &lookup, None, /* with_clobbers */ true);
        let mut kinds =
            FxHashMap::from_iter([(addr, merge_kinds(kinds_by_name(image, addr), kinds))]);
        found = merge(initial, found, crate::lift::convention_of(program, addr));
        if let Some(seen) = seen {
            hand_on_kinds(program, [(addr, &seen)], &mut kinds);
            found.returned = seen
                .left(program, addr, &found)
                .joined(word, |target| outside(target).unwrap_or_default().returned);
            found.writes_only_frame =
                super::constant_spills::writes_only_frame(program, addr, &seen.blocks);
        }
        return Ok(FxHashMap::from_iter([(addr, (found, kinds[&addr]))]));
    }
    let mut cycle = Cycle::of(part, recursive, edges);
    // Settle register changes before recovering arguments across calls in
    // the cycle, which may preserve argument registers.
    let clobbers = settle_clobbers(program, part, &cycle.callers, outside, deadline)?;
    let mut current: FxHashMap<u64, Summary> = part
        .iter()
        .map(|addr| (*addr, assumed(image, *addr, /* cyclic */ true)))
        .collect();
    let mut kinds: FxHashMap<u64, ParameterKinds> = FxHashMap::default();
    // Start from the least: no arguments, and returning unless the name says otherwise. What
    // is found of a member takes the place of what was found while less was known of those it
    // calls, so that in the end each has what its code shows with the final facts of the others.
    // Where members change each other in turns, what is found joins what is known instead,
    // which can only grow, so the work ends.
    let mut changes: FxHashMap<u64, usize> = part.iter().map(|addr| (*addr, 0)).collect();
    let mut seen: FxHashMap<u64, CachedSignature> = FxHashMap::default();
    while let Some(first) = cycle.next() {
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
            vlk_base::parallel::map(&first, |addr| {
                passed(deadline)?;
                let known = |target| Some(lookup(target));
                let told = told(program, *addr, &known);
                Ok(compute(
                    program,
                    *addr,
                    &|target| told(target).unwrap_or_default(),
                    seen.get(addr),
                    /* with_clobbers */ false,
                ))
            })
        };
        for (addr, found) in first.iter().zip(found) {
            let (found, found_kinds, lifted) = found?;
            if let Some(lifted) = lifted {
                seen.insert(*addr, lifted);
            }
            kinds.insert(*addr, merge_kinds(kinds_by_name(image, *addr), found_kinds));
            let changes = changes.get_mut(addr).expect("a member");
            let known = if *changes < IN_TURNS {
                assumed(image, *addr, /* cyclic */ true)
            } else {
                current[addr].clone()
            };
            let convention = crate::lift::convention_of(program, *addr);
            let merged = merge(known, found, convention);
            if merged != current[addr] {
                *changes += 1;
                cycle.changed(*addr);
            }
            current.insert(*addr, merged);
        }
    }
    hand_on_kinds(
        program,
        seen.iter().map(|(addr, seen)| (*addr, seen)),
        &mut kinds,
    );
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
            let outside = told(program, *addr, outside);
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
        .map(|(addr, summary)| (addr, (summary, kinds[&addr])))
        .collect())
}

/// How often what is known of a member of a cycle may change before it can only grow.
const IN_TURNS: usize = 8;

/// The members of a cycle of calls.
struct Cycle {
    /// The members that call each.
    callers: FxHashMap<u64, Vec<u64>>,
    /// The most calls in a row that lead down from each, but for those that close the cycle.
    levels: FxHashMap<u64, usize>,
    /// The members to summarize, by the pass over the cycle and their level.
    pending: BTreeMap<(usize, usize), BTreeSet<u64>>,
    /// The pass and the level of those summarized last.
    reached: (usize, usize),
}

impl Cycle {
    fn of(part: &[u64], recursive: &FxHashSet<u64>, edges: &FxHashMap<u64, Vec<u64>>) -> Self {
        let itself = |addr: &u64| recursive.get(addr).copied().into_iter().collect();
        let mut callers: FxHashMap<u64, Vec<u64>> =
            part.iter().map(|addr| (*addr, itself(addr))).collect();
        for caller in part {
            for callee in edges.get(caller).into_iter().flatten() {
                if let Some(callers) = callers.get_mut(callee) {
                    callers.push(*caller);
                }
            }
        }
        let mut entered = FxHashSet::from_iter([part[0]]);
        let mut levels: FxHashMap<u64, usize> = FxHashMap::default();
        let mut walk = vec![(part[0], edges.get(&part[0]).into_iter().flatten())];
        while let Some((addr, callees)) = walk.last_mut() {
            let entering = |callee: &&u64| callers.contains_key(callee) && entered.insert(**callee);
            if let Some(callee) = callees.find(entering) {
                walk.push((*callee, edges.get(callee).into_iter().flatten()));
            } else {
                let below = edges.get(addr).into_iter().flatten();
                let below = below.filter_map(|callee| levels.get(callee)).max();
                let level = below.map_or(0, |below| below + 1);
                levels.insert(*addr, level);
                walk.pop();
            }
        }
        let mut pending: BTreeMap<_, BTreeSet<u64>> = BTreeMap::new();
        for (addr, level) in &levels {
            pending.entry((0, *level)).or_default().insert(*addr);
        }
        Self {
            callers,
            levels,
            pending,
            reached: (0, 0),
        }
    }

    /// The members to summarize next, none of which calls another but to close the cycle.
    fn next(&mut self) -> Option<Vec<u64>> {
        let (reached, members) = self.pending.pop_first()?;
        self.reached = reached;
        Some(members.into_iter().collect())
    }

    /// Puts the callers of `addr`, one of those summarized last, where this pass still comes
    /// to them, or else into the next: each is summarized once in a pass, however many of
    /// those it calls change.
    fn changed(&mut self, addr: u64) {
        let (pass, reached) = self.reached;
        for caller in &self.callers[&addr] {
            let level = self.levels[caller];
            let place = (pass + usize::from(level <= reached), level);
            self.pending.entry(place).or_default().insert(*caller);
        }
    }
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
            let known = |target| Some(lookup(target));
            let told = told(program, *addr, &known);
            Ok(own_body(program, *addr, &|target| {
                told(target).unwrap_or_default()
            }))
        }))
        .map(|(addr, body)| Ok((addr, body?)))
        .collect::<Result<_>>()?;
    let convention = |addr: u64| crate::lift::convention_of(program, addr);
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    let mut current: FxHashMap<u64, Option<Registers>> = part
        .iter()
        .map(|addr| (*addr, Some(super::results::kept::registers(program, *addr))))
        .collect();
    let mut indifferent: FxHashMap<u64, Indifferent> = FxHashMap::default();
    let mut pending: Vec<u64> = part.to_vec();
    while !pending.is_empty() {
        passed(deadline)?;
        let found = {
            let known = |target: u64| current.get(&target).copied();
            vlk_base::parallel::map(&pending, |addr| {
                let mut asked = Indifferent::default();
                let found = bodies[addr].as_ref().and_then(|blocks| {
                    clobbers_knowing(blocks, convention(*addr), sp, &known, &mut asked)
                });
                (found, asked)
            })
        };
        let mut changed = Vec::new();
        for (addr, (found, asked)) in pending.iter().zip(found) {
            let merged = match (current[addr], found) {
                (Some(a), Some(b)) => Some(a.union(b)),
                _ => None,
            };
            let before = current.insert(*addr, merged).expect("a member");
            if merged != before {
                changed.push((*addr, before, merged));
            }
            indifferent.insert(*addr, asked);
        }
        let mut next = Vec::new();
        for (addr, before, after) in changed {
            let tells = |caller: &&u64| {
                current[*caller].is_some()
                    && (indifferent[*caller].get(&addr)).is_some_and(|kept| match (before, after) {
                        (Some(before), Some(after)) => {
                            !after.difference(before).difference(*kept).is_empty()
                        }
                        _ => true,
                    })
            };
            next.extend(callers.get(&addr).into_iter().flatten().filter(tells));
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
    let function = image.functions.get(&addr)?;
    if function.is_import_stub() {
        return None;
    }
    let blocks = body(program, addr, summaries)?;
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
        let kept = super::results::kept::registers(program, addr);
        return super::clobbers::clobbers(blocks, convention, sp).map(|found| found.union(kept));
    }
    super::clobbers::clobbers(&without_stack_growth(image, addr, blocks), convention, sp)
}

/// Adds to the `kinds` of a part what its functions hand on to others that take a pointer or
/// text there. In a cycle that goes on until nothing is new.
fn hand_on_kinds<'s>(
    program: &Program,
    members: impl IntoIterator<Item = (u64, &'s CachedSignature)>,
    kinds: &mut FxHashMap<u64, ParameterKinds>,
) {
    let facts = program.facts();
    let isa = program.image().isa;
    let mut links = Vec::new();
    for (addr, seen) in members {
        if super::runtime::declaration(program, addr).is_some() {
            continue;
        }
        let shown = body_shown::of(program, addr).unwrap_or_default();
        let positions = |callee: u64| match kinds.contains_key(&callee) {
            true => u32::MAX,
            false if !shown.callees.contains(callee) => 0,
            false => facts
                .parameter_kinds
                .get(callee)
                .map_or(0, |kinds| kinds.pointers),
        };
        let registers = crate::lift::convention_of(program, addr).arguments();
        for handed in
            signature::handed_on_untyped(&seen.blocks, isa, &seen.signature.params, &positions)
        {
            let place = registers
                .iter()
                .position(|register| *register == handed.param);
            links.extend(
                place
                    .filter(|place| *place < 32)
                    .map(|place| (addr, place, handed)),
            );
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for (addr, place, handed) in &links {
            let Some(taken) = (kinds.get(&handed.callee).copied())
                .or_else(|| facts.parameter_kinds.get(handed.callee))
            else {
                continue;
            };
            let bit = |kind: u32| (kind >> handed.position & 1) << place;
            let known = kinds[addr];
            let told = ParameterKinds {
                pointers: known.pointers | bit(taken.pointers),
                strings: known.strings | bit(taken.strings),
                ..known
            };
            changed |= told != known;
            kinds.insert(*addr, told);
        }
    }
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
        first_unsettled: next.first_unsettled,
        stack_bytes: next.stack_bytes,
        stack_reached: next.stack_reached,
        indirect_result: current.indirect_result || next.indirect_result,
        narrow_return: current.narrow_return && next.narrow_return,
        float_return: current.float_return.max(next.float_return),
        clobbers: next.clobbers,
        returned: next.returned,
        writes_only_frame: next.writes_only_frame,
    }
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
    /// Whether the function returns a float, which its callers may tell.
    float: bool,
}

impl CachedSignature {
    fn left(&self, program: &Program, addr: u64, summary: &Summary) -> Left {
        let function = &program.image().functions[&addr];
        left(program, function, &self.blocks, &self.signature, summary)
    }
}

/// Where the first argument comes in the register of the result, a function that never writes
/// that register, or does nothing with what it holds on entry but return it on some path,
/// returns nothing if its callers ignore the result. Except on 64-bit ARM, RISC-V and PowerPC
/// for a function that never writes it, the calls have to show as well that the register
/// passes nothing.
fn recover_signature(
    program: &Program,
    function: &vlk_loader::loader::Function,
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    summaries: crate::lift::Summaries<'_>,
    float: bool,
) -> signature::Signature {
    let recover = |blocks: &[Block]| {
        signature::recover_for(program, function, blocks, landing_pads, summaries)
    };
    let signature = recover(blocks);
    let convention = crate::lift::convention_of(program, function.addr);
    let result = vlk_arch::arch::RETURN;
    let writes = |stmt: &Stmt| vlk_ir::ir::visit::statement_writes_register(stmt, result);
    let kept = !blocks.iter().flat_map(|block| &block.stmts).any(writes);
    let may_return_nothing = convention.arguments().contains(&result)
        && (kept || signature.only_returned.contains(result));
    if !may_return_nothing {
        return signature;
    }
    // The first argument left in the integer register is no result beside a float, but
    // where both may be the members of a structure and a caller reads it.
    let beside = float
        && !(convention.mixed_results()
            && super::results::first_integer_read(program, function.addr));
    let alone = kept
        && matches!(
            convention,
            vlk_types::types::Convention::Aapcs64
                | vlk_types::types::Convention::AppleArm64
                | vlk_types::types::Convention::WindowsArm64
                | vlk_types::types::Convention::Lp64
                | vlk_types::types::Convention::Ilp32
                | vlk_types::types::Convention::PowerPc
                | vlk_types::types::Convention::Elfv2
                | vlk_types::types::Convention::GoArm64
        );
    let ignored = super::results::ignored_by_callers(program, function.addr);
    let nothing =
        ignored && (alone || super::import_arguments::left_over(program, function.addr, result));
    let unsettled = !beside
        && !nothing
        && ignored
        && signature.only_returned.contains(result)
        && !super::import_arguments::set_by_callers(program, function.addr, result).0;
    if !beside && !nothing && !unsettled {
        return signature;
    }
    let mut returning_nothing = blocks.to_vec();
    super::lifted::set_returns(&mut returning_nothing, &vlk_ir::ir::Expr::number(0));
    signature::Signature {
        first_unsettled: unsettled,
        ..recover(&returning_nothing)
    }
}

fn argument_count(
    signature: &signature::Signature,
    convention: vlk_types::types::Convention,
    registers: &[RegisterIndex],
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
        crate::conventions::runtime::float_abi_at(image, addr),
    )
}

/// The arguments that the variadic function at `addr` names by its declaration. Its code shows no
/// further ones where these fill the registers, so that it saves none, or where it reads none.
fn declared_further(program: &Program, addr: u64) -> Option<super::variadic::Further> {
    let image = program.image();
    let convention = crate::lift::convention_of(program, addr);
    let types = vlk_loader::loader::dwarf::function_types(image, addr)?;
    if !types.variadic {
        return None;
    }
    let abi = vlk_types::types::Abi {
        convention,
        floats: crate::conventions::runtime::declared_float_abi(image, addr, true),
        ..image.abi(convention)
    };
    let placed = crate::conventions::declared::places(&types, abi).ok()?;
    let mut registers = Registers::default();
    let mut take = |location: &AbiLocation| {
        if let AbiLocation::Register(register) = location {
            registers.insert(*register);
        }
    };
    for value in &placed.arguments {
        match &value.passing {
            Passing::Direct(pieces) => pieces.iter().for_each(|piece| take(&piece.location)),
            Passing::Indirect { pointer, .. } => take(pointer),
        }
    }
    if let Some(Passing::Indirect { pointer, .. }) = placed.result.as_ref().map(|it| &it.passing) {
        take(pointer);
    }
    let last = |all: &[RegisterIndex]| {
        let last = all
            .iter()
            .rposition(|register| registers.contains(*register));
        last.map_or(0, |last| last + 1)
    };
    let floats = last(convention.float_arguments());
    let slot = convention.stack_slot_bytes() as u64;
    let stack = placed.stack_bytes().div_ceil(slot) as usize;
    let every = convention.arguments().len();
    // A value on the stack ends the use of the registers where one of two words may be left out.
    let integers = match last(convention.arguments()) {
        _ if stack != 0 && convention.splits_wide_arguments() => every,
        integers => integers,
    };
    if floats != 0 && !convention.counts_floats_apart() || stack != 0 && integers < every {
        return None;
    }
    let on_stack = convention.further_on_stack();
    Some(super::variadic::Further {
        from: u8::try_from(integers + stack).ok()?,
        floats: floats as u8,
        skips_integers: on_stack,
        skips_floats: on_stack,
    })
}

pub(crate) fn declared_registers(program: &Program, addr: u64) -> Option<Registers> {
    declared_places(program, addr).map(|(registers, _)| registers)
}

/// Makes calls of the jumps through pointers in `blocks` that are tail calls.
#[expect(
    clippy::rc_buffer,
    reason = "Only a body with such jumps is cloned out of the shared lift."
)]
pub(super) fn name_jumps(program: &Program, addr: u64, blocks: &mut Arc<Vec<Block>>) {
    let jumps = |stmt: &Stmt| matches!(&stmt.kind, StmtKind::BrIndirect { .. });
    if blocks.iter().flat_map(|block| &block.stmts).any(jumps) {
        super::lifted::tail_calls_through_pointers(
            Arc::make_mut(blocks).as_mut_slice(),
            program.image(),
            addr,
        );
    }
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
    name_jumps(program, addr, blocks);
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

/// The function at `addr` as it is lifted, with the arguments its calls pass.
pub(super) fn with_calls(
    program: &Program,
    addr: u64,
    summaries: crate::lift::Summaries<'_>,
) -> Option<vlk_ir::ir::FunctionIr> {
    let mut blocks = body(program, addr, summaries)?;
    name_calls(program, addr, summaries, &mut blocks);
    Some(whole(program.image(), addr, &blocks))
}

fn compute(
    program: &Program,
    addr: u64,
    summaries: crate::lift::Summaries<'_>,
    seen: Option<&CachedSignature>,
    with_clobbers: bool,
) -> (Summary, ParameterKinds, Option<CachedSignature>) {
    let image = program.image();
    let named = by_name(image, addr);
    let named_kinds = kinds_by_name(image, addr);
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
    let ir = || whole(image, addr, &blocks);
    let built = std::cell::OnceCell::new();
    let ssa = |ir| built.get_or_init(|| crate::ssa::own(ir)).as_ref();
    let convention = crate::lift::convention_of(program, addr);
    let extent = addr..addr.saturating_add(size_of(image, function));
    let landing_pads = image.landing_pads_of(extent);
    let float_abi = crate::conventions::runtime::float_abi_at(image, addr);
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
    let count = |registers: &[RegisterIndex]| {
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
        && crate::analysis::word_calls::types(program, addr).is_some_and(|(_, ret)| {
            crate::conventions::words::wide(&crate::conventions::words::passed_as(&ret, float_abi))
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
    let demands = || {
        let [demands] = crate::ssa::entry_demands_in(ir(), ssa, [&[]])?;
        Some(demands)
    };
    let kinds = kinds_of(program, addr, &signature, &blocks, &demands);
    let further = if runtime.is_none() && !image.go_code(addr) && !complete {
        super::variadic::further_arguments(
            image.isa,
            crate::conventions::words::high_first(image),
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
    let further = match further.none() {
        true => {
            let registers = convention.arguments();
            let used = count(registers);
            // One that saves only some of the others reads those.
            declared_further(program, addr)
                .filter(|named| used <= usize::from(named.from) || used == registers.len())
                .unwrap_or(further)
        }
        false => further,
    };
    let further = match further.none() {
        true if runtime.is_none() && declared.is_none() => match count(convention.arguments()) {
            0 => further,
            _ if !super::import_arguments::ignores_further(program, addr) => further,
            named => super::variadic::Further::past(named as u8),
        },
        _ => further,
    };
    let counted = !further.none();
    let unknown = signature.stack_unknown && declared.is_none() && !counted;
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
    // One returning on the stack leaves nothing in the return register.
    let narrow_return = go_runtime.map_or_else(
        || {
            !wide_return
                && !vlk_arch::arch::narrow_registers(image.isa).contains(&vlk_arch::arch::RETURN)
                && signature.stack_results.is_empty()
                && {
                    let narrow_return = |target| summaries(target).narrow_return;
                    built
                        .get_or_init(|| crate::ssa::own(ir()))
                        .as_ref()
                        .is_some_and(|ssa| {
                            let returned =
                                super::returned_width::returned_width(ssa, &narrow_return);
                            let returned = super::returned_width::with_words(
                                program,
                                &std::cell::LazyCell::new(ir),
                                ssa,
                                addr,
                                returned,
                            );
                            returned.width == super::returned_width::Width::Word
                                && returned.entered.is_empty()
                        })
                }
        },
        vlk_prototypes::prototypes::Prototype::narrow_return,
    );
    drop(built);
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
        first_unsettled: signature.first_unsettled,
        stack_bytes: signature.stack_bytes,
        stack_reached: (signature.stack_reached)
            // Go's functions take no further arguments: they ask for the stack pointer of
            // their caller this way.
            .filter(|_| declared.is_none() && !counted && !image.go_code(addr))
            .and_then(|word| u8::try_from(word).ok()),
        indirect_result: signature.indirect_result,
        narrow_return,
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
    let unread = |register: RegisterIndex, (block, position): (usize, usize)| {
        let call = &blocks[block].stmts[position];
        let through = matches!(call.call(), Some(Call { through: Some(through), .. })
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
    if !further.none() {
        return Arguments {
            read: places.read,
            further: Some(Further {
                integers: !further.skips_integers,
                floats: convention.counts_floats_apart() && !further.skips_floats,
            }),
            ..Arguments::leading(convention, named, 0)
                .with_floats(&convention.float_arguments()[..usize::from(further.floats)])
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
    let single = |register: RegisterIndex| {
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
    demands: &dyn Fn() -> Option<FxHashMap<RegisterIndex, u64>>,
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
        wide: wide_arguments(program, addr, signature, demands),
    }
}

/// The first 32 integer arguments whose upper halves the code observes, one bit for each.
/// `demands` gives the bits it observes of each register on entry.
fn wide_arguments(
    program: &Program,
    addr: u64,
    signature: &signature::Signature,
    demands: &dyn Fn() -> Option<FxHashMap<RegisterIndex, u64>>,
) -> u32 {
    let candidates: Vec<(usize, RegisterIndex)> = crate::lift::convention_of(program, addr)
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
    if candidates.is_empty() {
        return 0;
    }
    let observed = demands();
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
    ir.code.blocks = blocks.to_vec().into();
    ir.code.landing_pads = image.landing_pads_of(extent);
    ir.big_endian = image.byte_order() == Some(object::Endianness::Big);
    ir
}

/// Whether some path from the entry reaches a return, an unknown jump, or
/// the end of the code; a call that does not return ends its block in a trap.
pub(super) fn can_return(blocks: &[Block]) -> bool {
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
