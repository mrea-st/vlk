use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

use super::Binary;
use super::spill::Spill;
use crate::analysis::shared_structures::{Sharing, Summary};
use crate::analysis::{self, Analysis, Passed};
use crate::deadline::passed;
use crate::error::{Error, LiftError, Result};
use crate::program::Program;
use crate::sigs::Database;

type Analyses = FxHashMap<u64, Arc<Result<Analysis, LiftError>>>;

/// The structures of the binaries this process shared last, by what their
/// analysis depends on, with the bytes they encode to, so that a binary opened
/// again shares them without another pass over all its functions.
static SHARINGS: Mutex<Vec<(String, Arc<Sharing>, usize)>> = Mutex::new(Vec::new());
const SHARINGS_KEPT: usize = 8;
/// The most bytes the kept structures encode to together, so that a process
/// opening many binaries holds a bounded amount of them.
const SHARINGS_BYTES: usize = 64 << 20;

/// Keeps `entry` last among `kept`, in place of one with its key, dropping the
/// oldest until at most `count` entries of at most `bytes` together remain; an entry
/// larger than `bytes` by itself is not kept.
fn keep_within<T>(
    kept: &mut Vec<(String, T, usize)>,
    entry: (String, T, usize),
    count: usize,
    bytes: usize,
) {
    kept.retain(|(known, _, _)| *known != entry.0);
    if entry.2 > bytes {
        return;
    }
    while kept.len() >= count
        || kept.iter().map(|(_, _, held)| held).sum::<usize>() + entry.2 > bytes
    {
        kept.remove(0);
    }
    kept.push(entry);
}

/// The analyses a request holds while it renders, and for a large request
/// how many of its functions still want each of them.
struct Held {
    analyses: Analyses,
    /// For each requested function, how many requested functions not yet
    /// rendered may ask for its analysis. None when every analysis is kept
    /// until the request ends.
    wanted: Option<Wanted>,
}

struct Wanted {
    counts: FxHashMap<u64, usize>,
    /// The requested functions each requested function may ask for: its
    /// callees and the callers `neighbors` can reach.
    asked: FxHashMap<u64, Vec<u64>>,
}

impl Wanted {
    fn new(requested: impl Iterator<Item = u64>, callers: impl Fn(u64) -> Arc<[u64]>) -> Self {
        let mut asked: FxHashMap<u64, Vec<u64>> =
            requested.map(|addr| (addr, Vec::new())).collect();
        let requested: Vec<u64> = asked.keys().copied().collect();
        for &callee in &requested {
            let callers = callers(callee);
            // `neighbors` takes the lowest addresses among callers and
            // callees, so no caller after that many.
            let near = callers.iter().take(NEIGHBORS).copied();
            asked.get_mut(&callee).expect("requested").extend(near);
            for caller in callers.iter() {
                if let Some(asked) = asked.get_mut(caller) {
                    asked.push(callee);
                }
            }
        }
        let mut counts: FxHashMap<u64, usize> = requested.iter().map(|&addr| (addr, 1)).collect();
        for (addr, others) in &mut asked {
            others.sort_unstable();
            others.dedup();
            others.retain(|other| other != addr && counts.contains_key(other));
            for other in others.iter() {
                *counts.get_mut(other).expect("requested") += 1;
            }
        }
        Self { counts, asked }
    }
}

impl Held {
    /// Drops the analyses no function left to render is expected to ask
    /// for, now that `addr` is rendered. One asked for all the same is made
    /// again.
    fn rendered(&mut self, addr: u64) {
        let Some(wanted) = &mut self.wanted else {
            return;
        };
        let Some(asked) = wanted.asked.remove(&addr) else {
            return;
        };
        for other in std::iter::once(addr).chain(asked) {
            if let Some(count) = wanted.counts.get_mut(&other) {
                *count -= 1;
                if *count == 0 {
                    self.analyses.remove(&other);
                }
            }
        }
    }

    fn keeps(&self, addr: u64) -> bool {
        self.wanted
            .as_ref()
            .and_then(|wanted| wanted.counts.get(&addr))
            .is_none_or(|count| *count != 0)
    }
}

/// The most functions of one request whose analyses are kept for later
/// requests. Those of a larger request, such as every function of a
/// binary, would stay in memory for as long as the binary is open.
const KEPT_ANALYSES: usize = 256;

/// How many functions are rendered between drops of the lifts still kept.
/// A function's own lifts go once it is analysed; these are the ones made
/// to answer what its callers ask of it before then, or after.
const LIFTS_DROPPED_EVERY: usize = 512;

const NEIGHBORS: usize = 8;

pub(super) fn neighbors(program: &Program, analysis: &Analysis) -> Vec<u64> {
    let image = &program.image;
    let addr = analysis.ir.addr;
    let ir = &analysis.ir;
    let pointer = |register| {
        ir.pointer_values.contains(&register)
            || ir
                .value_types
                .get(&register)
                .is_some_and(crate::types::CType::is_pointer)
            || ir
                .params
                .iter()
                .any(|param| param.index == register && param.ty.is_pointer())
    };
    let mut neighbors = std::collections::BTreeSet::new();
    let mut required = std::collections::BTreeSet::new();
    let statements = ir.blocks.iter().flat_map(|block| &block.stmts);
    for stmt in statements {
        let crate::ir::Stmt::Call {
            target: Some(target),
            through: None,
            args: Some(args),
            outputs,
            ..
        } = stmt
        else {
            continue;
        };
        let Some(function) = image.functions.get(target) else {
            continue;
        };
        let mut pointer_arguments = false;
        let mut stack_arguments = false;
        for arg in args {
            let mut reads = rustc_hash::FxHashSet::default();
            crate::ir::visit::collect_reads(arg, &mut reads);
            stack_arguments |=
                !image.go_code(addr) && reads.contains(&crate::arch::stack_pointer(ir.isa));
            pointer_arguments |= reads.into_iter().any(pointer);
        }
        let pointer_dependency = pointer_arguments
            || outputs.iter().any(|output| pointer(output.dest.index))
            || (!image.go_code(*target)
                && analysis::summary::parameter_kinds(program, *target).pointers != 0);
        if pointer_dependency
            || stack_arguments
            || (!image.go_code(*target)
                && !function.sources.contains(&crate::loader::NameSource::Plt))
        {
            neighbors.insert(*target);
            if pointer_dependency
                || (!image.go_code(addr) && !ir.structures.is_empty())
                || (!image.go_code(*target)
                    && analysis::summary::needs_parameter_analysis(program, *target))
            {
                required.insert(*target);
            }
        }
    }
    if ir.params.iter().any(|param| param.ty.is_pointer()) {
        let callers = analysis::results::callers(program, addr);
        neighbors.extend(callers.iter());
        required.extend(callers.iter());
    }
    neighbors.remove(&addr);
    // Prune after the limit so skipped callees do not change the sharing neighborhood.
    neighbors
        .into_iter()
        .take(NEIGHBORS)
        .filter(|addr| required.contains(addr))
        .collect()
}

/// The types of the arguments a call of a definition passes, in the order it
/// passes them, and which of them each parameter takes.
#[derive(Clone)]
pub(super) struct Placed {
    convention: crate::types::Convention,
    types: Vec<crate::types::CType>,
    order: Vec<Passed>,
    /// The structures the parameters are, and those within them.
    structures: Vec<crate::types::Structure>,
    returns: crate::types::CType,
}

/// The parameters of `ir` as its definition declares them, or None for a
/// definition whose calls take what it declares some other way. Its calls
/// list the arguments in that order already when `as_declared`.
fn placed_parameters(ir: &crate::ir::FunctionIr, as_declared: bool) -> Option<Placed> {
    if ir.variadic
        || matches!(
            ir.convention,
            crate::types::Convention::GoAmd64
                | crate::types::Convention::GoArm64
                | crate::types::Convention::GoAbi0
                | crate::types::Convention::GoAbi0Arm64
        )
        || ir.params.iter().any(|param| {
            !param.ty.is_pointer() && param.ty.integer().is_none() && !param.ty.is_sse_float()
        })
    {
        return None;
    }
    // A definition that prints its declaration's aggregate parameters
    // takes them as the declaration says, not as recovered.
    if crate::render::prints_declaration(ir) {
        return None;
    }
    // The parameters, each with where a call passes it: a call lists
    // the integer registers, then the stack, then the float registers,
    // then the address of a result returned in memory.
    let integers = ir.convention.arguments();
    let floats = ir.convention.float_arguments();
    let word = crate::arch::pointer_bytes(ir.isa);
    let mut declared = Vec::new();
    let mut structures: Vec<crate::types::Structure> = Vec::new();
    let mut registers = ir.params.iter();
    for position in 0..ir.params.len().saturating_add(ir.stack_params.len()) {
        if let Some(param) = ir
            .stack_params
            .iter()
            .find(|param| param.position == position)
        {
            let carried = match &param.ty {
                crate::types::CType::Named(name) => name
                    .strip_prefix("struct ")
                    .map(|name| analysis::indirect_result::carried(&ir.structures, name))
                    .unwrap_or_default(),
                _ => Vec::new(),
            };
            let words = if carried.is_empty() {
                1
            } else {
                param.size.div_ceil(u64::from(word)) as usize
            };
            for structure in carried {
                if !structures.iter().any(|known| known.name == structure.name) {
                    structures.push(structure);
                }
            }
            declared.push(((1, position), param.ty.clone(), words));
        } else if let Some(param) = registers.next() {
            let place = integers
                .iter()
                .position(|register| *register == param.index)
                .map(|at| (0, at))
                .or_else(|| {
                    floats
                        .iter()
                        .position(|register| *register == param.index)
                        .map(|at| (2, at))
                })
                .or_else(|| {
                    (ir.convention.indirect_result() == Some(param.index)).then_some((3, 0))
                });
            declared.push((place?, param.ty.clone(), 1));
        }
    }
    let mut passed: Vec<usize> = (0..declared.len()).collect();
    if !as_declared {
        passed.sort_by_key(|index| declared[*index].0);
    }
    let mut types = Vec::new();
    let mut order = vec![Passed::Argument(0); declared.len()];
    for index in passed {
        let (_, ty, words) = &declared[index];
        let first = types.len();
        if structures.iter().any(|structure| {
            matches!(ty, crate::types::CType::Named(name)
                if name.strip_prefix("struct ") == Some(&structure.name))
        }) {
            types.extend(std::iter::repeat_n(
                crate::types::CType::int(word, true),
                *words,
            ));
            order[index] = Passed::Structure(ty.clone(), first..types.len());
        } else {
            types.push(ty.clone());
            order[index] = Passed::Argument(first);
        }
    }
    Some(Placed {
        convention: ir.convention,
        types,
        order,
        structures,
        returns: ir.ret_type.clone(),
    })
}

type Rendered = Result<String>;

/// The analyses a request made, as made, by address.
type Made = Vec<(u64, Result<Analysis, LiftError>)>;

/// What every function of one request renders with.
struct Request<'a> {
    originals: &'a Mutex<Held>,
    spill: &'a Spill,
    sharing: &'a Sharing,
    overrides: &'a std::collections::BTreeMap<u64, crate::types::DeclaredSignature>,
    identified: &'a FxHashMap<u64, String>,
    deadline: Option<Instant>,
}

/// The functions that `ir` calls directly with known arguments.
fn calls(ir: &crate::ir::FunctionIr) -> impl Iterator<Item = u64> + '_ {
    ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match stmt {
            crate::ir::Stmt::Call {
                target: Some(target),
                through: None,
                args: Some(_),
                ..
            } => Some(*target),
            _ => None,
        })
}

/// The definitions of a program placed so far, and the functions waiting
/// to be rendered until the definitions they call are placed.
struct Pending<T> {
    /// The parameters of each function analysed so far, or None for one
    /// whose calls do not pass what its definition declares.
    placed: FxHashMap<u64, Option<Placed>>,
    /// Each waiting function by its position in the request, with how
    /// many of its callees are not placed yet.
    parked: FxHashMap<usize, (T, usize)>,
    /// The positions waiting for each callee.
    waiting: FxHashMap<u64, Vec<usize>>,
}

impl<T> Default for Pending<T> {
    fn default() -> Self {
        Self {
            placed: FxHashMap::default(),
            parked: FxHashMap::default(),
            waiting: FxHashMap::default(),
        }
    }
}

impl<T> Pending<T> {
    /// Places `addr`, analysed for `position` as `item`, which calls
    /// `callees`, and returns the functions now ready to render.
    fn place(
        &mut self,
        addr: u64,
        placed: Option<Placed>,
        position: usize,
        item: Option<T>,
        callees: &[u64],
    ) -> Vec<(usize, T)> {
        self.placed.entry(addr).or_insert(placed);
        let mut ready = Vec::new();
        for waiter in self.waiting.remove(&addr).unwrap_or_default() {
            let (_, missing) = self.parked.get_mut(&waiter).expect("parked");
            *missing -= 1;
            if *missing == 0 {
                ready.push((waiter, self.parked.remove(&waiter).expect("parked").0));
            }
        }
        if let Some(item) = item {
            let mut missing = 0;
            for &callee in callees {
                if !self.placed.contains_key(&callee) {
                    self.waiting.entry(callee).or_default().push(position);
                    missing += 1;
                }
            }
            if missing == 0 {
                ready.push((position, item));
            } else {
                self.parked.insert(position, (item, missing));
            }
        }
        ready
    }
}

/// Types the calls `analysis` makes to the definitions of `parameters`.
fn apply_parameters(analysis: &mut Analysis, parameters: &FxHashMap<u64, Placed>) {
    apply_returns(analysis, parameters);
    let mut structures = Vec::new();
    for stmt in analysis.ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let crate::ir::Stmt::Call {
            target: Some(target),
            through: None,
            args: Some(args),
            convention,
            ..
        } = stmt
            && let Some(placed) = parameters.get(target)
            && *convention == placed.convention
            && args.len() == placed.types.len()
        {
            analysis
                .callee_parameters
                .insert(*target, placed.types.clone());
            if placed
                .order
                .iter()
                .enumerate()
                .any(|(index, passed)| *passed != Passed::Argument(index))
            {
                structures.extend(&placed.structures);
                analysis.callee_orders.insert(*target, placed.order.clone());
            } else {
                analysis.callee_orders.remove(target);
            }
        }
    }
    for structure in structures {
        if !analysis
            .ir
            .structures
            .iter()
            .any(|known| known.name == structure.name)
        {
            analysis.ir.structures.push(structure.clone());
        }
    }
}

/// Gives the calls `analysis` makes to the definitions of `parameters` the type
/// those return, where it is nothing or an integer.
fn apply_returns(analysis: &mut Analysis, parameters: &FxHashMap<u64, Placed>) {
    for stmt in analysis.ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let crate::ir::Stmt::Call {
            target: Some(target),
            through: None,
            args: Some(args),
            convention,
            ..
        } = stmt
            && let Some(placed) = parameters.get(target)
            && *convention == placed.convention
            && args.len() == placed.types.len()
            && (placed.returns == crate::types::CType::Void || placed.returns.integer().is_some())
        {
            analysis
                .callee_returns
                .insert(*target, placed.returns.clone());
        }
    }
}

/// Shares with the calls between `functions` the parameter types a call
/// cannot pass without knowing them: promoted integers, floats, and the
/// pointers the debug information types, which a caller's buffer converts
/// to only when the call knows its type, and to every call the type its
/// definition returns where that is nothing or an integer, as a batch does.
/// A function `left_out` names shares nothing: a linkage stub, whose
/// import's own declaration types the calls, or a Go function, whose
/// parameters Go's own metadata types.
/// `as_declared` tells the functions whose calls list the arguments in the
/// order of the declaration.
pub(super) fn share_parameters(
    functions: &mut [Analysis],
    left_out: &dyn Fn(u64) -> bool,
    as_declared: &dyn Fn(u64) -> bool,
) {
    let placed: FxHashMap<u64, Placed> = functions
        .iter()
        .filter(|analysis| !left_out(analysis.ir.addr))
        .filter_map(|analysis| {
            placed_parameters(&analysis.ir, as_declared(analysis.ir.addr))
                .map(|placed| (analysis.ir.addr, placed))
        })
        .collect();
    let parameters: FxHashMap<u64, Placed> = functions
        .iter()
        .filter_map(|analysis| {
            let declared_types = analysis.ir.declared_signature.is_some();
            placed
                .get(&analysis.ir.addr)
                .filter(|placed| {
                    !placed.structures.is_empty()
                        || placed.types.iter().any(|ty| {
                            crate::types::promoted_parameter(ty)
                                || ty.is_sse_float()
                                || (declared_types && ty.is_pointer())
                        })
                })
                .map(|placed| (analysis.ir.addr, placed.clone()))
        })
        .collect();
    for analysis in functions {
        apply_parameters(analysis, &parameters);
        apply_returns(analysis, &placed);
    }
}

/// The functions that size the results `root` and its callees return in
/// memory the caller passes: the callees that take such memory, those they
/// pass it on to, and the callers of each.
fn result_dependencies(program: &Program, functions: &[Analysis], root: u64) -> Vec<u64> {
    let image = &program.image;
    if image.isa != crate::target::Isa::AArch64 || image.go_code(root) {
        return Vec::new();
    }
    let takes = |target: u64| {
        image.functions.contains_key(&target)
            && !image.go_code(target)
            && analysis::summary::summary(program, target).indirect_result
    };
    let body = |addr: u64| {
        functions
            .iter()
            .find(|analysis| analysis.ir.addr == addr)
            .map(|analysis| &analysis.ir)
    };
    let direct: Vec<u64> = body(root)
        .into_iter()
        .flat_map(calls)
        .filter(|target| takes(*target))
        .collect();
    let mut wanted = direct.clone();
    for addr in std::iter::once(root).chain(direct) {
        if takes(addr) {
            let callers = analysis::results::callers(program, addr);
            if callers.len() <= crate::analysis::indirect_result::READ_CALLERS {
                wanted.extend(callers.iter());
            }
        }
    }
    // A callee passes the memory on to callees of its own.
    let mut chain = vec![root];
    let mut seen = FxHashSet::default();
    while let Some(addr) = chain.pop() {
        if !seen.insert(addr) {
            continue;
        }
        let Some(ir) = body(addr) else {
            continue;
        };
        for target in calls(ir).filter(|target| takes(*target)) {
            wanted.push(target);
            chain.push(target);
        }
    }
    wanted.sort_unstable();
    wanted.dedup();
    wanted
}

/// The analysis of `root` after it shared parameter types and declarations
/// with the functions around it. `other` gives the analysis of one of those,
/// or None for one to leave out. The analyses already hold the structures the
/// binary shares.
pub(super) fn shared(
    program: &Program,
    root: Analysis,
    mut other: impl FnMut(u64) -> Result<Option<Analysis>>,
) -> Result<Analysis> {
    let image = &program.image;
    let addr = root.ir.addr;
    let neighbors = neighbors(program, &root);
    let dependencies = super::declarations::dependencies(program, &root);
    let mut functions = vec![root];
    for neighbor in neighbors {
        match other(neighbor) {
            Ok(Some(analysis)) => functions.push(analysis),
            Ok(None) => {}
            Err(error) => return Err(error),
        }
    }
    functions.sort_by_key(|analysis| analysis.ir.addr);
    for address in dependencies {
        if functions.iter().any(|analysis| analysis.ir.addr == address) {
            continue;
        }
        match other(address) {
            Ok(Some(analysis)) => functions.push(analysis),
            Ok(None) => {}
            Err(error) => return Err(error),
        }
    }
    let mut asked = FxHashSet::default();
    loop {
        let wanted: Vec<u64> = result_dependencies(program, &functions, addr)
            .into_iter()
            .filter(|address| asked.insert(*address))
            .collect();
        if wanted.is_empty() {
            break;
        }
        for address in wanted {
            if functions.iter().any(|analysis| analysis.ir.addr == address) {
                continue;
            }
            match other(address) {
                Ok(Some(analysis)) => functions.push(analysis),
                Ok(None) => {}
                Err(error) => return Err(error),
            }
        }
    }
    crate::analysis::indirect_result::settle(program, &mut functions, addr);
    share_parameters(
        &mut functions,
        &|address| {
            image.go_code(address)
                || image.functions.get(&address).is_some_and(|function| {
                    function.sources.contains(&crate::loader::NameSource::Plt)
                })
        },
        &|address| crate::lift::pairs32::listed_as_declared(image, address),
    );
    crate::analysis::declarations::recover(program, &mut functions);
    Ok(functions
        .into_iter()
        .find(|analysis| analysis.ir.addr == addr)
        .expect("root belongs to its neighborhood"))
}

/// The analysis of `addr` with the structures the request shares: kept while
/// functions still to render ask for it, read back from where the request
/// stored it, or made now for a function the request did not store.
fn original(
    program: &Program,
    request: &Request<'_>,
    addr: u64,
) -> Result<Arc<Result<Analysis, LiftError>>> {
    let image = &program.image;
    let held = request.originals;
    if let Err(error) = passed(request.deadline) {
        return Err(error);
    }
    if let Some(analysis) = held
        .lock()
        .expect("analysis cache lock")
        .analyses
        .get(&addr)
    {
        return Ok(Arc::clone(analysis));
    }
    let analyzed = match request.spill.load(addr) {
        Some(Ok(analysis)) => analysis,
        Some(Err(error)) => return Err(error),
        None => {
            let Some(function) = image.functions.get(&addr) else {
                return Err(Error::NoFunctionAt(addr));
            };
            let analyzed = match analysis::analyze(program, function, request.deadline) {
                Ok(analysis) => Ok(analysis),
                Err(Error::Lift { source, .. }) => Err(source),
                Err(error) => return Err(error),
            };
            // What asks for the function from here on reads its analysis; the few
            // questions callers still ask of its body lift it again.
            program.lifts.forget_function(addr);
            analyzed
        }
    };
    let analyzed = analyzed.map(|mut analysis| {
        request.sharing.apply(&mut analysis.ir);
        analysis
    });
    if let Err(error) = passed(request.deadline) {
        return Err(error);
    }
    let mut held = held.lock().expect("analysis cache lock");
    if !held.keeps(addr) {
        return Ok(Arc::new(analyzed));
    }
    Ok(Arc::clone(
        held.analyses
            .entry(addr)
            .or_insert_with(|| Arc::new(analyzed)),
    ))
}

impl Binary {
    /// Renders functions concurrently, returning one result per requested address in order.
    /// `deadline` limits the entire batch.
    ///
    /// # Panics
    ///
    /// Panics if an analysis cache lock is poisoned by another worker.
    pub fn decompile_many(
        &mut self,
        addresses: &[u64],
        signatures: Option<&Database>,
        deadline: Option<Instant>,
    ) -> Result<Vec<Result<String>>> {
        self.render_batch(addresses, signatures, deadline, false)
    }

    /// Renders functions to be printed together as one program: as
    /// `decompile_many` does, except that each call to a function among
    /// `addresses` passes its arguments as that function's definition
    /// declares its parameters.
    ///
    /// # Panics
    ///
    /// Panics if an analysis cache lock is poisoned by another worker.
    pub fn decompile_program(
        &mut self,
        addresses: &[u64],
        signatures: Option<&Database>,
        deadline: Option<Instant>,
    ) -> Result<Vec<Result<String>>> {
        self.render_batch(addresses, signatures, deadline, true)
    }

    fn render_batch(
        &mut self,
        addresses: &[u64],
        signatures: Option<&Database>,
        deadline: Option<Instant>,
        program: bool,
    ) -> Result<Vec<Result<String>>> {
        if let Err(error) = self.refresh_project() {
            return Err(error);
        }
        if let Err(error) = passed(deadline) {
            return Err(error);
        }
        if addresses.is_empty() {
            return Ok(Vec::new());
        }
        if addresses.len() == 1 && !program {
            return Ok(vec![self.decompile(addresses[0], signatures, deadline)]);
        }
        let identified: FxHashMap<_, _> = match signatures {
            Some(database) => match self.identify(database, deadline) {
                Ok(result) => result
                    .matches
                    .into_iter()
                    .map(|matched| (matched.addr, matched.matched))
                    .collect(),
                Err(error) => return Err(error),
            },
            None => FxHashMap::default(),
        };
        let overrides = match self.project_signatures(deadline) {
            Ok(overrides) => overrides,
            Err(error) => return Err(error),
        };
        if let Err(error) = self.prepare_summaries(deadline) {
            return Err(error);
        }
        let spill = match Spill::new() {
            Ok(spill) => spill,
            Err(error) => return Err(error),
        };
        let kept = addresses.len() <= KEPT_ANALYSES;
        let held = self.held_sharing();
        let (made_sharing, made) =
            match self.share_program(addresses, Some((&spill, kept)), held.is_none(), deadline) {
                Ok(shared) => shared,
                Err(error) => return Err(error),
            };
        let sharing = match held {
            Some(sharing) => sharing,
            None => {
                let sharing = Arc::new(made_sharing.expect("the structures were shared"));
                self.keep_sharing(&sharing);
                self.sharing = Some((Arc::clone(&sharing), true));
                sharing
            }
        };
        let originals = Mutex::new(Held {
            analyses: Analyses::default(),
            wanted: (!kept).then(|| {
                Wanted::new(
                    addresses
                        .iter()
                        .map(|&addr| self.program.image.code_address(addr)),
                    |addr| analysis::results::callers(&self.program, addr),
                )
            }),
        });
        let results = {
            let request = Request {
                originals: &originals,
                spill: &spill,
                sharing: &sharing,
                overrides: &overrides,
                identified: &identified,
                deadline,
            };
            if program {
                match self.render_program(addresses, &request) {
                    Ok(results) => results,
                    Err(error) => return Err(error),
                }
            } else {
                let finished = AtomicUsize::new(0);
                crate::parallel::map(addresses, |&addr| {
                    self.drop_lifts(&finished);
                    let addr = self.program.image.code_address(addr);
                    let result = self.render_one(addr, &request);
                    originals
                        .lock()
                        .expect("analysis cache lock")
                        .rendered(addr);
                    result
                })
            }
        };
        // The analyses as made, before the request shared its structures, serve
        // later requests; what the request shared is its own.
        for (addr, analysis) in made {
            self.analyses.entry(addr).or_insert(analysis);
        }
        Ok(results)
    }

    /// Runs the call summaries of the whole binary ahead, where threads can
    /// share the work.
    fn prepare_summaries(&self, deadline: Option<Instant>) -> Result<()> {
        if crate::parallel::threads() > 1 {
            return analysis::summary::prepare(
                &self.program,
                deadline,
                analysis::summary::Bodies::Dropped,
            );
        }
        Ok(())
    }

    /// The structures every function of the binary shares, if this process or
    /// the analysis cache holds them.
    fn held_sharing(&mut self) -> Option<Arc<Sharing>> {
        if self.sharing.is_none()
            && let Some(key) = &self.analysis_key
        {
            let kept = SHARINGS
                .lock()
                .expect("sharings lock")
                .iter()
                .find(|(known, _, _)| known == key)
                .map(|(_, sharing, _)| Arc::clone(sharing));
            self.sharing = match kept {
                Some(sharing) => {
                    let unsaved = self
                        .cache
                        .as_ref()
                        .is_some_and(|cache| !cache.holds_structures());
                    Some((sharing, unsaved))
                }
                None => {
                    let read = self
                        .cache
                        .as_mut()
                        .and_then(super::cache::Cache::read_structures)
                        .map(Arc::new);
                    if let Some(sharing) = &read {
                        self.keep_sharing(sharing);
                    }
                    read.map(|sharing| (sharing, false))
                }
            };
        }
        self.sharing
            .as_ref()
            .map(|(sharing, _)| Arc::clone(sharing))
    }

    fn keep_sharing(&self, sharing: &Arc<Sharing>) {
        let Some(key) = &self.analysis_key else {
            return;
        };
        let Ok(bytes) = postcard::to_stdvec(sharing.as_ref()).map(|encoded| encoded.len()) else {
            return;
        };
        keep_within(
            &mut SHARINGS.lock().expect("sharings lock"),
            (key.clone(), Arc::clone(sharing), bytes),
            SHARINGS_KEPT,
            SHARINGS_BYTES,
        );
    }

    /// The structures every function of the binary shares, unified once along
    /// the pointer flow between all of them, so that a function prints them
    /// alike whatever else a request asks for.
    pub(super) fn sharing(&mut self, deadline: Option<Instant>) -> Result<Arc<Sharing>> {
        if let Some(sharing) = self.held_sharing() {
            return Ok(sharing);
        }
        if let Err(error) = self.prepare_summaries(deadline) {
            return Err(error);
        }
        let sharing = match self.share_program(&[], None, true, deadline) {
            Ok((sharing, _)) => Arc::new(sharing.expect("the structures were shared")),
            Err(error) => return Err(error),
        };
        self.keep_sharing(&sharing);
        self.sharing = Some((Arc::clone(&sharing), true));
        Ok(sharing)
    }

    /// Analyses the functions of `addresses` and those around them and keeps
    /// each analysis in the spill of `stored`, giving back those made now as
    /// well where its flag says so. With `summarized`, summarizes every
    /// function of the binary too and unifies the structures they share along
    /// the pointer flow between all of them.
    fn share_program(
        &self,
        addresses: &[u64],
        stored: Option<(&Spill, bool)>,
        summarized: bool,
        deadline: Option<Instant>,
    ) -> Result<(Option<Sharing>, Made)> {
        let image = &self.program.image;
        let made = Mutex::new(Vec::new());
        // Only a pass that keeps no analyses goes on from the summaries an interrupted
        // one made.
        let resumed = summarized && stored.is_none();
        let summarize =
            |addr: u64, around: bool, kept_here: bool| -> Result<(Option<Summary>, Vec<u64>)> {
                if let Err(error) = passed(deadline) {
                    return Err(error);
                }
                if resumed
                    && let Some(summary) =
                        self.summaries.lock().expect("summaries lock").remove(&addr)
                {
                    return Ok((summary, Vec::new()));
                }
                let analyzed = match self.analyses.get(&addr) {
                    Some(analysis) => std::borrow::Cow::Borrowed(analysis),
                    None => {
                        let Some(function) = image.functions.get(&addr) else {
                            return Ok((None, Vec::new()));
                        };
                        let analyzed = match analysis::analyze(&self.program, function, deadline) {
                            Ok(analysis) => Ok(analysis),
                            Err(Error::Lift { source, .. }) => Err(source),
                            Err(error) => return Err(error),
                        };
                        // What asks for the function from here on reads its
                        // analysis; the few questions callers still ask of its
                        // body lift it again.
                        self.program.lifts.forget_function(addr);
                        std::borrow::Cow::Owned(analyzed)
                    }
                };
                let found = match analyzed.as_ref() {
                    Ok(analysis) => (
                        summarized.then(|| Summary::of(&analysis.ir, &self.data_ranges)),
                        if around {
                            neighbors(&self.program, analysis)
                        } else {
                            Vec::new()
                        },
                    ),
                    Err(_) => (None, Vec::new()),
                };
                let Some((spill, kept)) = stored.filter(|_| kept_here) else {
                    return Ok(found);
                };
                if let Err(error) = spill.store(addr, &analyzed) {
                    return Err(error);
                }
                if kept && let std::borrow::Cow::Owned(analyzed) = analyzed {
                    made.lock().expect("analyses lock").push((addr, analyzed));
                }
                Ok(found)
            };
        let requested: BTreeSet<u64> = addresses
            .iter()
            .map(|&addr| image.code_address(addr))
            .collect();
        let mut summaries = Vec::new();
        let mut around = BTreeSet::new();
        let first: Vec<u64> = requested.iter().copied().collect();
        let mut interrupted = None;
        for (addr, found) in first.iter().zip(crate::parallel::map(&first, |&addr| {
            summarize(addr, true, true)
        })) {
            match found {
                Ok((summary, near)) => {
                    summaries.push((*addr, summary));
                    around.extend(near);
                }
                Err(error) => interrupted = interrupted.or(Some(error)),
            }
        }
        let keep = |summaries: Vec<(u64, Option<Summary>)>| {
            if resumed {
                self.summaries
                    .lock()
                    .expect("summaries lock")
                    .extend(summaries);
            }
        };
        if let Some(error) = interrupted {
            keep(summaries);
            return Err(error);
        }
        let rest: Vec<u64> = if summarized {
            image.functions.keys().copied().collect()
        } else {
            around.iter().copied().collect()
        };
        let rest: Vec<u64> = rest
            .into_iter()
            .filter(|addr| !requested.contains(addr))
            .collect();
        for (addr, found) in rest.iter().zip(crate::parallel::map(&rest, |&addr| {
            summarize(addr, false, around.contains(&addr))
        })) {
            match found {
                Ok((summary, _)) => summaries.push((*addr, summary)),
                Err(error) => interrupted = interrupted.or(Some(error)),
            }
        }
        if let Some(error) = interrupted {
            keep(summaries);
            return Err(error);
        }
        let sharing = summarized.then(|| {
            Sharing::of(
                &summaries
                    .iter()
                    .filter_map(|(_, summary)| summary.as_ref())
                    .collect::<Vec<_>>(),
            )
        });
        Ok((sharing, made.into_inner().expect("analyses lock")))
    }

    /// Renders `addresses` as one program: each function once the
    /// definitions it calls are placed, so that its calls pass their
    /// arguments as those definitions declare their parameters. Each
    /// analysis goes once its function is rendered, so that a large
    /// request holds only those of the functions still waiting for callees.
    fn render_program(&self, addresses: &[u64], request: &Request<'_>) -> Result<Vec<Rendered>> {
        let image = &self.program.image;
        let code: Vec<u64> = addresses
            .iter()
            .map(|&addr| image.code_address(addr))
            .collect();
        // The requested functions whose definitions may declare how their
        // calls pass arguments; a call to a linkage stub waits for nothing.
        let defined: FxHashSet<u64> = code
            .iter()
            .copied()
            .filter(|addr| {
                !image.go_code(*addr)
                    && image.functions.get(addr).is_some_and(|function| {
                        !function.sources.contains(&crate::loader::NameSource::Plt)
                    })
            })
            .collect();
        let finished = AtomicUsize::new(0);
        let pending = Mutex::new(Pending::default());
        let results: Mutex<Vec<Option<Rendered>>> =
            Mutex::new((0..code.len()).map(|_| None).collect());
        let failed = Mutex::new(None);
        let finish = |position: usize, result| {
            results.lock().expect("results lock")[position] = Some(result);
            request
                .originals
                .lock()
                .expect("analysis cache lock")
                .rendered(code[position]);
        };
        let positions: Vec<usize> = (0..code.len()).collect();
        crate::parallel::map(&positions, |&position| {
            let addr = code[position];
            if failed.lock().expect("failure lock").is_some() {
                return;
            }
            self.drop_lifts(&finished);
            let shared = if image.functions.contains_key(&addr) {
                self.shared_one(addr, request)
            } else {
                Err(Error::NoFunctionAt(addr))
            };
            let (placed, item, callees) = match shared {
                Ok(analysis) => {
                    let placed = defined
                        .contains(&addr)
                        .then(|| {
                            placed_parameters(
                                &analysis.ir,
                                crate::lift::pairs32::listed_as_declared(image, addr),
                            )
                        })
                        .flatten();
                    let callees = calls(&analysis.ir)
                        .filter(|target| defined.contains(target))
                        .collect::<std::collections::BTreeSet<_>>()
                        .into_iter()
                        .collect();
                    (placed, Some(analysis), callees)
                }
                Err(error @ (Error::Lift { .. } | Error::NoFunctionAt(_))) => {
                    finish(position, Err(error));
                    (None, None, Vec::new())
                }
                Err(error) => {
                    *failed.lock().expect("failure lock") = Some(error);
                    return;
                }
            };
            let ready = pending.lock().expect("pending lock").place(
                addr,
                placed,
                position,
                item.map(|analysis| (analysis, callees.clone())),
                &callees,
            );
            for (position, (analysis, callees)) in ready {
                let parameters: FxHashMap<u64, Placed> = {
                    let pending = pending.lock().expect("pending lock");
                    callees
                        .iter()
                        .filter_map(|callee| {
                            pending.placed[callee]
                                .clone()
                                .map(|placed| (*callee, placed))
                        })
                        .collect()
                };
                let addr = code[position];
                let rendered = self.render_shared(addr, &analysis, Some(&parameters), request);
                finish(position, rendered);
            }
        });
        if let Some(error) = failed.into_inner().expect("failure lock") {
            return Err(error);
        }
        Ok(results
            .into_inner()
            .expect("results lock")
            .into_iter()
            .map(|result| result.expect("every function is rendered"))
            .collect())
    }

    fn drop_lifts(&self, finished: &AtomicUsize) {
        if finished.fetch_add(1, Ordering::Relaxed) % LIFTS_DROPPED_EVERY == LIFTS_DROPPED_EVERY - 1
        {
            self.program.lifts.clear();
        }
    }

    /// The analysis of `addr` after it shared what it shares with the
    /// functions around it.
    fn shared_one(&self, addr: u64, request: &Request<'_>) -> Result<Analysis> {
        let root = match original(&self.program, request, addr) {
            Ok(root) => root,
            Err(error) => return Err(error),
        };
        let root = match root.as_ref() {
            Ok(root) => root,
            Err(source) => {
                return Err(Error::Lift {
                    addr,
                    source: source.clone(),
                });
            }
        };
        shared(&self.program, root.clone(), |address| {
            original(&self.program, request, address)
                .map(|analysis| analysis.as_ref().as_ref().ok().cloned())
        })
    }

    fn render_one(&self, addr: u64, request: &Request<'_>) -> Rendered {
        match self.shared_one(addr, request) {
            Ok(analysis) => self.render_shared(addr, &analysis, None, request),
            Err(error) => Err(error),
        }
    }

    /// Renders the shared analysis of `addr`, with its calls to the
    /// definitions of `parameters` passing what those declare.
    fn render_shared(
        &self,
        addr: u64,
        analysis: &Analysis,
        parameters: Option<&FxHashMap<u64, Placed>>,
        request: &Request<'_>,
    ) -> Rendered {
        let decoded_strings = if self.string_decoding {
            match self.decoded_strings.get(&addr) {
                Some(strings) => strings.clone(),
                None => {
                    match crate::string_decoding::recover(&self.program, addr, request.deadline) {
                        Ok(strings) => strings,
                        Err(error) => return Err(error),
                    }
                }
            }
        } else {
            Vec::new()
        };
        let typed = parameters.map(|parameters| {
            let mut typed = analysis.clone();
            apply_parameters(&mut typed, parameters);
            typed
        });
        match self.render_analysis(
            typed.as_ref().unwrap_or(analysis),
            request.overrides,
            request.identified.get(&addr).map(String::as_str),
            &decoded_strings,
            request.deadline,
        ) {
            Ok(rendered) => Ok(rendered.code),
            Err(error) => Err(error),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn held(requested: &[u64], calls: &[(u64, u64)]) -> Held {
        let wanted = Wanted::new(requested.iter().copied(), |callee| {
            calls
                .iter()
                .filter(|(_, to)| *to == callee)
                .map(|(from, _)| *from)
                .collect()
        });
        Held {
            analyses: requested
                .iter()
                .map(|&addr| (addr, Arc::new(Err(LiftError::NoInstructions))))
                .collect(),
            wanted: Some(wanted),
        }
    }

    fn left(held: &Held) -> Vec<u64> {
        let mut left: Vec<u64> = held.analyses.keys().copied().collect();
        left.sort_unstable();
        left
    }

    #[test]
    fn kept_structures_stay_within_their_count_and_bytes() {
        let entry = |key: &str, bytes| (key.to_owned(), (), bytes);
        let keys = |kept: &Vec<(String, (), usize)>| {
            kept.iter()
                .map(|(key, _, _)| key.clone())
                .collect::<Vec<_>>()
        };
        let mut kept = Vec::new();
        for key in ["a", "b", "c"] {
            keep_within(&mut kept, entry(key, 10), 2, 100);
        }
        assert_eq!(keys(&kept), ["b", "c"]);
        keep_within(&mut kept, entry("d", 85), 2, 100);
        assert_eq!(keys(&kept), ["c", "d"]);
        keep_within(&mut kept, entry("e", 95), 3, 100);
        assert_eq!(keys(&kept), ["e"]);
        keep_within(&mut kept, entry("e", 20), 3, 100);
        keep_within(&mut kept, entry("f", 101), 3, 100);
        assert_eq!(keys(&kept), ["e"]);
        assert_eq!(kept[0].2, 20);
    }

    #[test]
    fn an_analysis_is_dropped_once_it_and_its_callers_are_rendered() {
        // 1 and 2 call 3; 3 calls 4; 5 is alone and 9 was not requested.
        let mut held = held(&[1, 2, 3, 4, 5], &[(1, 3), (2, 3), (3, 4), (9, 4)]);
        held.rendered(5);
        assert_eq!(left(&held), [1, 2, 3, 4]);
        // 3 may still ask for its caller 1.
        held.rendered(1);
        assert_eq!(left(&held), [1, 2, 3, 4]);
        held.rendered(3);
        assert_eq!(left(&held), [2, 3, 4]);
        assert!(!held.keeps(1) && held.keeps(3));
        // 4 may still ask for its caller 3.
        held.rendered(2);
        assert_eq!(left(&held), [3, 4]);
        assert!(held.keeps(9));
        held.rendered(4);
        assert!(left(&held).is_empty());
    }

    #[test]
    fn a_function_rendered_twice_or_calling_itself_counts_once() {
        let mut held = held(&[1, 2, 1], &[(1, 1), (1, 2)]);
        held.rendered(1);
        assert_eq!(left(&held), [1, 2]);
        held.rendered(1);
        assert_eq!(left(&held), [1, 2]);
        held.rendered(2);
        assert!(left(&held).is_empty());
    }

    #[test]
    fn a_callee_asks_for_no_more_callers_than_share_with_it() {
        // 100 is called by 1..=20: only its lowest callers wait for it.
        let callers: Vec<u64> = (1..=20).collect();
        let calls: Vec<(u64, u64)> = callers.iter().map(|&from| (from, 100)).collect();
        let requested: Vec<u64> = callers.iter().copied().chain([100]).collect();
        let mut held = held(&requested, &calls);
        for &caller in &callers[NEIGHBORS..] {
            held.rendered(caller);
        }
        let mut expected: Vec<u64> = callers[..NEIGHBORS].to_vec();
        expected.push(100);
        assert_eq!(left(&held), expected);
        held.rendered(100);
        assert_eq!(left(&held), expected);
        for &caller in &callers[..NEIGHBORS] {
            held.rendered(caller);
        }
        assert!(left(&held).is_empty());
    }

    #[test]
    fn a_request_that_keeps_everything_drops_nothing() {
        let mut held = Held {
            analyses: [(1, Arc::new(Err(LiftError::NoInstructions)))]
                .into_iter()
                .collect(),
            wanted: None,
        };
        held.rendered(1);
        assert!(held.keeps(1) && left(&held) == [1]);
    }

    #[test]
    fn a_function_waits_until_the_definitions_it_calls_are_placed() {
        let mut pending = Pending::<&str>::default();
        // 1 calls 2, 3 and itself.
        assert!(
            pending
                .place(1, None, 0, Some("one"), &[1, 2, 3])
                .is_empty()
        );
        // 2 calls nothing; 4 calls 2, which is placed.
        assert_eq!(pending.place(2, None, 1, Some("two"), &[]), [(1, "two")]);
        assert_eq!(pending.place(4, None, 3, Some("four"), &[2]), [(3, "four")]);
        // 3 did not analyse; 1 may render now.
        assert_eq!(pending.place(3, None, 2, None, &[]), [(0, "one")]);
        assert!(pending.parked.is_empty() && pending.waiting.is_empty());
    }
}
