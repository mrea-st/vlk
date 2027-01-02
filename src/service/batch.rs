use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeSet, VecDeque};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

use super::spill::Spill;
use super::structures::Structures;
use super::{Binary, analyzed};
use crate::analysis::shared_structures::{Sharing, Summary};
use crate::analysis::sharing::{
    Placed, declared_alone, defined_callees, definition, neighbors, shared,
};
use crate::analysis::{self, Analysis};
use crate::deadline::passed;
use crate::error::{Error, LiftError, Result};
use crate::program::Program;
use crate::render::{self, Unit};

/// The positions of `functions`, each after those it calls where no cycle prevents it, so
/// that few wait for the definitions of their callees and few analyses are held.
fn callees_first(functions: &[u64], callers: impl Fn(u64) -> Arc<[u64]>) -> Vec<usize> {
    let positions: FxHashMap<u64, usize> = std::iter::zip(functions.iter().copied(), 0..).collect();
    let mut callees = vec![Vec::new(); functions.len()];
    for (callee, &addr) in functions.iter().enumerate() {
        for caller in callers(addr)
            .iter()
            .filter_map(|caller| positions.get(caller))
        {
            callees[*caller].push(callee);
        }
    }
    let mut order = Vec::with_capacity(functions.len());
    let mut seen = vec![false; functions.len()];
    for root in 0..functions.len() {
        let mut path = Vec::new();
        if !std::mem::replace(&mut seen[root], true) {
            path.push((root, callees[root].iter()));
        }
        while let Some((position, left)) = path.last_mut() {
            match left.next() {
                Some(&callee) => {
                    if !std::mem::replace(&mut seen[callee], true) {
                        path.push((callee, callees[callee].iter()));
                    }
                }
                None => {
                    order.push(*position);
                    path.pop();
                }
            }
        }
    }
    order
}

/// The most functions of one request whose analyses are kept for later
/// requests. Those of a larger request, such as every function of a
/// binary, would stay in memory for as long as the binary is open.
const KEPT_ANALYSES: usize = 256;

/// How many functions are rendered between drops of the lifts still kept.
/// A function's own lifts go once it is analysed; these are the ones made
/// to answer what its callers ask of it before then, or after.
const LIFTS_DROPPED_EVERY: usize = 512;

/// How many analyses read back last are kept: the functions rendered next often call or are
/// called by the same ones, whichever thread renders them.
const RECENT: usize = 64;

type Rendered = Result<Unit>;

/// Takes the analysis of each function of a request with its address.
type See<'a> = dyn Fn(u64, &Analysis) + Sync + 'a;

/// The analyses a request made, as made, by address.
type Made = Vec<(u64, Result<Analysis, LiftError>)>;

/// What every function of one request renders with.
struct Request<'a> {
    /// The analyses `original` gave last, the latest at the end.
    recent: Mutex<VecDeque<(u64, Arc<Analysis>)>>,
    spill: &'a Spill,
    structures: Structures<'a>,
    declared: &'a super::decompile::Declared,
    deadline: Option<Instant>,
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

/// The analysis of `addr` with the structures the request shares, read back from where the
/// request stored it. One it did not store is made now and stored.
fn original(
    program: &Program,
    request: &Request<'_>,
    addr: u64,
) -> Result<Result<Arc<Analysis>, LiftError>> {
    passed(request.deadline)?;
    let recent = || request.recent.lock().expect("analyses lock");
    let known = {
        let mut recent = recent();
        let at = recent.iter().position(|(known, _)| *known == addr);
        at.and_then(|at| recent.remove(at))
            .inspect(|known| recent.push_back(known.clone()))
    };
    if let Some((_, analysis)) = known {
        return Ok(Ok(analysis));
    }
    let analyzed = match request.spill.load(addr) {
        Some(analysis) => analysis?,
        None => {
            let Some(function) = program.image().functions.get(&addr) else {
                return Err(Error::NoFunctionAt(addr));
            };
            let analyzed = analyzed(program, None, function, request.deadline)?;
            // What asks for the function from here on reads its analysis; the few
            // questions callers still ask of its body lift it again.
            program.facts().lifts.forget_function(addr);
            request.spill.store(addr, &analyzed)?;
            analyzed
        }
    };
    let analyzed = analyzed.map(|mut analysis| {
        request.structures.apply(&mut analysis.ir);
        Arc::new(analysis)
    });
    passed(request.deadline)?;
    if let Ok(analysis) = &analyzed {
        let mut recent = recent();
        if recent.len() == RECENT {
            recent.pop_front();
        }
        recent.push_back((addr, Arc::clone(analysis)));
    }
    Ok(analyzed)
}

/// Why a pass comes to a function.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Requested,
    /// The rendering of a requested function asks for its analysis.
    Around,
    Other,
}

/// One pass over functions that share structures, by threads that each take some of them.
struct Pass<'a> {
    binary: &'a Binary,
    /// Where to keep each analysis, and whether to give back those made now as well.
    stored: Option<(&'a Spill, bool)>,
    summarized: bool,
    deadline: Option<Instant>,
    started: AtomicUsize,
    made: Mutex<Made>,
}

impl Pass<'_> {
    /// The summary of the function at `addr`, and the functions around one requested.
    fn function(&self, addr: u64, role: Role) -> Result<(Option<Summary>, Vec<u64>)> {
        passed(self.deadline)?;
        let Binary {
            program, derived, ..
        } = self.binary;
        self.binary.drop_lifts(&self.started);
        if self.summarized
            && role == Role::Other
            && let Some(summary) = derived
                .summaries
                .lock()
                .expect("summaries lock")
                .remove(&addr)
        {
            return Ok((summary, Vec::new()));
        }
        let spilled = self.stored.and_then(|(spill, _)| spill.load(addr)?.ok());
        let spill_holds = spilled.is_some();
        let analyzed = match (derived.analyses.get(&addr), spilled) {
            (Some(analysis), _) => std::borrow::Cow::Borrowed(analysis),
            (None, Some(analysis)) => std::borrow::Cow::Owned(analysis),
            (None, None) => {
                let Some(function) = program.image().functions.get(&addr) else {
                    return Ok((None, Vec::new()));
                };
                let analyzed = analyzed(program, None, function, self.deadline)?;
                // What asks for the function from here on reads its
                // analysis; the few questions callers still ask of its
                // body lift it again.
                program.facts().lifts.forget_function(addr);
                std::borrow::Cow::Owned(analyzed)
            }
        };
        let found = match analyzed.as_ref() {
            Ok(analysis) => (
                self.summarized.then(|| {
                    let returns_any = analysis::returns_any_pointer(program, addr);
                    let given =
                        |stmt: &_| analysis::data_accesses::bytes_given(program.image(), stmt);
                    let ranges = &self.binary.data_ranges;
                    Summary::of(
                        &analysis.ir,
                        ranges,
                        &analysis.references,
                        returns_any,
                        &given,
                    )
                }),
                if role == Role::Requested {
                    neighbors(program, analysis)
                } else {
                    Vec::new()
                },
            ),
            Err(_) => (None, Vec::new()),
        };
        let Some((spill, kept)) = self.stored else {
            return Ok(found);
        };
        if !spill_holds {
            spill.store(addr, &analyzed)?;
        }
        if kept
            && role != Role::Other
            && let std::borrow::Cow::Owned(analyzed) = analyzed
        {
            let mut made = self.made.lock().expect("analyses lock");
            made.push((addr, analyzed));
        }
        Ok(found)
    }
}

impl Binary {
    /// What each of `functions` contributes to the structures the functions of the binary
    /// share. Their analyses go into `spill`.
    pub(super) fn summarize(
        &self,
        functions: &[u64],
        spill: Option<&Spill>,
    ) -> Result<Vec<(u64, Option<Summary>)>> {
        let pass = Pass {
            binary: self,
            stored: spill.map(|spill| (spill, false)),
            summarized: true,
            deadline: None,
            started: AtomicUsize::new(0),
            made: Mutex::default(),
        };
        let found = crate::parallel::map(functions, |&addr| {
            let (summary, _) = pass.function(addr, Role::Other)?;
            Ok((addr, summary))
        });
        found.into_iter().collect()
    }

    /// Finds the structures the functions of the binary share, which otherwise the first
    /// function decompiled does.
    pub fn share(&mut self, deadline: Option<Instant>) -> Result<()> {
        self.refresh_project(deadline)?;
        self.sharing(deadline)?;
        Ok(())
    }

    /// Whether what functions share is found, or left unknown.
    pub fn is_shared(&self) -> bool {
        self.derived.sharing.is_some()
    }

    /// Leaves unknown what functions share, for hosts without the memory to find it: each is
    /// printed with the structures it shows itself.
    pub fn share_nothing(&mut self) {
        self.derived.sharing = Some((Arc::new(Sharing::of(&[])), false));
    }

    /// Renders functions concurrently, returning one result per requested address in order:
    /// each as it is printed alone and in the whole program. `render::join` puts them together.
    /// `deadline` limits the entire batch.
    ///
    /// # Panics
    ///
    /// Panics if an analysis cache lock is poisoned by another worker.
    pub fn decompile_many(
        &mut self,
        addresses: &[u64],
        deadline: Option<Instant>,
    ) -> Result<Vec<Result<Unit>>> {
        if let [address] = addresses {
            self.refresh_project(deadline)?;
            passed(deadline)?;
            return Ok(vec![self.decompile_unit(*address, deadline)]);
        }
        self.decompile_all(addresses, deadline, &|_, _| ())
    }

    /// The same of any number of functions, with each analysis shown to `see` with its
    /// address before the function is rendered from it.
    pub(crate) fn decompile_all(
        &mut self,
        addresses: &[u64],
        deadline: Option<Instant>,
        see: &See<'_>,
    ) -> Result<Vec<Result<Unit>>> {
        let kept = addresses.len() <= KEPT_ANALYSES;
        let mut results = self.render_batch(addresses, kept, deadline, see)?;
        let mut units: Vec<&mut Unit> = results.iter_mut().flatten().collect();
        self.close(addresses, &mut units, deadline)?;
        self.forget_spill();
        Ok(results)
    }

    /// What `of` tells of the analysis each of `addresses` is printed from, in their order.
    /// The analyses are not kept.
    pub(crate) fn map_analyses<T: Send>(
        &mut self,
        addresses: &[u64],
        deadline: Option<Instant>,
        of: impl Fn(&Analysis) -> T + Sync,
    ) -> Result<Vec<Result<T>>> {
        let found = self.with_request(addresses, false, deadline, |binary, request| {
            let started = AtomicUsize::new(0);
            let found = crate::parallel::map(addresses, |&addr| {
                binary.drop_lifts(&started);
                let addr = binary.program.image().code_address(addr);
                Ok(binary
                    .own_analysis(addr, request)?
                    .map(|analysis| of(&analysis)))
            });
            found.into_iter().collect()
        })?;
        self.forget_spill();
        Ok(found)
    }

    /// Lets the analyses of a pass go unless a cache takes them.
    fn forget_spill(&mut self) {
        if self.cache.is_none() {
            self.derived.spill = None;
        }
    }

    /// The same, each with what it leaves to the program open. Their analyses are `kept` for
    /// later requests.
    pub(super) fn render_batch(
        &mut self,
        addresses: &[u64],
        kept: bool,
        deadline: Option<Instant>,
        see: &See<'_>,
    ) -> Result<Vec<Result<Unit>>> {
        if addresses.is_empty() {
            return Ok(Vec::new());
        }
        self.with_request(addresses, kept, deadline, |binary, request| {
            binary.render_program(addresses, request, see)
        })
    }

    /// What `answer` makes of a request for `addresses`, whose analyses, and those around
    /// them, are made by then.
    fn with_request<T>(
        &mut self,
        addresses: &[u64],
        kept: bool,
        deadline: Option<Instant>,
        answer: impl FnOnce(&Self, &Request<'_>) -> Result<T>,
    ) -> Result<T> {
        self.refresh_project(deadline)?;
        passed(deadline)?;
        self.symbols();
        let declared = self.declared_signatures(deadline)?;
        self.prepare_summaries(deadline)?;
        // The analyses a cache holds come with the structures.
        let held = self.held_sharing();
        let spill = self.derived.spill.take().unwrap_or_else(Spill::new);
        let answer =
            self.answer_spilled(addresses, &declared, (&spill, kept), held, deadline, answer);
        self.derived.spill = Some(spill);
        answer
    }

    fn answer_spilled<T>(
        &mut self,
        addresses: &[u64],
        declared: &super::decompile::Declared,
        (spill, kept): (&Spill, bool),
        held: Option<Arc<Sharing>>,
        deadline: Option<Instant>,
        answer: impl FnOnce(&Self, &Request<'_>) -> Result<T>,
    ) -> Result<T> {
        let (made_sharing, made) =
            self.share_program(addresses, (spill, kept), held.is_none(), deadline)?;
        let sharing = match held {
            Some(sharing) => sharing,
            None => {
                let sharing = Arc::new(made_sharing.expect("the structures were shared"));
                self.derived.sharing = Some((Arc::clone(&sharing), true));
                sharing
            }
        };
        let given = self.given(deadline)?;
        let request = Request {
            recent: Mutex::default(),
            spill,
            structures: self.printed_structures(&sharing, &given),
            declared,
            deadline,
        };
        let answer = answer(self, &request)?;
        // The analyses as made, before the request shared its structures, serve
        // later requests; what the request shared is its own.
        for (addr, analysis) in made {
            self.derived.analyses.entry(addr).or_insert(analysis);
        }
        Ok(answer)
    }

    /// Runs the call summaries of the whole binary ahead, where threads can
    /// share the work.
    fn prepare_summaries(&self, deadline: Option<Instant>) -> Result<()> {
        if crate::parallel::threads() > 1 {
            analysis::import_arguments::prepare(&self.program);
            return analysis::summary::prepare(&self.program, deadline);
        }
        Ok(())
    }

    /// The structures every function of the binary shares, if an earlier request made them
    /// or the analysis cache holds them.
    pub(super) fn held_sharing(&mut self) -> Option<Arc<Sharing>> {
        if self.derived.sharing.is_none()
            && let Some(cache) = &mut self.cache
            && let Some(sharing) = cache.read_structures()
        {
            self.derived.sharing = Some((Arc::new(sharing), false));
            if self.derived.spill.is_none() {
                self.derived.spill = cache.read_analyses().map(Spill::over);
            }
        }
        self.derived
            .sharing
            .as_ref()
            .map(|(sharing, _)| Arc::clone(sharing))
    }

    /// The structures every function of the binary shares, unified once along
    /// the pointer flow between all of them, so that a function prints them
    /// alike whatever else a request asks for.
    pub(super) fn sharing(&mut self, deadline: Option<Instant>) -> Result<Arc<Sharing>> {
        self.symbols();
        if let Some(sharing) = self.held_sharing() {
            return Ok(sharing);
        }
        self.prepare_summaries(deadline)?;
        let spill = self.derived.spill.take().unwrap_or_else(Spill::new);
        let shared = self.share_program(&[], (&spill, false), true, deadline);
        self.derived.spill = Some(spill);
        let sharing = Arc::new(shared?.0.expect("the structures were shared"));
        self.derived.sharing = Some((Arc::clone(&sharing), true));
        Ok(sharing)
    }

    /// Analyses the functions of `addresses` and those around them into
    /// `spill`, giving back those made now as well where they are to be `kept`.
    /// With `summarized`, does so with every function of the binary too, and
    /// unifies the structures they share along the pointer flow between all of
    /// them.
    fn share_program(
        &self,
        addresses: &[u64],
        (spill, kept): (&Spill, bool),
        summarized: bool,
        deadline: Option<Instant>,
    ) -> Result<(Option<Sharing>, Made)> {
        let image = self.program.image();
        let pass = Pass {
            binary: self,
            stored: Some((spill, kept)),
            summarized,
            deadline,
            started: AtomicUsize::new(0),
            made: Mutex::default(),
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
            pass.function(addr, Role::Requested)
        })) {
            match found {
                Ok((summary, near)) => {
                    summaries.push((*addr, summary));
                    around.extend(near);
                }
                Err(error) => interrupted = interrupted.or(Some(error)),
            }
        }
        if let Some(error) = interrupted {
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
            let role = if around.contains(&addr) {
                Role::Around
            } else {
                Role::Other
            };
            pass.function(addr, role)
        })) {
            match found {
                Ok((summary, _)) => summaries.push((*addr, summary)),
                Err(error) => interrupted = interrupted.or(Some(error)),
            }
        }
        if let Some(error) = interrupted {
            return Err(error);
        }
        // Rendering asks little more of the bodies the analyses were made from.
        let facts = self.program.facts();
        facts.lifts.clear();
        if summarized {
            facts.drop_analyzed();
        }
        let sharing = summarized.then(|| {
            Sharing::of(
                &summaries
                    .iter()
                    .filter_map(|(_, summary)| summary.as_ref())
                    .collect::<Vec<_>>(),
            )
        });
        Ok((sharing, pass.made.into_inner().expect("analyses lock")))
    }

    /// Renders `addresses`, each function once the definitions it calls are
    /// placed, so that its calls pass their arguments as those definitions
    /// declare their parameters. Each analysis goes once its function is
    /// rendered, so that a large request holds only those of the functions
    /// still waiting for callees.
    fn render_program(
        &self,
        addresses: &[u64],
        request: &Request<'_>,
        see: &See<'_>,
    ) -> Result<Vec<Rendered>> {
        let image = self.program.image();
        let code: Vec<u64> = addresses
            .iter()
            .map(|&addr| image.code_address(addr))
            .collect();
        let requested: FxHashSet<u64> = code.iter().copied().collect();
        // The callees that are not requested, each placed by the first that asks for it.
        let claimed = Mutex::new(FxHashSet::default());
        let finished = AtomicUsize::new(0);
        let pending = Mutex::new(Pending::default());
        let results: Mutex<Vec<Option<Rendered>>> =
            Mutex::new((0..code.len()).map(|_| None).collect());
        let failed = Mutex::new(None);
        let common = Mutex::new(render::Common::default());
        let finish = |position: usize, mut result: Rendered| {
            if let Ok(unit) = &mut result {
                unit.share(&mut common.lock().expect("common declarations lock"));
            }
            results.lock().expect("results lock")[position] = Some(result);
        };
        let render = |position: usize| -> Result<()> {
            let addr = code[position];
            let (placed, item, callees) = match self.own_analysis(addr, request)? {
                Ok(analysis) => {
                    see(addr, &analysis);
                    let callees: Vec<u64> =
                        defined_callees(image, &analysis.ir).into_iter().collect();
                    (
                        definition(&self.program, &analysis.ir),
                        Some((Box::new(analysis), callees.clone())),
                        callees,
                    )
                }
                Err(error) => {
                    finish(position, Err(error));
                    (None, None, Vec::new())
                }
            };
            let place = |addr, placed, item, callees: &[u64]| {
                pending
                    .lock()
                    .expect("pending lock")
                    .place(addr, placed, position, item, callees)
            };
            let mut ready = place(addr, placed, item, &callees);
            for callee in callees {
                if requested.contains(&callee)
                    || !claimed.lock().expect("claims lock").insert(callee)
                {
                    continue;
                }
                let placed = match original(&self.program, request, callee)? {
                    Ok(analysis) if declared_alone(&analysis.ir) => {
                        definition(&self.program, &analysis.ir)
                    }
                    Ok(_) => self
                        .own_analysis(callee, request)?
                        .ok()
                        .and_then(|analysis| definition(&self.program, &analysis.ir)),
                    Err(_) => None,
                };
                ready.extend(place(callee, placed, None, &[]));
            }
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
                let rendered = self.render_shared(code[position], *analysis, &parameters, request);
                finish(position, rendered);
            }
            Ok(())
        };
        let positions = callees_first(&code, |addr| {
            crate::lift::transfers::callers(&self.program, addr)
        });
        // Taken in another order, callers would wait for callees that come much later.
        crate::parallel::in_order(&positions, |&position| {
            if failed.lock().expect("failure lock").is_some() {
                return;
            }
            self.drop_lifts(&finished);
            if let Err(error) = render(position) {
                *failed.lock().expect("failure lock") = Some(error);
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

    fn drop_lifts(&self, functions: &AtomicUsize) {
        if functions.fetch_add(1, Ordering::Relaxed) % LIFTS_DROPPED_EVERY
            == LIFTS_DROPPED_EVERY - 1
        {
            self.program.facts().lifts.clear();
        }
    }

    /// The analysis of `addr`, or why this function alone has none.
    fn own_analysis(&self, addr: u64, request: &Request<'_>) -> Result<Result<Analysis>> {
        if !self.program.image().functions.contains_key(&addr) {
            return Ok(Err(Error::NoFunctionAt(addr)));
        }
        match self.shared_one(addr, request) {
            Err(error) if !matches!(error, Error::Lift { .. } | Error::NoFunctionAt(_)) => {
                Err(error)
            }
            result => Ok(result),
        }
    }

    /// The analysis of `addr` after it shared what it shares with the
    /// functions around it.
    fn shared_one(&self, addr: u64, request: &Request<'_>) -> Result<Analysis> {
        let root = original(&self.program, request, addr)?
            .map_err(|source| Error::Lift { addr, source })?;
        shared(&self.program, root, |address| {
            original(&self.program, request, address).map(Result::ok)
        })
    }

    /// Renders the shared analysis of `addr`, with its calls to the
    /// definitions of `parameters` passing what those declare.
    fn render_shared(
        &self,
        addr: u64,
        mut analysis: Analysis,
        parameters: &FxHashMap<u64, Placed>,
        request: &Request<'_>,
    ) -> Rendered {
        let decoded_strings = if self.printing.string_decoding {
            match self.derived.decoded_strings.get(&addr) {
                Some(strings) => strings.clone(),
                None => crate::string_decoding::recover(&self.program, addr, request.deadline)?,
            }
        } else {
            Vec::new()
        };
        crate::analysis::sharing::apply(&mut analysis, parameters);
        analysis.ir.code.blocks.keep_nothing();
        Ok(self
            .render_analysis(
                analysis,
                request.declared,
                &decoded_strings,
                &|addr| Some(request.spill.load(addr)?.ok()?.ok()?.ir),
                request.deadline,
            )?
            .0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn callees_come_before_their_callers_and_every_function_once() {
        // 1 calls 4, which calls 3; 2 and 5 call each other.
        let callers = |addr: u64| -> Arc<[u64]> {
            match addr {
                2 => [5].into(),
                3 => [4].into(),
                4 => [1, 9].into(),
                5 => [2].into(),
                _ => [].into(),
            }
        };
        assert_eq!(callees_first(&[1, 2, 3, 4, 5], callers), [2, 3, 0, 4, 1]);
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
