use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

use super::Binary;
use super::spill::Spill;
use crate::analysis::shared_structures::{Sharing, Summary};
use crate::analysis::sharing::{NEIGHBORS, Placed, calls, neighbors, placed_parameters, shared};
use crate::analysis::{self, Analysis};
use crate::deadline::passed;
use crate::error::{Error, LiftError, Result};
use crate::program::Program;
use crate::render::Unit;

type Analyses = FxHashMap<u64, Arc<Result<Analysis, LiftError>>>;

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

type Rendered = Result<Unit>;

/// The analyses a request made, as made, by address.
type Made = Vec<(u64, Result<Analysis, LiftError>)>;

/// What every function of one request renders with.
struct Request<'a> {
    originals: &'a Mutex<Held>,
    spill: &'a Spill,
    sharing: &'a Sharing,
    overrides: &'a std::collections::BTreeMap<u64, crate::types::DeclaredSignature>,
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

/// The analysis of `addr` with the structures the request shares: kept while
/// functions still to render ask for it, read back from where the request
/// stored it, or made now for a function the request did not store.
fn original(
    program: &Program,
    request: &Request<'_>,
    addr: u64,
) -> Result<Arc<Result<Analysis, LiftError>>> {
    let image = program.image();
    let held = request.originals;
    passed(request.deadline)?;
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
            program.facts().lifts.forget_function(addr);
            analyzed
        }
    };
    let analyzed = analyzed.map(|mut analysis| {
        request.sharing.apply(&mut analysis.ir);
        analysis
    });
    passed(request.deadline)?;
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
        deadline: Option<Instant>,
    ) -> Result<Vec<Result<String>>> {
        if let [address] = addresses {
            self.refresh_project(deadline)?;
            passed(deadline)?;
            return Ok(vec![self.decompile(*address, deadline)]);
        }
        let units = self.render_batch(addresses, deadline, false)?;
        let codes = crate::parallel::map(&units, |unit| unit.as_ref().ok().map(Unit::code));
        Ok(std::iter::zip(units, codes)
            .map(|(unit, code)| unit.map(|_| code.expect("a rendered function has code")))
            .collect())
    }

    /// Renders functions to be printed together as one program: as
    /// `decompile_many` does, except that each call to a function among
    /// `addresses` passes its arguments as that function's definition
    /// declares its parameters. `render::join` makes the program of them.
    ///
    /// # Panics
    ///
    /// Panics if an analysis cache lock is poisoned by another worker.
    pub fn decompile_program(
        &mut self,
        addresses: &[u64],
        deadline: Option<Instant>,
    ) -> Result<Vec<Result<Unit>>> {
        self.render_batch(addresses, deadline, true)
    }

    fn render_batch(
        &mut self,
        addresses: &[u64],
        deadline: Option<Instant>,
        program: bool,
    ) -> Result<Vec<Result<Unit>>> {
        self.refresh_project(deadline)?;
        passed(deadline)?;
        if addresses.is_empty() {
            return Ok(Vec::new());
        }
        let overrides = self.declared_signatures(deadline)?;
        self.prepare_summaries(deadline)?;
        let spill = Spill::new()?;
        let kept = addresses.len() <= KEPT_ANALYSES;
        let held = self.held_sharing();
        let (made_sharing, made) =
            self.share_program(addresses, Some((&spill, kept)), held.is_none(), deadline)?;
        let sharing = match held {
            Some(sharing) => sharing,
            None => {
                let sharing = Arc::new(made_sharing.expect("the structures were shared"));
                self.derived.sharing = Some((Arc::clone(&sharing), true));
                sharing
            }
        };
        let originals = Mutex::new(Held {
            analyses: Analyses::default(),
            wanted: (!kept).then(|| {
                Wanted::new(
                    addresses
                        .iter()
                        .map(|&addr| self.program.image().code_address(addr)),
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
                deadline,
            };
            if program {
                self.render_program(addresses, &request)?
            } else {
                let finished = AtomicUsize::new(0);
                crate::parallel::map(addresses, |&addr| {
                    self.drop_lifts(&finished);
                    let addr = self.program.image().code_address(addr);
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
            self.derived.analyses.entry(addr).or_insert(analysis);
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

    /// The structures every function of the binary shares, if an earlier request made them
    /// or the analysis cache holds them.
    fn held_sharing(&mut self) -> Option<Arc<Sharing>> {
        if self.derived.sharing.is_none() {
            self.derived.sharing = self
                .cache
                .as_mut()
                .and_then(super::cache::Cache::read_structures)
                .map(|sharing| (Arc::new(sharing), false));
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
        if let Some(sharing) = self.held_sharing() {
            return Ok(sharing);
        }
        self.prepare_summaries(deadline)?;
        let (sharing, _) = self.share_program(&[], None, true, deadline)?;
        let sharing = Arc::new(sharing.expect("the structures were shared"));
        self.derived.sharing = Some((Arc::clone(&sharing), true));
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
        let image = self.program.image();
        let made = Mutex::new(Vec::new());
        // Only a pass that keeps no analyses goes on from the summaries an interrupted
        // one made.
        let resumed = summarized && stored.is_none();
        let summarize =
            |addr: u64, around: bool, kept_here: bool| -> Result<(Option<Summary>, Vec<u64>)> {
                passed(deadline)?;
                if resumed
                    && let Some(summary) = self
                        .derived
                        .summaries
                        .lock()
                        .expect("summaries lock")
                        .remove(&addr)
                {
                    return Ok((summary, Vec::new()));
                }
                let analyzed = match self.derived.analyses.get(&addr) {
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
                        self.program.facts().lifts.forget_function(addr);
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
                spill.store(addr, &analyzed)?;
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
                self.derived
                    .summaries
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
        let image = self.program.image();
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
                    && image
                        .functions
                        .get(addr)
                        .is_some_and(|function| !function.is_import_stub())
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
                                crate::lift::pairs32::listed_as_declared(&self.program, addr),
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
                let rendered = self.render_shared(addr, analysis, Some(&parameters), request);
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
            self.program.facts().lifts.clear();
        }
    }

    /// The analysis of `addr` after it shared what it shares with the
    /// functions around it.
    fn shared_one(&self, addr: u64, request: &Request<'_>) -> Result<Analysis> {
        let root = original(&self.program, request, addr)?;
        let root = (*root).as_ref().map_err(|source| Error::Lift {
            addr,
            source: source.clone(),
        })?;
        shared(&self.program, root.clone(), |address| {
            original(&self.program, request, address)
                .map(|analysis| analysis.as_ref().as_ref().ok().cloned())
        })
    }

    fn render_one(&self, addr: u64, request: &Request<'_>) -> Rendered {
        let analysis = self.shared_one(addr, request)?;
        self.render_shared(addr, analysis, None, request)
    }

    /// Renders the shared analysis of `addr`, with its calls to the
    /// definitions of `parameters` passing what those declare.
    fn render_shared(
        &self,
        addr: u64,
        mut analysis: Analysis,
        parameters: Option<&FxHashMap<u64, Placed>>,
        request: &Request<'_>,
    ) -> Rendered {
        let decoded_strings = if self.string_decoding {
            match self.derived.decoded_strings.get(&addr) {
                Some(strings) => strings.clone(),
                None => crate::string_decoding::recover(&self.program, addr, request.deadline)?,
            }
        } else {
            Vec::new()
        };
        if let Some(parameters) = parameters {
            crate::analysis::sharing::apply(&mut analysis, parameters);
        }
        Ok(self
            .render_analysis(
                &analysis,
                request.overrides,
                &decoded_strings,
                request.deadline,
            )?
            .0)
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
