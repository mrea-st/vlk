//! Divides what the first function of a binary waits for between processes that have the same
//! file open, for hosts whose threads share no memory. Each process does it with the code
//! that threads do it with, and what one is not given it finds itself, so that the result
//! does not depend on who did what.

use std::sync::Arc;

use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};

use super::Binary;
use super::cache::{Analyses, Storage, packed};
use super::spill::Spill;
use crate::analysis::{import_arguments, shared_structures, summary};
use crate::error::{Error, Result};
use crate::program::{BodyShown, ImportArguments, ParameterKinds, Summary};

/// The steps, each from what the one before it found of all functions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// What the code shows without what is known of other functions.
    Code,
    /// What the callers of each function have to know of it.
    Summaries,
    /// What each function contributes to the structures all of them share.
    Structures,
}

impl Step {
    pub const ALL: [Self; 3] = [Self::Code, Self::Summaries, Self::Structures];
}

/// What one process does without another.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Work {
    Bodies(Vec<u64>),
    /// What the calls of imports show of their arguments, from the bodies with the calls.
    Imports,
    Summaries(Vec<u64>),
    Structures(Vec<u64>),
}

#[derive(Debug)]
pub struct Part {
    pub work: Work,
    /// The places of the parts of the step that are to be done before.
    pub after: Vec<usize>,
}

#[derive(Serialize, Deserialize)]
enum Found {
    Bodies(
        Vec<(u64, Option<Arc<BodyShown>>)>,
        Vec<(u64, Option<import_arguments::CallsShown>)>,
    ),
    Imports(ImportArguments),
    Summaries(Vec<(u64, Summary, Option<ParameterKinds>)>),
    Structures(Vec<(u64, Option<shared_structures::Summary>)>),
}

/// Into how many parts a step is divided at most, so that none is long beside the whole.
const PARTS: u64 = 256;
/// The least code worth a part.
const LEAST: u64 = 256;
/// How many functions stay lifted from one part to the next.
const LIFTED: usize = 4096;

impl Binary {
    /// Divides `step` into parts, in the order to begin them. This binary has to know what
    /// the step before found.
    pub fn divide(&self, step: Step) -> Result<Vec<Part>> {
        let image = self.program.image();
        let mut functions: Vec<(u64, u64)> = image
            .functions
            .values()
            .map(|function| {
                let size = crate::analysis::size_of(image, function);
                (function.addr, size.max(1))
            })
            .collect();
        let whole: u64 = functions.iter().map(|(_, size)| size).sum();
        let share = whole.div_ceil(PARTS).max(LEAST);
        if step == Step::Summaries {
            let functions: Vec<u64> = functions.iter().map(|(addr, _)| *addr).collect();
            let lists = summary::divide(&self.program, &functions, share)?.into_iter();
            let parts = lists.map(|list| Part {
                work: Work::Summaries(list.functions),
                after: list.after,
            });
            return Ok(parts.collect());
        }
        functions.sort_by_key(|(_, size)| std::cmp::Reverse(*size));
        if step == Step::Structures {
            let parts = lists(&functions, share).into_iter().map(|list| Part {
                work: Work::Structures(list),
                after: Vec::new(),
            });
            return Ok(parts.collect());
        }
        // The arguments of imports wait for the calls of them, which are therefore read first.
        let (callers, others): (Vec<_>, Vec<_>) = functions
            .into_iter()
            .partition(|(addr, _)| import_arguments::calls_import(&self.program, *addr));
        let callers = lists(&callers, share);
        let mut parts = vec![Part {
            work: Work::Imports,
            after: (1..=callers.len()).collect(),
        }];
        let bodies = callers.into_iter().chain(lists(&others, share));
        parts.extend(bodies.map(|list| Part {
            work: Work::Bodies(list),
            after: Vec::new(),
        }));
        Ok(parts)
    }

    /// Does a part, and gives what it found for [`Self::add_found`] of another process of
    /// the same build. Where the part analyzes whole functions, `analyses` takes what
    /// [`Self::add_analyses`] of that process needs to print them without doing so again.
    pub fn find_part(&self, work: &Work, analyses: Option<&mut Vec<u8>>) -> Result<Vec<u8>> {
        let facts = self.program.facts();
        let found = match work {
            Work::Bodies(functions) => {
                let calls = import_arguments::calls_in(&self.program, functions);
                summary::read_bodies(&self.program, functions);
                let bodies = functions.iter().copied();
                let bodies = bodies.filter_map(|addr| Some((addr, facts.bodies.get(addr)?)));
                Found::Bodies(bodies.collect(), calls)
            }
            Work::Imports => {
                let calls = self.derived.import_calls.clone();
                Found::Imports(import_arguments::found_from(&self.program, calls).clone())
            }
            Work::Summaries(functions) => {
                summary::prepare_some(&self.program, functions, None)?;
                let summaries = functions.iter().copied().filter_map(|addr| {
                    let summary = facts.summaries.get(addr)?;
                    Some((addr, summary, facts.parameter_kinds.get(addr)))
                });
                Found::Summaries(summaries.collect())
            }
            Work::Structures(functions) => {
                let spill = analyses.is_some().then(Spill::new);
                let summaries = self.summarize(functions, spill.as_ref())?;
                if let (Some(analyses), Some(spill)) = (analyses, spill) {
                    *analyses = packed(&spill).unwrap_or_default();
                }
                Found::Structures(summaries)
            }
        };
        // Callers and callees that other processes settle are kept lifted here to the end.
        if facts.lifts.functions() > LIFTED {
            facts.lifts.clear();
        }
        encoded(&found)
    }

    /// Takes over what another process found with [`Self::find_part`].
    ///
    /// # Panics
    ///
    /// Panics if a thread panicked while it held the lock of the summaries.
    pub fn add_found(&mut self, found: &[u8]) -> Result<()> {
        let found: Found =
            postcard::from_bytes(found).map_err(|error| Error::Internal(error.to_string()))?;
        let facts = self.program.facts();
        match found {
            Found::Bodies(bodies, calls) => {
                facts.bodies.extend(bodies);
                self.derived.import_calls.extend(calls);
            }
            Found::Imports(imports) => {
                self.derived.import_calls = FxHashMap::default();
                // It may have found the same already.
                drop(facts.import_arguments.set(imports));
            }
            Found::Summaries(summaries) => {
                for (addr, summary, kinds) in summaries {
                    if let Some(kinds) = kinds {
                        facts.parameter_kinds.insert(addr, kinds);
                    }
                    facts.summaries.insert(addr, summary);
                }
            }
            Found::Structures(summaries) => {
                let known = self.derived.summaries.get_mut().expect("summaries lock");
                known.extend(summaries);
            }
        }
        Ok(())
    }

    /// Reads analyses that [`Self::find_part`] of another process gave from `storage` when a
    /// function needs them. One the storage has no more is made again.
    pub fn add_analyses(&mut self, storage: Box<dyn Storage>) {
        if let Some(analyses) = Analyses::unpacked(storage) {
            let spill = self.derived.spill.get_or_insert_with(Spill::new);
            spill.add(analyses);
        }
    }
}

/// Divides `functions`, given with their sizes, into lists of about `share` bytes of code.
fn lists(functions: &[(u64, u64)], share: u64) -> Vec<Vec<u64>> {
    let mut lists: Vec<Vec<u64>> = Vec::new();
    let mut room = 0;
    for (addr, size) in functions {
        match lists.last_mut() {
            Some(list) if room > 0 => list.push(*addr),
            _ => {
                lists.push(vec![*addr]);
                room = share;
            }
        }
        room = room.saturating_sub(*size);
    }
    lists
}

fn encoded(found: &Found) -> Result<Vec<u8>> {
    postcard::to_stdvec(found).map_err(|error| Error::Internal(error.to_string()))
}
