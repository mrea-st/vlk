use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use super::{DirectCall, MAX_BYTES, MIN_BYTES, constants, normalize, registers};
use crate::sigs::{Database, Entry};
use vlk_base::deadline::passed;
use vlk_base::error::Result;
use vlk_loader::loader::library::{Candidate, Certainty, Evidence};
use vlk_loader::loader::{Function, Image};

pub enum MatchScope {
    Unnamed,
    All,
}

struct PossibleMatch<'database> {
    entries: Vec<&'database Entry>,
    calls: Vec<DirectCall>,
    name_eligible: bool,
}

struct EntryIndex<'database> {
    by_bytes: FxHashMap<&'database [u8], Vec<&'database Entry>>,
    sizes: FxHashSet<u64>,
}

impl<'database> EntryIndex<'database> {
    fn new(database: &'database Database, isa: vlk_base::target::Isa) -> Self {
        let mut by_bytes: FxHashMap<&[u8], Vec<&Entry>> = FxHashMap::default();
        let mut sizes = FxHashSet::default();
        for entry in &database.entries {
            if entry.isa == isa && entry.bytes.len() >= MIN_BYTES {
                by_bytes.entry(&entry.bytes).or_default().push(entry);
                sizes.insert(entry.bytes.len() as u64);
            }
        }
        Self { by_bytes, sizes }
    }
}

pub fn identify(
    image: &Image,
    database: &Database,
    deadline: Option<Instant>,
    scope: MatchScope,
) -> Result<Vec<(u64, Evidence)>> {
    if !super::covers_byte_order(image.isa, image.byte_order()) {
        return Ok(Vec::new());
    }
    let index = EntryIndex::new(database, image.isa);
    let inside_named = super::calls_inside_named_functions(image);
    let functions: Vec<_> = image
        .functions
        .values()
        .filter(|function| {
            !(matches!(scope, MatchScope::Unnamed) && function.name.is_some()
                || inside_named.contains(&function.addr))
        })
        .collect();
    let found = vlk_base::parallel::map(&functions, |function| {
        passed(deadline)?;
        Ok(body_match(image, &index, function))
    });
    let mut possible = BTreeMap::new();
    let mut evidence = BTreeMap::new();
    for result in found {
        match result {
            Ok(Some((addr, body))) => {
                if body.name_eligible {
                    evidence.insert(addr, (body.entries.clone(), Certainty::Unconfirmed));
                }
                possible.insert(addr, body);
            }
            Ok(None) => {}
            Err(error) => return Err(error),
        }
    }
    reject_unmatched_calls(image, &mut possible, deadline)?;
    let addresses = addresses_by_name(image, &possible);
    let mut confirmed = FxHashSet::default();
    for (addr, body) in &possible {
        if unique_name(&body.entries) && addresses[body.entries[0].name.as_str()].len() == 1 {
            confirmed.insert(*addr);
        }
        if let Some((entries, certainty)) = evidence.get_mut(addr) {
            entries.clone_from(&body.entries);
            if !unique_name(entries) {
                *certainty = Certainty::Ambiguous;
            }
        }
    }
    unconfirm_callers(image, &possible, &mut confirmed, deadline)?;
    for addr in &confirmed {
        let body = &possible[addr];
        if !body.name_eligible {
            continue;
        }
        let entries: Vec<_> = body
            .entries
            .iter()
            .copied()
            .filter(|entry| destinations_confirmed(image, body, entry, &confirmed, &possible))
            .collect();
        evidence.insert(*addr, (entries, Certainty::Exact));
    }
    Ok(evidence
        .into_iter()
        .map(|(addr, (entries, certainty))| {
            let candidates = descriptions(&entries, database);
            (
                addr,
                Evidence {
                    candidates,
                    certainty,
                },
            )
        })
        .collect())
}

/// The entries whose bytes and constants equal those of `function`, with
/// its direct calls. `None` when no entry matches.
fn body_match<'database>(
    image: &Image,
    index: &EntryIndex<'database>,
    function: &Function,
) -> Option<(u64, PossibleMatch<'database>)> {
    let size = function.size.filter(|size| *size <= MAX_BYTES)?;
    if !(0..=64).any(|padding| {
        size.checked_sub(padding)
            .is_some_and(|n| index.sizes.contains(&n))
    }) || super::outside_arm_mode(image, function.addr)
    {
        return None;
    }
    let bytes = image.read_vaddr(function.addr, size)?;
    let body = normalize::normalize(image.isa, bytes, function.addr, &FxHashSet::default())?;
    let mut entries = index
        .by_bytes
        .get(body.bytes.as_slice())
        .cloned()
        .unwrap_or_default();
    if let Some(alternative) = registers::alternative(image.isa, &body)
        && let Some(others) = index.by_bytes.get(alternative.as_slice())
    {
        entries.extend_from_slice(others);
    }
    if entries.is_empty() {
        return None;
    }
    let constants = constants::image_constants(image, &body)?;
    let entries: Vec<_> = entries
        .into_iter()
        .filter(|entry| entry.constants == constants)
        .collect();
    if entries.is_empty() {
        return None;
    }
    Some((
        function.addr,
        PossibleMatch {
            entries,
            calls: body.calls,
            name_eligible: body.name_eligible,
        },
    ))
}

/// The possible matches that call each address.
fn callers(possible: &BTreeMap<u64, PossibleMatch<'_>>) -> FxHashMap<u64, Vec<u64>> {
    let mut callers: FxHashMap<u64, Vec<u64>> = FxHashMap::default();
    for (addr, body) in possible {
        for call in &body.calls {
            callers.entry(call.target).or_default().push(*addr);
        }
    }
    callers
}

/// A callee must have the expected name already or an entry of that name among its own.
/// Removing a callee's entry can leave its callers without a match, so they are asked again.
fn reject_unmatched_calls(
    image: &Image,
    possible: &mut BTreeMap<u64, PossibleMatch<'_>>,
    deadline: Option<Instant>,
) -> Result<()> {
    let callers = callers(possible);
    let mut pending: BTreeSet<u64> = possible.keys().copied().collect();
    while let Some(addr) = pending.pop_first() {
        passed(deadline)?;
        let Some(body) = possible.get(&addr) else {
            continue;
        };
        let matches = |entry: &&Entry| {
            entry.calls.len() == body.calls.len()
                && body.calls.iter().zip(&entry.calls).all(|(call, expected)| {
                    known_name(image, call.target, expected)
                        || possible.get(&call.target).is_some_and(|callee| {
                            callee.entries.iter().any(|entry| entry.name == *expected)
                        })
                })
        };
        let entries: Vec<_> = body.entries.iter().copied().filter(matches).collect();
        if entries.len() == body.entries.len() {
            continue;
        }
        if entries.is_empty() {
            possible.remove(&addr);
        } else if let Some(body) = possible.get_mut(&addr) {
            body.entries = entries;
        }
        pending.extend(callers.get(&addr).into_iter().flatten());
    }
    Ok(())
}

/// The addresses that may hold each name among the possible matches: those
/// of the matches themselves and those of functions the image already
/// names so.
fn addresses_by_name<'database>(
    image: &Image,
    possible: &BTreeMap<u64, PossibleMatch<'database>>,
) -> FxHashMap<&'database str, FxHashSet<u64>> {
    let mut addresses: FxHashMap<&str, FxHashSet<u64>> = FxHashMap::default();
    for (address, body) in possible {
        for entry in &body.entries {
            addresses
                .entry(entry.name.as_str())
                .or_default()
                .insert(*address);
        }
    }
    for function in image.functions.values() {
        if !function
            .sources
            .contains(&vlk_loader::loader::NameSource::Signature)
            && let Some(name) = &function.name
            && let Some(known) = addresses.get_mut(name.as_str())
        {
            known.insert(function.addr);
        }
        for alias in &function.aliases {
            if let Some(known) = addresses.get_mut(alias.as_str()) {
                known.insert(function.addr);
            }
        }
    }
    addresses
}

/// Removes from `confirmed` each function none of whose entries has all its
/// callees named or confirmed, until nothing more goes.
fn unconfirm_callers(
    image: &Image,
    possible: &BTreeMap<u64, PossibleMatch<'_>>,
    confirmed: &mut FxHashSet<u64>,
    deadline: Option<Instant>,
) -> Result<()> {
    // Ambiguous destinations cannot confirm a caller, even in a cycle.
    let callers = callers(possible);
    let mut pending: BTreeSet<u64> = confirmed.iter().copied().collect();
    while let Some(addr) = pending.pop_first() {
        passed(deadline)?;
        if !confirmed.contains(&addr) {
            continue;
        }
        let body = &possible[&addr];
        if !body
            .entries
            .iter()
            .any(|entry| destinations_confirmed(image, body, entry, confirmed, possible))
        {
            confirmed.remove(&addr);
            pending.extend(callers.get(&addr).into_iter().flatten());
        }
    }
    Ok(())
}

fn destinations_confirmed(
    image: &Image,
    body: &PossibleMatch<'_>,
    entry: &Entry,
    confirmed: &FxHashSet<u64>,
    possible: &BTreeMap<u64, PossibleMatch<'_>>,
) -> bool {
    body.calls.iter().zip(&entry.calls).all(|(call, expected)| {
        known_name(image, call.target, expected)
            || (confirmed.contains(&call.target)
                && possible[&call.target].entries[0].name == *expected)
    })
}

fn known_name(image: &Image, target: u64, expected: &str) -> bool {
    image.functions.get(&target).is_some_and(|function| {
        (!function
            .sources
            .contains(&vlk_loader::loader::NameSource::Signature)
            && function.name.as_deref() == Some(expected))
            || function.aliases.iter().any(|alias| alias == expected)
    })
}

fn unique_name(entries: &[&Entry]) -> bool {
    entries.iter().all(|entry| entry.name == entries[0].name)
}

fn descriptions(entries: &[&Entry], database: &Database) -> Vec<Candidate> {
    let mut candidates = BTreeSet::new();
    for entry in entries {
        candidates.insert(Candidate {
            name: entry.name.clone(),
            set: entry
                .set
                .clone()
                .unwrap_or_else(|| database.sources.join(", ")),
        });
    }
    candidates.into_iter().collect()
}
