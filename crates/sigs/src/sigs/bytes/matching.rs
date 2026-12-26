use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use super::{DirectCall, MAX_BYTES, constants, normalize, registers};
use crate::sigs::Signatures;
use crate::sigs::bundled::owned;
use vlk_base::deadline::passed;
use vlk_base::error::Result;
use vlk_loader::loader::library::{Candidate, Certainty, Evidence};
use vlk_loader::loader::{Function, Image};

pub enum MatchScope {
    Unnamed,
    All,
}

struct PossibleMatch {
    /// The positions of the signatures.
    entries: Vec<usize>,
    calls: Vec<DirectCall>,
    name_eligible: bool,
}

pub fn identify(
    image: &Image,
    signatures: &Signatures<'_>,
    deadline: Option<Instant>,
    scope: MatchScope,
) -> Result<Vec<(u64, Evidence)>> {
    if !super::covers_byte_order(image.isa, image.byte_order()) {
        return Ok(Vec::new());
    }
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
        Ok(body_match(image, signatures, function))
    });
    let mut possible = BTreeMap::new();
    let mut evidence = BTreeMap::new();
    for result in found {
        if let Some((addr, body)) = result? {
            if body.name_eligible {
                evidence.insert(addr, (body.entries.clone(), Certainty::Unconfirmed));
            }
            possible.insert(addr, body);
        }
    }
    reject_unmatched_calls(image, signatures, &mut possible, deadline)?;
    let addresses = addresses_by_name(image, signatures, &possible);
    let mut confirmed = FxHashSet::default();
    for (addr, body) in &possible {
        if unique_name(signatures, &body.entries)
            && addresses[signatures.name(body.entries[0])].len() == 1
        {
            confirmed.insert(*addr);
        }
        if let Some((entries, certainty)) = evidence.get_mut(addr) {
            entries.clone_from(&body.entries);
            if !unique_name(signatures, entries) {
                *certainty = Certainty::Ambiguous;
            }
        }
    }
    unconfirm_callers(image, signatures, &possible, &mut confirmed, deadline)?;
    for addr in &confirmed {
        let body = &possible[addr];
        if !body.name_eligible {
            continue;
        }
        let entries: Vec<_> = body
            .entries
            .iter()
            .copied()
            .filter(|entry| {
                destinations_confirmed(image, signatures, body, *entry, &confirmed, &possible)
            })
            .collect();
        evidence.insert(*addr, (entries, Certainty::Exact));
    }
    Ok(evidence
        .into_iter()
        .map(|(addr, (entries, certainty))| {
            let candidates = descriptions(signatures, &entries);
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
fn body_match(
    image: &Image,
    signatures: &Signatures<'_>,
    function: &Function,
) -> Option<(u64, PossibleMatch)> {
    let size = function.size.filter(|size| *size <= MAX_BYTES)?;
    // The body leaves out what pads the function.
    if !signatures.has_size(size.saturating_sub(64)..size + 1)
        || super::outside_arm_mode(image, function.addr)
    {
        return None;
    }
    let bytes = image.read_vaddr(function.addr, size)?;
    let body = normalize::normalize(image.isa, bytes, function.addr, &FxHashSet::default())?;
    let same = signatures.with_body(&body.bytes);
    let others = registers::alternative(image.isa, &body)
        .map_or(0..0, |alternative| signatures.with_body(&alternative));
    if same.is_empty() && others.is_empty() {
        return None;
    }
    let constants = constants::image_constants(image, &body)?;
    let entries: Vec<_> = same
        .chain(others)
        .filter(|entry| signatures.constants(*entry) == constants)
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
fn callers(possible: &BTreeMap<u64, PossibleMatch>) -> FxHashMap<u64, Vec<u64>> {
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
    signatures: &Signatures<'_>,
    possible: &mut BTreeMap<u64, PossibleMatch>,
    deadline: Option<Instant>,
) -> Result<()> {
    let callers = callers(possible);
    let mut pending: BTreeSet<u64> = possible.keys().copied().collect();
    while let Some(addr) = pending.pop_first() {
        passed(deadline)?;
        let Some(body) = possible.get(&addr) else {
            continue;
        };
        let matches = |entry: &usize| {
            let calls = signatures.calls(*entry);
            calls.len() == body.calls.len()
                && body.calls.iter().zip(calls).all(|(call, expected)| {
                    known_name(image, call.target, expected)
                        || possible.get(&call.target).is_some_and(|callee| {
                            let mut entries = callee.entries.iter();
                            entries.any(|entry| signatures.name(*entry) == expected)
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
fn addresses_by_name<'a>(
    image: &Image,
    signatures: &'a Signatures<'_>,
    possible: &BTreeMap<u64, PossibleMatch>,
) -> FxHashMap<&'a [u8], FxHashSet<u64>> {
    let mut addresses: FxHashMap<&[u8], FxHashSet<u64>> = FxHashMap::default();
    for (address, body) in possible {
        for entry in &body.entries {
            addresses
                .entry(signatures.name(*entry))
                .or_default()
                .insert(*address);
        }
    }
    for function in image.functions.values() {
        if !function
            .sources
            .contains(&vlk_loader::loader::NameSource::Signature)
            && let Some(name) = &function.name
            && let Some(known) = addresses.get_mut(name.as_bytes())
        {
            known.insert(function.addr);
        }
        for alias in &function.aliases {
            if let Some(known) = addresses.get_mut(alias.as_bytes()) {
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
    signatures: &Signatures<'_>,
    possible: &BTreeMap<u64, PossibleMatch>,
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
        if !body.entries.iter().any(|entry| {
            destinations_confirmed(image, signatures, body, *entry, confirmed, possible)
        }) {
            confirmed.remove(&addr);
            pending.extend(callers.get(&addr).into_iter().flatten());
        }
    }
    Ok(())
}

fn destinations_confirmed(
    image: &Image,
    signatures: &Signatures<'_>,
    body: &PossibleMatch,
    entry: usize,
    confirmed: &FxHashSet<u64>,
    possible: &BTreeMap<u64, PossibleMatch>,
) -> bool {
    let calls = signatures.calls(entry);
    body.calls.iter().zip(calls).all(|(call, expected)| {
        known_name(image, call.target, expected)
            || (confirmed.contains(&call.target)
                && signatures.name(possible[&call.target].entries[0]) == expected)
    })
}

fn known_name(image: &Image, target: u64, expected: &[u8]) -> bool {
    image.functions.get(&target).is_some_and(|function| {
        (!function
            .sources
            .contains(&vlk_loader::loader::NameSource::Signature)
            && function.name.as_deref().map(str::as_bytes) == Some(expected))
            || function
                .aliases
                .iter()
                .any(|alias| alias.as_bytes() == expected)
    })
}

fn unique_name(signatures: &Signatures<'_>, entries: &[usize]) -> bool {
    let first = signatures.name(entries[0]);
    entries.iter().all(|entry| signatures.name(*entry) == first)
}

fn descriptions(signatures: &Signatures<'_>, entries: &[usize]) -> Vec<Candidate> {
    let named: BTreeSet<_> = entries
        .iter()
        .map(|entry| (signatures.name(*entry), signatures.set(*entry)))
        .collect();
    named
        .into_iter()
        .map(|(name, set)| Candidate {
            name: owned(name),
            set: owned(set),
        })
        .collect()
}
