//! Copies supported annotations without replacing destination targets.

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use serde::Serialize;

use super::{Pair, Snapshot};
use crate::deadline::passed;
use crate::error::Result;
use crate::project::{self, Place, Storage, Target};
use crate::service::Binary;
use crate::xrefs::{Kind, Xref};

#[derive(Serialize)]
pub struct Item {
    pub source: Target,
    pub destination: Option<Target>,
    pub reason: &'static str,
}

/// Results of an atomic, non-overwriting project update.
#[derive(Default, Serialize)]
pub struct Report {
    pub copied: Vec<Item>,
    pub skipped: Vec<Item>,
}

/// The references to data in each function.
fn data_uses(snapshot: &Snapshot) -> BTreeMap<u64, Vec<&Xref>> {
    let mut found = BTreeMap::<u64, Vec<&Xref>>::new();
    for reference in &snapshot.references {
        if matches!(reference.kind, Kind::Read | Kind::Write | Kind::Address)
            && snapshot.data_targets.contains(&reference.target)
        {
            found.entry(reference.function).or_default().push(reference);
        }
    }
    found
}

// Every use in an eligible matched function must agree, in both directions.
fn globals(left: &Snapshot, right: &Snapshot, pairs: &[Pair]) -> BTreeMap<u64, u64> {
    type Uses = BTreeMap<u64, BTreeSet<(usize, usize, usize, Kind)>>;
    let (first_references, second_references) = (data_uses(left), data_uses(right));
    let mut first = Uses::new();
    let mut second = Uses::new();
    for (index, pair) in pairs.iter().enumerate() {
        let first_entry = &left.entries[pair.first];
        let second_entry = &right.entries[pair.second];
        if left.isa != right.isa
            || first_entry.shown.hash.is_none()
            || first_entry.shown.hash != second_entry.shown.hash
            || first_entry.constants != second_entry.constants
            || first_entry.shown.block_starts.len() != second_entry.shown.block_starts.len()
        {
            continue;
        }
        for (references, entry, uses) in [
            (&first_references, first_entry, &mut first),
            (&second_references, second_entry, &mut second),
        ] {
            let Some(references) = references.get(&entry.function.addr) else {
                continue;
            };
            let blocks: BTreeMap<u64, usize> = std::iter::zip(&entry.shown.block_starts, 0..)
                .map(|(start, block)| (*start, block))
                .collect();
            for reference in references {
                if let Some(block) = blocks.get(&reference.block) {
                    uses.entry(reference.target).or_default().insert((
                        index,
                        *block,
                        reference.statement,
                        reference.kind,
                    ));
                }
            }
        }
    }
    let by_uses = |uses: Uses| {
        let mut found = BTreeMap::<_, Vec<u64>>::new();
        for (address, uses) in uses {
            found.entry(uses).or_default().push(address);
        }
        found
    };
    let second = by_uses(second);
    by_uses(first)
        .into_iter()
        .filter_map(|(uses, addresses)| {
            match (addresses.as_slice(), second.get(&uses)?.as_slice()) {
                ([first], [second]) => Some((*first, *second)),
                _ => None,
            }
        })
        .collect()
}

/// At the function paired with the one it starts, or at the same offset in a paired
/// function of identical bytes. `None` unless exactly one place is found.
fn comment_address(address: u64, left: &Snapshot, right: &Snapshot, pairs: &[Pair]) -> Option<u64> {
    let mut destinations = BTreeSet::new();
    for pair in pairs {
        let first_entry = &left.entries[pair.first];
        let second_entry = &right.entries[pair.second];
        if address == first_entry.function.addr {
            destinations.insert(second_entry.function.addr);
            continue;
        }
        if left.isa != right.isa
            || first_entry.bytes.is_none()
            || first_entry.bytes != second_entry.bytes
        {
            continue;
        }
        let Some(offset) = address.checked_sub(first_entry.function.addr) else {
            continue;
        };
        let Some(bytes) = &first_entry.bytes else {
            continue;
        };
        if usize::try_from(offset).is_ok_and(|offset| offset < bytes.len())
            && let Some(mapped) = second_entry.function.addr.checked_add(offset)
        {
            destinations.insert(mapped);
        }
    }
    match destinations.len() {
        1 => destinations.first().copied(),
        _ => None,
    }
}

fn target(
    source: &Target,
    left: &Snapshot,
    right: &Snapshot,
    pairs: &[Pair],
    globals: &BTreeMap<u64, u64>,
) -> Option<Target> {
    if let Target::Comment { address } = source {
        return comment_address(*address, left, right, pairs)
            .map(|address| Target::Comment { address });
    }
    if let Target::Structure { place, .. } | Target::Member { place, .. } = source {
        let mut mapped = source.clone();
        let (Target::Structure { place: to, .. } | Target::Member { place: to, .. }) = &mut mapped
        else {
            unreachable!("it was cloned");
        };
        *to = moved(place, left, right, pairs, globals)?;
        return Some(mapped);
    }
    let address = match source {
        Target::Function { address } => *address,
        Target::Signature { function }
        | Target::Parameter { function, .. }
        | Target::Local { function, .. } => *function,
        Target::Global { address } => {
            return globals
                .get(address)
                .map(|address| Target::Global { address: *address });
        }
        Target::Declaration { .. } => return Some(source.clone()),
        Target::Classification { .. }
        | Target::Comment { .. }
        | Target::Structure { .. }
        | Target::Member { .. } => return None,
    };
    let pair = pairs
        .iter()
        .find(|pair| left.entries[pair.first].function.addr == address)?;
    let first_entry = &left.entries[pair.first];
    let second_entry = &right.entries[pair.second];
    let destination = second_entry.function.addr;
    match source {
        Target::Function { .. } => Some(Target::Function {
            address: destination,
        }),
        _ if left.isa != right.isa
            || first_entry.shown.layout.is_none()
            || first_entry.shown.layout != second_entry.shown.layout =>
        {
            None
        }
        Target::Signature { .. } => Some(Target::Signature {
            function: destination,
        }),
        Target::Parameter { storage, .. } | Target::Local { storage, .. } => {
            if matches!(source, Target::Local { .. })
                && (first_entry.bytes.is_none() || first_entry.bytes != second_entry.bytes)
            {
                return None;
            }
            if !first_entry.shown.origins.contains(source) {
                return None;
            }
            let mut storage = storage.clone();
            if let Storage::Definition { block, .. } = &mut storage {
                let index = first_entry
                    .shown
                    .block_starts
                    .iter()
                    .position(|start| start == block)?;
                let start = second_entry.shown.block_starts.get(index)?;
                *block = *start;
            }
            let mapped = if matches!(source, Target::Parameter { .. }) {
                Target::Parameter {
                    function: destination,
                    storage,
                }
            } else {
                Target::Local {
                    function: destination,
                    storage,
                }
            };
            second_entry
                .shown
                .origins
                .contains(&mapped)
                .then_some(mapped)
        }
        _ => None,
    }
}

/// The same place of a structure in the other binary.
fn moved(
    place: &Place,
    left: &Snapshot,
    right: &Snapshot,
    pairs: &[Pair],
    globals: &BTreeMap<u64, u64>,
) -> Option<Place> {
    let as_target = match place.clone() {
        Place::Parameter { function, storage } => Target::Parameter { function, storage },
        Place::Local { function, storage } => Target::Local { function, storage },
        Place::Result { function } => Target::Signature { function },
        Place::Global { address } => Target::Global { address },
    };
    Some(match target(&as_target, left, right, pairs, globals)? {
        Target::Parameter { function, storage } => Place::Parameter { function, storage },
        Target::Local { function, storage } => Place::Local { function, storage },
        Target::Signature { function } => Place::Result { function },
        Target::Global { address } => Place::Global { address },
        _ => return None,
    })
}

pub(super) fn carry(
    second: &Binary,
    left: &Snapshot,
    right: &Snapshot,
    pairs: &[Pair],
    deadline: Option<Instant>,
) -> Result<Report> {
    let (Some(left_project), Some(right_project)) = (&left.project_path, &right.project_path)
    else {
        return Err(project::no_file());
    };
    let same_project = match (
        std::fs::canonicalize(left_project),
        std::fs::canonicalize(right_project),
    ) {
        (Ok(first), Ok(second)) => first == second,
        _ => left_project == right_project,
    };
    let same_file = left.source.file().is_some() && left.source.file() == right.source.file();
    if same_file || same_project {
        return Err(project::error(
            "comparison_destination",
            "annotation transfer requires distinct binaries and project files",
        ));
    }
    let Some(source) = project::load_at(&left.source, left_project, &mut None)? else {
        return Ok(Report::default());
    };
    let globals = globals(left, right, pairs);
    let raw = second.input_options().raw.clone();
    project::update_cached(
        second.source(),
        second.project_path(),
        &mut None,
        |destination| {
            destination.set_raw_mapping(raw.as_ref())?;
            let mut report = Report::default();
            let conflicting_types = source.annotations.iter().any(|annotation| {
                matches!(annotation.target, Target::Declaration { .. })
                    && destination
                        .get(&annotation.target)
                        .is_some_and(|existing| existing != annotation)
            });
            for annotation in &source.annotations {
                passed(deadline)?;
                let mapped = target(&annotation.target, left, right, pairs, &globals);
                let reason = match &mapped {
                    None => Some("no unambiguous compatible target"),
                    Some(target) if destination.get(target).is_some() => {
                        Some("destination already has an annotation")
                    }
                    _ if conflicting_types
                        && (annotation.c_type.is_some()
                            || matches!(
                                annotation.target,
                                Target::Signature { .. } | Target::Declaration { .. }
                            )) =>
                    {
                        Some("destination has a conflicting type declaration")
                    }
                    _ => None,
                };
                if let Some(reason) = reason {
                    report.skipped.push(Item {
                        source: annotation.target.clone(),
                        destination: mapped,
                        reason,
                    });
                    continue;
                }
                let mapped = mapped.expect("unmapped targets were skipped");
                let mut copied = annotation.clone();
                copied.target = mapped.clone();
                destination.set(copied);
                report.copied.push(Item {
                    source: annotation.target.clone(),
                    destination: Some(mapped),
                    reason: "matching target is unannotated",
                });
            }
            passed(deadline)?;
            Ok(report)
        },
    )
}
