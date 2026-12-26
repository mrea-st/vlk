//! The equations that proved an application, which a later check of it tries first. They
//! only choose where that check starts, as it proves again each one it uses: with others
//! the check goes on as it does without them.

use sha2::Digest as _;
use std::collections::BTreeSet;

use super::Candidate;

/// What the hint of an application is kept under, apart from any request's reply.
pub(super) fn key(application: &super::Application) -> crate::Digest {
    super::solver::kept_key(&["hint", &format!("{:?}", application.key())])
}

/// What the key of the last hint of an application recorded at this place is kept under,
/// first with its place among the function's applications, then for any at the same site:
/// what else a check reads changes more often than the equations that prove it.
pub(super) fn places(application: &super::Application) -> [crate::Digest; 2] {
    let starts = |blocks: &[vlk_ir::ir::Block]| {
        let starts: Vec<u64> = blocks.iter().map(|block| block.start).collect();
        format!("{starts:x?}")
    };
    let (before, after) = (starts(&application.before), starts(&application.after));
    let shared = ["place", &application.tag, application.site, &before, &after];
    let index = application.index.to_string();
    let own = [&shared[..], &[&index]].concat();
    [&own[..], &shared].map(super::solver::kept_key)
}

/// The candidates each block is `proved` to start with: the names of those any block does,
/// and for each block which of them it does, four to a hexadecimal digit.
pub(super) fn written(candidates: &[Candidate], proved: &[BTreeSet<usize>]) -> String {
    let named: BTreeSet<usize> = proved.iter().flatten().copied().collect();
    let names: Vec<String> = named.iter().map(|&at| name(&candidates[at])).collect();
    let mut text = names.join(",");
    for block in proved {
        text.push(' ');
        let held: Vec<bool> = named.iter().map(|at| block.contains(at)).collect();
        text.extend(held.chunks(4).map(|four| {
            let digit = four
                .iter()
                .enumerate()
                .map(|(bit, &held)| u32::from(held) << bit)
                .sum();
            char::from_digit(digit, 16).expect("four bits")
        }));
    }
    text
}

/// The candidates `text` names for each of `blocks`, and whether every name is of one; none
/// where it is not of so many blocks.
pub(super) fn read(
    text: &str,
    candidates: &[Candidate],
    blocks: usize,
) -> Option<(Vec<BTreeSet<usize>>, bool)> {
    let mut parts = text.split(' ');
    let names: Vec<&str> = parts.next()?.split(',').collect();
    let numbered: rustc_hash::FxHashMap<String, usize> = candidates
        .iter()
        .enumerate()
        .map(|(number, candidate)| (name(candidate), number))
        .collect();
    let numbers: Vec<Option<usize>> = names.iter().map(|&at| numbered.get(at).copied()).collect();
    let hinted: Vec<BTreeSet<usize>> = parts
        .map(|block| {
            block
                .chars()
                .zip(numbers.chunks(4))
                .flat_map(|(digit, four)| {
                    let digit = digit.to_digit(16).unwrap_or(0);
                    four.iter()
                        .enumerate()
                        .filter(move |(bit, _)| digit >> bit & 1 == 1)
                        .filter_map(|(_, number)| *number)
                })
                .collect()
        })
        .collect();
    (hinted.len() == blocks).then(|| (hinted, numbers.iter().all(Option::is_some)))
}

fn name(candidate: &Candidate) -> String {
    let digest = sha2::Sha256::digest(format!("{candidate:?}"));
    digest[..4]
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}
