use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};

/// Where the code goes on after an instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::lift) enum Flow {
    Next,
    /// A call, with its target where the instruction names it.
    Call(Option<u64>),
    /// A jump, which nothing falls through, with its target where the
    /// instruction names it.
    Jump(Option<u64>),
    /// A conditional branch.
    Branch(u64),
    /// A return.
    End,
    /// A trap that always happens.
    Trap,
}

/// An instruction, with its delay slot where it has one, as the search for
/// function starts sees it.
#[derive(Clone, Copy, Debug)]
pub(in crate::lift) struct Unit {
    pub(in crate::lift) at: u64,
    pub(in crate::lift) next: u64,
    pub(in crate::lift) flow: Flow,
    /// Fills the space between functions.
    pub(in crate::lift) padding: bool,
    /// Does what a function does first: opens its frame, saves its return
    /// address or sets its global pointer.
    pub(in crate::lift) opens: bool,
    /// Begins to set the global pointer from the function's own address,
    /// which only a function's first instructions do.
    pub(in crate::lift) enters: bool,
}

/// The direct calls and jumps among `units`, conditional ones too, each as its
/// address and target.
pub(in crate::lift) fn direct_transfers(units: &[Unit]) -> Vec<(u64, u64)> {
    units
        .iter()
        .filter_map(|unit| match unit.flow {
            Flow::Call(Some(target)) | Flow::Jump(Some(target)) | Flow::Branch(target) => {
                Some((unit.at, target))
            }
            _ => None,
        })
        .collect()
}

/// The addresses that conditional branches pass over or go to forwards, and
/// those they come from.
struct Spans(Vec<(u64, u64)>);

impl Spans {
    fn new(mut spans: Vec<(u64, u64)>) -> Self {
        spans.sort_unstable();
        let mut merged: Vec<(u64, u64)> = Vec::new();
        for (low, high) in spans {
            match merged.last_mut() {
                Some(last) if low <= last.1 => last.1 = last.1.max(high),
                _ => merged.push((low, high)),
            }
        }
        Self(merged)
    }

    fn contains(&self, address: u64) -> bool {
        let after = self.0.partition_point(|(low, _)| *low < address);
        after > 0 && address <= self.0[after - 1].1
    }
}

/// Function starts in code without symbols, the `size` bytes at `base`: the
/// targets of calls, and the first instruction after a return, jump or trap
/// unless the code around it shows that it goes on with the function before
/// it. One that read-only data points at, in `tabled`, is a switch case
/// unless it opens as a function does or follows padding.
pub(in crate::lift) fn function_starts(
    units: &[Unit],
    base: u64,
    size: u64,
    tabled: &FxHashSet<u64>,
) -> Vec<u64> {
    let mut starts = BTreeSet::new();
    let mut spans = Vec::new();
    let mut jumps: FxHashMap<u64, Vec<u64>> = FxHashMap::default();
    let mut leaving: Vec<(u64, u64)> = Vec::new();
    for unit in units {
        match unit.flow {
            // A call to the instruction it returns to only reads where the
            // code runs, and one to itself waits for a linker.
            Flow::Call(Some(target))
                if target.wrapping_sub(base) < size && target != unit.next && target != unit.at =>
            {
                starts.insert(target);
            }
            Flow::Jump(Some(target)) => {
                jumps.entry(target).or_default().push(unit.at);
                leaving.push((unit.at, target));
            }
            // A conditional branch stays in its function, so nothing between
            // it and where it goes starts another.
            Flow::Branch(target) => spans.push((unit.at.min(target), unit.at.max(target))),
            _ => {}
        }
    }
    let spans = Spans::new(spans);
    let mut candidates = Vec::new();
    let mut doubtful = FxHashSet::default();
    let mut entries = FxHashSet::default();
    let mut closed = false;
    let mut padded = false;
    // Where the call just before returns to.
    let mut returns = None;
    let mut next = base;
    for (index, unit) in units.iter().enumerate() {
        // Data lies before a function more often than within one.
        let after_data = std::mem::replace(&mut next, unit.next) != unit.at;
        // A trap that nothing leads to fills space too, but also stands
        // before the first case of a switch without a default.
        let filling =
            unit.flow == Flow::Trap && !jumps.contains_key(&unit.at) && !tabled.contains(&unit.at);
        if unit.padding || filling {
            padded |= closed && unit.padding;
            closed |= matches!(unit.flow, Flow::End | Flow::Trap);
            continue;
        }
        // A frame is not opened right after a call that returns: the caller's
        // is still open there. So that call does not return, and a function
        // starts.
        let after_call = returns == Some(unit.at);
        if (closed || ((after_call || after_data) && (unit.opens || unit.enters)))
            && !spans.contains(unit.at)
        {
            candidates.push(unit.at);
            let opens = units[index..].iter().take(3).any(|unit| unit.opens);
            if tabled.contains(&unit.at) && !opens && !padded {
                doubtful.insert(unit.at);
            }
            if unit.enters {
                entries.insert(unit.at);
            }
        }
        closed = matches!(unit.flow, Flow::Jump(_) | Flow::End | Flow::Trap);
        padded = false;
        returns = match unit.flow {
            Flow::Call(target) if target != Some(unit.next) => Some(unit.next),
            _ => None,
        };
    }
    loop {
        let found: Vec<u64> = candidates
            .iter()
            .enumerate()
            .filter(|(_, candidate)| !starts.contains(*candidate))
            // A doubtful one is a function only when a jump from another
            // function goes to it.
            .filter(|(_, candidate)| {
                !doubtful.contains(*candidate) || jumps.contains_key(candidate)
            })
            .filter(|(index, candidate)| {
                let candidate = **candidate;
                let function = |address: u64| starts.range(..=address).next_back().copied();
                let own = function(candidate.saturating_sub(1));
                // The code before the first start found is a function too.
                let from = own.unwrap_or(base);
                let end = [
                    candidates.get(index + 1).copied(),
                    starts.range(candidate + 1..).next().copied(),
                ]
                .into_iter()
                .flatten()
                .min()
                .unwrap_or(u64::MAX);
                // A jump to it from the function before makes it a part of
                // that function, unless it begins as a function whose
                // predecessor ends by going on to it. A jump back to it from
                // further on is its own.
                let continued = !entries.contains(&candidate)
                    && jumps.get(&candidate).is_some_and(|sources| {
                        sources
                            .iter()
                            .any(|source| *source < candidate && function(*source) == own)
                    });
                // So does a jump between the middle of one and the middle of
                // the other. A jump to what may start a function is a call
                // that does not return here.
                let crosses = |sources: std::ops::Range<u64>, targets: std::ops::Range<u64>| {
                    let first = leaving.partition_point(|(source, _)| *source < sources.start);
                    leaving[first..]
                        .iter()
                        .take_while(|(source, _)| *source < sources.end)
                        .any(|(_, target)| {
                            targets.start < *target
                                && *target < targets.end
                                && candidates.binary_search(target).is_err()
                        })
                };
                !continued
                    && !crosses(candidate..end, from..candidate)
                    && !crosses(from..candidate, candidate..end)
            })
            .map(|(_, candidate)| *candidate)
            .collect();
        if found.is_empty() {
            break;
        }
        starts.extend(found);
    }
    starts.into_iter().collect()
}
