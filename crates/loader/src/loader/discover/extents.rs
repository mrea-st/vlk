//! Estimated extents must include code reached across another call entry.

use rustc_hash::FxHashSet;

use super::{Decode, Extents, Transfer};
use crate::loader::{Image, NameSource};

pub fn refine(image: &mut Image, decode: &dyn Decode) {
    let mut sizes = Vec::new();
    let known = Extents::new(
        image
            .functions
            .values()
            .filter(|function| !function.size_estimated),
    );
    // The nearest later function that more than a call shows to be one.
    let mut next = u64::MAX;
    for function in image.functions.values().rev() {
        let following = next;
        if !function.sources.contains(&NameSource::Call) {
            next = function.addr;
        }
        if !function.size_estimated {
            continue;
        }
        let Some(section) = image.section_at(function.addr) else {
            continue;
        };
        let section_end = section.vaddr.saturating_add(section.file_size);
        let mut limit = section_end
            .min(following)
            .max(function.addr.saturating_add(function.size.unwrap_or(0)));
        if function.sources.contains(&NameSource::Call)
            && let Some(end) = known.end(function.addr)
        {
            limit = limit.min(end);
        }
        if let Some((&start, _)) = image
            .fragments
            .range(function.addr.saturating_add(1)..)
            .next()
        {
            limit = limit.min(start);
        }
        limit = limit.min(section_end);
        if limit <= function.addr {
            continue;
        }
        let reached = reachable_end(image, decode, function.addr, limit);
        let end = image
            .functions
            .range(reached.max(function.addr.saturating_add(1))..)
            .next()
            .map_or(limit, |(start, _)| limit.min(*start));
        sizes.push((function.addr, end - function.addr));
    }
    for (address, size) in sizes {
        image
            .functions
            .get_mut(&address)
            .expect("function exists")
            .size = Some(size);
    }
}

fn reachable_end(image: &Image, decode: &dyn Decode, start: u64, limit: u64) -> u64 {
    let mut pending = vec![start];
    let mut seen = FxHashSet::default();
    let mut end = start;
    while let Some(mut address) = pending.pop() {
        while (start..limit).contains(&address) && seen.insert(address) {
            let Some(bytes) = image.bytes_from(address, (limit - address).min(15)) else {
                return limit;
            };
            let Some(step) = decode.step(bytes, address) else {
                return limit;
            };
            end = end.max(step.next);
            match step.transfer {
                Transfer::Branch(target) => pending.push(super::relocated(image, address, target)),
                Transfer::Jump(target) => {
                    pending.push(super::relocated(image, address, target));
                    break;
                }
                // An unresolved dispatch can reach cases beyond any candidate boundary.
                Transfer::IndirectJump => return limit,
                Transfer::Return | Transfer::Fault | Transfer::Stop => break,
                Transfer::Next | Transfer::Call(_) => {}
            }
            address = step.next;
        }
    }
    end
}
