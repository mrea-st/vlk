//! Estimated extents must include code reached across another call entry.

use rustc_hash::FxHashSet;

use super::{Decode, Extents, Scan, Transfer};
use crate::loader::{Image, NameSource, Section};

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

/// Makes what follows the last function of a code section, where firmware often has its
/// constants, a read-only section of data.
pub fn separate_data(image: &mut Image, scan: &dyn Scan) {
    let mut found = Vec::new();
    for (index, section) in image.sections.iter().enumerate() {
        let end = section.vaddr.saturating_add(section.size);
        if section.executable
            && section.loaded
            && section.file_size == section.size
            && let Some(offset) = section.file_offset
            && let Some(bytes) = image.bytes_from(section.vaddr, section.size)
            && let Some(start) = scan.trailing_data(image, bytes, section.vaddr)
            && let Some((&last, function)) = image.functions.range(section.vaddr..end).next_back()
            && last < start
        {
            let known = function.size.filter(|_| !function.size_estimated);
            let start = start.max(last.saturating_add(known.unwrap_or(0)));
            if start < end {
                found.push((
                    index,
                    last,
                    Section {
                        vaddr: start,
                        size: end - start,
                        file_offset: Some(offset + (start - section.vaddr)),
                        file_size: end - start,
                        executable: false,
                        read_only: true,
                        ..section.clone()
                    },
                ));
            }
        }
    }
    for (index, last, data) in found {
        let code = &mut image.sections[index];
        code.size -= data.size;
        code.file_size = code.size;
        let size = &mut image.functions.get_mut(&last).expect("found above").size;
        *size = Some(size.unwrap_or(u64::MAX).min(data.vaddr - last));
        image.sections.push(data);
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
