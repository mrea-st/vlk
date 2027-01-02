use crate::emulation::{Access, HEAP_SIZE};

use object::pe::{IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_WRITE};
use vlk_loader::loader::pe::Headers;

use super::{Runner, Stop};

pub(super) struct HeapBlock {
    size: u64,
    capacity: u64,
}

pub(super) struct Allocation {
    size: u64,
    pages: Vec<Option<u32>>,
}

fn page_range(address: u64, size: u64) -> Option<(u64, u64)> {
    if size == 0 {
        return None;
    }
    address
        .checked_add(size)
        .and_then(|end| end.checked_add(0xfff))
        .map(|end| (address & !0xfff, end & !0xfff))
}

fn access(protection: u32) -> Result<Access, Stop> {
    match protection {
        0x01 | 0x10 => Ok(Access::None),
        0x02 | 0x20 => Ok(Access::Read),
        0x04 | 0x40 => Ok(Access::ReadWrite),
        _ => Err(Stop::Error(format!(
            "unsupported Windows page protection 0x{protection:x}"
        ))),
    }
}

impl Runner<'_> {
    /// The base of the program mapped around `address`: an allocation the
    /// Windows program filled with the headers and sections of a PE file,
    /// whose image covers the address.
    pub(in crate::eval::emulation::runner) fn windows_mapped_program(
        &self,
        address: u64,
    ) -> Option<u64> {
        let state = self.windows.as_ref()?;
        let (&base, allocation) = state.virtual_allocations.range(..=address).next_back()?;
        if address - base >= allocation.size {
            return None;
        }
        let word = |at: u64, width: u64| {
            (0..width).fold(0u64, |value, index| {
                value | u64::from(self.machine.memory.get(at + index).unwrap_or(0)) << (index * 8)
            })
        };
        if word(base, 2) != 0x5a4d {
            return None;
        }
        let header = base + word(base + 0x3c, 4);
        if header - base > 0x1000 || word(header, 4) != 0x4550 {
            return None;
        }
        (address - base < word(header + 24 + 56, 4)).then_some(base)
    }

    pub(super) fn windows_heap(&mut self, name: &str, args: &[u64]) -> Result<u64, Stop> {
        if args[0] != self.windows_state().heap {
            return Err(Stop::Error(format!(
                "{name}: invalid process heap 0x{:x}",
                args[0]
            )));
        }
        let flags = args[1] as u32;
        let supported = if name == "HeapFree" {
            1
        } else if name == "HeapReAlloc" {
            0x19
        } else {
            9
        };
        if flags & !supported != 0 {
            return Err(Stop::Error(format!(
                "{name}: unsupported flags 0x{flags:x}"
            )));
        }
        if name == "HeapFree" {
            if args[2] != 0 {
                if self
                    .windows_state_mut()
                    .heap_blocks
                    .remove(&args[2])
                    .is_none()
                {
                    return Err(Stop::Error(format!(
                        "HeapFree: unallocated pointer 0x{:x}",
                        args[2]
                    )));
                }
                self.heap.allocations.remove(&args[2]);
            }
            return Ok(1);
        }
        let (old, size) = if name == "HeapReAlloc" {
            (args[2], args[3])
        } else {
            (0, args[2])
        };
        let (old_size, old_capacity) = if name == "HeapReAlloc" {
            let Some(block) = self.windows_state().heap_blocks.get(&old) else {
                return Err(Stop::Error(format!(
                    "HeapReAlloc: unallocated pointer 0x{old:x}"
                )));
            };
            (block.size, block.capacity)
        } else {
            (0, 0)
        };
        let Some(capacity) = size.max(1).checked_add(15).map(|value| value & !15) else {
            return Ok(0);
        };
        let pointer = if old != 0 && capacity <= old_capacity {
            old
        } else if old != 0
            && old.checked_add(old_capacity) == Some(self.heap.next)
            && old
                .checked_add(capacity)
                .is_some_and(|end| end <= self.heap.base + HEAP_SIZE)
        {
            self.heap.next = old + capacity;
            old
        } else if flags & 0x10 != 0 {
            return Ok(0);
        } else {
            self.allocate(capacity)
        };
        if pointer == 0 {
            return Ok(0);
        }
        if old != 0 && pointer != old {
            let bytes = self.bytes_at(old, Some(old_size.min(size) as usize))?;
            self.store_bytes(pointer, &bytes)?;
        }
        if flags & 8 != 0 && size > old_size {
            self.store_bytes(pointer + old_size, &vec![0; (size - old_size) as usize])?;
        }
        if pointer != old {
            self.windows_state_mut().heap_blocks.remove(&old);
            self.heap.allocations.remove(&old);
        }
        let capacity = if pointer == old {
            capacity.max(old_capacity)
        } else {
            capacity
        };
        self.windows_state_mut()
            .heap_blocks
            .insert(pointer, HeapBlock { size, capacity });
        Ok(pointer)
    }

    fn protect_virtual_pages(
        &mut self,
        address: u64,
        size: u64,
        access: Access,
    ) -> Result<(), Stop> {
        match self.machine.space.protect_pages(address, size, access) {
            Ok(()) => Ok(()),
            Err(error) => Err(Stop::Error(error)),
        }
    }

    fn image_headers(&self) -> Result<Headers, Stop> {
        Headers::parse(self.program.image().input()).map_err(Stop::Error)
    }

    /// `VirtualProtect` on memory the program did not allocate itself: the
    /// headers or a section of its file, or the heap.
    fn protect_image_or_heap(&mut self, args: &[u64]) -> Result<u64, Stop> {
        let protection = args[2] as u32;
        let permissions = access(protection)?;
        let Some((start, end)) = page_range(args[0], args[1]) else {
            return self.windows_failure(87);
        };
        if args[3] == 0 {
            return self.windows_failure(998);
        }
        self.check_memory_range(args[3], 4, /* write */ true)?;
        let headers = self.image_headers()?;
        let section = args[0].checked_sub(headers.base).and_then(|address| {
            headers.sections.iter().find(|section| {
                address
                    .checked_sub(section.address.into())
                    .is_some_and(|displacement| displacement < section.size().into())
            })
        });
        // A writable page of a file is copied when it is first written.
        let written = (start..start + 0x1000).any(|at| self.machine.memory.contains(at));
        let of_headers = headers.covers(args[0]);
        let initial = section.map_or(if of_headers { 0x02 } else { 0x04 }, |section| {
            let executable = section.characteristics & IMAGE_SCN_MEM_EXECUTE.0 != 0;
            let writable = section.characteristics & IMAGE_SCN_MEM_WRITE.0 != 0;
            match (executable, writable, written) {
                (true, false, _) => 0x20,
                (true, true, true) => 0x40,
                (true, true, false) => 0x80,
                (false, false, _) => 0x02,
                (false, true, true) => 0x04,
                (false, true, false) => 0x08,
            }
        });
        let protections = &self.windows_state().protections;
        let old = protections.get(&start).copied().unwrap_or(initial);
        self.machine.store(args[3], old.into(), 4);
        let memory = &mut self.machine.space;
        if memory
            .protect_pages(start, end - start, permissions)
            .is_err()
        {
            return self.windows_failure(487);
        }
        let pages = (start..end).step_by(0x1000);
        self.windows_state_mut()
            .protections
            .extend(pages.map(|page| (page, protection)));
        Ok(1)
    }

    pub(super) fn windows_virtual_memory(&mut self, name: &str, args: &[u64]) -> Result<u64, Stop> {
        if name == "VirtualAlloc" {
            return self.virtual_allocate(args);
        }
        if name == "VirtualFree" && args[2] as u32 == 0x8000 && args[1] != 0 {
            return self.windows_failure(87);
        }
        let address = args[0];
        if name == "VirtualProtect"
            && (self.program.image().section_at(address).is_some()
                || self.image_headers()?.covers(address)
                || (self.heap.base..self.heap.base + HEAP_SIZE).contains(&address))
        {
            return self.protect_image_or_heap(args);
        }
        let Some((&base, allocation)) = self
            .windows_state()
            .virtual_allocations
            .range(..=address)
            .next_back()
        else {
            return self.windows_failure(487);
        };
        let allocation_end = base + allocation.size;
        if address >= allocation_end {
            return self.windows_failure(487);
        }
        if name == "VirtualFree" && args[2] as u32 == 0x8000 {
            if address != base {
                return Err(Stop::Error(
                    "VirtualFree with a non-base release address is unsupported".to_owned(),
                ));
            }
            self.windows_state_mut().virtual_allocations.remove(&base);
            self.machine.space.unmap(base);
            self.machine.memory.remove_range(base..allocation_end);
            return Ok(1);
        }
        if name == "VirtualFree" && args[2] as u32 != 0x4000 {
            return self.windows_failure(87);
        }
        let size = if name == "VirtualFree" && args[1] == 0 && address == base {
            allocation.size
        } else {
            args[1]
        };
        let Some((start, end)) =
            page_range(address, size).filter(|(_, end)| *end <= allocation_end)
        else {
            return self.windows_failure(87);
        };
        let first = ((start - base) / 0x1000) as usize;
        let last = ((end - base) / 0x1000) as usize;
        if name == "VirtualProtect" {
            let protection = args[2] as u32;
            let permissions = access(protection)?;
            if allocation.pages[first..last].iter().any(Option::is_none) {
                return self.windows_failure(487);
            }
            let old = allocation.pages[first].expect("committed pages");
            if args[3] == 0 {
                return self.windows_failure(998);
            }
            if let Err(stop) = self.check_memory_range(args[3], 4, /* write */ true) {
                return Err(Stop::Error(format!(
                    "VirtualProtect: invalid output pointer 0x{:x}: {stop:?}",
                    args[3]
                )));
            }
            if args[3] < end && args[3].saturating_add(4) > start {
                return Err(Stop::Error(
                    "VirtualProtect output in the changed region is unsupported".to_owned(),
                ));
            }
            self.protect_virtual_pages(start, end - start, permissions)?;
            self.windows_state_mut()
                .virtual_allocations
                .get_mut(&base)
                .expect("reserved allocation")
                .pages[first..last]
                .fill(Some(protection));
            for (offset, byte) in old.to_le_bytes().into_iter().enumerate() {
                self.machine.set_byte(args[3] + offset as u64, byte);
            }
        } else {
            self.protect_virtual_pages(start, end - start, Access::None)?;
            self.windows_state_mut()
                .virtual_allocations
                .get_mut(&base)
                .expect("reserved allocation")
                .pages[first..last]
                .fill(None);
            self.machine.memory.remove_range(start..end);
        }
        Ok(1)
    }

    fn virtual_allocate(&mut self, args: &[u64]) -> Result<u64, Stop> {
        let flags = args[2] as u32;
        if !matches!(flags, 0x1000 | 0x2000 | 0x3000) {
            return Err(Stop::Error(format!(
                "VirtualAlloc: unsupported allocation flags 0x{flags:x}"
            )));
        }
        let protection = args[3] as u32;
        let permissions = access(protection)?;
        let reserve = flags & 0x2000 != 0 || args[0] == 0;
        let Some((start, end)) = page_range(args[0], args[1]) else {
            return self.windows_failure(87);
        };
        let start = if reserve { start & !0xffff } else { start };
        let size = end - start;
        if size > HEAP_SIZE {
            return self.windows_failure(8);
        }
        let base = if reserve {
            let total: u64 = self
                .windows_state()
                .virtual_allocations
                .values()
                .map(|allocation| allocation.size)
                .sum();
            if total.saturating_add(size) > HEAP_SIZE {
                return self.windows_failure(8);
            }
            let memory = &mut self.machine.space;
            let base = if args[0] == 0 {
                match memory.map_zeroed(size, false) {
                    Ok(base) => base,
                    Err(_) => return self.windows_failure(8),
                }
            } else {
                if start == 0 {
                    return self.windows_failure(487);
                }
                if memory.map(start, size, false).is_err() {
                    return self.windows_failure(487);
                }
                start
            };
            self.protect_virtual_pages(base, size, Access::None)?;
            self.windows_state_mut().virtual_allocations.insert(
                base,
                Allocation {
                    size,
                    pages: vec![None; (size / 0x1000) as usize],
                },
            );
            base
        } else {
            let Some((&base, allocation)) = self
                .windows_state()
                .virtual_allocations
                .range(..=start)
                .next_back()
            else {
                return self.windows_failure(487);
            };
            if end > base + allocation.size {
                return self.windows_failure(487);
            }
            base
        };
        let pointer = if reserve { base } else { start };
        if flags & 0x1000 != 0 {
            let first = ((pointer - base) / 0x1000) as usize;
            let last = first + (size / 0x1000) as usize;
            self.protect_virtual_pages(pointer, size, permissions)?;
            // New reservations are zero-filled; decommit removes stored bytes.
            self.windows_state_mut()
                .virtual_allocations
                .get_mut(&base)
                .expect("reserved allocation")
                .pages[first..last]
                .fill(Some(protection));
        }
        Ok(pointer)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn page_ranges_match_wide_arithmetic() {
        for address in [0, 1, 0xfff, 0x1000, 0xffff_ffff, u64::MAX - 0xfff, u64::MAX] {
            for size in [0, 1, 2, 0xfff, 0x1000, 0x1001, u64::MAX] {
                let wide_end = u128::from(address) + u128::from(size) + 0xfff;
                let expected = if size != 0 && wide_end <= u128::from(u64::MAX) {
                    Some((
                        address / 0x1000 * 0x1000,
                        (wide_end / 0x1000 * 0x1000) as u64,
                    ))
                } else {
                    None
                };
                assert_eq!(page_range(address, size), expected, "{address:x} {size:x}");
            }
        }
    }
}

#[cfg(kani)]
mod proofs {
    #[kani::proof]
    fn page_ranges_cover_the_request() {
        let address: u64 = kani::any();
        let size: u64 = kani::any();
        match super::page_range(address, size) {
            Some((start, end)) => {
                kani::cover!(
                    address % 0x1000 != 0 && end - start > 0x1000,
                    "an unaligned request spans pages"
                );
                let request_end = address + size;
                assert!(
                    start % 0x1000 == 0 && end % 0x1000 == 0,
                    "the range is page aligned"
                );
                assert!(
                    start <= address && request_end <= end,
                    "the range covers the request"
                );
                assert!(
                    address - start < 0x1000,
                    "no page precedes the first touched page"
                );
                assert!(
                    end - request_end < 0x1000,
                    "no page follows the last touched page"
                );
            }
            None => {
                kani::cover!(size != 0, "a non-empty request overflows");
                assert!(
                    size == 0
                        || address
                            .checked_add(size)
                            .and_then(|end| end.checked_add(0xfff))
                            .is_none(),
                    "only empty or overflowing requests are rejected"
                )
            }
        }
    }
}
