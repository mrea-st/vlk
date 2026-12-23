use std::collections::BTreeMap;

use crate::loader::Function;
use crate::loader::NameSource;
use crate::loader::Section;

mod extents;

pub use extents::refine as refine_sizes;

pub trait Scan: Sync {
    /// Where functions start in the executable section `bytes` of `image`,
    /// loaded at `base`.
    fn function_starts(&self, image: &super::Image, bytes: &[u8], base: u64) -> Vec<u64>;

    /// Whether the section's code begins with a function and not with
    /// padding.
    fn opens(&self, bytes: &[u8]) -> bool;

    /// The global pointer the code at the entry sets, for an instruction
    /// set that has one and a file that does not give it.
    fn global_pointer(&self, _image: &super::Image) -> Option<u64> {
        None
    }

    /// Whether the names a file exports can leave functions between them
    /// unnamed, so that code is scanned though exports name some of it.
    fn scans_beside_exports(&self) -> bool {
        false
    }

    /// What decodes the instructions, for an instruction set whose code
    /// is followed to find called functions and the extents of functions.
    fn decoder(&self) -> Option<&dyn Decode> {
        None
    }

    /// The precision of x87 arithmetic that the start code of a Windows program sets.
    fn start_precision(&self, _image: &super::Image) -> Option<super::X87Precision> {
        None
    }

    /// Where `prologue`, the first instructions of a function, sets the frame register that
    /// its body uses, and how far above the stack pointer.
    fn frame_register(&self, _prologue: &[u8]) -> Option<(u64, i64)> {
        None
    }

    /// Gives `found` what each instruction of `code`, which begins at `start`, reaches.
    fn references(&self, _code: &[u8], _start: u64, _found: &mut dyn FnMut(Reference)) {}

    /// Which of `entries`, the addresses of symbols another module defines, the
    /// code loads an address from and calls or jumps to it.
    fn called_entries(
        &self,
        _image: &mut super::Image,
        _entries: &BTreeMap<u64, String>,
    ) -> Vec<u64> {
        Vec::new()
    }

    /// The address the startup code at the entry passes to the C runtime
    /// as `main`, by the arguments it sets up, for a runtime without a name.
    fn startup_main(&self, _image: &super::Image) -> Option<u64> {
        None
    }
}

/// What an instruction reaches.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Reference {
    Branch(u64),
    /// The address that it forms, or reads or writes at.
    Data(u64),
}

pub trait Decode: Sync {
    /// The instruction that `bytes` begin with at `address`, or none where
    /// they are no instruction.
    fn step(&self, bytes: &[u8], address: u64) -> Option<Step>;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Step {
    pub next: u64,
    pub transfer: Transfer,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Transfer {
    /// To the next instruction, as also after an indirect call.
    Next,
    Call(u64),
    Branch(u64),
    Jump(u64),
    IndirectJump,
    Return,
    /// An instruction that raises an exception.
    Fault,
    /// A breakpoint or a halt.
    Stop,
}

/// The instructions of `bytes` one after the other, each with its address. A byte that
/// begins none is left out.
pub(super) fn sweep(
    decoder: &dyn Decode,
    bytes: &[u8],
    base: u64,
) -> impl Iterator<Item = (u64, Step)> {
    let mut at = 0;
    std::iter::from_fn(move || {
        while let Some(rest) = bytes.get(at..).filter(|rest| !rest.is_empty()) {
            let address = base.wrapping_add(at as u64);
            let step = decoder.step(rest, address);
            let length = step.map_or(1, |step| step.next.wrapping_sub(address).max(1));
            at = at.saturating_add(length as usize);
            if let Some(step) = step {
                return Some((address, step));
            }
        }
        None
    })
}

/// The end of the nearest function that covers each address: from each key to
/// the next, or none where no function does. An entry added up to the end of
/// the function around it leaves these as they are.
pub struct Extents(std::collections::BTreeMap<u64, Option<u64>>);

impl Extents {
    pub fn new<'a>(functions: impl Iterator<Item = &'a super::Function>) -> Self {
        fn close(
            open: &mut Vec<u64>,
            until: u64,
            ends: &mut std::collections::BTreeMap<u64, Option<u64>>,
        ) {
            while let Some(end) = open.pop_if(|end| *end <= until) {
                while open.pop_if(|outer| *outer <= end).is_some() {}
                ends.insert(end, open.last().copied());
            }
        }
        let mut ends = std::collections::BTreeMap::new();
        let mut open = Vec::new();
        for function in functions {
            let size = function.size.filter(|size| *size > 0);
            let Some(end) = size.and_then(|size| function.addr.checked_add(size)) else {
                continue;
            };
            close(&mut open, function.addr, &mut ends);
            ends.insert(function.addr, Some(end));
            open.push(end);
        }
        close(&mut open, u64::MAX, &mut ends);
        Self(ends)
    }

    pub fn end(&self, address: u64) -> Option<u64> {
        let (_, end) = self.0.range(..=address).next_back()?;
        *end
    }
}

/// Keep the enclosing extent available to entries that share its instructions.
pub fn add_entry(image: &mut super::Image, extents: &Extents, address: u64) {
    if image.functions.contains_key(&address) {
        return;
    }
    let size = extents.end(address).map(|end| end - address);
    super::upsert(&mut image.functions, address, None, size, NameSource::Call);
    if let Some(function) = image.functions.get_mut(&address) {
        function.size_estimated = size.is_some();
    }
}

/// Follows the instructions reachable from the known functions and adds
/// the targets of their direct calls, including calls in code inside
/// symbol ranges.
pub fn direct_calls(image: &mut super::Image, decode: &dyn Decode) {
    let mut pending: Vec<u64> = image.functions.keys().copied().collect();
    let mut seen = rustc_hash::FxHashSet::default();
    let mut called = std::collections::BTreeSet::new();
    let extents = Extents::new(image.functions.values());
    let mut section_starts: Vec<u64> = image
        .sections
        .iter()
        .filter(|section| section.loaded)
        .map(|section| section.vaddr)
        .collect();
    section_starts.sort_unstable();
    loop {
        while let Some(address) = pending.pop() {
            let Some(section) = image
                .section_at(address)
                .filter(|section| section.executable)
            else {
                continue;
            };
            if section.holds_stubs() {
                continue;
            }
            // The selected mapping can change at its end or another section's start.
            let next = section_starts.partition_point(|start| *start <= address);
            let mapping_end = section
                .vaddr
                .saturating_add(section.size)
                .min(section_starts.get(next).copied().unwrap_or(u64::MAX));
            let whole = image.bytes_from(address, u64::MAX);
            let Some(bytes) = whole.or_else(|| image.bytes_from(address, 15)) else {
                continue;
            };
            let mut at = address;
            loop {
                if !(section.vaddr..mapping_end).contains(&at) {
                    pending.push(at);
                    break;
                }
                let Some(rest) = bytes
                    .get((at - address) as usize..)
                    .filter(|rest| !rest.is_empty())
                else {
                    break;
                };
                if !seen.insert(at) {
                    break;
                }
                let Some(step) = decode.step(rest, at) else {
                    break;
                };
                match step.transfer {
                    Transfer::Call(target) => {
                        let target = relocated(image, at, target);
                        if target != step.next && image.is_code(target) {
                            called.insert(target);
                        }
                    }
                    Transfer::Branch(target) => pending.push(relocated(image, at, target)),
                    Transfer::Jump(target) => {
                        pending.push(relocated(image, at, target));
                        break;
                    }
                    Transfer::Return | Transfer::IndirectJump | Transfer::Fault => break,
                    Transfer::Next | Transfer::Stop => {}
                }
                if whole.is_none() {
                    pending.push(step.next);
                    break;
                }
                at = step.next;
            }
        }
        let mut added = false;
        while let Some(address) = called.pop_first() {
            if image.functions.contains_key(&address) || image.fragment_at(address).is_some() {
                continue;
            }
            add_entry(image, &extents, address);
            pending.push(address);
            added = true;
            break;
        }
        if !added {
            break;
        }
    }
}

/// The target a relocation gives the branch at `address`, or the one its
/// instruction encodes.
fn relocated(image: &super::Image, address: u64, target: u64) -> u64 {
    image.relocations.get(&address).copied().unwrap_or(target)
}

/// Names the function at `address` as the program's `main`. Where it was unknown, the
/// functions reached only through it are added too.
pub fn add_main(image: &mut super::Image, address: u64, scan: Option<&'static dyn Scan>) {
    let Some(start) = image.code_start(address) else {
        return;
    };
    let known = image.functions.contains_key(&start);
    if !known && image.fragment_at(start).is_none() {
        let extents = Extents::new(image.functions.values());
        add_entry(image, &extents, start);
    }
    if let Some(function) = image.functions.get_mut(&start) {
        function.merge(Some("main".to_owned()), None, NameSource::Call);
        if !known {
            super::load::settle_functions(image, scan);
        }
    }
}

pub fn read_word(bytes: &[u8], offset: usize) -> Option<u32> {
    let end = offset.checked_add(4)?;
    let slice = bytes.get(offset..end)?;
    Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

#[cfg(kani)]
mod proofs {
    #[kani::proof]
    fn instruction_word() {
        let bytes: [u8; 8] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= bytes.len());
        let offset: usize = kani::any();
        let result = super::read_word(&bytes[..len], offset);
        assert_eq!(result.is_some(), offset <= len && len - offset >= 4);
        if let Some(value) = result {
            assert_eq!(value.to_le_bytes(), bytes[offset..offset + 4]);
        }
        kani::cover!(
            len == 8 && offset == 4 && result.is_some(),
            "the last complete word is read"
        );
        kani::cover!(
            offset == usize::MAX && result.is_none(),
            "an overflowing offset is rejected"
        );
    }
}

/// How many words of `code` are ARM instructions that always run, which are
/// most of ARM code and few of the words of Thumb code; and whether they are
/// stored big-endian, as a big-endian image may or may not do.
pub fn arm_instructions(image: &super::Image, code: &[u8]) -> (usize, bool) {
    let always = |last: usize| {
        code.as_chunks::<4>()
            .0
            .iter()
            .filter(|word| word[last] >> 4 == 0xe)
            .count()
    };
    let little = always(3);
    if image.byte_order() == Some(object::Endianness::Big) {
        let big = always(0);
        if big > little {
            return (big, true);
        }
    }
    (little, false)
}

/// Whether code with `always` such words out of `words` is ARM code.
pub fn mostly_arm(always: usize, words: usize) -> bool {
    always * 8 >= words * 3
}

pub(crate) fn estimate_sizes(sections: &[Section], functions: &mut BTreeMap<u64, Function>) {
    let addrs: Vec<u64> = functions.keys().copied().collect();

    for (index, addr) in addrs.iter().enumerate() {
        let Some(func) = functions.get(addr) else {
            continue;
        };
        if func.size.is_some() {
            continue;
        }
        let Some(section) = sections
            .iter()
            .find(|s| s.executable && *addr >= s.vaddr && *addr < s.vaddr.saturating_add(s.size))
        else {
            continue;
        };
        let next = addrs
            .get(index + 1)
            .copied()
            .filter(|next| *next < section.vaddr.saturating_add(section.size));
        let end = next.unwrap_or_else(|| section.vaddr.saturating_add(section.size));
        let delta = end - addr;
        if delta >= 1 {
            let func = functions.get_mut(addr).expect("entry exists");
            func.size = Some(delta);
            func.size_estimated = true;
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn an_address_belongs_to_the_nearest_function_that_covers_it() {
        use super::super::{NameSource, upsert};
        let mut functions = std::collections::BTreeMap::new();
        for (address, size) in [
            (0x10, Some(0x100)),
            (0x20, Some(0x10)),
            (0x28, Some(0x28)),
            (0x40, None),
            (0x110, Some(8)),
            (u64::MAX - 1, Some(4)),
        ] {
            upsert(&mut functions, address, None, size, NameSource::Symtab);
        }
        let extents = super::Extents::new(functions.values());
        for address in (0..0x130).chain([u64::MAX]) {
            let expected = functions
                .range(..=address)
                .rev()
                .find_map(|(start, function)| {
                    start
                        .checked_add(function.size?)
                        .filter(|end| address < *end)
                });
            assert_eq!(extents.end(address), expected, "{address:#x}");
        }
    }

    #[test]
    fn instruction_words_reject_overflow_and_truncation() {
        for offset in [usize::MAX, usize::MAX - 1, usize::MAX - 3, 1, 4] {
            assert_eq!(super::read_word(&[1, 2, 3, 4], offset), None);
        }
        for len in 0..4 {
            assert_eq!(super::read_word(&[1, 2, 3, 4][..len], 0), None);
        }
        assert_eq!(super::read_word(&[1, 2, 3, 4], 0), Some(0x0403_0201));
    }

    #[test]
    fn estimated_sizes_respect_nearby_starts_explicit_sizes_and_section_ends() {
        use crate::loader::{Function, Image, NameSource};
        use vlk_base::target::Isa;

        let mut image = Image::from_code(Isa::X86_64, 0, vec![0xc3; 0x10020]);
        for (addr, size) in [
            (0, None),
            (3, Some(2)),
            (7, None),
            (0x10010, None),
            (0x20000, None),
        ] {
            image.functions.insert(
                addr,
                Function {
                    addr,
                    size,
                    size_estimated: false,
                    name: None,
                    aliases: Vec::new(),
                    library: None,
                    sources: vec![NameSource::Symtab],
                },
            );
        }
        super::estimate_sizes(&image.sections, &mut image.functions);
        for (addr, size, estimated) in [
            (0, Some(3), true),
            (3, Some(2), false),
            (7, Some(0x10009), true),
            (0x10010, Some(16), true),
            (0x20000, None, false),
        ] {
            let function = &image.functions[&addr];
            assert_eq!((function.size, function.size_estimated), (size, estimated));
        }
        image.functions.get_mut(&7).unwrap().size = None;
        image.functions.get_mut(&0x10010).unwrap().sources = vec![NameSource::Entry];
        super::estimate_sizes(&image.sections, &mut image.functions);
        assert_eq!(image.functions[&7].size, Some(0x10009));
        assert!(image.functions[&7].size_estimated);
    }
}
