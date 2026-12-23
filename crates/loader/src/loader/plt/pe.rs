use std::cell::LazyCell;

use rustc_hash::{FxHashMap, FxHashSet};

use object::{Object, ObjectSection};

use crate::loader::discover::{Decode, Transfer, sweep};
use crate::loader::pe::{self, Imported};

/// The slots that receive the address of a function of another library, by its name there
/// or, for one taken by its number, by that of the library and the number.
pub(super) fn imports<Pe: object::read::pe::ImageNtHeaders>(
    file: &object::read::pe::PeFile<'_, Pe>,
) -> FxHashMap<u64, String> {
    named_imports(file, |library, function| match function {
        Imported::Name(name) => name,
        Imported::Ordinal(number) => {
            let library = library.strip_suffix(".dll").unwrap_or(library);
            let library = library.replace(|c: char| !c.is_ascii_alphanumeric(), "_");
            format!("{library}_{number}")
        }
    })
}

pub(super) fn qualified_imports<Pe: object::read::pe::ImageNtHeaders>(
    file: &object::read::pe::PeFile<'_, Pe>,
) -> FxHashMap<u64, String> {
    named_imports(file, |library, function| match function {
        Imported::Name(name) => format!("{library}!{name}"),
        Imported::Ordinal(number) => format!("{library}!#{number}"),
    })
}

fn named_imports<Pe: object::read::pe::ImageNtHeaders>(
    file: &object::read::pe::PeFile<'_, Pe>,
    name: impl Fn(&str, Imported) -> String,
) -> FxHashMap<u64, String> {
    let mapped = |address: u32| file.section_table().pe_data_at(file.data(), address);
    let width = if file.is_64() { 8 } else { 4 };
    let size = file.data().len();
    let table = |index| Some(file.data_directory(index)?.address_range().0).filter(|at| *at != 0);
    let bound = table(object::pe::IMAGE_DIRECTORY_ENTRY_IMPORT)
        .and_then(|at| pe::imports(&mapped, at, width, size).ok());
    let delayed = table(object::pe::IMAGE_DIRECTORY_ENTRY_DELAY_IMPORT)
        .and_then(|at| pe::delayed_imports(&mapped, at, width, size).ok());
    let mut imports = FxHashMap::default();
    for import in [bound, delayed].into_iter().flatten().flatten() {
        let library = import.library.to_ascii_lowercase();
        let slots = file
            .relative_address_base()
            .saturating_add(import.slots.into());
        for (slot, function) in (slots..).step_by(width).zip(import.functions) {
            imports.insert(slot, name(&library, function));
        }
    }
    imports
}

/// `(stub address, slot)` for each `adrp x16, page; ldr x16, [x16, #offset]; br x16`.
fn aarch64_slots(bytes: &[u8], base: u64) -> Vec<(u64, u64)> {
    let words = bytes.as_chunks::<4>().0;
    words
        .windows(3)
        .enumerate()
        .filter_map(|(index, window)| {
            let &[adrp, load, jump] = window else {
                return None;
            };
            let [adrp, load, jump] = [adrp, load, jump].map(u32::from_le_bytes);
            if adrp & 0x1f != 16 || load & 0xffc0_03ff != 0xf940_0210 || jump != 0xd61f_0200 {
                return None;
            }
            let pc = base.wrapping_add(4 * index as u64);
            let page = vlk_arch::arch::aarch64::page(adrp, pc)?;
            Some((pc, page.wrapping_add(u64::from(load >> 10 & 0xfff) * 8)))
        })
        .collect()
}

pub(super) fn stubs<Pe: object::read::pe::ImageNtHeaders>(
    file: &object::read::pe::PeFile<'_, Pe>,
    decoder: Option<&dyn Decode>,
) -> Vec<(u64, String)> {
    let imports = imports(file);
    let mut stubs = Vec::new();
    for section in file.sections() {
        if section.kind() != object::SectionKind::Text {
            continue;
        }
        let Ok(bytes) = section.data() else { continue };
        if file.architecture() == object::Architecture::Aarch64 {
            let slots = aarch64_slots(bytes, section.address()).into_iter();
            stubs.extend(slots.filter_map(|(at, slot)| Some((at, imports.get(&slot)?.clone()))));
            continue;
        }
        if !matches!(
            file.architecture(),
            object::Architecture::I386 | object::Architecture::X86_64
        ) {
            continue;
        }
        let mut after_stub = None;
        let wide = file.is_64();
        // The places after the returns of i386 code, whose stubs have no padding before them.
        let returns = LazyCell::new(|| -> FxHashSet<u64> {
            let decoder = decoder.filter(|_| !wide);
            decoder
                .into_iter()
                .flat_map(|decoder| sweep(decoder, bytes, section.address()))
                .filter(|(_, step)| step.transfer == Transfer::Return)
                .map(|(_, step)| step.next)
                .collect()
        });
        for (jump, slot) in super::x86_slots(bytes, section.address(), wide, None) {
            let Some(name) = imports.get(&slot) else {
                continue;
            };
            let before = |address: u64| {
                let at = usize::try_from(address.wrapping_sub(section.address())).ok()?;
                bytes.get(at.checked_sub(1)?)
            };
            // Some compilers put a prefix before a jump out of a function.
            let address = if wide && before(jump) == Some(&0x48) {
                jump - 1
            } else {
                jump
            };
            if matches!(before(address), None | Some(0xcc | 0x90))
                || after_stub == Some(address)
                || returns.contains(&address)
            {
                stubs.push((address, name.clone()));
                after_stub = Some(jump + 6);
            }
        }
    }
    stubs
}

#[cfg(test)]
mod tests {
    #[test]
    fn stubs_without_padding_between_them_and_imports_by_number_have_names() {
        let mut bytes = crate::loader::pe::tests::image(true);
        // The section is code.
        bytes[0x58 + 240 + 36..][..4].copy_from_slice(&0x6000_0020u32.to_le_bytes());
        bytes[0x390..0x398].fill(0xcc);
        bytes[0x398..0x3a4].copy_from_slice(&[
            0xff, 0x25, 0xc2, 0xff, 0xff, 0xff, 0xff, 0x25, 0xc4, 0xff, 0xff, 0xff,
        ]);
        let Ok(object::File::Pe64(file)) = object::File::parse(bytes.as_slice()) else {
            panic!("a PE file");
        };
        let named = |entries: [(u64, &str); 2]| entries.map(|(at, name)| (at, name.to_owned()));
        let sorted = |slots: rustc_hash::FxHashMap<u64, String>| {
            slots
                .into_iter()
                .collect::<std::collections::BTreeMap<_, _>>()
        };
        assert_eq!(
            sorted(super::imports(&file)),
            named([(0x360, "f"), (0x368, "a_9")]).into()
        );
        assert_eq!(
            sorted(super::qualified_imports(&file)),
            named([(0x360, "a.dll!f"), (0x368, "a.dll!#9")]).into()
        );
        assert_eq!(
            super::stubs(&file, None),
            named([(0x398, "f"), (0x39e, "a_9")])
        );
    }

    #[test]
    fn an_aarch64_stub_jumps_through_its_slot() {
        // adrp x16, +1 page; ldr x16, [x16, #0x18]; br x16
        let stub = [0xb000_0010u32, 0xf940_0e10, 0xd61f_0200];
        let slots = |words: &[u32]| {
            let code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
            super::aarch64_slots(&code, 0x2000)
        };
        assert_eq!(slots(&stub), [(0x2000, 0x3018)]);
        // blr x16 calls through the slot in the middle of a function.
        assert!(slots(&[stub[0], stub[1], 0xd63f_0200]).is_empty());
    }
}
