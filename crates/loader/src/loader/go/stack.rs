use rustc_hash::FxHashMap;

use crate::loader::Image;
use vlk_base::target::Isa;

pub(super) fn ranges(image: &Image) -> FxHashMap<u64, (i64, i64)> {
    let mut ranges = FxHashMap::default();
    // FUNCDATA_ArgLiveInfo is entry six after the PCDATA offsets.
    function_data(image, 6, |address, args, data| {
        let Some(live) = crate::loader::image_reads::bounded_bytes(image, data, 1) else {
            return;
        };
        let start = i64::from(live[0]);
        let end = i64::from(args);
        if start < end {
            // Both supported Go ports reserve one word before argument storage.
            ranges.insert(address, (start + 8, end + 8));
        }
    });
    ranges
}

/// The most bytes Go writes for the list of a function's arguments: ten arguments of two
/// bytes, each up to five deep in structures, and the end.
const LONGEST_LIST: u64 = (5 * 3 + 2) * 10 + 1;

pub(super) fn argument_registers(image: &Image) -> FxHashMap<u64, usize> {
    let mut counts = FxHashMap::default();
    // FUNCDATA_ArgInfo is entry five.
    function_data(image, 5, |address, _, data| {
        let list = image
            .section_at(data)
            .map(|section| section.vaddr.saturating_add(section.size) - data)
            .and_then(|left| image.read_vaddr(data, left.min(LONGEST_LIST)));
        if let Some(count) = list.and_then(listed_registers) {
            counts.insert(address, count);
        }
    });
    counts
}

/// From the list Go keeps for printing arguments in a traceback: one offset and size
/// per register-passed word. A list cut short, as a long one is, tells nothing.
fn listed_registers(list: &[u8]) -> Option<usize> {
    let mut count = 0;
    let mut list = list.iter();
    loop {
        match list.next()? {
            // The end of the list.
            0xff => return Some(count),
            // The start and the end of a structure or an array.
            0xfe | 0xfd => {}
            // Arguments left out, or one too far to describe.
            0xfc | 0xfb => return None,
            _ => {
                list.next()?;
                count += 1;
            }
        }
    }
}

/// Calls `visit` for each function that has the entry `index` of Go's
/// function data, with the function's address, the bytes of its
/// arguments and the address of the entry's data.
fn function_data(image: &Image, index: u8, mut visit: impl FnMut(u64, i32, u64)) {
    if !matches!(image.isa, Isa::X86_64 | Isa::AArch64) {
        return;
    }
    let Some(module) = super::module(image).filter(|module| module.current) else {
        return;
    };
    let (Some(layout), Some(tables)) = (module.layout, module.tables(image)) else {
        return;
    };
    let Some(data) = module
        .address
        .checked_add(layout.function_data)
        .and_then(|address| super::u64_at(image, address))
    else {
        return;
    };
    let Some((_, functions)) = tables.entries.split_last() else {
        return;
    };
    for entry in functions {
        let pc = u32::from_le_bytes(entry[..4].try_into().expect("four bytes"));
        let offset = u32::from_le_bytes(entry[4..].try_into().expect("four bytes"));
        let Some(function) = tables.data.get(offset as usize..) else {
            continue;
        };
        let Some(header) = function.get(..44) else {
            continue;
        };
        if header[43] <= index {
            continue;
        }
        let args = i32::from_le_bytes(header[8..12].try_into().expect("four bytes"));
        let count = u32::from_le_bytes(header[28..32].try_into().expect("four bytes"));
        let Some(offset) = u64::from(count)
            .checked_add(u64::from(index))
            .and_then(|count| count.checked_mul(4))
            .and_then(|offset| offset.checked_add(44))
        else {
            continue;
        };
        let Ok(offset) = usize::try_from(offset) else {
            continue;
        };
        let Some(offset) = super::super::discover::read_word(function, offset) else {
            continue;
        };
        if offset == u32::MAX || args <= 0 {
            continue;
        }
        let (Some(data), Some(address)) = (
            data.checked_add(u64::from(offset)),
            module.text.checked_add(u64::from(pc)),
        ) else {
            continue;
        };
        visit(address, args, data);
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_list_of_arguments_counts_only_where_it_is_whole() {
        for (list, count) in [
            (&[0, 8, 0xfe, 8, 8, 16, 1, 0xfd, 0xff][..], Some(3)),
            (&[0xff], Some(0)),
            (&[0, 8, 0xfc, 0xff], None),
            (&[0, 8, 0xfb, 0xff], None),
            (&[0, 8], None),
            (&[0], None),
        ] {
            assert_eq!(super::listed_registers(list), count, "{list:x?}");
        }
    }

    #[test]
    fn unsupported_or_truncated_tables_do_not_claim_spill_storage() {
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/fixtures/go_probe");
        for mutation in 0..4 {
            let mut image = crate::loader::load_file(&path).unwrap();
            let section = image
                .sections
                .iter_mut()
                .find(|section| section.name == ".gopclntab")
                .unwrap();
            let offset = section.file_offset.unwrap() as usize;
            match mutation {
                0 => image.bytes[offset] = 0xf0,
                1 => image.bytes[offset + 7] = 4,
                2 => section.size = 4,
                _ => image.isa = vlk_base::target::Isa::Arm32,
            }
            image.go_facts.module = Default::default();
            assert!(super::ranges(&image).is_empty(), "mutation {mutation}");
        }
    }

    #[test]
    fn fixture_spills_follow_stack_arguments() {
        for (file, name) in [
            ("go_probe", "main.sumSlice"),
            ("go_probe_arm64", "main.sumSlice"),
            ("go_probe_arm64_1_27", "main.sumSlice"),
        ] {
            let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
                .join("tests/fixtures")
                .join(file);
            let image = crate::loader::load_file(&path).unwrap();
            let address = image
                .functions
                .values()
                .find(|function| function.name.as_deref() == Some(name))
                .expect("named function")
                .addr;
            let ranges = super::ranges(&image);
            assert_eq!(ranges.get(&address).copied(), Some((8, 32)), "{file}");
        }
    }

    #[test]
    fn argument_registers_follow_the_types_of_the_arguments() {
        for file in ["go_probe", "go_probe_arm64", "go_probe_arm64_1_27"] {
            let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
                .join("tests/fixtures")
                .join(file);
            let image = crate::loader::load_file(&path).unwrap();
            let counts = super::argument_registers(&image);
            // A slice fills three registers, two integers two.
            for (name, expected) in [("main.sumSlice", 3), ("main.divmod", 2)] {
                let address = image
                    .functions
                    .values()
                    .find(|function| function.name.as_deref() == Some(name))
                    .expect("named function")
                    .addr;
                assert_eq!(counts.get(&address), Some(&expected), "{file}: {name}");
            }
        }
    }

    #[test]
    fn module_data_layout_follows_the_go_release() {
        let layout = |file: &str| {
            let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
                .join("tests/fixtures")
                .join(file);
            let image = crate::loader::load_file(&path).unwrap();
            crate::loader::go::module(&image).unwrap().layout
        };
        for file in ["go_probe", "go_probe_arm64"] {
            let found = layout(file).expect("Go 1.23 layout");
            assert_eq!((found.types_end, found.function_data), (304, 320), "{file}");
            assert_eq!(found.links, Some((352, 376)), "{file}");
        }
        let found = layout("go_probe_arm64_1_27").expect("Go 1.27 layout");
        assert_eq!((found.types_end, found.function_data), (312, 344));
        assert_eq!(found.links, None);
    }
}
