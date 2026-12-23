//! The exception tables of 32-bit ARM ELF images: an index of the functions, and for
//! those with handlers an entry that tells the personality routine and the data it reads.

use super::lsda::{self, Region, Rows};
use crate::loader::Image;
use crate::loader::image_reads::word;
use vlk_base::target::Isa;

const COMPACT: u64 = 1 << 31;

/// A function of the index, and the address of its entry in the exception table.
pub(crate) struct Entry {
    pub function: u64,
    pub table: Option<u64>,
}

/// The address that the word at `at` gives in its low 31 bits as a distance from itself.
fn relative(image: &Image, at: u64) -> Option<u64> {
    Some(target(at, word(image, at, 4)?))
}

fn target(at: u64, word: u64) -> u64 {
    let distance = ((word as u32) << 1) as i32 >> 1;
    at.wrapping_add_signed(distance.into()) & 0xffff_ffff
}

pub(crate) fn index(image: &Image) -> Vec<Entry> {
    if image.isa != Isa::Arm32 {
        return Vec::new();
    }
    let mut sections: Vec<_> = image
        .sections
        .iter()
        .filter(|section| {
            let suffix = section.name.strip_prefix(".ARM.exidx");
            section.loaded && suffix.is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
        })
        .collect();
    sections.sort_by_key(|section| section.file_offset);
    let mut entries = Vec::new();
    // Sections of a damaged file may share bytes, each of which is read once.
    let mut read = 0_u64;
    for section in sections {
        let Some(offset) = section.file_offset else {
            continue;
        };
        let bytes = image.held_bytes(section);
        let known = read.saturating_sub(offset).div_ceil(8);
        read = read.max(offset.saturating_add(bytes.len() as u64));
        for (index, words) in (0u64..).zip(bytes.as_chunks::<8>().0).skip(known as usize) {
            let at = section.vaddr + index * 8;
            if image.unread.hides(&(at..at + 8)) {
                continue;
            }
            let [first, second] = [&words[..4], &words[4..]].map(|word| image.value(word));
            let function = target(at, first) & !1;
            // One stands for a function that nothing unwinds through.
            let table = (second != 1 && second & COMPACT == 0).then(|| target(at + 4, second));
            if image.is_code(function) {
                entries.push(Entry { function, table });
            }
        }
    }
    entries
}

/// The personality routine that the entry at `table` gives by its address, with the
/// lowest bit set for Thumb code.
pub(crate) fn personality(image: &Image, table: u64) -> Option<u64> {
    (word(image, table, 4)? & COMPACT == 0).then(|| relative(image, table))?
}

pub(super) fn regions(image: &Image, rows: &mut Rows) -> Vec<Region> {
    let mut regions = Vec::new();
    for entry in index(image) {
        let Some(table) = entry.table else {
            continue;
        };
        if personality(image, table).is_some() {
            // The top byte counts the words of unwinding instructions after this one.
            if let Some(unwinding) = word(image, table + 4, 4) {
                let data = table + 8 + (unwinding >> 24) * 4;
                regions.extend(lsda::read(image, data, entry.function, rows));
            }
        } else {
            let _ = descriptors(image, table, entry.function, rows, &mut regions);
        }
    }
    regions
}

/// Reads the scopes that follow the unwinding instructions of an entry for one of the
/// three personality routines the ABI defines. None where they end early.
fn descriptors(
    image: &Image,
    table: u64,
    function: u64,
    rows: &mut Rows,
    regions: &mut Vec<Region>,
) -> Option<()> {
    let first = word(image, table, 4)?;
    let (skipped, width) = match first >> 24 & 15 {
        0 => (0, 2),
        1 => (first >> 16 & 0xff, 2),
        2 => (first >> 16 & 0xff, 4),
        _ => return None,
    };
    let mut at = table + 4 + skipped * 4;
    while word(image, at, 4)? != 0 {
        rows.take(1)?;
        let length = word(image, at, width)?;
        let offset = word(image, at + width, width)?;
        at += 2 * width;
        let mut catches = Vec::new();
        let landing_pad = match (length & 1, offset & 1) {
            (0, 0) => {
                at += 4;
                relative(image, at - 4)
            }
            (1, 0) => {
                at += 8;
                match word(image, at - 4, 4)? {
                    0xffff_ffff => catches.push("...".to_owned()),
                    // The search for a handler ends here.
                    0xffff_fffe => continue,
                    _ => catches.push(
                        lsda::arm_type(image, at - 4).unwrap_or_else(|| "unknown type".to_owned()),
                    ),
                }
                relative(image, at - 8)
            }
            (0, 1) => {
                let count = word(image, at, 4)?;
                at += 4 + (count & !COMPACT) * 4;
                if count & COMPACT == 0 {
                    continue;
                }
                catches.push("exception specification".to_owned());
                at += 4;
                relative(image, at - 4)
            }
            _ => return None,
        };
        let start = function + (offset & !1);
        let landing_pad = landing_pad? & !1;
        if image.is_code(landing_pad) && image.is_code(start) {
            regions.push(Region {
                function,
                start,
                end: start + (length & !1),
                landing_pad,
                cleanup: catches.is_empty(),
                catches,
            });
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::loader::Section;
    use object::Endianness::{self, Big, Little};
    use vlk_base::target::Format;

    /// Code at 0x1000, the index at 0x2000, the table at 0x2100, the global offset table
    /// at 0x2200 and type descriptions at 0x2300, in a file that starts with the code.
    fn image(order: Endianness) -> Image {
        let mut bytes = vec![0; 0x1400];
        let mut put = |at: usize, value: u32| {
            let value = match order {
                Little => value.to_le_bytes(),
                Big => value.to_be_bytes(),
            };
            bytes[at - 0x1000..][..4].copy_from_slice(&value);
        };
        let near = |at: usize, target: u32| target.wrapping_sub(at as u32) & 0x7fff_ffff;
        let far = |at: usize, target: u32| target.wrapping_sub(at as u32);
        for (at, function, second) in [
            (0x2000, 0x1000, near(0x2004, 0x2100)),
            (0x2008, 0x1080, 1),
            (0x2010, 0x10a0, 0x80b0_b0b0),
            (0x2018, 0x10c0, near(0x201c, 0x2140)),
        ] {
            put(at, near(at, function));
            put(at + 4, second);
        }
        put(0x2100, near(0x2100, 0x10e1));
        put(0x2104, 0x01b0_b0b0);
        put(0x2108, 0xb0b0_b0b0);
        // The types from the last: one in the image, one through the offset table.
        put(0x2120, far(0x2120, 0x2200));
        put(0x2124, far(0x2124, 0x2310));
        put(0x2200, 0x2300);
        for (at, name) in [(0x2300, 0x2320), (0x2310, 0x2324)] {
            put(at + 4, name);
        }
        // Three scopes and the end: a catch, a cleanup and a specification.
        put(0x2140, 0x80b0_b0b0);
        put(0x2148, near(0x2148, 0x10d0));
        put(0x214c, far(0x214c, 0x2204));
        put(0x2154, near(0x2154, 0x10d4));
        put(0x215c, 0x8000_0001);
        put(0x2160, far(0x2160, 0x2310));
        put(0x2164, near(0x2164, 0x10d8));
        for (at, scope) in [(0x2144, [9u16, 4]), (0x2150, [4, 0]), (0x2158, [4, 9])] {
            for (at, value) in [(at, scope[0]), (at + 2, scope[1])] {
                let value = match order {
                    Little => value.to_le_bytes(),
                    Big => value.to_be_bytes(),
                };
                bytes[at - 0x1000..][..2].copy_from_slice(&value);
            }
        }
        bytes[0x110c..0x111d].copy_from_slice(&[
            0xff, 0, 0x19, 1, 8, 0, 4, 0x20, 1, 4, 4, 0x28, 0, 1, 1, 2, 0,
        ]);
        bytes[0x1320..0x1327].copy_from_slice(b"i\0\0\x001E\0");
        let mut image = Image::from_code(Isa::Arm32, 0x1000, bytes);
        image.format = Format::Elf;
        image.byte_order = Some(order);
        image.imports.insert(0x2204, "_ZTIf".to_owned());
        image.sections = [
            (".text", 0x1000, 0x100),
            (".ARM.exidx", 0x2000, 0x20),
            (".ARM.extab", 0x2100, 0x100),
            (".got", 0x2200, 8),
            (".rodata", 0x2300, 0x100),
        ]
        .map(|(name, vaddr, size)| Section {
            name: name.to_owned(),
            vaddr,
            size,
            file_offset: Some(vaddr - 0x1000),
            file_size: size,
            executable: name == ".text",
            loaded: true,
            read_only: true,
        })
        .to_vec()
        .into();
        image
    }

    fn functions(image: &Image) -> Vec<u64> {
        index(image).iter().map(|entry| entry.function).collect()
    }

    #[test]
    fn an_index_ends_with_the_file_whatever_its_size_says() {
        let mut image = image(Little);
        let expected = functions(&image);
        image.bytes = image.bytes[..0x1020].to_vec().into();
        let section = &mut image.sections[1];
        (section.size, section.file_size) = (1 << 40, 1 << 40);
        assert_eq!(functions(&image), expected);
    }

    #[test]
    fn bytes_that_index_sections_share_are_read_once() {
        let mut image = image(Little);
        let expected = functions(&image);
        let whole = image.sections[1].clone();
        for skipped in [0, 8, 16] {
            image.sections.push(Section {
                name: ".ARM.exidx.text".to_owned(),
                vaddr: whole.vaddr + skipped,
                size: whole.size - skipped,
                file_offset: whole.file_offset.map(|offset| offset + skipped),
                file_size: whole.file_size - skipped,
                ..whole.clone()
            });
        }
        assert_eq!(functions(&image), expected);
    }

    #[test]
    fn the_index_leads_to_personalities_and_landing_pads() {
        for order in [Little, Big] {
            let image = image(order);
            let entries: Vec<_> = index(&image)
                .iter()
                .map(|entry| (entry.function, entry.table))
                .collect();
            assert_eq!(
                entries,
                [
                    (0x1000, Some(0x2100)),
                    (0x1080, None),
                    (0x10a0, None),
                    (0x10c0, Some(0x2140)),
                ]
            );
            assert_eq!(personality(&image, 0x2100), Some(0x10e1));
            assert_eq!(personality(&image, 0x2140), None);
            let found = regions(&image, &mut Rows::new(64));
            let found: Vec<_> = found
                .iter()
                .map(|region| {
                    let catches: Vec<&str> = region.catches.iter().map(String::as_str).collect();
                    let code = region.start..region.end;
                    (code, region.landing_pad, catches, region.cleanup)
                })
                .collect();
            assert_eq!(
                found,
                [
                    (0x1000..0x1004, 0x1020, vec!["E", "int"], false),
                    (0x1004..0x1008, 0x1028, vec![], true),
                    (0x10c4..0x10cc, 0x10d0, vec!["float"], false),
                    (0x10c0..0x10c4, 0x10d4, vec![], true),
                    (
                        0x10c8..0x10cc,
                        0x10d8,
                        vec!["exception specification"],
                        false
                    ),
                ],
                "{order:?}"
            );
        }
    }
}
