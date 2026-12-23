pub(crate) mod encoding;

use std::collections::BTreeSet;

use crate::loader::Image;
use crate::loader::classes;
use vlk_base::target::{Format, Isa};

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Region {
    pub function: u64,
    pub start: u64,
    pub end: u64,
    pub landing_pad: u64,
    pub catches: Vec<String>,
    pub cleanup: bool,
}

struct Reader<'a> {
    image: &'a Image,
    at: u64,
    end: u64,
}

impl<'a> Reader<'a> {
    fn new(image: &'a Image, at: u64) -> Option<Self> {
        let section = image.section_at(at)?;
        let end = section.vaddr.checked_add(section.size)?;
        Some(Self { image, at, end })
    }

    fn take(&mut self, size: u64) -> Option<u64> {
        let end = self.at.checked_add(size)?;
        if end > self.end {
            return None;
        }
        let value = classes::word(self.image, self.at, size);
        self.at = end;
        value
    }

    fn uleb(&mut self) -> Option<u64> {
        encoding::uleb(64, |size| self.take(size))
    }

    fn sleb(&mut self) -> Option<i64> {
        encoding::sleb(64, |size| self.take(size))
    }

    fn encoded(&mut self, encoding: u8) -> Option<u64> {
        encoding::encoded(
            encoding,
            self.at,
            vlk_arch::arch::pointer_bytes(self.image.isa),
            |size| self.take(size),
        )
    }
}

/// How many call sites and actions the exception tables of an image may give
/// together. Each takes bytes of its own unless functions or call sites share
/// tables, which a file can do so often that the regions fill the memory.
#[derive(Debug)]
pub(crate) struct Rows {
    left: usize,
    pub exceeded: bool,
}

impl Rows {
    pub fn of(image: &Image) -> Self {
        Self::new(image.bytes.len().max(1 << 16))
    }

    pub fn new(left: usize) -> Self {
        Self {
            left,
            exceeded: false,
        }
    }

    pub fn take(&mut self, count: usize) -> Option<()> {
        let left = self.left.checked_sub(count);
        self.exceeded |= left.is_none();
        self.left = left?;
        Some(())
    }
}

pub fn read(image: &Image, lsda: u64, function: u64, rows: &mut Rows) -> Vec<Region> {
    let mut regions = Vec::new();
    let Some(mut reader) = Reader::new(image, lsda) else {
        return regions;
    };
    let Some(start_encoding) = reader.take(1) else {
        return regions;
    };
    let base = if start_encoding == 0xff {
        function
    } else {
        let Some(mut base) = reader.encoded(start_encoding as u8) else {
            return regions;
        };
        if start_encoding & 0x80 != 0 {
            let Some(pointer) = classes::word(
                image,
                base,
                u64::from(vlk_arch::arch::pointer_bytes(image.isa)),
            ) else {
                return regions;
            };
            base = pointer;
        }
        base
    };
    let Some(type_encoding) = reader.take(1) else {
        return regions;
    };
    let type_table = if type_encoding == 0xff {
        None
    } else {
        let Some(offset) = reader.uleb() else {
            return regions;
        };
        let Some(table) = reader
            .at
            .checked_add(offset)
            .filter(|end| *end <= reader.end)
        else {
            return regions;
        };
        Some(table)
    };
    let (Some(encoding), Some(size)) = (reader.take(1), reader.uleb()) else {
        return regions;
    };
    // Call-site entries contain offsets, never relative or indirect pointers.
    if encoding & 0xf0 != 0 {
        return regions;
    }
    let Some(actions) = reader.at.checked_add(size).filter(|end| *end <= reader.end) else {
        return regions;
    };
    reader.end = actions;
    while reader.at < actions {
        let (Some(start), Some(size), Some(pad), Some(action)) = (
            reader.encoded(encoding as u8),
            reader.encoded(encoding as u8),
            reader.encoded(encoding as u8),
            reader.uleb(),
        ) else {
            break;
        };
        if rows.take(1).is_none() {
            break;
        }
        if pad == 0 || size == 0 {
            continue;
        }
        let (Some(start), Some(landing_pad)) = (base.checked_add(start), base.checked_add(pad))
        else {
            continue;
        };
        let Some(end) = start.checked_add(size) else {
            continue;
        };
        if !image.is_code(landing_pad)
            || !image.section_at(start).is_some_and(|section| {
                section.executable && end <= section.vaddr.saturating_add(section.size)
            })
        {
            continue;
        }
        let mut region = Region {
            function,
            start,
            end,
            landing_pad,
            catches: Vec::new(),
            cleanup: action == 0,
        };
        if action != 0 {
            let Some(at) = actions.checked_add(action - 1) else {
                continue;
            };
            decode_actions(
                image,
                at,
                actions,
                type_table,
                type_encoding as u8,
                &mut region,
                rows,
            );
        }
        regions.push(region);
    }
    regions
}

fn decode_actions(
    image: &Image,
    mut at: u64,
    actions: u64,
    types: Option<u64>,
    encoding: u8,
    region: &mut Region,
    rows: &mut Rows,
) {
    let mut visited = BTreeSet::new();
    while rows.take(1).is_some() {
        if at < actions || types.is_some_and(|end| at >= end) || !visited.insert(at) {
            break;
        }
        let Some(mut reader) = Reader::new(image, at) else {
            break;
        };
        if let Some(end) = types {
            reader.end = reader.end.min(end);
        }
        let Some(filter) = reader.sleb() else {
            break;
        };
        let next_at = reader.at;
        let Some(next) = reader.sleb() else {
            break;
        };
        if filter == 0 {
            region.cleanup = true;
        } else if filter > 0 {
            let name = catch_type(image, types, encoding, filter as u64);
            region
                .catches
                .push(name.unwrap_or_else(|| format!("unknown type #{filter}")));
        } else {
            region.catches.push("exception specification".to_owned());
        }
        if next == 0 {
            break;
        }
        let Some(next) = next_at.checked_add_signed(next) else {
            break;
        };
        at = next;
    }
}

fn catch_type(image: &Image, table: Option<u64>, encoding: u8, filter: u64) -> Option<String> {
    let size = match encoding & 0x0f {
        0 => u64::from(vlk_arch::arch::pointer_bytes(image.isa)),
        2 | 10 => 2,
        3 | 11 => 4,
        4 | 12 => 8,
        _ => return None,
    };
    let at = filter
        .checked_mul(size)
        .and_then(|offset| table.and_then(|table| table.checked_sub(offset)))?;
    let mut reader = Reader::new(image, at)?;
    let absolute = encoding & 0x7f == 0;
    if absolute && image.isa == Isa::Arm32 && image.format == Format::Elf {
        return match reader.take(size)? {
            0 => Some("...".to_owned()),
            _ => arm_type(image, at),
        };
    }
    let mut type_info_address = reader.encoded(encoding)?;
    if type_info_address == 0 {
        return Some("...".to_owned());
    }
    if encoding & 0x80 != 0 {
        if let Some(name) = image.imports.get(&type_info_address) {
            return described_type(name);
        }
        let pointer = classes::word(
            image,
            type_info_address,
            u64::from(vlk_arch::arch::pointer_bytes(image.isa)),
        )?;
        type_info_address = pointer;
    }
    classes::itanium_type_name(image, type_info_address)
}

/// The type that the symbol `name` of a type description is for.
fn described_type(name: &str) -> Option<String> {
    crate::loader::demangle_name(name)
        .trim_start_matches('_')
        .strip_prefix("typeinfo for ")
        .map(str::to_owned)
}

/// The type whose description the word at `at` of an ARM exception table refers to by its
/// distance: directly, or on systems with shared libraries through the global offset table.
pub(super) fn arm_type(image: &Image, at: u64) -> Option<String> {
    let distance = classes::word(image, at, 4)?;
    let mut address = at.wrapping_add(distance) & 0xffff_ffff;
    if let Some(name) = image.imports.get(&address) {
        return described_type(name);
    }
    if image.section_at(address)?.name == ".got" {
        address = classes::word(image, address, 4)?;
    }
    classes::itanium_type_name(image, address)
        .or_else(|| described_type(image.data_symbols.get(&address)?))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn leb_overflow_and_unterminated_values_are_rejected() {
        for bytes in [
            vec![0xff; 10],
            vec![0x80; 10],
            vec![0x80; 9].into_iter().chain([2]).collect(),
        ] {
            let image = Image::from_code(Isa::X86_64, 0x1000, bytes);
            assert_eq!(Reader::new(&image, 0x1000).unwrap().uleb(), None);
        }
        let image = Image::from_code(Isa::X86_64, 0x1000, vec![0x80; 10]);
        assert_eq!(Reader::new(&image, 0x1000).unwrap().sleb(), None);
    }
}

#[cfg(test)]
mod malformed {
    use super::*;

    fn image(bytes: Vec<u8>) -> Image {
        Image::from_code(Isa::X86_64, 0x1000, bytes)
    }

    #[test]
    fn bad_lengths_and_cyclic_actions_do_not_escape_the_section() {
        // LPStart omitted, type table omitted, uleb sites, one protected byte.
        for bytes in [
            vec![0xff, 0xff, 1, 0xff],
            vec![0xff, 0xff, 1, 4, 0xff, 0xff, 0xff, 0xff],
        ] {
            assert!(read(&image(bytes), 0x1000, 0x1000, &mut Rows::new(64)).is_empty());
        }
        let mut bytes = vec![0xff, 0xff, 1, 4, 0, 1, 1, 1, 0, 0x7f];
        bytes.resize(32, 0);
        let image = image(bytes);
        let regions = read(&image, 0x1000, 0x1000, &mut Rows::new(64));
        assert_eq!(regions.len(), 1);
        assert!(regions[0].cleanup);
        assert!(regions[0].catches.is_empty());
    }

    #[test]
    fn call_sites_that_share_their_actions_give_a_limited_number_of_catches() {
        // 4096 call sites, each naming the first of 4096 actions.
        let mut bytes = vec![0xff, 0xff, 1, 0x80, 0x80, 1];
        bytes.extend([0, 1, 1, 1].repeat(4096));
        bytes.extend([1, 1].repeat(4096));
        bytes.extend([0, 0]);
        let image = image(bytes);
        let mut rows = Rows::of(&image);
        let most = rows.left;
        let regions = read(&image, 0x1000, 0x1000, &mut rows);
        assert_eq!(regions[0].catches.len(), 4096);
        let catches: usize = regions.iter().map(|region| region.catches.len()).sum();
        assert!(catches <= most);
        assert!(rows.exceeded);
    }

    #[test]
    fn signed_relative_encodings_check_overflow() {
        let image = image(vec![0xff; 8]);
        let mut reader = Reader::new(&image, 0x1000).unwrap();
        assert_eq!(reader.encoded(0x1c), Some(0xfff));
        let mut reader = Reader::new(&image, 0x1000).unwrap();
        assert_eq!(reader.encoded(0x14), None);
    }
}
