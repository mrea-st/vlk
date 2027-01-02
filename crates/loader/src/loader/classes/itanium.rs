use rustc_hash::FxHashMap;
use std::collections::BTreeMap;

use super::references;

use super::{Base, Class, Vtable};
use crate::loader::Image;

pub(crate) fn type_name(image: &Image, address: u64) -> Option<String> {
    let width = u64::from(vlk_arch::arch::pointer_bytes(image.isa));
    let at = address.checked_add(width)?;
    let name = crate::loader::image_reads::word(image, at, width).and_then(|pointer| {
        let pointer = if width == 8 {
            pointer & !(1 << 63)
        } else {
            pointer
        };
        super::text(image, pointer)
    })?;
    let name = name.trim_start_matches('*');
    let demangled = crate::loader::demangle_name(&format!("_ZTS{name}"));
    if let Some(name) = demangled.strip_prefix("typeinfo name for ") {
        return Some(name.to_owned());
    }
    // Some names of closures are not known to the demangler. Those of classes begin with their
    // length or what they are in.
    (name.len() > 2
        && name.starts_with(|c: char| c.is_ascii_digit() || "NZS".contains(c))
        && name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || b"_.$".contains(&byte)))
    .then(|| name.to_owned())
}

/// The class whose type information the word at `at` points to. That of a class of another library
/// is known by its symbol alone: the one the word is bound to, or the one of the place where the
/// dynamic linker puts a copy.
fn pointed_type(
    image: &Image,
    names: &BTreeMap<u64, String>,
    at: u64,
    width: u64,
) -> Option<String> {
    let address = crate::loader::image_reads::word(image, at, width)?;
    type_name(image, address).or_else(|| {
        let symbol = names
            .get(&at)
            .or_else(|| image.data_symbols.get(&address))?;
        crate::loader::demangle_name(symbol)
            .strip_prefix("typeinfo for ")
            .map(str::to_owned)
    })
}

pub fn read(image: &Image) -> Vec<Class> {
    let width = u64::from(vlk_arch::arch::pointer_bytes(image.isa));
    let mut classes = descriptors(image, width);
    attach_vtables(image, width, &mut classes);
    resolve_virtual_bases(image, width, &mut classes);
    classes.into_values().collect()
}

fn descriptors(image: &Image, width: u64) -> BTreeMap<u64, Class> {
    let names = references::read(image);
    let mut classes = BTreeMap::<u64, Class>::new();
    for section in &image.sections {
        if !section.loaded || section.executable || section.file_offset.is_none() {
            continue;
        }
        let Some(bytes) = image.bytes_from(section.vaddr, section.size) else {
            continue;
        };
        let mut listed = 0;
        for (index, chunk) in bytes.chunks_exact(width as usize).enumerate() {
            let Some(address) = section.vaddr.checked_add(index as u64 * width) else {
                break;
            };
            // No type information lies in the list of bases of another.
            if address < listed {
                continue;
            }
            let pointer = image.value(chunk);
            let kind = names.get(&address).or_else(|| {
                pointer
                    .checked_sub(2 * width)
                    .and_then(|address| image.data_symbols.get(&address))
            });
            let Some(kind) = kind else {
                continue;
            };
            let Some(inheritance) = Inheritance::of_type_info(kind.trim_start_matches('_')) else {
                continue;
            };
            let Some(name) = type_name(image, address) else {
                continue;
            };
            let Some(bases) = bases(image, &names, address, width, inheritance, &mut listed) else {
                continue;
            };
            classes.insert(
                address,
                Class {
                    name,
                    type_info: address,
                    bases,
                    vtables: Vec::new(),
                },
            );
        }
    }
    classes
}

#[derive(Clone, Copy)]
enum Inheritance {
    None,
    Single,
    /// Several bases, or a virtual one.
    Multiple,
}

impl Inheritance {
    /// The inheritance that the virtual table symbol of a type information
    /// object stands for; `None` when the symbol is of no class.
    fn of_type_info(vtable_symbol: &str) -> Option<Self> {
        match vtable_symbol {
            "ZTVN10__cxxabiv117__class_type_infoE" => Some(Self::None),
            "ZTVN10__cxxabiv120__si_class_type_infoE" => Some(Self::Single),
            "ZTVN10__cxxabiv121__vmi_class_type_infoE" => Some(Self::Multiple),
            _ => None,
        }
    }
}

/// The base classes that the type information at `address` lists, with the end of those
/// read in `listed`. `None` when one of them cannot be read or has no name.
fn bases(
    image: &Image,
    names: &BTreeMap<u64, String>,
    address: u64,
    width: u64,
    inheritance: Inheritance,
    listed: &mut u64,
) -> Option<Vec<Base>> {
    let word = |at, width| crate::loader::image_reads::word(image, at, width);
    match inheritance {
        Inheritance::None => Some(Vec::new()),
        Inheritance::Single => {
            let name = pointed_type(image, names, address.checked_add(2 * width)?, width)?;
            Some(vec![Base {
                name,
                offset: Some(0),
                is_virtual: false,
                is_public: true,
                vtable_offset: None,
                vbtable: None,
            }])
        }
        Inheritance::Multiple => {
            let count = address
                .checked_add(2 * width + 4)
                .and_then(|at| word(at, 4))?;
            if count > 4096 {
                return None;
            }
            let mut bases = Vec::new();
            for index in 0..count {
                let at = address.checked_add(2 * width + 8 + index * 2 * width)?;
                let flags = word(at.saturating_add(width), width)?;
                let name = pointed_type(image, names, at, width)?;
                *listed = at.saturating_add(2 * width);
                let is_virtual = flags & 1 != 0;
                let offset = signed(flags, width) >> 8;
                bases.push(Base {
                    name,
                    offset: (!is_virtual).then_some(offset),
                    is_virtual,
                    is_public: flags & 2 != 0,
                    vtable_offset: is_virtual.then_some(offset),
                    vbtable: None,
                });
            }
            Some(bases)
        }
    }
}

fn attach_vtables(image: &Image, width: u64, classes: &mut BTreeMap<u64, Class>) {
    for section in &image.sections {
        if !section.loaded || section.executable || section.file_offset.is_none() {
            continue;
        }
        let Some(bytes) = image.bytes_from(section.vaddr, section.size) else {
            continue;
        };
        for (index, chunk) in bytes.chunks_exact(width as usize).enumerate() {
            let info = image.value(chunk);
            let Some(class) = classes.get_mut(&info) else {
                continue;
            };
            let Some(at) = section.vaddr.checked_add(index as u64 * width) else {
                break;
            };
            let (Some(top_at), Some(point)) = (at.checked_sub(width), at.checked_add(width)) else {
                continue;
            };
            let Some(top) = crate::loader::image_reads::word(image, top_at, width)
                .map(|value| signed(value, width))
            else {
                continue;
            };
            if !(-0x100_0000..=0).contains(&top) {
                continue;
            }
            let methods = super::methods(image, point);
            if methods.is_empty() {
                continue;
            }
            class.vtables.push(Vtable {
                address: point,
                offset: -top,
                construction_displacement: None,
                methods,
            });
        }
    }
}

fn resolve_virtual_bases(image: &Image, width: u64, classes: &mut BTreeMap<u64, Class>) {
    let mut points: Vec<u64> = classes
        .values()
        .flat_map(|class| class.vtables.iter().map(|table| table.address))
        .collect();
    points.sort_unstable();
    for class in classes.values_mut() {
        let tables: Vec<(u64, u64)> = class
            .vtables
            .iter()
            .filter(|table| table.offset == 0)
            .map(|table| {
                let earlier = &points[..points.partition_point(|point| *point < table.address)];
                (earlier.last().copied().unwrap_or(0), table.address)
            })
            .collect();
        let mut known = FxHashMap::default();
        for base in &mut class.bases {
            if let Some(offset) = base.vtable_offset {
                base.offset = *known
                    .entry(offset)
                    .or_insert_with(|| virtual_base(image, width, &tables, offset));
            }
        }
    }
}

/// The place of a virtual base in its class, which each of `tables` holds at `offset` from
/// its address point: in front of it, and behind that of the table before.
fn virtual_base(image: &Image, width: u64, tables: &[(u64, u64)], offset: i64) -> Option<i64> {
    let mut place = None;
    for &(before, point) in tables {
        let at = point
            .checked_add_signed(offset)
            .filter(|at| (before + 1..point).contains(at))?;
        let value = signed(crate::loader::image_reads::word(image, at, width)?, width);
        if place.is_some_and(|known| known != value) {
            return None;
        }
        place = Some(value);
    }
    place
}

fn signed(value: u64, width: u64) -> i64 {
    if width == 4 {
        i64::from(value as i32)
    } else {
        value as i64
    }
}
