//! Absolute MSVC x86 and image-relative x64 RTTI descriptors.

use rustc_hash::FxHashMap;
use std::collections::BTreeMap;

use super::{Base, Class, VirtualBase, Vtable};
use crate::loader::Image;
use crate::loader::image_reads::{unsigned, word};

pub(crate) fn decorated_name(image: &Image, address: u64) -> Option<&str> {
    let at = address.checked_add(2 * u64::from(vlk_arch::arch::pointer_bytes(image.isa)))?;
    super::text(image, at)?.strip_prefix('.')
}

/// The type a descriptor names; a class whose name cannot be decoded, such as a local
/// one, by its decorated name.
pub(crate) fn type_name(image: &Image, address: u64) -> Option<String> {
    let name = decorated_name(image, address)?;
    super::decorated::type_name(name).or_else(|| {
        let whole = is_class(name)
            && name.len() > "?AV@@".len()
            && name.ends_with('@')
            && name.bytes().all(|byte| byte.is_ascii_graphic());
        whole.then(|| name.to_owned())
    })
}

fn is_class(decorated: &str) -> bool {
    decorated.starts_with("?AV") || decorated.starts_with("?AU")
}

fn class_name(image: &Image, address: u64) -> Option<String> {
    decorated_name(image, address).filter(|name| is_class(name))?;
    type_name(image, address)
}

pub fn read(image: &Image) -> Vec<Class> {
    let width = u64::from(vlk_arch::arch::pointer_bytes(image.isa));
    let base = if width == 8 { image.base } else { 0 };
    let mut classes = BTreeMap::<u64, Class>::new();
    let mut names = FxHashMap::default();
    let mut lists = BTreeMap::new();
    for section in &image.sections {
        if !section.loaded || section.executable || !section.read_only {
            continue;
        }
        let Some(bytes) = image.bytes_from(section.vaddr, section.size) else {
            continue;
        };
        for (index, chunk) in bytes.chunks_exact(width as usize).enumerate() {
            let locator = unsigned(chunk, true);
            if word(image, locator, 4) != Some(u64::from(width == 8)) {
                continue;
            }
            let field = |offset| {
                locator
                    .checked_add(offset)
                    .and_then(|at| word(image, at, 4))
            };
            let rva = |offset| field(offset).and_then(|rva| base.checked_add(rva));
            let (Some(offset), Some(displacement), Some(info), Some(hierarchy)) =
                (field(4), field(8), rva(12), rva(16))
            else {
                continue;
            };
            if width == 8 && rva(20) != Some(locator) {
                continue;
            }
            let name = names.entry(info).or_insert_with(|| class_name(image, info));
            let Some(name) = name else {
                continue;
            };
            let Some(bases) = bases(image, base, hierarchy, info, &mut lists) else {
                continue;
            };
            let Some(point) = section.vaddr.checked_add(index as u64 * width + width) else {
                break;
            };
            let methods = super::methods(image, point);
            if methods.is_empty() {
                continue;
            }
            let class = classes.entry(info).or_insert_with(|| Class {
                name: name.clone(),
                type_info: info,
                bases: bases.to_vec(),
                vtables: Vec::new(),
            });
            class.vtables.push(Vtable {
                address: point,
                offset: offset as i64,
                construction_displacement: Some(displacement as u32),
                methods,
            });
        }
    }
    for section in &image.sections {
        if !section.loaded || section.executable || section.file_offset.is_none() {
            continue;
        }
        let Some(bytes) = image.bytes_from(section.vaddr, section.size) else {
            continue;
        };
        for (index, chunk) in bytes.chunks_exact(width as usize).enumerate() {
            let target = unsigned(chunk, true);
            let Some(function) = image.functions.get(&target) else {
                continue;
            };
            if function.name.as_deref() != Some("??_7type_info@@6B@") {
                continue;
            }
            let Some(info) = section.vaddr.checked_add(index as u64 * width) else {
                break;
            };
            let Some(name) = class_name(image, info) else {
                continue;
            };
            classes.entry(info).or_insert_with(|| Class {
                name,
                type_info: info,
                bases: Vec::new(),
                vtables: Vec::new(),
            });
        }
    }
    classes.into_values().collect()
}

/// The list of a class and all it derives from, which starts with the class itself.
struct List {
    end: u64,
    own: u64,
    bases: Option<Vec<Base>>,
}

/// The direct bases of the class whose type descriptor is at `own`. `lists` has those read
/// before, by address.
fn bases<'lists>(
    image: &Image,
    base: u64,
    hierarchy: u64,
    own: u64,
    lists: &'lists mut BTreeMap<u64, List>,
) -> Option<&'lists [Base]> {
    let field = |offset| {
        hierarchy
            .checked_add(offset)
            .and_then(|at| word(image, at, 4))
    };
    let (Some(0), Some(count), Some(array)) = (
        field(0),
        field(8),
        field(12).and_then(|rva| base.checked_add(rva)),
    ) else {
        return None;
    };
    if count == 0 || count > 4096 {
        return None;
    }
    let end = array.checked_add(count * 4)?;
    if !lists.contains_key(&array) {
        let class = word(image, array, 4).and_then(|rva| base.checked_add(rva))?;
        let field = |offset| word(image, class.checked_add(offset)?, 4);
        // No two classes share a part of their lists.
        let before = lists.range(..end).next_back();
        if base.checked_add(field(0)?)? != own
            || field(4)? != count - 1
            || before.is_some_and(|(_, list)| list.end > array)
        {
            return None;
        }
        let bases = direct_bases(image, base, array, count);
        lists.insert(array, List { end, own, bases });
    }
    let list = &lists[&array];
    if list.own != own || list.end != end {
        return None;
    }
    list.bases.as_deref()
}

fn direct_bases(image: &Image, base: u64, array: u64, count: u64) -> Option<Vec<Base>> {
    let mut out = Vec::new();
    let mut index = 1;
    while index < count {
        let descriptor = array
            .checked_add(index * 4)
            .and_then(|at| word(image, at, 4))
            .and_then(|rva| base.checked_add(rva))?;
        let field = |offset| {
            descriptor
                .checked_add(offset)
                .and_then(|at| word(image, at, 4))
        };
        let (
            Some(info),
            Some(contained),
            Some(member),
            Some(pointer),
            Some(entry),
            Some(attributes),
        ) = (
            field(0).and_then(|rva| base.checked_add(rva)),
            field(4),
            field(8),
            field(12),
            field(16),
            field(20),
        )
        else {
            return None;
        };
        // Those that the base derives from follow it.
        index += 1 + contained;
        if index > count {
            return None;
        }
        let name = class_name(image, info)?;
        let is_virtual = pointer as i32 != -1;
        out.push(Base {
            name,
            offset: (!is_virtual).then_some(member as i32 as i64),
            is_virtual,
            is_public: attributes & 0x0d == 0,
            vtable_offset: None,
            vbtable: is_virtual.then_some(VirtualBase {
                pointer_offset: pointer as i32,
                entry_offset: entry as i32,
                member_offset: member as i32,
            }),
        });
    }
    Some(out)
}

pub(super) struct Thunk {
    pub(super) target: u64,
    pub(super) size: u64,
}

pub(super) fn adjustment_thunk(image: &Image, address: u64) -> Option<Thunk> {
    let bytes = image.bytes_from(address, 15)?;
    // These adjust only the Windows x64 object argument before a tail jump.
    let size = if bytes.starts_with(&[
        0x31, 0xc0, 0x2b, 0x41, 0xfc, 0x48, 0x98, 0x48, 0x01, 0xc1, 0xe9,
    ]) {
        15
    } else if bytes.starts_with(&[0x48, 0x83, 0xc1]) && bytes.get(4) == Some(&0xe9) {
        9
    } else if bytes.starts_with(&[0x48, 0x81, 0xc1]) && bytes.get(7) == Some(&0xe9) {
        12
    } else {
        return None;
    };
    let displacement = bytes.get(size - 4..size)?;
    let displacement =
        i32::from_le_bytes(displacement.try_into().expect("a four-byte displacement"));
    let end = address.checked_add(size as u64)?;
    let target = end.checked_add_signed(i64::from(displacement))?;
    if (address..end).contains(&target) || !image.is_code(target) {
        return None;
    }
    Some(Thunk {
        target,
        size: size as u64,
    })
}
