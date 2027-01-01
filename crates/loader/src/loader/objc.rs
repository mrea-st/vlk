mod encodings;

pub use encodings::{Method, MethodTypes};
pub(super) use encodings::{SOURCE, function_types, unit_types};

use super::{Image, NameSource, upsert};
use vlk_base::target::Format;

fn word(image: &Image, address: u64, offset: u64, width: u64) -> Option<u64> {
    super::image_reads::word(image, address.checked_add(offset)?, width)
}

fn string(image: &Image, address: u64, selector: bool) -> Option<String> {
    let section = image.section_at(address)?;
    // A dyld shared cache image's selectors lie in another image, whose
    // strings the loader copies.
    if selector && section.name != "__objc_methname" && section.name != "__cache_strings" {
        return None;
    }
    let name = super::image_reads::text(image, address)?;
    // Restrict annotations to runtime identifiers so metadata cannot end a C comment.
    if name.is_empty()
        || !name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || b"_:.$".contains(&byte))
    {
        return None;
    }
    Some(name.to_owned())
}

/// The flag of a constant string whose characters have 16 bits.
const WIDE_CHARACTERS: u64 = 0x10;
const MAX_CONSTANT_STRING: u64 = 4095;

impl Image {
    /// The text of the constant string object at `address`, as `@"text"` and `CFSTR` leave
    /// one, and where its characters are.
    #[must_use]
    pub fn constant_string(&self, address: u64) -> Option<(u64, String)> {
        let section = self.section_at(address)?;
        let size = u64::from(vlk_arch::arch::pointer_bytes(self.isa));
        if section.name != "__cfstring" || !(address - section.vaddr).is_multiple_of(4 * size) {
            return None;
        }
        let field = |index: u64| self.read_vaddr(address.checked_add(index * size)?, size);
        let super::Pointer::Address(text) = self.read_pointer(address + 2 * size)? else {
            return None;
        };
        let length = self.value(field(3)?);
        if length > MAX_CONSTANT_STRING {
            return None;
        }
        if self.value(field(1)?) & WIDE_CHARACTERS == 0 {
            let bytes = self.read_vaddr(text, length)?;
            return Some((text, String::from_utf8_lossy(bytes).into_owned()));
        }
        let units = self.read_vaddr(text, length * 2)?.as_chunks::<2>().0;
        let units = units.iter().map(|unit| self.value(unit) as u16);
        let text_of =
            char::decode_utf16(units).map(|unit| unit.unwrap_or(char::REPLACEMENT_CHARACTER));
        Some((text, text_of.collect()))
    }
}

fn relative(image: &Image, address: u64, offset: u64) -> Option<u64> {
    let field = address.checked_add(offset)?;
    let raw_displacement = word(image, field, 0, 4)?;
    let displacement = raw_displacement as u32 as i32;
    field.checked_add_signed(displacement as i64)
}

fn class_ro(image: &Image, address: u64) -> Option<u64> {
    // The low three bits of class_data_bits_t hold flags in 64-bit images.
    word(image, address, 32, 8).map(|bits| bits & !7)
}

fn class_name(image: &Image, address: u64) -> Option<String> {
    let ro = class_ro(image, address)?;
    let string_address = word(image, ro, 24, 8)?;
    string(image, string_address, false)
}

/// The flags of a method list whose selectors and types are offsets from one address.
pub(super) const SELECTOR_OFFSETS: u32 = 0x4000_0000;
pub(super) const TYPE_OFFSETS: u32 = 0x2000_0000;

/// The class whose methods a list holds, with the sign before their names. None for those a
/// protocol declares, which have no code.
type Owner<'a> = Option<(&'a str, char)>;

/// Reads the methods of the list a class, category or protocol points at.
fn methods(image: &mut Image, list: u64, owner: Owner<'_>) {
    if list & 1 == 0 {
        return method_list(image, list, owner);
    }
    // In a dyld shared cache it can be a list of lists: each entry holds the
    // index of the image a list is in and the list's distance from the entry.
    let lists = list & !1;
    let count = word(image, lists, 4, 4).unwrap_or(0);
    for index in 0..count {
        let entry = lists.wrapping_add(8 + index * 8);
        let Some(value) = word(image, entry, 0, 8) else {
            return;
        };
        method_list(image, entry.wrapping_add_signed(value as i64 >> 16), owner);
    }
}

fn method_list(image: &mut Image, list: u64, owner: Owner<'_>) {
    let (Some(flags), Some(count)) = (word(image, list, 0, 4), word(image, list, 4, 4)) else {
        return;
    };
    let small = flags & 0x8000_0000 != 0;
    let stride = flags & 0xfffc;
    if stride != if small { 12 } else { 24 } {
        return;
    }
    let Some(size) = count
        .checked_mul(stride)
        .and_then(|size| size.checked_add(8))
    else {
        return;
    };
    let Some(section) = image.section_at(list) else {
        return;
    };
    if size > section.size.saturating_sub(list - section.vaddr)
        || image.read_vaddr(list, size).is_none()
    {
        return;
    }
    for index in 0..count {
        let Some(entry) = index
            .checked_mul(stride)
            .and_then(|at| at.checked_add(8))
            .and_then(|at| list.checked_add(at))
        else {
            continue;
        };
        let (name, encoding, implementation) = if small {
            // A list of a dyld shared cache may give its selectors, and its types, as offsets
            // from one address; other lists point at selector references.
            let from_base = |at| {
                let offset = word(image, entry, at, 4)? as u32 as i32;
                image.objc_selector_base?.checked_add_signed(offset.into())
            };
            let name = if flags & u64::from(SELECTOR_OFFSETS) != 0 {
                from_base(0)
            } else {
                relative(image, entry, 0).and_then(|address| word(image, address, 0, 8))
            };
            let encoding = if flags & u64::from(TYPE_OFFSETS) != 0 {
                from_base(4)
            } else {
                relative(image, entry, 4)
            };
            (name, encoding, relative(image, entry, 8))
        } else {
            let field = |offset| word(image, entry, offset, 8);
            (field(0), field(8), field(16))
        };
        let Some(selector) = name.and_then(|name| string(image, name, true)) else {
            continue;
        };
        let implementation = match owner {
            Some((owner, kind)) => {
                let Some(address) = implementation.filter(|address| image.is_code(*address)) else {
                    continue;
                };
                Some((address, format!("{kind}[{owner} {selector}]")))
            }
            None => None,
        };
        if let Some(encoding) = encoding.and_then(|at| super::image_reads::text(image, at)) {
            let encoding = encoding.to_owned();
            image.objc_methods.push(Method {
                address: implementation.as_ref().map(|(address, _)| *address),
                selector,
                encoding,
            });
        }
        if let Some((address, name)) = implementation {
            let name = Some(name);
            upsert(&mut image.functions, address, name, None, NameSource::Objc);
        }
    }
}

/// The selector whose name is at `address`.
pub(super) fn selector(image: &Image, address: u64) -> Option<String> {
    string(image, address, true)
}

pub fn read(image: &mut Image) {
    if image.format != Format::MachO
        || !matches!(
            image.isa,
            vlk_base::target::Isa::AArch64 | vlk_base::target::Isa::X86_64
        )
        || image.byte_order() != Some(object::Endianness::Little)
    {
        return;
    }
    let sections: Vec<_> = image
        .sections
        .iter()
        .filter(|section| {
            matches!(
                section.name.as_str(),
                "__objc_classlist" | "__objc_catlist" | "__objc_protolist" | "__objc_selrefs"
            )
        })
        .map(|section| (section.name.clone(), section.vaddr, section.size))
        .collect();
    // No two classes share a list, except in a damaged file.
    let mut lists = rustc_hash::FxHashSet::default();
    for (name, base, size) in sections {
        if image.read_vaddr(base, size).is_none() {
            continue;
        }
        for offset in (0..size.saturating_sub(7)).step_by(8) {
            let Some(slot) = base.checked_add(offset) else {
                continue;
            };
            let Some(address) = word(image, slot, 0, 8) else {
                continue;
            };
            if name == "__objc_selrefs" {
                if let Some(selector) = string(image, address, true) {
                    image.objc_selectors.insert(slot, selector);
                }
                continue;
            }
            if name == "__objc_protolist" {
                // The methods an object must have and may have, each of the object and its class.
                for offset in [24, 32, 40, 48] {
                    if let Some(list) = word(image, address, offset, 8)
                        && lists.insert(list)
                    {
                        methods(image, list, None);
                    }
                }
                continue;
            }
            let class = if name == "__objc_catlist" {
                word(image, address, 8, 8)
            } else {
                Some(address)
            };
            let Some(class) = class else {
                continue;
            };
            // A category of a class of another module names it through
            // the import its class pointer is bound to.
            let owner = class_name(image, class).or_else(|| {
                if name != "__objc_catlist" {
                    return None;
                }
                let imported = image.imports.get(&address.checked_add(8)?)?;
                imported.strip_prefix("_OBJC_CLASS_$_").map(str::to_owned)
            });
            let Some(owner) = owner else {
                continue;
            };
            if name == "__objc_catlist" {
                for (offset, kind) in [(16, '-'), (24, '+')] {
                    if let Some(list) = word(image, address, offset, 8)
                        && lists.insert(list)
                    {
                        methods(image, list, Some((&owner, kind)));
                    }
                }
            } else {
                let metaclass = word(image, class, 0, 8);
                for (object, kind) in [(Some(class), "CLASS"), (metaclass, "METACLASS")] {
                    if let Some(object) =
                        object.filter(|object| image.section_at(*object).is_some())
                    {
                        image
                            .data_symbols
                            .entry(object)
                            .or_insert_with(|| format!("_OBJC_{kind}_$_{owner}"));
                    }
                }
                if let Some(ro) = class_ro(image, class)
                    && lists.insert(ro)
                {
                    ivars(image, ro, &owner);
                }
                for (class, kind) in [(Some(class), '-'), (word(image, class, 0, 8), '+')] {
                    if let Some(ro) = class.and_then(|class| class_ro(image, class))
                        && let Some(list) = word(image, ro, 32, 8)
                        && lists.insert(list)
                    {
                        methods(image, list, Some((&owner, kind)));
                    }
                }
            }
        }
    }
    class_references(image);
}

/// Names each reference to a class as the compiler's symbol for it does.
fn class_references(image: &mut Image) {
    for (section, kind) in [
        ("__objc_classrefs", "REFERENCES"),
        ("__objc_superrefs", "SUP_REFS"),
    ] {
        let sections = image.sections.iter().filter(|held| held.name == section);
        let slots: Vec<u64> = sections
            .flat_map(|held| (held.vaddr..held.vaddr.saturating_add(held.size)).step_by(8))
            .collect();
        for slot in slots {
            let class = word(image, slot, 0, 8).and_then(|class| image.data_symbols.get(&class));
            let Some(class) = class.and_then(|name| name.strip_prefix("_OBJC_CLASS_$_")) else {
                continue;
            };
            let name = format!("_OBJC_CLASSLIST_{kind}_$_{class}");
            image.data_symbols.entry(slot).or_insert(name);
        }
    }
}

/// Names each instance variable's offset variable, which code reads to
/// reach the variable, as the compiler's symbol for it does:
/// `_OBJC_IVAR_$_Class.name`.
fn ivars(image: &mut Image, ro: u64, owner: &str) {
    let Some(list) = word(image, ro, 48, 8).filter(|list| *list != 0) else {
        return;
    };
    let (Some(stride), Some(count)) = (word(image, list, 0, 4), word(image, list, 4, 4)) else {
        return;
    };
    if stride & 0xffff != 32 {
        return;
    }
    if image.read_vaddr(list, count * 32 + 8).is_none() {
        return;
    }
    for index in 0..count {
        let entry = list + 8 + index * 32;
        let (Some(offset), Some(name)) = (word(image, entry, 0, 8), word(image, entry, 8, 8))
        else {
            continue;
        };
        let Some(name) = string(image, name, false) else {
            continue;
        };
        if offset != 0 {
            image
                .data_symbols
                .entry(offset)
                .or_insert_with(|| format!("_OBJC_IVAR_$_{owner}.{name}"));
        }
    }
}

#[cfg(test)]
mod tests;
