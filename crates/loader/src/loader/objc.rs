use super::{Image, NameSource, upsert};
use vlk_base::target::Format;

fn word(image: &Image, address: u64, offset: u64, width: u64) -> Option<u64> {
    let Some(address) = address.checked_add(offset) else {
        return None;
    };
    let Some(section) = image.section_at(address) else {
        return None;
    };
    let (Some(end), Some(section_end)) = (
        address.checked_add(width),
        section.vaddr.checked_add(section.size),
    ) else {
        return None;
    };
    if !matches!(width, 4 | 8) || end > section_end {
        return None;
    }
    super::image_reads::word(image, address, width)
}

fn string(image: &Image, address: u64, selector: bool) -> Option<String> {
    let Some(section) = image.section_at(address) else {
        return None;
    };
    // A dyld shared cache image's selectors lie in another image, whose
    // strings the loader copies.
    if selector && section.name != "__objc_methname" && section.name != "__cache_strings" {
        return None;
    }
    let Some(section_offset) = address.checked_sub(section.vaddr) else {
        return None;
    };
    let Some(remaining) = section.size.checked_sub(section_offset) else {
        return None;
    };
    let Some(bytes) = image.read_vaddr(address, remaining.min(4096)) else {
        return None;
    };
    let Some(end) = bytes.iter().position(|byte| *byte == 0) else {
        return None;
    };
    let Some(name) = std::str::from_utf8(&bytes[..end]).ok() else {
        return None;
    };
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

fn relative(image: &Image, address: u64, offset: u64) -> Option<u64> {
    let Some(field) = address.checked_add(offset) else {
        return None;
    };
    let Some(raw_displacement) = word(image, field, 0, 4) else {
        return None;
    };
    let displacement = raw_displacement as u32 as i32;
    field.checked_add_signed(displacement as i64)
}

fn class_ro(image: &Image, address: u64) -> Option<u64> {
    // The low three bits of class_data_bits_t hold flags in 64-bit images.
    word(image, address, 32, 8).map(|bits| bits & !7)
}

fn class_name(image: &Image, address: u64) -> Option<String> {
    let Some(ro) = class_ro(image, address) else {
        return None;
    };
    let Some(string_address) = word(image, ro, 24, 8) else {
        return None;
    };
    string(image, string_address, false)
}

fn methods(image: &mut Image, list: u64, owner: &str, kind: char) {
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
        let (name, implementation_address) = if small {
            // A list of a dyld shared cache gives its selectors as offsets
            // from one address; other lists point at selector references.
            let name = if flags & 0x4000_0000 != 0 {
                image.objc_selector_base.and_then(|base| {
                    let offset = word(image, entry, 0, 4)? as u32 as i32;
                    base.checked_add_signed(i64::from(offset))
                })
            } else {
                relative(image, entry, 0).and_then(|address| word(image, address, 0, 8))
            };
            (name, relative(image, entry, 8))
        } else {
            (word(image, entry, 0, 8), word(image, entry, 16, 8))
        };
        let (Some(name), Some(implementation_address)) = (name, implementation_address) else {
            continue;
        };
        let Some(selector) = string(image, name, true) else {
            continue;
        };
        if !image
            .section_at(implementation_address)
            .is_some_and(|section| section.executable)
        {
            continue;
        }
        upsert(
            &mut image.functions,
            implementation_address,
            Some(format!("{kind}[{owner} {selector}]")),
            None,
            NameSource::Objc,
        );
    }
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
                "__objc_classlist" | "__objc_catlist" | "__objc_selrefs"
            )
        })
        .map(|section| (section.name.clone(), section.vaddr, section.size))
        .collect();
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
                    if let Some(list) = word(image, address, offset, 8) {
                        methods(image, list, &owner, kind);
                    }
                }
            } else {
                if let Some(ro) = class_ro(image, class) {
                    ivars(image, ro, &owner);
                }
                for (class, kind) in [(Some(class), '-'), (word(image, class, 0, 8), '+')] {
                    if let Some(ro) = class.and_then(|class| class_ro(image, class))
                        && let Some(list) = word(image, ro, 32, 8)
                    {
                        methods(image, list, &owner, kind);
                    }
                }
            }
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
    let Some(section) = image.section_at(list) else {
        return;
    };
    if count.saturating_mul(32).saturating_add(8)
        > section.size.saturating_sub(list - section.vaddr)
    {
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
