//! Normalize chained pointers before any image metadata is read.

use std::collections::BTreeMap;

use object::read::macho::Fixup;
use object::{Object, ObjectSegment};

use crate::loader::Unread;

/// What applying a file's chained fixups found.
#[derive(Default)]
pub(crate) struct Applied {
    /// The pointers bound to other modules, by address.
    pub(crate) bindings: BTreeMap<u64, Binding>,
    /// The signing data of the authenticated pointers, by address.
    pub(crate) authenticated: BTreeMap<u64, crate::loader::Authentication>,
}

pub(crate) struct Binding {
    pub(crate) name: String,
    pub(crate) addend: i64,
}

struct PointerFormat {
    value: u16,
    next_mask: u64,
    stride: u64,
    absolute_bits: Option<u32>,
}

const POINTER_FORMATS: &[PointerFormat] = &[
    PointerFormat {
        value: 1,
        next_mask: 0x7ff,
        stride: 8,
        absolute_bits: Some(43),
    },
    PointerFormat {
        value: 2,
        next_mask: 0xfff,
        stride: 4,
        absolute_bits: Some(36),
    },
    PointerFormat {
        value: 6,
        next_mask: 0xfff,
        stride: 4,
        absolute_bits: None,
    },
    PointerFormat {
        value: 7,
        next_mask: 0x7ff,
        stride: 4,
        absolute_bits: None,
    },
    // The kernel collection formats: an offset from the collection's
    // `__TEXT`, with a cache level that names a collection.
    PointerFormat {
        value: 8,
        next_mask: 0xfff,
        stride: 4,
        absolute_bits: None,
    },
    PointerFormat {
        value: 9,
        next_mask: 0x7ff,
        stride: 8,
        absolute_bits: None,
    },
    PointerFormat {
        value: 10,
        next_mask: 0x7ff,
        stride: 4,
        absolute_bits: Some(43),
    },
    PointerFormat {
        value: 11,
        next_mask: 0xfff,
        stride: 1,
        absolute_bits: None,
    },
    PointerFormat {
        value: 12,
        next_mask: 0x7ff,
        stride: 8,
        absolute_bits: None,
    },
];

fn pointer_format(value: u16) -> Option<&'static PointerFormat> {
    POINTER_FORMATS.iter().find(|format| format.value == value)
}

/// Writes what each chained pointer holds once it is resolved. One that
/// cannot be resolved is hidden, as is all that a broken chain leads to.
pub(in crate::loader) fn apply(
    file: &object::File<'_>,
    bytes: &mut std::borrow::Cow<'_, [u8]>,
    unread: &mut Unread,
) -> Applied {
    let mut applied = Applied::default();
    let object::File::MachO64(macho) = file else {
        return applied;
    };
    if !file.is_little_endian() {
        return applied;
    }
    if let Err(cause) = apply_chains(file, macho, bytes, &mut applied, unread) {
        unread.note(PART, cause);
        for segment in macho.segments() {
            let name = segment.name().ok().flatten().unwrap_or_default();
            if name != "__TEXT" && name != "__LINKEDIT" {
                hide(&segment, 0, &mut applied, unread);
            }
        }
    }
    applied
}

const PART: &str = "chained pointers";

/// Forgets what the segment's pointers from `offset` on were resolved to.
fn hide<'data>(
    segment: &impl ObjectSegment<'data>,
    offset: u64,
    applied: &mut Applied,
    unread: &mut Unread,
) {
    let start = segment.address().saturating_add(offset);
    let end = segment.address().saturating_add(segment.file_range().1);
    applied
        .bindings
        .retain(|address, _| !(start..end).contains(address));
    applied
        .authenticated
        .retain(|address, _| !(start..end).contains(address));
    unread.hide(start..end);
}

fn apply_chains<'data>(
    file: &object::File<'data>,
    macho: &object::read::macho::MachOFile64<'data, object::Endianness>,
    bytes: &mut std::borrow::Cow<'_, [u8]>,
    applied: &mut Applied,
    unread: &mut Unread,
) -> Result<(), String> {
    let endian = macho.endian();
    let mut commands = macho
        .macho_load_commands()
        .map_err(|error| format!("load commands: {error}"))?;
    let segments: Vec<_> = macho.segments().collect();
    let base = segments
        .iter()
        .find_map(|segment| (segment.name() == Ok(Some("__TEXT"))).then_some(segment.address()));
    while let Some(command) = commands
        .next()
        .map_err(|error| format!("load command: {error}"))?
    {
        let Some(command) = command
            .dyld_chained_fixups()
            .map_err(|error| format!("chained load command: {error}"))?
        else {
            continue;
        };
        let base = base.ok_or("no __TEXT segment")?;
        let fixups = command
            .chained_fixups(endian, macho.data())
            .map_err(|error| format!("header: {error}"))?;
        let mut import_iter = fixups
            .imports(endian)
            .map_err(|error| format!("imports: {error}"))?;
        let mut imports = Vec::new();
        while let Some(import) = import_iter
            .next()
            .map_err(|error| format!("import {}: {error}", imports.len()))?
        {
            imports.push(import);
        }
        let definitions = if imports
            .iter()
            .any(|import| import.dylib == object::macho::BIND_SPECIAL_DYLIB_SELF)
        {
            own_definitions(file)
        } else {
            BTreeMap::new()
        };
        let pointers = Pointers {
            base,
            imports,
            definitions,
        };
        let mut starts = fixups
            .segments(endian)
            .map_err(|error| format!("segment starts: {error}"))?;
        while let Some(starts) = starts
            .next()
            .map_err(|error| format!("segment starts: {error}"))?
        {
            let index = starts.index();
            let segment = segments
                .get(index as usize)
                .ok_or_else(|| format!("invalid segment index {index}"))?;
            let mut reached = 0;
            if let Err(cause) =
                pointers.apply_segment(&starts, segment, bytes, applied, unread, &mut reached)
            {
                unread.note(PART, format!("segment {index}: {cause}"));
                hide(segment, reached, applied, unread);
            }
        }
    }
    Ok(())
}

struct Pointers<'data> {
    base: u64,
    imports: Vec<object::read::macho::DyldChainedImport<'data>>,
    definitions: BTreeMap<Vec<u8>, u64>,
}

impl Pointers<'_> {
    /// Resolves the pointers of a segment. `reached` is the offset up to
    /// which they are resolved where the chain breaks.
    fn apply_segment<'data>(
        &self,
        starts: &object::read::macho::DyldChainedSegment<'data, object::Endianness>,
        segment: &impl ObjectSegment<'data>,
        bytes: &mut std::borrow::Cow<'_, [u8]>,
        applied: &mut Applied,
        unread: &mut Unread,
        reached: &mut u64,
    ) -> Result<(), String> {
        let endian = object::Endianness::Little;
        let header = starts.header();
        let format = header.pointer_format.get(endian);
        let description = pointer_format(format.0)
            .ok_or_else(|| format!("unsupported pointer format {format:?}"))?;
        let page_size = u64::from(header.page_size.get(endian));
        if !valid_segment_geometry(
            page_size,
            self.base,
            header.segment_offset.get(endian),
            segment.address(),
            u64::from(header.page_count.get(endian)),
            segment.size(),
        ) {
            return Err("invalid page geometry".to_owned());
        }
        let segment_bytes = segment.data().map_err(|error| error.to_string())?;
        let (file_offset, file_size) = segment.file_range();
        let mut pointers = starts.fixups(endian, self.base, segment_bytes);
        let mut visited = std::collections::BTreeSet::new();
        // Even repeated multi-start entries must be bounded by the file size.
        for _ in 0..=segment_bytes.len() / 4 {
            let Some((offset, pointer)) = pointers.next().map_err(|error| error.to_string())?
            else {
                break;
            };
            let address = segment.address().wrapping_add(offset);
            let end = offset.saturating_add(8);
            if end > file_size
                || end > segment.size()
                || offset % description.stride.min(4) != 0
                || visited
                    .range(offset.saturating_sub(7)..end)
                    .next()
                    .is_some()
            {
                return Err(format!(
                    "pointer at {address:#x}: invalid or overlapping chain offset"
                ));
            }
            visited.insert(offset);
            let raw = u64::from_le_bytes(
                segment_bytes[offset as usize..end as usize]
                    .try_into()
                    .expect("an eight-byte pointer"),
            );
            let next = ((raw >> 51) & description.next_mask) * description.stride;
            // A chain stays in its page, but its last pointer may end
            // past it: kernel collections place pointers at any
            // four-byte offset.
            if next != 0 && offset % page_size + next >= page_size {
                return Err(format!("pointer at {address:#x}: chain leaves its page"));
            }
            *reached = (*reached).max(end);
            let auth = match pointer {
                Fixup::Rebase(rebase) => rebase.auth,
                Fixup::Bind(bind) => bind.auth,
                Fixup::KernelCacheRebase(rebase) => rebase.auth,
                _ => None,
            };
            if let Some(auth) = auth {
                applied.authenticated.insert(
                    address,
                    crate::loader::Authentication {
                        key: crate::loader::PointerKey::from_bits(auth.key as u8),
                        diversity: auth.diversity,
                        address_diversity: auth.addr_div,
                    },
                );
            }
            let value = self.value(address, format.0, raw, pointer, &mut applied.bindings);
            let field = file_offset
                .checked_add(offset)
                .and_then(|offset| usize::try_from(offset).ok())
                .and_then(|place| bytes.to_mut().get_mut(place..place.checked_add(8)?));
            match (value, field) {
                (Ok(value), Some(field)) => field.copy_from_slice(&value.to_le_bytes()),
                (value, _) => {
                    let cause = value.err().unwrap_or("outside the file");
                    unread.note(PART, format!("pointer at {address:#x}: {cause}"));
                    unread.hide(address..address.saturating_add(8));
                }
            }
        }
        Ok(())
    }

    fn value(
        &self,
        address: u64,
        format: u16,
        raw: u64,
        pointer: Fixup,
        bindings: &mut BTreeMap<u64, Binding>,
    ) -> Result<u64, &'static str> {
        const OVERFLOW: &str = "target overflow";
        match pointer {
            Fixup::Rebase(rebase) => rebase_value(self.base, format, raw, rebase).ok_or(OVERFLOW),
            // Level 0 is the collection itself; the others are collections it
            // is loaded beside, whose addresses this file does not tell.
            Fixup::KernelCacheRebase(rebase) if rebase.cache_level == 0 => {
                self.base.checked_add(rebase.target_offset).ok_or(OVERFLOW)
            }
            Fixup::KernelCacheRebase(rebase) => {
                bindings.insert(
                    address,
                    Binding {
                        name: format!(
                            "collection{}_{:x}",
                            rebase.cache_level, rebase.target_offset
                        ),
                        addend: 0,
                    },
                );
                Ok(0)
            }
            Fixup::Bind(bind) => self.bind_value(address, bind, bindings),
            _ => Err("unsupported rebase"),
        }
    }

    fn bind_value(
        &self,
        address: u64,
        bind: object::read::macho::FixupBind,
        bindings: &mut BTreeMap<u64, Binding>,
    ) -> Result<u64, &'static str> {
        let import = self
            .imports
            .get(bind.ordinal as usize)
            .ok_or("invalid import ordinal")?;
        let name = std::str::from_utf8(import.name)
            .ok()
            .filter(|name| !name.is_empty())
            .ok_or("invalid import name")?;
        let addend = import
            .addend
            .checked_add(i64::from(bind.addend))
            .ok_or("import addend overflow")?;
        if import.dylib == object::macho::BIND_SPECIAL_DYLIB_SELF
            && let Some(target) = self.definitions.get(import.name)
        {
            return target
                .checked_add_signed(addend)
                .ok_or("self-bind target overflow");
        }
        bindings.insert(
            address,
            Binding {
                name: name.to_owned(),
                addend,
            },
        );
        // An external address is symbolic; never expose chain bits as a target.
        Ok(0)
    }
}

/// The addresses of the symbols and exports the file defines itself, by
/// name; an export takes the place of a symbol of its name.
fn own_definitions(file: &object::File<'_>) -> BTreeMap<Vec<u8>, u64> {
    use object::ObjectSymbol as _;
    let mut definitions = BTreeMap::new();
    for symbol in file.symbols() {
        if !symbol.is_undefined()
            && let Ok(name) = symbol.name_bytes()
        {
            definitions.insert(name.to_vec(), symbol.address());
        }
    }
    if let Ok(exports) = file.exports() {
        for export in crate::loader::limited_exports(exports.into_iter()).flatten() {
            if let (
                object::read::NameOrOrdinal::Name(name),
                object::read::ExportTarget::Address { address },
            ) = (export.name(), export.target())
            {
                definitions.insert(name.to_vec(), address);
            }
        }
    }
    definitions
}

fn valid_segment_geometry(
    page_size: u64,
    base: u64,
    segment_offset: u64,
    address: u64,
    page_count: u64,
    size: u64,
) -> bool {
    matches!(page_size, 0x1000 | 0x4000)
        && base.checked_add(segment_offset) == Some(address)
        && page_count <= size.div_ceil(page_size)
}

fn rebase_value(
    base: u64,
    format: u16,
    raw: u64,
    rebase: object::read::macho::FixupRebase,
) -> Option<u64> {
    // Absolute formats carry the top byte separately from the low target.
    let absolute_bits = pointer_format(format).and_then(|format| format.absolute_bits);
    if rebase.auth.is_none()
        && let Some(bits) = absolute_bits
    {
        Some((raw & ((1u64 << bits) - 1)) | ((raw >> bits) & 0xff) << 56)
    } else {
        let low = rebase.target_offset & 0x00ff_ffff_ffff_ffff;
        let target = base.checked_add(low)?;
        Some(target | (rebase.target_offset & 0xff00_0000_0000_0000))
    }
}

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod tests;
