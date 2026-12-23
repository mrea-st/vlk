use object::Object;

use super::{Image, NameSource, unwind, upsert};
use vlk_base::target::Isa;

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Handler {
    pub function: u64,
    pub address: u64,
    pub data: u64,
    pub name: Option<String>,
    pub scopes: Vec<Scope>,
    pub catches: Vec<(i32, i32, u64)>,
    pub regions: Vec<unwind::Region>,
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Scope {
    pub begin: u64,
    pub end: u64,
    pub filter: u32,
    pub handler: u64,
    pub target: Option<u64>,
}

fn word(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(
        bytes[offset..offset + 4]
            .try_into()
            .expect("a four-byte slice always fits a u32"),
    )
}

use super::image_reads::bounded_bytes as read_bytes;

fn code(image: &Image, address: u64) -> bool {
    image.section_at(address).is_some_and(|s| s.executable)
        && read_bytes(image, address, 1).is_some()
}

/// The base of a PE image and the contents of its exception directory.
pub fn exception_directory(image: &Image) -> Option<(u64, &[u8])> {
    fn read<Pe: object::read::pe::ImageNtHeaders>(
        bytes: &[u8],
    ) -> Option<(u64, std::ops::Range<usize>)> {
        let file = object::read::pe::PeFile::<Pe>::parse(bytes).ok()?;
        let directory = file.data_directory(object::pe::IMAGE_DIRECTORY_ENTRY_EXCEPTION)?;
        let table = directory.data(file.data(), &file.section_table()).ok()?;
        let start = table.as_ptr().addr() - bytes.as_ptr().addr();
        Some((file.relative_address_base(), start..start + table.len()))
    }
    let bytes = image.bytes.as_slice();
    let (base, range) = image
        .exception_directory
        .get_or_init(|| {
            read::<object::pe::ImageNtHeaders64>(bytes)
                .or_else(|| read::<object::pe::ImageNtHeaders32>(bytes))
        })
        .as_ref()?;
    Some((*base, bytes.get(range.clone())?))
}

pub fn read(image: &Image, frames: &[unwind::Frame]) -> Vec<Handler> {
    if image.isa != Isa::X86_64 {
        return Vec::new();
    }
    let Some((base, entries)) = exception_directory(image) else {
        return Vec::new();
    };
    let frames: std::collections::BTreeMap<_, _> = frames
        .iter()
        .map(|frame| (frame.start, frame.size))
        .collect();
    let mut left = unwind::lsda::most_rows(image);
    let mut handlers = Vec::new();
    for entry in entries.as_chunks::<12>().0 {
        let (Some(function), Some(unwind)) = (
            base.checked_add(u64::from(word(entry, 0))),
            base.checked_add(u64::from(word(entry, 8))),
        ) else {
            continue;
        };
        if word(entry, 8) & 3 != 0 {
            continue;
        }
        if frames.get(&function).copied()
            != Some(u64::from(word(entry, 4)).saturating_sub(u64::from(word(entry, 0))))
        {
            continue;
        }
        let Some(header) = read_bytes(image, unwind, 4) else {
            continue;
        };
        if !matches!(header[0] & 7, 1 | 2)
            || header[0] >> 3 & 3 == 0
            || header[0] >> 3 & !3 != 0
            || u64::from(header[1]) > frames[&function]
        {
            continue;
        }
        let aligned_size = 4 + u64::from(header[2]).div_ceil(2) * 4;
        if read_bytes(image, unwind, aligned_size).is_none() {
            continue;
        }
        let Some(handler_data) = unwind.checked_add(aligned_size) else {
            continue;
        };
        let Some(bytes) = read_bytes(image, handler_data, 8) else {
            continue;
        };
        let (Some(address), Some(table_address)) = (
            base.checked_add(u64::from(word(bytes, 0))),
            handler_data.checked_add(4),
        ) else {
            continue;
        };
        if !code(image, address) {
            continue;
        }
        let name = image.functions.get(&address).and_then(|f| f.name.clone());
        let mut handler = Handler {
            function,
            address,
            data: table_address,
            name,
            scopes: Vec::new(),
            catches: Vec::new(),
            regions: Vec::new(),
        };
        match handler.name.as_deref() {
            Some("__C_specific_handler") => {
                let count = u64::from(word(bytes, 4));
                let Some(table) = read_bytes(image, table_address.saturating_add(4), count * 16)
                else {
                    continue;
                };
                let rows = table.as_chunks::<16>().0;
                let Some(rest) = left.checked_sub(rows.len()) else {
                    continue;
                };
                left = rest;
                for row in rows {
                    let (Some(begin), Some(end), Some(action), Some(target)) = (
                        base.checked_add(u64::from(word(row, 0))),
                        base.checked_add(u64::from(word(row, 4))),
                        base.checked_add(u64::from(word(row, 8))),
                        base.checked_add(u64::from(word(row, 12))),
                    ) else {
                        continue;
                    };
                    let filter = word(row, 8);
                    let finally = word(row, 12) == 0;
                    if begin < function
                        || end <= begin
                        || end > function.saturating_add(frames[&function])
                        || (!finally && !code(image, target))
                        || ((finally || filter != 1) && !code(image, action))
                    {
                        continue;
                    }
                    handler.scopes.push(Scope {
                        begin,
                        end,
                        filter,
                        handler: action,
                        target: if finally { None } else { Some(target) },
                    });
                }
            }
            _ => {
                // The table tells what it is, whatever the handler is called.
                if let Some(info) = base
                    .checked_add(u64::from(word(bytes, 4)))
                    .filter(|info| function_info(image, *info).is_some())
                {
                    handler.data = info;
                    handler.catches = read_catches(image, base, info, &mut left);
                    handler.regions = cpp_regions(image, base, info, function, &frames, &mut left);
                }
            }
        }
        handlers.push(handler);
    }
    handlers.sort_by_key(|handler| handler.function);
    handlers
}

/// The C++ exception data of a function at `address`: its first 28 bytes,
/// which all versions with four-byte fields share.
fn function_info(image: &Image, address: u64) -> Option<&[u8]> {
    read_bytes(image, address, 28)
        .filter(|header| matches!(word(header, 0) & 0x1fff_ffff, 0x1993_0520..=0x1993_0522))
}

fn read_catches(
    image: &Image,
    base: u64,
    function_info_address: u64,
    left: &mut usize,
) -> Vec<(i32, i32, u64)> {
    let mut catches = Vec::new();
    let Some(header) = function_info(image, function_info_address) else {
        return catches;
    };
    let Some(table) = base.checked_add(u64::from(word(header, 16))) else {
        return catches;
    };
    let Some(rows) = read_bytes(image, table, u64::from(word(header, 12)) * 20) else {
        return catches;
    };
    for row in rows.as_chunks::<20>().0 {
        let Some(rest) = left.checked_sub(1) else {
            break;
        };
        *left = rest;
        let low = word(row, 0) as i32;
        let high = word(row, 4) as i32;
        if low < 0 || high < low || word(row, 8) as i32 <= high || word(row, 8) >= word(header, 4) {
            continue;
        }
        let Some(table) = base.checked_add(u64::from(word(row, 16))) else {
            continue;
        };
        let Some(entries) = read_bytes(image, table, u64::from(word(row, 12)) * 20) else {
            continue;
        };
        for entry in entries.as_chunks::<20>().0 {
            let Some(rest) = left.checked_sub(1) else {
                break;
            };
            *left = rest;
            let Some(address) = base.checked_add(u64::from(word(entry, 12))) else {
                continue;
            };
            if code(image, address) {
                catches.push((low, high, address));
            }
        }
    }
    catches
}

fn cpp_regions(
    image: &Image,
    base: u64,
    function_info_address: u64,
    function: u64,
    frames: &std::collections::BTreeMap<u64, u64>,
    left: &mut usize,
) -> Vec<unwind::Region> {
    let mut regions = Vec::new();
    let Some(header) = function_info(image, function_info_address) else {
        return regions;
    };
    let rva = |value| base.checked_add(u64::from(value));
    let (Some(table), Some(ips)) = (rva(word(header, 16)), rva(word(header, 24))) else {
        return regions;
    };
    let count = u64::from(word(header, 12));
    let ip_count = u64::from(word(header, 20));
    if count > 4096 || ip_count > 65536 {
        return regions;
    }
    let (Some(rows), Some(ip_rows)) = (
        read_bytes(image, table, count * 20),
        read_bytes(image, ips, ip_count * 8),
    ) else {
        return regions;
    };
    let mut states = Vec::new();
    for ip in ip_rows.as_chunks::<8>().0 {
        let Some(address) = rva(word(ip, 0)) else {
            return regions;
        };
        if states
            .last()
            .is_some_and(|&(previous, _)| previous >= address)
        {
            return regions;
        }
        states.push((address, word(ip, 4) as i32));
    }
    let Some(rest) = left.checked_sub(states.len()) else {
        return regions;
    };
    *left = rest;
    let mut by_state: std::collections::BTreeMap<i32, Vec<usize>> = Default::default();
    for (index, (_, state)) in states.iter().enumerate() {
        by_state.entry(*state).or_default().push(index);
    }
    if states.first().map(|&(address, _)| address) != Some(function) {
        return regions;
    }
    let mut allowed = std::collections::BTreeSet::from([function]);
    for row in rows.as_chunks::<20>().0 {
        let count = u64::from(word(row, 12));
        if count > 4096 {
            continue;
        }
        let Some(table) = rva(word(row, 16)).and_then(|table| read_bytes(image, table, count * 20))
        else {
            continue;
        };
        for entry in table.as_chunks::<20>().0 {
            if let Some(address) = rva(word(entry, 12)) {
                allowed.insert(address);
            }
        }
    }
    for row in rows.as_chunks::<20>().0 {
        let low = word(row, 0) as i32;
        let high = word(row, 4) as i32;
        let handlers = u64::from(word(row, 12));
        if low < 0
            || high < low
            || word(row, 8) as i32 <= high
            || word(row, 8) >= word(header, 4)
            || handlers > 4096
        {
            continue;
        }
        let Some(table) =
            rva(word(row, 16)).and_then(|table| read_bytes(image, table, handlers * 20))
        else {
            continue;
        };
        for entry in table.as_chunks::<20>().0 {
            let Some(landing_pad) = rva(word(entry, 12)).filter(|address| code(image, *address))
            else {
                continue;
            };
            let name = if word(entry, 4) == 0 {
                "...".to_owned()
            } else {
                let name = rva(word(entry, 4)).and_then(|type_descriptor_address| {
                    super::classes::msvc_type_name(image, type_descriptor_address)
                });
                let Some(mut name) = name else {
                    continue;
                };
                if word(entry, 0) & 8 != 0 {
                    name.push_str(" &");
                }
                name
            };
            let mut covered: Vec<usize> = by_state
                .range(low..=high)
                .flat_map(|(_, indices)| indices)
                .copied()
                .take(*left)
                .collect();
            covered.sort_unstable();
            *left -= covered.len();
            for index in covered {
                let (start, _) = states[index];
                let Some((&frame, &size)) = frames.range(..=start).next_back() else {
                    continue;
                };
                if !allowed.contains(&frame) {
                    continue;
                }
                let Some(end) = frame.checked_add(size) else {
                    continue;
                };
                let finish = states
                    .get(index + 1)
                    .map_or(end, |&(address, _)| address)
                    .min(end);
                if start < frame || start >= finish {
                    continue;
                }
                regions.push(unwind::Region {
                    function,
                    start,
                    end: finish,
                    landing_pad,
                    catches: vec![name.clone()],
                    cleanup: false,
                });
            }
        }
    }
    regions
}

pub fn discover(image: &mut Image, frames: &[unwind::Frame]) {
    let handled: rustc_hash::FxHashSet<u64> = image
        .exception_handlers
        .iter()
        .filter(|handler| {
            handler.name.as_deref() == Some("__CxxFrameHandler3") || !handler.regions.is_empty()
        })
        .map(|handler| handler.function)
        .collect();
    // Source debug ranges may include funclets with separate unwind frames.
    for frame in frames {
        if !handled.contains(&frame.start) {
            continue;
        }
        if let Some(function) = image.functions.get_mut(&frame.start)
            && function.size.is_some_and(|size| size > frame.size)
        {
            function.size = Some(frame.size);
            function.size_estimated = false;
        }
    }
    for handler in &image.exception_handlers {
        let parent = image
            .functions
            .get(&handler.function)
            .and_then(|f| f.name.clone())
            .unwrap_or_else(|| format!("sub_{:x}", handler.function));
        for (index, scope) in handler.scopes.iter().enumerate() {
            let (address, role) = if scope.target.is_none() {
                (scope.handler, "finally")
            } else if scope.filter != 1 {
                (scope.handler, "except_filter")
            } else {
                continue;
            };
            upsert(
                &mut image.functions,
                address,
                Some(format!("{parent}__{role}_{index}")),
                None,
                NameSource::Unwind,
            );
        }
        // Exception targets in a scope table are blocks in the parent frame,
        // not independently callable function entries.
        for (index, &(_, _, address)) in handler.catches.iter().enumerate() {
            if address == handler.function {
                continue;
            }
            upsert(
                &mut image.functions,
                address,
                Some(format!("{parent}__catch_{index}")),
                None,
                NameSource::Unwind,
            );
        }
    }
}

#[cfg(test)]
mod tests;
