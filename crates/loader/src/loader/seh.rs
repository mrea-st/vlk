mod compact;

use super::discover::read_word;
use super::unwind::lsda::Rows;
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
    /// Whether the C++ tables behind the handler were read.
    pub decoded: bool,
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
    super::discover::read_word(bytes, offset).expect("each field lies in its record")
}

fn code(image: &Image, address: u64) -> bool {
    image.is_code(address) && image.read_vaddr(address, 1).is_some()
}

/// The place of the exception directory in the file.
pub(super) fn directory(file: &object::File) -> Option<std::ops::Range<usize>> {
    fn range<Pe: object::read::pe::ImageNtHeaders>(
        file: &object::read::pe::PeFile<Pe>,
    ) -> Option<std::ops::Range<usize>> {
        let directory = file.data_directory(object::pe::IMAGE_DIRECTORY_ENTRY_EXCEPTION)?;
        let table = directory.data(file.data(), &file.section_table()).ok()?;
        let start = table.as_ptr().addr() - file.data().as_ptr().addr();
        Some(start..start + table.len())
    }
    match file {
        object::File::Pe32(file) => range(file),
        object::File::Pe64(file) => range(file),
        _ => None,
    }
}

/// The base of a PE image and the contents of its exception directory.
pub fn exception_directory(image: &Image) -> Option<(u64, &[u8])> {
    let entries = image.bytes.get(image.exception_directory.clone()?)?;
    Some((image.base, entries))
}

/// Where the code of each entry of an x64 exception directory starts and ends, and where
/// its unwind record is, relative to the image.
pub(super) fn entries(directory: &[u8]) -> impl Iterator<Item = [u32; 3]> {
    let entries = directory.as_chunks::<12>().0;
    entries
        .iter()
        .map(|entry| [0, 4, 8].map(|at| word(entry, at)))
}

/// An `UNWIND_INFO`: how the prologue of x64 code sets up its frame.
pub(super) struct UnwindInfo<'data> {
    pub(super) version: u8,
    flags: u8,
    /// The bytes of code in the prologue.
    pub(super) prologue: u8,
    /// The frame register, and its distance from the stack pointer in units of 16 bytes.
    pub(super) register: u8,
    pub(super) distance: u8,
    pub(super) codes: &'data [[u8; 2]],
    /// The place of what follows the codes: a handler and its data, or the entry of the
    /// code this one continues.
    end: usize,
}

impl<'data> UnwindInfo<'data> {
    /// `record` starts with it.
    pub(super) fn read(record: &'data [u8]) -> Option<Self> {
        let &[header, prologue, count, frame, ref codes @ ..] = record else {
            return None;
        };
        let (version, flags) = (header & 7, header >> 3);
        if !matches!(version, 1 | 2) || flags > 4 {
            return None;
        }
        let count = usize::from(count);
        let end = 4 + count.next_multiple_of(2) * 2;
        Some(Self {
            version,
            flags,
            prologue,
            register: frame & 15,
            distance: frame >> 4,
            codes: codes.get(..count * 2)?.as_chunks().0,
            end,
        })
    }

    pub(super) fn at(image: &'data Image, address: u64) -> Option<Self> {
        const LONGEST: u64 = 4 + 2 * 256 + 8;
        Self::read(image.bytes_from(address, LONGEST)?)
    }

    /// Whether the code continues that of another entry inside its frame.
    pub(super) fn chained(&self) -> bool {
        self.flags == 4
    }

    fn has_handler(&self) -> bool {
        matches!(self.flags, 1..=3)
    }
}

/// Whether the data of the handler `name` begins with a table of `__try` blocks.
#[must_use]
pub fn has_scope_table(name: &str) -> bool {
    matches!(
        name,
        "__C_specific_handler"
            | "__C_specific_handler_noexcept"
            | "__GSHandlerCheck_SEH"
            | "__GSHandlerCheck_SEH_noexcept"
    )
}

/// Code with an exception handler: its start and size, and where its unwind record has
/// the relative address of the handler, which the handler's data follow.
struct Handled {
    function: u64,
    size: u64,
    handler: u64,
}

fn handled(image: &Image, base: u64, directory: &[u8]) -> Vec<Handled> {
    match image.isa {
        Isa::X86_64 => entries(directory)
            .filter_map(|[start, end, record]| {
                let unwind = base.checked_add(record.into())?;
                let info = UnwindInfo::at(image, unwind)
                    .filter(|info| record & 3 == 0 && info.has_handler())?;
                Some(Handled {
                    function: base.checked_add(start.into())?,
                    size: end.saturating_sub(start).into(),
                    handler: unwind.checked_add(info.end as u64)?,
                })
            })
            .collect(),
        Isa::AArch64 => directory
            .as_chunks::<8>()
            .0
            .iter()
            .filter_map(|entry| arm64_handled(image, base, word(entry, 0), word(entry, 4)))
            .collect(),
        _ => Vec::new(),
    }
}

/// Where the unwind record of ARM64 code at the start of `record` has its unwind codes. The
/// place of its handler follows them.
pub(super) fn arm64_codes(record: &[u8]) -> Option<std::ops::Range<usize>> {
    let header = read_word(record, 0)?;
    if header >> 18 & 3 != 0 {
        return None;
    }
    let one_epilogue = header >> 21 & 1 != 0;
    let (mut epilogues, mut codes, mut words) = (header >> 22 & 31, header >> 27, 1);
    if epilogues == 0 && codes == 0 {
        let more = read_word(record, 4)?;
        (epilogues, codes, words) = (more & 0xffff, more >> 16 & 0xff, 2);
    }
    // The place of the only epilogue stands where the count of the others would.
    if !one_epilogue {
        words += epilogues;
    }
    let start = words as usize * 4;
    Some(start..start + codes as usize * 4)
}

fn arm64_handled(image: &Image, base: u64, start: u32, unwind: u32) -> Option<Handled> {
    // Packed unwind data have no handler.
    if unwind & 3 != 0 {
        return None;
    }
    let record = base.checked_add(unwind.into())?;
    let bytes = image.bytes_from(record, 8)?;
    let header = read_word(bytes, 0)?;
    if header >> 20 & 1 == 0 {
        return None;
    }
    let codes = arm64_codes(bytes)?;
    Some(Handled {
        function: base.checked_add(start.into())?,
        size: u64::from(header & 0x3_ffff) * 4,
        handler: record.checked_add(codes.end as u64)?,
    })
}

pub(crate) fn read(image: &Image, frames: &[unwind::Frame], left: &mut Rows) -> Vec<Handler> {
    let Some((base, directory)) = exception_directory(image) else {
        return Vec::new();
    };
    let frames: std::collections::BTreeMap<_, _> = frames
        .iter()
        .map(|frame| (frame.start, frame.size))
        .collect();
    let mut handlers = Vec::new();
    for Handled {
        function,
        size,
        handler,
    } in handled(image, base, directory)
    {
        if frames.get(&function) != Some(&size) {
            continue;
        }
        let Some(bytes) = image.read_vaddr(handler, 8) else {
            continue;
        };
        let (Some(address), Some(table_address)) = (
            base.checked_add(u64::from(word(bytes, 0))),
            handler.checked_add(4),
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
            decoded: false,
        };
        match handler.name.as_deref() {
            Some(name) if has_scope_table(name) => {
                let count = u64::from(word(bytes, 4));
                let Some(table) = image.read_vaddr(table_address.saturating_add(4), count * 16)
                else {
                    continue;
                };
                let rows = table.as_chunks::<16>().0;
                if left.take(rows.len()).is_none() {
                    continue;
                }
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
                        || end > function.saturating_add(size)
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
                let info = base.checked_add(u64::from(word(bytes, 4)));
                let tables = info.and_then(|info| {
                    if has_compact_tables(handler.name.as_deref()) {
                        return compact::tables(image, base, info, function, left);
                    }
                    // The table tells what it is, whatever the handler is called.
                    let header = function_info(image, info)?;
                    Some(tables(image, base, header, function, left))
                });
                if let (Some(info), Some(tables)) = (info, tables) {
                    handler.data = info;
                    handler.decoded = true;
                    handler.catches = tables
                        .tries
                        .iter()
                        .flat_map(|block| {
                            let caught = |catch: &Catch| (block.low, block.high, catch.address);
                            block.catches.iter().map(caught)
                        })
                        .collect();
                    handler.regions = cpp_regions(image, base, function, &tables, &frames, left);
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
    image
        .read_vaddr(address, 28)
        .filter(|header| matches!(word(header, 0) & 0x1fff_ffff, 0x1993_0520..=0x1993_0522))
}

fn has_compact_tables(handler: Option<&str>) -> bool {
    matches!(handler, Some("__CxxFrameHandler4" | "__GSHandlerCheck_EH4"))
}

/// The exception tables of a C++ function.
struct Tables {
    tries: Vec<Try>,
    /// The state the code from each address on is in, by address.
    states: Vec<(u64, i32)>,
}

fn tables(image: &Image, base: u64, header: &[u8], function: u64, left: &mut Rows) -> Tables {
    Tables {
        tries: tries(image, base, header, left),
        states: states(image, base, header, function, left).unwrap_or_default(),
    }
}

/// A `try` block of a C++ function: the states its code is in, and its handlers.
struct Try {
    low: i32,
    high: i32,
    catches: Vec<Catch>,
}

struct Catch {
    flags: u32,
    /// The relative address of the type it catches, none for `...`.
    descriptor: u32,
    address: u64,
}

fn tries(image: &Image, base: u64, header: &[u8], left: &mut Rows) -> Vec<Try> {
    let table = |address: u32, count: u32| {
        image.read_vaddr(base.checked_add(address.into())?, u64::from(count) * 20)
    };
    let mut tries = Vec::new();
    let rows = table(word(header, 16), word(header, 12)).unwrap_or_default();
    for row in rows.as_chunks::<20>().0 {
        if left.take(1).is_none() {
            break;
        }
        let low = word(row, 0) as i32;
        let high = word(row, 4) as i32;
        if low < 0 || high < low || word(row, 8) as i32 <= high || word(row, 8) >= word(header, 4) {
            continue;
        }
        let mut catches = Vec::new();
        let entries = table(word(row, 16), word(row, 12)).unwrap_or_default();
        for entry in entries.as_chunks::<20>().0 {
            if left.take(1).is_none() {
                break;
            }
            if let Some(address) = base
                .checked_add(u64::from(word(entry, 12)))
                .filter(|address| code(image, *address))
            {
                catches.push(Catch {
                    flags: word(entry, 0),
                    descriptor: word(entry, 4),
                    address,
                });
            }
        }
        tries.push(Try { low, high, catches });
    }
    tries
}

/// What `catch` catches, as C++ writes it.
fn caught(image: &Image, base: u64, catch: &Catch) -> String {
    if catch.descriptor == 0 {
        return "...".to_owned();
    }
    let mut name = base
        .checked_add(u64::from(catch.descriptor))
        .and_then(|descriptor| super::classes::msvc_type_name(image, descriptor))
        .unwrap_or_else(|| format!("unknown type at {:#x}", catch.descriptor));
    if catch.flags & 8 != 0 {
        name.push_str(" &");
    }
    name
}

fn states(
    image: &Image,
    base: u64,
    header: &[u8],
    function: u64,
    left: &mut Rows,
) -> Option<Vec<(u64, i32)>> {
    let table = base.checked_add(word(header, 24).into())?;
    let rows = image.read_vaddr(table, u64::from(word(header, 20)) * 8)?;
    let rows = rows.as_chunks::<8>().0;
    left.take(rows.len())?;
    let mut states: Vec<(u64, i32)> = Vec::new();
    for row in rows {
        let address = base.checked_add(word(row, 0).into())?;
        if states
            .last()
            .map_or(address != function, |&(previous, _)| previous >= address)
        {
            return None;
        }
        states.push((address, word(row, 4) as i32));
    }
    Some(states)
}

fn cpp_regions(
    image: &Image,
    base: u64,
    function: u64,
    Tables { tries, states }: &Tables,
    frames: &std::collections::BTreeMap<u64, u64>,
    left: &mut Rows,
) -> Vec<unwind::Region> {
    let mut regions = Vec::new();
    let mut by_state: std::collections::BTreeMap<i32, Vec<usize>> = Default::default();
    for (index, (_, state)) in states.iter().enumerate() {
        by_state.entry(*state).or_default().push(index);
    }
    let handlers = tries.iter().flat_map(|block| &block.catches);
    let allowed: std::collections::BTreeSet<u64> = handlers
        .map(|catch| catch.address)
        .chain([function])
        .collect();
    for block in tries {
        for catch in &block.catches {
            let name = caught(image, base, catch);
            let mut covered: Vec<usize> = by_state
                .range(block.low..=block.high)
                .flat_map(|(_, indices)| indices)
                .copied()
                .map_while(|index| left.take(1).map(|()| index))
                .collect();
            covered.sort_unstable();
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
                    landing_pad: catch.address,
                    catches: vec![name.clone()],
                    cleanup: false,
                });
            }
        }
    }
    regions
}

pub(crate) fn discover(image: &mut Image, frames: &[unwind::Frame]) {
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
