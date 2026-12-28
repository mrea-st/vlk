use rustc_hash::FxHashSet;

use crate::loader::Image;

mod stack;
pub mod types;

/// What is read of Go's tables, each part when it is first asked for.
#[derive(Debug, Default)]
pub(crate) struct Facts {
    pub module: std::sync::OnceLock<Option<Module>>,
    pub stack_spills: std::sync::OnceLock<rustc_hash::FxHashMap<u64, (i64, i64)>>,
    pub argument_registers: std::sync::OnceLock<rustc_hash::FxHashMap<u64, usize>>,
    /// The registers the results of each Go function its debug information describes fill.
    /// Built on first use.
    pub results: std::sync::OnceLock<rustc_hash::FxHashMap<u64, super::dwarf::go_results::Filled>>,
    pub assembly: std::sync::OnceLock<Option<FxHashSet<u64>>>,
}

pub fn stack_spills(image: &Image, addr: u64) -> Option<(i64, i64)> {
    if !image.go {
        return None;
    }
    image
        .go_facts
        .stack_spills
        .get_or_init(|| stack::ranges(image))
        .get(&addr)
        .copied()
}

/// How many registers pass the arguments of the Go function at `addr`,
/// where its function data lists them all.
pub fn argument_registers(image: &Image, addr: u64) -> Option<usize> {
    if !image.go {
        return None;
    }
    image
        .go_facts
        .argument_registers
        .get_or_init(|| stack::argument_registers(image))
        .get(&addr)
        .copied()
}

/// The version of Go the build information names, such as `go1.24.3`, with the
/// experiments that changed it. Go before 1.18 keeps only pointers to it there.
fn version(image: &Image) -> Option<&str> {
    let (version, _) = sized(build_information(image)?)?;
    std::str::from_utf8(version).ok()
}

/// The path of the module that the program was built from.
pub(crate) fn module_path(image: &Image) -> Option<&str> {
    let (_, rest) = sized(build_information(image)?)?;
    let (modules, _) = sized(rest)?;
    // It lies between marks of 16 bytes, which are no text.
    let text = std::str::from_utf8(modules.get(16..modules.len().checked_sub(16)?)?).ok()?;
    let line = text.lines().find_map(|line| line.strip_prefix("mod\t"))?;
    line.split('\t').next()
}

/// The text that `bytes` begins with after its length, and what follows it.
fn sized(bytes: &[u8]) -> Option<(&[u8], &[u8])> {
    let mut length = 0;
    for (at, byte) in bytes.iter().enumerate().take(4) {
        length |= usize::from(byte & 0x7f) << (7 * at);
        if byte & 0x80 == 0 {
            return bytes[at + 1..].split_at_checked(length);
        }
    }
    None
}

/// The version and the modules, each after its length.
fn build_information(image: &Image) -> Option<&[u8]> {
    const MARK: &[u8] = b"\xff Go buildinf:";
    // On Windows it starts the data, aligned like everywhere to 16 bytes.
    [".go.buildinfo", "__go_buildinfo", ".data"]
        .into_iter()
        .filter_map(|name| image.section_data(name))
        .find_map(|data| {
            let at = data.chunks(16).position(|chunk| chunk.starts_with(MARK))?;
            data[at * 16..].get(32..)
        })
}

const MODULE_NAMES: u64 = 8;
const MODULE_PC_TABLE: u64 = 104;
const MODULE_FUNCTION_TABLE: u64 = 128;
const MODULE_TEXT: u64 = 176;
const MODULE_TEXT_END: u64 = 184;

/// Where the module data holds what Go releases have moved.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ModuleLayout {
    pub(super) types: u64,
    pub(super) types_end: u64,
    pub(super) function_data: u64,
    /// The slice of type offsets and the slice of interface tables, in
    /// the releases that keep them.
    pub(super) links: Option<(u64, u64)>,
}

/// Told by where the slice of text sections sits. Go 1.20 put the coverage counters before
/// the types; what comes before it is not `current`. Go 1.26 put the end of the function
/// table before that slice; Go 1.27 also added the type descriptors' size and the
/// interface tables' place before it and dropped the two link slices after it.
pub(super) fn module_layout(
    image: &Image,
    module: u64,
    pclntab: u64,
    current: bool,
) -> Option<ModuleLayout> {
    let word = |offset: u64| {
        module
            .checked_add(offset)
            .and_then(|address| u64_at(image, address))
    };
    let mapped = |address: u64| image.section_at(address).is_some();
    let sections = |offset: u64| {
        matches!(
            (word(offset), word(offset + 8), word(offset + 16)),
            (Some(pointer), Some(length), Some(capacity))
                if mapped(pointer) && length != 0 && length <= capacity && capacity < 0x1_0000
        )
    };
    let after = |offset: u64, start: u64| matches!((word(offset), word(start)), (Some(end), Some(start)) if end >= start);
    let table_end = |offset: u64| word(offset).is_some_and(|end| end > pclntab);
    if !current {
        let found = sections(312) && after(288, 280) && word(304).is_some_and(mapped);
        return found.then_some(ModuleLayout {
            types: 280,
            types_end: 288,
            function_data: 304,
            links: Some((336, 360)),
        });
    }
    let mut found = Vec::new();
    if sections(328) && after(304, 296) && word(320).is_some_and(mapped) {
        found.push(ModuleLayout {
            types: 296,
            types_end: 304,
            function_data: 320,
            links: Some((352, 376)),
        });
    }
    if sections(336) && after(304, 296) && table_end(328) {
        found.push(ModuleLayout {
            types: 296,
            types_end: 304,
            function_data: 320,
            links: Some((360, 384)),
        });
    }
    if sections(360)
        && after(312, 296)
        && table_end(352)
        && matches!(
            (word(296), word(304), word(312)),
            (Some(start), Some(length), Some(end)) if start.checked_add(length).is_some_and(|sum| sum <= end)
        )
    {
        found.push(ModuleLayout {
            types: 296,
            types_end: 312,
            function_data: 344,
            links: None,
        });
    }
    match found.as_slice() {
        [layout] => Some(*layout),
        _ => None,
    }
}

#[derive(Debug, Clone)]
pub struct GoFunction {
    pub addr: u64,
    /// None where the table's name is not text.
    pub name: Option<String>,
    /// To the next function of the table, or to the end of the code.
    pub size: Option<u64>,
    /// The bytes of its arguments, where the table tells.
    pub args: Option<u32>,
}

fn u64_at(image: &Image, addr: u64) -> Option<u64> {
    super::image_reads::word(image, addr, 8)
}

fn slice_at(image: &Image, addr: u64) -> Option<(u64, u64)> {
    let length = addr.checked_add(8)?;
    match (u64_at(image, addr), u64_at(image, length)) {
        (Some(pointer), Some(length)) => Some((pointer, length)),
        _ => None,
    }
}

/// What Go's module data says of the image, and where it is.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Module {
    pub address: u64,
    /// The table is that of Go 1.20 or later, not 1.18 or 1.19.
    pub current: bool,
    pub text: u64,
    pub layout: Option<ModuleLayout>,
    data: (u64, u64),
    functions: (u64, u64),
    names: (u64, u64),
}

/// The module data of a 64-bit, little-endian Go image, found once.
pub(super) fn module(image: &Image) -> Option<&Module> {
    image
        .go_facts
        .module
        .get_or_init(|| find_module(image))
        .as_ref()
}

/// Whether `header` starts a table of functions of Go 1.18 or later: its magic
/// number, two zeros, the size of an instruction and that of a pointer.
fn is_table(header: &[u8]) -> bool {
    matches!(
        header,
        [0xf0 | 0xf1, 0xff, 0xff, 0xff, 0, 0, 1 | 2 | 4, 8, ..]
    )
}

/// The table is a section of its own, or lies among other constants where the
/// format has no such section; the module data names it either way.
fn find_module(image: &Image) -> Option<Module> {
    let readable = |section: &super::Section| image.read_vaddr(section.vaddr, section.size);
    let named = image.sections.iter().find(|section| {
        section
            .name
            .trim_start_matches(['.', '_'])
            .starts_with("gopclntab")
    });
    let mut tables = FxHashSet::default();
    if let Some(section) = named {
        if image.read_vaddr(section.vaddr, 8).is_some_and(is_table) {
            tables.insert(section.vaddr);
        }
    } else {
        for section in image.sections.iter().filter(|section| !section.executable) {
            let words = readable(section).unwrap_or_default().as_chunks::<8>().0;
            for (index, _) in words.iter().enumerate().filter(|(_, word)| is_table(*word)) {
                tables.insert(section.vaddr.wrapping_add(index as u64 * 8));
            }
        }
    }
    if tables.is_empty() {
        return None;
    }
    for section in image.sections.iter().filter(|section| !section.executable) {
        let words = readable(section).unwrap_or_default().as_chunks::<8>().0;
        for (index, word) in words.iter().enumerate() {
            let table = u64::from_le_bytes(*word);
            if tables.contains(&table)
                && let Some(module) =
                    module_at(image, section.vaddr.wrapping_add(index as u64 * 8), table)
            {
                return Some(module);
            }
        }
    }
    None
}

fn module_at(image: &Image, address: u64, table: u64) -> Option<Module> {
    address.checked_add(MODULE_TEXT_END)?;
    let data = slice_at(image, address + MODULE_PC_TABLE)?;
    let functions = slice_at(image, address + MODULE_FUNCTION_TABLE)?;
    let names = slice_at(image, address + MODULE_NAMES)?;
    let text = u64_at(image, address + MODULE_TEXT)?;
    image.read_vaddr(data.0, data.1)?;
    image.read_vaddr(functions.0, functions.1.checked_mul(8)?)?;
    image.read_vaddr(names.0, names.1)?;
    let current = image.read_vaddr(table, 1)? == [0xf1];
    let found = functions.1 > 1 && names.1 > 0 && image.is_code(text);
    found.then(|| Module {
        address,
        current,
        text,
        layout: module_layout(image, address, table, current),
        data,
        functions,
        names,
    })
}

struct Tables<'a> {
    entries: &'a [[u8; 8]],
    data: &'a [u8],
    names: &'a [u8],
}

impl Module {
    /// How many bytes start the data of each function: entryOff, nameOff, args,
    /// deferreturn, pcsp, pcfile, pcln, npcdata, cuOffset and, from Go 1.20 on, startLine
    /// take four each, then funcID, the flags, a zero and nfuncdata one each.
    fn function_header(&self) -> usize {
        if self.current { 44 } else { 40 }
    }

    fn tables<'a>(&self, image: &'a Image) -> Option<Tables<'a>> {
        let bytes = |(at, length)| image.read_vaddr(at, length);
        let entries = bytes((self.functions.0, self.functions.1.checked_mul(8)?))?;
        Some(Tables {
            entries: entries.as_chunks().0,
            data: bytes(self.data)?,
            names: bytes(self.names)?,
        })
    }
}

/// Whether `name` is one the linker gives to bytes it places among the code itself, the
/// build ID or the marks around a part of the code, which nothing runs.
pub(super) fn is_linker_mark(name: &str) -> bool {
    name.starts_with("go:") || name == "go.buildid"
}

/// Whether `name` is that of a method on a pointer, as `pkg.(*T).Method`: the pointer is
/// its first argument. A function written inside a method takes only what it declares.
pub fn pointer_method(name: &str) -> bool {
    name.rsplit_once(").")
        .is_some_and(|(receiver, method)| receiver.contains(".(*") && !method.contains(['.', '-']))
}

/// The functions Go's table lists, by address.
pub fn functions(image: &Image) -> Vec<GoFunction> {
    let Some(module) = module(image) else {
        return Vec::new();
    };
    let Some(Tables {
        entries,
        data,
        names,
    }) = module.tables(image)
    else {
        return Vec::new();
    };
    let mut functions = Vec::new();
    walk_table(entries, data, names, module.text, |addr, name, args| {
        if image.is_code(addr) {
            functions.push(GoFunction {
                addr,
                name: name.map(str::to_owned),
                size: None,
                args,
            });
        }
    });
    functions.sort_by_key(|function| function.addr);
    functions.dedup_by_key(|function| function.addr);
    // The last entry of the table is the end of the code.
    let mut next = entries.last().and_then(|[a, b, c, d, ..]| {
        module
            .text
            .checked_add(u64::from(u32::from_le_bytes([*a, *b, *c, *d])))
    });
    for function in functions.iter_mut().rev() {
        function.size = next
            .and_then(|next| next.checked_sub(function.addr))
            .filter(|size| *size > 0);
        next = Some(function.addr);
    }
    functions
}

/// Go's flag for a function written in assembly, in its table entry.
const FUNC_FLAG_ASM: u8 = 4;

/// The functions the table flags as written in assembly; none when it flags none, as a
/// table of a version without the flag would.
pub fn assembly_functions(image: &Image) -> Option<&FxHashSet<u64>> {
    let assembly = &image.go_facts.assembly;
    assembly.get_or_init(|| flagged_assembly(image)).as_ref()
}

fn flagged_assembly(image: &Image) -> Option<FxHashSet<u64>> {
    let module = module(image)?;
    let Tables { entries, data, .. } = module.tables(image)?;
    let mut functions = FxHashSet::default();
    for (address, function) in table_functions(entries, module.text) {
        let flags = function
            .checked_add(module.function_header() - 3)
            .and_then(|at| data.get(at));
        if flags.is_some_and(|flags| flags & FUNC_FLAG_ASM != 0) {
            functions.insert(address);
        }
    }
    (!functions.is_empty()).then_some(functions)
}

/// The address of each function of the table, and where its data is. The last entry
/// only ends the function before it.
fn table_functions(entries: &[[u8; 8]], text: u64) -> impl Iterator<Item = (u64, usize)> {
    let entries = entries.split_last().map_or(&[][..], |(_, entries)| entries);
    entries.iter().filter_map(move |entry| {
        let [entry, function] = entry.as_chunks::<4>().0 else {
            return None;
        };
        let address = text.checked_add(u64::from(u32::from_le_bytes(*entry)))?;
        let function = usize::try_from(i32::from_le_bytes(*function)).ok()?;
        Some((address, function))
    })
}

fn walk_table<'a>(
    entries: &[[u8; 8]],
    data: &[u8],
    names: &'a [u8],
    text: u64,
    mut emit: impl FnMut(u64, Option<&'a str>, Option<u32>),
) {
    for (addr, function) in table_functions(entries, text) {
        let Some(name) = function
            .checked_add(4)
            .and_then(|field| super::discover::read_word(data, field))
            .and_then(|offset| usize::try_from(offset as i32).ok())
            .and_then(|offset| names.get(offset..))
            .and_then(|names| Some(&names[..names.iter().position(|byte| *byte == 0)?]))
        else {
            continue;
        };
        let name = std::str::from_utf8(name)
            .ok()
            .filter(|name| !name.is_empty() && !name.contains(char::is_control));
        let args = function
            .checked_add(8)
            .and_then(|offset| super::discover::read_word(data, offset))
            .and_then(|args| i32::try_from(args).ok())
            .and_then(|args| u32::try_from(args).ok());
        emit(addr, name, args);
    }
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
mod proofs {
    #[kani::proof]
    #[kani::unwind(9)]
    fn go_table_walk() {
        let entries: [u8; 24] = kani::any();
        let table_bytes: [u8; 16] = kani::any();
        let names: [u8; 8] = kani::any();
        let entries_len: usize = kani::any();
        let data_len: usize = kani::any();
        let names_len: usize = kani::any();
        kani::assume(entries_len <= entries.len());
        kani::assume(data_len <= table_bytes.len());
        kani::assume(names_len <= names.len());
        let text: u64 = kani::any();
        let mut count = 0;
        super::walk_table(
            entries[..entries_len].as_chunks().0,
            &table_bytes[..data_len],
            &names[..names_len],
            text,
            |addr, name, _args| {
                count += 1;
                assert!(addr >= text);
                assert!(addr - text <= u64::from(u32::MAX));
                assert!(name.is_none_or(|name| !name.is_empty() && name.len() < names_len));
            },
        );
        assert!(count <= (entries_len / 8).saturating_sub(1));
        kani::cover!(count == 2, "two function entries are accepted");
        kani::cover!(
            count == 1
                && entries_len == 24
                && i32::from_le_bytes(entries[4..8].try_into().unwrap()) < 0,
            "a rejected first entry does not hide the second"
        );
    }

    #[kani::proof]
    #[kani::unwind(17)]
    fn go_table_offsets() {
        let entry: u32 = kani::any();
        let offset: i32 = kani::any();
        let name_offset: i32 = kani::any();
        let text: u64 = kani::any();
        let mut entries = [0; 16];
        entries[..4].copy_from_slice(&entry.to_le_bytes());
        entries[4..8].copy_from_slice(&offset.to_le_bytes());
        let mut table_bytes = [0; 8];
        table_bytes[4..].copy_from_slice(&name_offset.to_le_bytes());
        let valid = offset == 0
            && name_offset >= 0
            && name_offset <= 9
            && u64::from(entry) <= u64::MAX - text;
        let mut count = 0;
        super::walk_table(
            entries.as_chunks().0,
            &table_bytes,
            b"main.work\0",
            text,
            |addr, name, _args| {
                count += 1;
                assert!(valid);
                assert_eq!(addr, text + u64::from(entry));
                let expected = &"main.work"[name_offset as usize..];
                assert_eq!(name.unwrap_or_default(), expected);
            },
        );
        assert_eq!(count, usize::from(valid));
        kani::cover!(
            valid && entry != 0 && name_offset == 8,
            "a nonzero address and final valid name suffix are accepted"
        );
        kani::cover!(
            u64::from(entry) > u64::MAX - text && count == 0,
            "an overflowing function address is rejected"
        );
    }
}
