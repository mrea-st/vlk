//! WebAssembly modules in the binary format of the core specification.
//!
//! A module has no address space of its own beyond its linear memory, so the
//! image gives each of its parts one. The linear memory keeps the addresses a
//! 32-bit pointer names: its active data segments lie at their offsets, and
//! the rest of its initial size reads as zeros. Code lies past those 4 GiB,
//! at its offset in the file plus [`CODE`], each function starting where its
//! entry in the code section does. The imported functions and the globals
//! follow at addresses of their own, the globals holding the values
//! instantiation gives them, eight bytes each. A function pointer is an
//! index into a table, as it is in C compiled for the module.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::path::Path;
use std::sync::Arc;

use vlk_arch::arch::wasm::{CODE, GLOBALS, IMPORTS};
use vlk_base::error::{Error, Result};
use vlk_base::target::{Format, Isa};

use super::unwind::lsda::encoding;
use super::{Image, NameSource, Section, bytes, upsert};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValType {
    I32,
    I64,
    F32,
    F64,
    V128,
    /// A reference to a function or to something outside the module.
    Ref,
}

impl ValType {
    fn from_byte(byte: u8) -> Option<Self> {
        Some(match byte {
            0x7f => Self::I32,
            0x7e => Self::I64,
            0x7d => Self::F32,
            0x7c => Self::F64,
            0x7b => Self::V128,
            0x70 | 0x6f => Self::Ref,
            _ => return None,
        })
    }

    /// The bits a value of the type takes in a register.
    #[must_use]
    pub fn bits(self) -> u8 {
        match self {
            Self::I32 | Self::F32 => 32,
            Self::I64 | Self::F64 | Self::Ref => 64,
            Self::V128 => 128,
        }
    }

    /// The types of the registers that values of `types` are passed in: a vector takes two.
    #[must_use]
    pub fn in_registers(types: &[Self]) -> Vec<Self> {
        types
            .iter()
            .flat_map(|ty| match ty {
                Self::V128 => &[Self::I64, Self::I64][..],
                _ => std::slice::from_ref(ty),
            })
            .copied()
            .collect()
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FuncType {
    pub params: Vec<ValType>,
    pub results: Vec<ValType>,
}

#[derive(Debug, Clone)]
pub struct Global {
    pub ty: ValType,
    pub mutable: bool,
    /// The value it starts with, when a constant expression gives it.
    pub value: Option<u64>,
}

/// What lifting a function needs of the module it is in.
#[derive(Debug, Default)]
pub struct Module {
    pub types: Vec<FuncType>,
    /// Each function's type index and address, the imported ones first.
    pub functions: Vec<(u32, u64)>,
    pub imported_functions: usize,
    pub globals: Vec<Global>,
    /// The global the toolchain keeps the C stack pointer in.
    pub stack_pointer: Option<u32>,
    /// How many tables the module defines or imports.
    pub tables: usize,
    /// The functions the tables start with, by table and index.
    elements: BTreeMap<(u32, u32), u32>,
    by_address: BTreeMap<u64, u32>,
}

impl Module {
    /// The index of the function at `address`.
    #[must_use]
    pub fn function_at(&self, address: u64) -> Option<u32> {
        self.by_address.get(&address).copied()
    }

    #[must_use]
    pub fn function_type(&self, function: u32) -> Option<&FuncType> {
        let (ty, _) = self.functions.get(function as usize)?;
        self.types.get(*ty as usize)
    }

    /// The type of the function at `address`.
    #[must_use]
    pub fn type_at(&self, address: u64) -> Option<&FuncType> {
        self.function_type(self.function_at(address)?)
    }

    /// The address of the function at `index` of `table` when the module starts, where no
    /// other module reaches the table. The code of this one may still write it.
    #[must_use]
    pub fn element(&self, table: u32, index: u32) -> Option<u64> {
        let function = *self.elements.get(&(table, index))?;
        Some(self.functions.get(function as usize)?.1)
    }

    #[must_use]
    pub fn global_address(global: u32) -> u64 {
        GLOBALS + 8 * u64::from(global)
    }
}

/// A cursor over the bytes of a module.
pub struct Reader<'a> {
    bytes: &'a [u8],
    pub at: usize,
}

impl<'a> Reader<'a> {
    #[must_use]
    pub fn new(bytes: &'a [u8], at: usize) -> Self {
        Self { bytes, at }
    }

    #[must_use]
    pub fn done(&self) -> bool {
        self.at >= self.bytes.len()
    }

    pub fn byte(&mut self) -> Option<u8> {
        let byte = *self.bytes.get(self.at)?;
        self.at += 1;
        Some(byte)
    }

    pub fn take(&mut self, count: usize) -> Option<&'a [u8]> {
        let bytes = self.bytes.get(self.at..self.at.checked_add(count)?)?;
        self.at += count;
        Some(bytes)
    }

    /// An unsigned LEB128 number of at most `bits`.
    pub fn unsigned(&mut self, bits: u32) -> Option<u64> {
        encoding::uleb(bits, |_| self.byte().map(u64::from))
    }

    pub fn u32(&mut self) -> Option<u32> {
        self.unsigned(32).map(|value| value as u32)
    }

    /// A signed LEB128 number of at most `bits`, sign-extended to 64 bits.
    pub fn signed(&mut self, bits: u32) -> Option<i64> {
        encoding::sleb(bits, |_| self.byte().map(u64::from))
    }

    pub fn name(&mut self) -> Option<String> {
        let length = self.u32()? as usize;
        let bytes = self.take(length)?;
        Some(String::from_utf8_lossy(bytes).into_owned())
    }

    pub fn val_type(&mut self) -> Option<ValType> {
        ValType::from_byte(self.byte()?)
    }

    /// The minimum of limits, and the maximum when there is one; flags that
    /// ask for 64-bit indices give None.
    fn limits(&mut self) -> Option<(u64, Option<u64>)> {
        let flags = self.byte()?;
        if flags & !0x03 != 0 {
            return None;
        }
        let minimum = self.unsigned(32)?;
        let maximum = if flags & 1 != 0 {
            Some(self.unsigned(32)?)
        } else {
            None
        };
        Some((minimum, maximum))
    }
}

/// The value of a constant expression, an `i32` one zero-extended; None
/// where it reads an imported global.
fn constant(
    reader: &mut Reader<'_>,
    globals: &[Global],
    functions: &[(u32, u64)],
) -> Option<Option<u64>> {
    let mut stack: Vec<Option<u64>> = Vec::new();
    loop {
        let opcode = reader.byte()?;
        let value = match opcode {
            0x0b => return Some(stack.pop().flatten()),
            0x41 => Some(u64::from(reader.signed(32)? as u32)),
            0x42 => Some(reader.signed(64)? as u64),
            0x43 => Some(u64::from(u32::from_le_bytes(
                reader.take(4)?.try_into().ok()?,
            ))),
            0x44 => Some(u64::from_le_bytes(reader.take(8)?.try_into().ok()?)),
            0x23 => globals
                .get(reader.u32()? as usize)
                .and_then(|global| global.value),
            0xd0 => {
                reader.byte()?;
                Some(0)
            }
            // v128.const, the only vector instruction a constant may have.
            0xfd if reader.u32()? == 12 => {
                reader.take(16)?;
                None
            }
            // The module's own functions have no address before the code section is read.
            0xd2 => functions
                .get(reader.u32()? as usize)
                .map(|(_, address)| *address),
            0x6a..=0x6c | 0x7c..=0x7e => {
                let rhs = stack.pop()?;
                let lhs = stack.pop()?;
                let (Some(lhs), Some(rhs)) = (lhs, rhs) else {
                    stack.push(None);
                    continue;
                };
                let value = match opcode {
                    0x6a | 0x7c => lhs.wrapping_add(rhs),
                    0x6b | 0x7d => lhs.wrapping_sub(rhs),
                    _ => lhs.wrapping_mul(rhs),
                };
                Some(if opcode < 0x7c {
                    value & 0xffff_ffff
                } else {
                    value
                })
            }
            _ => return None,
        };
        stack.push(value);
    }
}

struct Segment {
    name: Option<String>,
    address: u64,
    offset: usize,
    length: usize,
}

struct Parsed {
    module: Module,
    /// Each defined function's entry, as its offset in the file and length.
    bodies: Vec<(usize, usize)>,
    /// The module and the name of each imported function.
    imports: Vec<(String, String)>,
    function_names: BTreeMap<u32, String>,
    global_names: BTreeMap<u32, String>,
    exports: Vec<(String, u8, u32)>,
    start: Option<u32>,
    code: Option<(usize, usize)>,
    /// The initial size of the linear memory, in bytes.
    memory: u64,
    segments: Vec<Segment>,
    unread: super::Unread,
}

/// The bytes of a memory of `pages`, which a 32-bit address reaches.
fn memory_size(pages: u64) -> Option<u64> {
    (pages <= 1 << 16).then_some(pages << 16)
}

fn malformed(what: &str) -> Error {
    Error::Wasm(format!("malformed {what}"))
}

fn parse(bytes: &[u8]) -> Result<Parsed> {
    if bytes.get(4..8) != Some(&[1, 0, 0, 0]) {
        return Err(Error::Wasm(
            "only version 1 of the binary format is supported".to_owned(),
        ));
    }
    let mut parsed = Parsed {
        module: Module::default(),
        bodies: Vec::new(),
        imports: Vec::new(),
        function_names: BTreeMap::new(),
        global_names: BTreeMap::new(),
        exports: Vec::new(),
        start: None,
        code: None,
        memory: 0,
        segments: Vec::new(),
        unread: Default::default(),
    };
    let mut defined_types = Vec::new();
    let mut segment_names = BTreeMap::new();
    let mut imported_tables = 0;
    let mut reader = Reader::new(bytes, 8);
    while !reader.done() {
        let (Some(id), Some(size)) = (reader.byte(), reader.u32()) else {
            return Err(malformed("section header"));
        };
        let start = reader.at;
        let Some(contents) = reader.take(size as usize) else {
            return Err(malformed("section size"));
        };
        let mut section = Reader::new(&bytes[..start + contents.len()], start);
        let read = match id {
            0 => {
                custom(&mut section, &mut parsed, &mut segment_names);
                Some(())
            }
            1 => types(&mut section, &mut parsed.module),
            2 => {
                let read = imports(&mut section, &mut parsed);
                imported_tables = parsed.module.tables;
                read
            }
            3 => (|| {
                for _ in 0..section.u32()? {
                    defined_types.push(section.u32()?);
                }
                Some(())
            })(),
            4 => (|| {
                for _ in 0..section.u32()? {
                    section.byte()?;
                    section.limits()?;
                    parsed.module.tables += 1;
                }
                Some(())
            })(),
            5 => (|| {
                for _ in 0..section.u32()? {
                    let (minimum, _) = section.limits()?;
                    parsed.memory = memory_size(minimum)?;
                }
                Some(())
            })(),
            6 => globals(&mut section, &mut parsed),
            7 => (|| {
                for _ in 0..section.u32()? {
                    let name = section.name()?;
                    let kind = section.byte()?;
                    parsed.exports.push((name, kind, section.u32()?));
                }
                Some(())
            })(),
            8 => section.u32().map(|start| parsed.start = Some(start)),
            9 => {
                let read = elements(&mut section, &mut parsed.module);
                if read.is_none() {
                    parsed.module.elements.clear();
                }
                read
            }
            10 => (|| {
                parsed.code = Some((start, contents.len()));
                for _ in 0..section.u32()? {
                    let entry = section.at;
                    let length = section.u32()? as usize;
                    section.take(length)?;
                    parsed.bodies.push((entry, section.at - entry));
                }
                Some(())
            })(),
            11 => data(&mut section, &mut parsed),
            12 => section.u32().map(|_| ()),
            // The tags of exceptions, which name no address.
            13 => Some(()),
            _ => None,
        };
        if read.is_none() {
            // Without these there is no telling a function from another.
            if matches!(id, 1..=6 | 10) {
                return Err(malformed(&format!("section {id}")));
            }
            parsed.unread.note(
                "WebAssembly sections",
                format!("section {id} at {start:#x}"),
            );
        }
        // A function's address is known once the code section is read; the
        // defined functions follow the imported ones.
        if id == 10 {
            if defined_types.len() != parsed.bodies.len() {
                return Err(malformed("code section"));
            }
            for (ty, (entry, _)) in defined_types.iter().zip(&parsed.bodies) {
                parsed.module.functions.push((*ty, CODE + *entry as u64));
            }
        }
    }
    if parsed.module.functions.len() != parsed.module.imported_functions + defined_types.len() {
        return Err(malformed("function section"));
    }
    let exported_tables: BTreeSet<u32> = parsed
        .exports
        .iter()
        .filter(|(_, kind, _)| *kind == 1)
        .map(|(_, _, index)| *index)
        .collect();
    parsed.module.elements.retain(|(table, _), _| {
        *table as usize >= imported_tables && !exported_tables.contains(table)
    });
    for (index, segment) in parsed.segments.iter_mut().enumerate() {
        segment.name = segment_names.remove(&(index as u32));
    }
    Ok(parsed)
}

fn custom(
    section: &mut Reader<'_>,
    parsed: &mut Parsed,
    segment_names: &mut BTreeMap<u32, String>,
) -> Option<()> {
    // A custom section that does not parse is ignored, as the specification
    // has it.
    let name = section.name()?;
    if name != "name" {
        return Some(());
    }
    let names = |section: &mut Reader<'_>, into: &mut BTreeMap<u32, String>| -> Option<()> {
        for _ in 0..section.u32()? {
            let index = section.u32()?;
            into.insert(index, section.name()?);
        }
        Some(())
    };
    while !section.done() {
        let Some(id) = section.byte() else {
            break;
        };
        let Some(size) = section.u32() else {
            break;
        };
        let Some(contents) = section.take(size as usize) else {
            break;
        };
        let mut subsection = Reader::new(contents, 0);
        let _ = match id {
            1 => names(&mut subsection, &mut parsed.function_names),
            7 => names(&mut subsection, &mut parsed.global_names),
            9 => names(&mut subsection, segment_names),
            _ => Some(()),
        };
    }
    Some(())
}

fn types(section: &mut Reader<'_>, module: &mut Module) -> Option<()> {
    for _ in 0..section.u32()? {
        if section.byte()? != 0x60 {
            return None;
        }
        let mut ty = FuncType::default();
        for _ in 0..section.u32()? {
            ty.params.push(section.val_type()?);
        }
        for _ in 0..section.u32()? {
            ty.results.push(section.val_type()?);
        }
        module.types.push(ty);
    }
    Some(())
}

fn imports(section: &mut Reader<'_>, parsed: &mut Parsed) -> Option<()> {
    for _ in 0..section.u32()? {
        let module = section.name()?;
        let field = section.name()?;
        match section.byte()? {
            0 => {
                let ty = section.u32()?;
                let index = parsed.module.functions.len() as u64;
                parsed.module.functions.push((ty, IMPORTS + 8 * index));
                parsed.module.imported_functions += 1;
                parsed.imports.push((module, field));
            }
            1 => {
                section.byte()?;
                section.limits()?;
                parsed.module.tables += 1;
            }
            2 => {
                let (minimum, _) = section.limits()?;
                parsed.memory = memory_size(minimum)?;
            }
            3 => {
                let ty = section.val_type()?;
                let mutable = section.byte()? != 0;
                let index = parsed.module.globals.len() as u32;
                parsed.module.globals.push(Global {
                    ty,
                    mutable,
                    value: None,
                });
                parsed.global_names.entry(index).or_insert_with(|| {
                    if module == "env" {
                        field
                    } else {
                        format!("{module}.{field}")
                    }
                });
            }
            4 => {
                section.byte()?;
                section.u32()?;
            }
            _ => return None,
        }
    }
    Some(())
}

fn globals(section: &mut Reader<'_>, parsed: &mut Parsed) -> Option<()> {
    for _ in 0..section.u32()? {
        let ty = section.val_type()?;
        let mutable = section.byte()? != 0;
        let value = constant(section, &parsed.module.globals, &parsed.module.functions)?;
        parsed.module.globals.push(Global { ty, mutable, value });
    }
    Some(())
}

fn elements(section: &mut Reader<'_>, module: &mut Module) -> Option<()> {
    // Tables a segment fills from an index only the running module knows.
    let mut unknown = BTreeSet::new();
    for _ in 0..section.u32()? {
        let flags = section.u32()?;
        if flags > 7 {
            return None;
        }
        let active = flags & 1 == 0;
        let table = if active && flags & 2 != 0 {
            section.u32()?
        } else {
            0
        };
        let first = if active {
            constant(section, &module.globals, &module.functions)?
        } else {
            None
        };
        // What the elements are, which is always a reference.
        if flags & 3 != 0 {
            section.byte()?;
        }
        if active && first.is_none() {
            unknown.insert(table);
        }
        for index in 0..section.u32()? {
            let function = if flags & 4 == 0 {
                Some(section.u32()?)
            } else {
                function_reference(section, module)?
            };
            let Some(place) = first
                .and_then(|first| u32::try_from(first).ok()?.checked_add(index))
                .map(|index| (table, index))
            else {
                continue;
            };
            // A later segment writes over an earlier one.
            match function {
                Some(function) => module.elements.insert(place, function),
                None => module.elements.remove(&place),
            };
        }
    }
    module
        .elements
        .retain(|(table, _), _| !unknown.contains(table));
    Some(())
}

/// The function a constant expression refers to, or None where it gives another value.
fn function_reference(section: &mut Reader<'_>, module: &Module) -> Option<Option<u32>> {
    let start = section.at;
    if section.byte()? == 0xd2 {
        let function = section.u32()?;
        if section.byte()? == 0x0b {
            return Some(Some(function));
        }
    }
    section.at = start;
    constant(section, &module.globals, &module.functions)?;
    Some(None)
}

fn data(section: &mut Reader<'_>, parsed: &mut Parsed) -> Option<()> {
    for _ in 0..section.u32()? {
        let flags = section.u32()?;
        let address = match flags {
            0 => constant(section, &parsed.module.globals, &parsed.module.functions)?,
            1 => None,
            2 => {
                section.u32()?;
                constant(section, &parsed.module.globals, &parsed.module.functions)?
            }
            _ => return None,
        };
        let length = section.u32()? as usize;
        let offset = section.at;
        section.take(length)?;
        parsed.segments.push(Segment {
            name: None,
            // A passive segment, or one placed by an imported global, has
            // no address before the module runs.
            address: address.unwrap_or(u64::MAX),
            offset,
            length,
        });
    }
    Some(())
}

/// The global the toolchain's C ABI keeps the stack pointer in: the one so
/// named, or else the first mutable `i32` global.
fn stack_pointer(parsed: &Parsed) -> Option<u32> {
    let globals = &parsed.module.globals;
    let mutable_i32 = |index: &u32| {
        globals
            .get(*index as usize)
            .is_some_and(|global| global.mutable && global.ty == ValType::I32)
    };
    parsed
        .global_names
        .iter()
        .find(|(index, name)| name.as_str() == "__stack_pointer" && mutable_i32(index))
        .map(|(index, _)| *index)
        .or_else(|| (0..globals.len() as u32).find(mutable_i32))
}

/// The parts of memory that the segments fill, in order. A later segment writes over an
/// earlier one.
fn filled(segments: &[Segment]) -> Vec<(Range<u64>, &Segment)> {
    let mut parts: BTreeMap<u64, (u64, &Segment)> = BTreeMap::new();
    for segment in segments {
        if segment.address >= 1 << 32 || segment.length == 0 {
            continue;
        }
        let (start, end) = (segment.address, segment.address + segment.length as u64);
        while let Some((&from, &(to, earlier))) = parts.range(..end).next_back()
            && to > start
        {
            parts.remove(&from);
            if to > end {
                parts.insert(end, (to, earlier));
            }
            if from < start {
                parts.insert(from, (start, earlier));
            }
        }
        parts.insert(start, (end, segment));
    }
    let range = |(start, (end, segment))| (start..end, segment);
    parts.into_iter().map(range).collect()
}

pub(super) fn is_module(bytes: &[u8]) -> bool {
    bytes.starts_with(b"\0asm")
}

pub(super) fn load(
    path: &Path,
    input: &bytes::Bytes,
    input_digest: bytes::Digest,
    restore: impl FnOnce(&mut Image) -> bool,
) -> Result<Image> {
    let file: &[u8] = input;
    let mut parsed = parse(file).map_err(|error| match error {
        Error::Wasm(message) => Error::Wasm(format!("{}: {message}", path.display())),
        other => other,
    })?;
    parsed.module.stack_pointer = stack_pointer(&parsed);
    let mut contents = file.to_vec();
    let mut sections = Vec::new();
    if let Some((offset, length)) = parsed.code {
        sections.push(Section {
            name: "code".to_owned(),
            vaddr: CODE + offset as u64,
            size: length as u64,
            file_offset: Some(offset as u64),
            file_size: length as u64,
            executable: true,
            loaded: true,
            read_only: true,
        });
    }
    let filled = filled(&parsed.segments);
    let mut constant_sections = Vec::new();
    // Memory past the first segment reads as zeros where no segment lies,
    // up to the initial size; below it lies nothing the toolchain places.
    let mut end = filled.first().map_or(0, |(range, _)| range.start);
    for (index, (range, segment)) in filled.iter().enumerate() {
        let size = range.end - range.start;
        if range.start > end {
            sections.push(zeros("memory", end, range.start - end));
        }
        let name = segment
            .name
            .clone()
            .unwrap_or_else(|| format!("data{index}"));
        let read_only = name.starts_with(".rodata");
        if read_only {
            constant_sections.push(range.clone());
        }
        sections.push(Section {
            name,
            vaddr: range.start,
            size,
            file_offset: Some(segment.offset as u64 + (range.start - segment.address)),
            file_size: size,
            executable: false,
            loaded: true,
            read_only,
        });
        end = range.end;
    }
    if !filled.is_empty() && end < parsed.memory {
        sections.push(zeros("memory", end, parsed.memory - end));
    }
    // The globals as instantiation leaves them follow the file's bytes.
    let module = &parsed.module;
    if !module.globals.is_empty() {
        let offset = contents.len() as u64;
        for global in &module.globals {
            contents.extend_from_slice(&global.value.unwrap_or(0).to_le_bytes());
        }
        sections.push(Section {
            name: "globals".to_owned(),
            vaddr: GLOBALS,
            size: 8 * module.globals.len() as u64,
            file_offset: Some(offset),
            file_size: 8 * module.globals.len() as u64,
            executable: false,
            loaded: true,
            read_only: false,
        });
    }
    let mut image = Image::code_image(Isa::Wasm32, CODE, bytes::Bytes::from(contents));
    image.input_digest = input_digest;
    image.format = Format::Wasm;
    image.sections = sections.into();
    image.constant_sections = constant_sections;
    image.unread = parsed.unread;
    for (index, segment) in parsed.segments.iter().enumerate() {
        if segment.address >= 1 << 32 && segment.length > 0 {
            image.unread.note(
                "WebAssembly data",
                format!("segment {index} has no address before the module runs"),
            );
        }
    }
    let mut module = parsed.module;
    for (index, (_, address)) in module.functions.iter().enumerate() {
        module.by_address.insert(*address, index as u32);
    }
    let mut exports = rustc_hash::FxHashMap::default();
    for (name, kind, index) in &parsed.exports {
        exports.entry((*kind, *index)).or_insert(name);
    }
    let export_name =
        |kind: u8, index: u32| exports.get(&(kind, index)).map(|name| (*name).clone());
    for (index, (_, address)) in module.functions.iter().enumerate() {
        let index = index as u32;
        let named = parsed.function_names.get(&index).cloned();
        if (index as usize) < module.imported_functions {
            let (library, name) = &parsed.imports[index as usize];
            image.import_libraries.insert(*address, library.clone());
            let name = named.unwrap_or_else(|| name.clone());
            upsert(
                &mut image.functions,
                *address,
                Some(name),
                Some(0),
                NameSource::Plt,
            );
            continue;
        }
        if exports.contains_key(&(0, index)) {
            image.exports.insert(*address);
        }
        let (_, length) = parsed.bodies[index as usize - module.imported_functions];
        let (name, source) = match (named, export_name(0, index)) {
            (Some(name), _) => (Some(name), NameSource::Symtab),
            (None, Some(name)) => (Some(name), NameSource::Dynamic),
            (None, None) => (None, NameSource::Entry),
        };
        upsert(
            &mut image.functions,
            *address,
            name,
            Some(length as u64),
            source,
        );
    }
    for (index, global) in module.globals.iter().enumerate() {
        let index = index as u32;
        if let Some(name) = parsed
            .global_names
            .get(&index)
            .cloned()
            .or_else(|| export_name(3, index))
        {
            image
                .data_symbols
                .insert(Module::global_address(index), name);
        }
        // A linker exports the address of each data symbol as an immutable
        // global, and that of each bound of the layout it made under a name
        // C reserves to the implementation.
        if let (false, ValType::I32, Some(value), Some(name)) = (
            global.mutable,
            global.ty,
            global.value,
            export_name(3, index),
        ) && !name.starts_with("__")
            && image
                .section_at(value)
                .is_some_and(|section| !section.executable)
        {
            image.data_symbols.entry(value).or_insert(name);
        }
    }
    image.entry = parsed
        .start
        .and_then(|start| module.functions.get(start as usize))
        .map(|(_, address)| *address);
    image.stripped = parsed.function_names.is_empty();
    image.wasm = Some(Arc::new(module));
    restore(&mut image);
    Ok(image)
}

fn zeros(name: &str, vaddr: u64, size: u64) -> Section {
    Section {
        name: name.to_owned(),
        vaddr,
        size,
        file_offset: None,
        file_size: 0,
        executable: false,
        loaded: true,
        read_only: false,
    }
}

#[cfg(test)]
mod tests {
    use super::Reader;

    #[test]
    fn sections_without_a_model_do_not_refuse_the_module() {
        let module = |sections: &[u8]| {
            let mut bytes = b"\0asm\x01\0\0\0".to_vec();
            bytes.extend(sections);
            super::parse(&bytes)
        };
        // Memory of one page, a tag section and one nobody defined.
        let parsed = module(&[5, 3, 1, 0, 1, 13, 3, 1, 0, 0, 77, 1, 9]).unwrap();
        assert_eq!(parsed.memory, 1 << 16);
        let parts: Vec<_> = parsed.unread.parts().collect();
        assert_eq!(parts.len(), 1);
        assert_eq!((parts[0].0, parts[0].1), ("WebAssembly sections", 1));
        // 65537 pages do not fit in 32 bits.
        assert!(module(&[5, 5, 1, 0, 0x81, 0x80, 4]).is_err());
        assert!(module(&[1, 9, 1]).is_err());
    }

    #[test]
    fn a_vector_constant_does_not_refuse_the_module() {
        let vector = |last: u8| {
            let mut body = vec![1, 0x7b, 0, 0xfd, 12];
            body.extend([last; 16]);
            body.push(0x0b);
            let mut bytes = b"\0asm\x01\0\0\0".to_vec();
            bytes.extend([6, body.len() as u8]);
            bytes.extend(&body);
            bytes
        };
        let parsed = super::parse(&vector(7)).unwrap();
        assert_eq!(parsed.module.globals.len(), 1);
        assert_eq!(parsed.module.globals[0].value, None);
        // Any other vector instruction is no constant.
        let mut other = vector(7);
        other[14] = 13;
        assert!(super::parse(&other).is_err());
    }

    #[test]
    fn a_global_may_hold_a_function_of_the_module() {
        let mut bytes = b"\0asm\x01\0\0\0".to_vec();
        bytes.extend([6, 6, 1, 0x70, 0, 0xd2, 0, 0x0b]);
        let parsed = super::parse(&bytes).unwrap();
        assert_eq!(parsed.module.globals.len(), 1);
        assert_eq!(parsed.module.globals[0].value, None);
    }

    #[test]
    fn the_functions_a_table_starts_with_are_known() {
        // One type, three functions of it, two tables of eight, `exports`, `segments` and
        // three empty bodies.
        let module = |exports: &[u8], segments: &[u8]| {
            let mut bytes = b"\0asm\x01\0\0\0".to_vec();
            bytes.extend([1, 4, 1, 0x60, 0, 0, 3, 4, 3, 0, 0, 0]);
            bytes.extend([4, 7, 2, 0x70, 0, 8, 0x70, 0, 8]);
            for (id, contents) in [(7, exports), (9, segments)] {
                bytes.extend([id, contents.len() as u8]);
                bytes.extend(contents);
            }
            bytes.extend([10, 10, 3, 2, 0, 0x0b, 2, 0, 0x0b, 2, 0, 0x0b]);
            super::parse(&bytes).unwrap().module
        };
        let found = |module: &super::Module, table, index| {
            let address = module.element(table, index)?;
            module.functions.iter().position(|(_, at)| *at == address)
        };
        // Functions 1 and 2 from index 1 of the first table; by expressions, none and
        // function 0 from index 2 of the second; and one that is not placed.
        let first = [0, 0x41, 1, 0x0b, 2, 1, 2];
        let second = [
            6, 1, 0x41, 2, 0x0b, 0x70, 2, 0xd0, 0x70, 0x0b, 0xd2, 0, 0x0b,
        ];
        let passive = [1, 0, 1, 0];
        let segments = [&[3][..], &first, &second, &passive].concat();
        let read = module(&[0], &segments);
        assert_eq!(found(&read, 0, 0), None);
        assert_eq!(found(&read, 0, 1), Some(1));
        assert_eq!(found(&read, 0, 2), Some(2));
        assert_eq!(found(&read, 1, 2), None);
        assert_eq!(found(&read, 1, 3), Some(0));
        // Another module may write a table it is given.
        let read = module(&[1, 1, b't', 1, 0], &segments);
        assert_eq!(found(&read, 0, 1), None);
        assert_eq!(found(&read, 1, 3), Some(0));
        // A later segment without a function writes over the first.
        let over = [4, 0x41, 1, 0x0b, 1, 0xd0, 0x70, 0x0b];
        let read = module(&[0], &[&[2][..], &first, &over].concat());
        assert_eq!(found(&read, 0, 1), None);
        assert_eq!(found(&read, 0, 2), Some(2));
    }

    #[test]
    fn a_later_segment_writes_over_an_earlier_one() {
        let segment = |address, offset, length| super::Segment {
            name: None,
            address,
            offset,
            length,
        };
        let filled = |segments: &[super::Segment]| {
            let parts = super::filled(segments);
            let part = |(range, segment): (std::ops::Range<u64>, &super::Segment)| {
                (range.start, range.end, segment.offset)
            };
            parts.into_iter().map(part).collect::<Vec<_>>()
        };
        // One inside another, one over the ends of two, one without an address.
        let mut segments = vec![segment(16, 100, 16), segment(20, 200, 4)];
        assert_eq!(
            filled(&segments),
            [(16, 20, 100), (20, 24, 200), (24, 32, 100)]
        );
        segments.push(segment(22, 300, 4));
        segments.push(segment(u64::MAX, 400, 4));
        assert_eq!(
            filled(&segments),
            [(16, 20, 100), (20, 22, 200), (22, 26, 300), (26, 32, 100)]
        );
        segments.push(segment(16, 500, 16));
        assert_eq!(filled(&segments), [(16, 32, 500)]);
    }

    #[test]
    fn reads_numbers_as_the_format_encodes_them() {
        let read = |bytes: &[u8], bits| Reader::new(bytes, 0).unsigned(bits);
        assert_eq!(read(&[0xe5, 0x8e, 0x26], 32), Some(624_485));
        assert_eq!(
            read(&[0xff, 0xff, 0xff, 0xff, 0x0f], 32),
            Some(u64::from(u32::MAX))
        );
        // Bits past the width are refused.
        assert_eq!(read(&[0xff, 0xff, 0xff, 0xff, 0x1f], 32), None);
        let signed = |bytes: &[u8], bits| Reader::new(bytes, 0).signed(bits);
        assert_eq!(signed(&[0x7f], 32), Some(-1));
        assert_eq!(signed(&[0xc0, 0xbb, 0x78], 32), Some(-123_456));
        assert_eq!(
            signed(&[0x80, 0x80, 0x80, 0x80, 0x78], 32),
            Some(i64::from(i32::MIN))
        );
        assert_eq!(signed(&[0x80, 0x80, 0x80, 0x80, 0x08], 32), None);
        assert_eq!(
            signed(
                &[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x7f],
                64
            ),
            Some(i64::MIN)
        );
        assert_eq!(
            signed(
                &[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x3e],
                64
            ),
            None
        );
    }
}
