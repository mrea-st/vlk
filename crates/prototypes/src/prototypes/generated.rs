//! Header-derived declarations and record layouts, loaded on first use.
//! Functions that take or return aggregates by value are left out.

use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::{LazyLock, OnceLock, RwLock};

use serde::Deserialize;
use serde_json::value::RawValue;

use super::Prototype;
use super::by_name::ByName;
use super::lines::Lines;
use vlk_base::target::{Format, Isa};
use vlk_ir::ir::FunctionIr;
use vlk_loader::loader::Image;
use vlk_types::types::{CType, Convention, Definition, Member};

#[derive(Deserialize)]
struct Variable<'a> {
    #[serde(rename = "type", borrow)]
    ty: &'a str,
    size: u64,
}

pub fn variable(name: &str, image: &Image) -> Option<super::LibraryVariable> {
    let library = image_library(image)?;
    let name = super::undecorated(name, image.format == Format::MachO);
    let name = if image.format == Format::MachO {
        name.strip_prefix('_').unwrap_or(name)
    } else {
        name
    };
    let variable = library.variable(name)?;
    Some(super::LibraryVariable {
        name: name.to_owned(),
        ty: super::parse_type(variable.ty),
        size: variable.size,
        header: super::headers::header(
            super::headers::Platform::of(Some(image.format)),
            super::headers::Declared::Variable,
            name,
        ),
    })
}

#[derive(Deserialize)]
struct Record<'a> {
    size: u64,
    align: u64,
    opaque: bool,
    #[serde(borrow)]
    fields: Vec<Field<'a>>,
}

#[derive(Deserialize)]
struct Field<'a> {
    offset: u64,
    #[serde(borrow)]
    name: &'a str,
    #[serde(borrow)]
    ty: &'a str,
    width: u64,
}

/// The declarations of one target.
#[derive(Deserialize)]
struct Library {
    #[serde(borrow)]
    functions: FxHashMap<&'static str, Lazy<Prototype>>,
    #[serde(default, borrow)]
    records: ByName<Lazy<Record<'static>>>,
    #[serde(default, borrow)]
    variables: ByName<Lazy<Variable<'static>>>,
    #[serde(default, borrow)]
    imports: ByName<&'static str>,
    #[serde(default, borrow)]
    parameter_names: ByName<&'static RawValue>,
    /// Asked only of 32-bit Windows programs.
    conventions: Option<Lazy<ByName<&'static str>>>,
    #[serde(default, borrow)]
    typedefs: ByName<&'static str>,
    #[serde(default, borrow, deserialize_with = "names_by_guid")]
    guids: FxHashMap<[u8; 16], Vec<&'static str>>,
    /// Whether a prototype without parameter names takes those of Linux.
    #[serde(skip)]
    inherits_parameter_names: bool,
}

/// An entry parsed when it is first looked up.
struct Lazy<T> {
    text: &'static RawValue,
    value: OnceLock<Box<T>>,
}

impl<T> Deserialize<'static> for Lazy<T> {
    fn deserialize<D: serde::Deserializer<'static>>(deserializer: D) -> Result<Self, D::Error> {
        Ok(Self {
            text: <&RawValue>::deserialize(deserializer)?,
            value: OnceLock::new(),
        })
    }
}

impl<T: Deserialize<'static>> Lazy<T> {
    fn get(&self) -> &T {
        self.value.get_or_init(|| Box::new(parsed(self.text)))
    }
}

fn parsed<T: Deserialize<'static>>(text: &'static RawValue) -> T {
    serde_json::from_str(text.get()).expect("valid generated entry")
}

fn names_by_guid<D: serde::Deserializer<'static>>(
    deserializer: D,
) -> Result<FxHashMap<[u8; 16], Vec<&'static str>>, D::Error> {
    let mut names = FxHashMap::<_, Vec<_>>::default();
    for (name, bytes) in FxHashMap::<&'static str, [u8; 16]>::deserialize(deserializer)? {
        names.entry(bytes).or_default().push(name);
    }
    for names in names.values_mut() {
        names.sort_unstable();
    }
    Ok(names)
}

impl Library {
    fn prototype(&self, name: &str) -> Option<&Prototype> {
        let entry = self.functions.get(name)?;
        Some(entry.value.get_or_init(|| {
            let (_, mut prototype) = super::parse(parsed(entry.text));
            if let Some(names) = self.parameter_names.get(name) {
                prototype.parameter_names = parsed(names);
            }
            if self.inherits_parameter_names {
                inherit_parameter_names(name, &mut prototype);
            }
            Box::new(prototype)
        }))
    }

    fn record(&self, name: &str) -> Option<&Record<'static>> {
        self.records.get(name).map(Lazy::get)
    }

    fn variable(&self, name: &str) -> Option<&Variable<'static>> {
        self.variables.get(name).map(Lazy::get)
    }
}

/// The declarations of the targets of one platform.
#[derive(Deserialize)]
struct Dataset {
    version: u32,
    #[serde(borrow)]
    targets: FxHashMap<&'static str, Lazy<Library>>,
    #[serde(default, borrow)]
    headers: Option<super::headers::Headers<'static>>,
}

impl Dataset {
    fn parse(text: &'static str) -> Self {
        let dataset: Self = serde_json::from_str(text).expect("valid generated type library");
        assert_eq!(dataset.version, 2, "supported type library version");
        dataset
    }

    fn target(&self, name: &str) -> &Library {
        self.targets[name].get()
    }
}

static WINDOWS: OnceLock<Dataset> = OnceLock::new();
static LINUX: OnceLock<Dataset> = OnceLock::new();
static MACOS: OnceLock<Dataset> = OnceLock::new();

fn windows() -> &'static Dataset {
    WINDOWS.get_or_init(|| Dataset::parse(include_str!("windows.json")))
}

fn linux() -> &'static Dataset {
    LINUX.get_or_init(|| Dataset::parse(include_str!("linux.json")))
}

fn macos() -> &'static Dataset {
    MACOS.get_or_init(|| Dataset::parse(include_str!("macos.json")))
}

fn macos_library() -> &'static Library {
    static LIBRARY: OnceLock<Library> = OnceLock::new();
    LIBRARY.get_or_init(|| Library {
        inherits_parameter_names: true,
        ..parsed(macos().targets["macos"].text)
    })
}

pub(super) static APPLE: Lines = Lines(include_str!("apple.json"));

/// What the frameworks and the system libraries of macOS declare besides the C library.
pub(super) fn apple(name: &str) -> Option<&'static Prototype> {
    type Asked = RwLock<FxHashMap<Box<str>, Option<&'static Prototype>>>;
    static ASKED: LazyLock<Asked> = LazyLock::new(RwLock::default);
    let known = ASKED.read().expect("no writer panics").get(name).copied();
    known.unwrap_or_else(|| {
        let found = APPLE
            .get(name)
            .map(|(_, text)| &*Box::leak(Box::new(declared(text))));
        let mut asked = ASKED.write().expect("no writer panics");
        *asked.entry(name.into()).or_insert(found)
    })
}

/// The function that a declaration followed by the names of its parameters declares.
fn declared(text: &'static str) -> Prototype {
    let mut texts: Vec<&str> = serde_json::from_str(text).expect("valid generated entry");
    let (_, mut prototype) = super::parse(texts.remove(0));
    prototype.parameter_names = texts.into_iter().map(str::to_owned).collect();
    prototype
}

#[cfg(test)]
pub(super) fn apple_declarations() -> impl Iterator<Item = &'static str> {
    let texts = |text| serde_json::from_str::<Vec<&str>>(text).expect("valid generated entry");
    APPLE.iter().map(move |(_, text)| texts(text)[0])
}

/// The headers that declare each C library name of a platform.
pub(super) fn headers(
    platform: super::headers::Platform,
) -> &'static super::headers::Headers<'static> {
    match platform {
        super::headers::Platform::Linux => linux(),
        super::headers::Platform::MacOs => macos(),
    }
    .headers
    .as_ref()
    .expect("the dataset lists the declaring headers")
}

pub(super) fn record(name: &str, image: &Image) -> Option<super::LibraryRecord> {
    let library = image_library(image)?;
    let record = library.record(name)?;
    let mut fields = Vec::new();
    for field in &record.fields {
        let ty = super::parse_type(field.ty);
        let function = match &ty {
            CType::Pointer(target) => match target.as_ref() {
                CType::Function {
                    params,
                    ret,
                    convention,
                    variadic,
                } => {
                    let convention = match convention {
                        vlk_types::types::Convention::Stdcall => "stdcall",
                        vlk_types::types::Convention::Fastcall => "fastcall",
                        vlk_types::types::Convention::Thiscall => "thiscall",
                        vlk_types::types::Convention::Win64 => "win64",
                        _ => "c",
                    };
                    Some(super::LibraryFunction {
                        parameters: params.iter().map(ToString::to_string).collect(),
                        return_type: ret.to_string(),
                        calling_convention: convention.to_owned(),
                        variadic: *variadic,
                    })
                }
                _ => None,
            },
            _ => None,
        };
        fields.push(super::LibraryField {
            name: field.name.to_owned(),
            offset: field.offset,
            width: field.width,
            c_type: ty.to_string(),
            function,
        });
    }
    Some(super::LibraryRecord {
        name: name.to_owned(),
        size: record.size,
        alignment: record.align,
        opaque: record.opaque,
        fields,
    })
}

pub(super) fn guid_at(image: &Image, address: u64) -> Option<super::LibraryGuid> {
    if !matches!(image.format, Format::Pe | Format::Coff) {
        return None;
    }
    let section = image.section_at(address)?;
    if section.executable || !section.read_only {
        return None;
    }
    if !address
        .checked_sub(section.vaddr)
        .and_then(|offset| offset.checked_add(16))
        .is_some_and(|end| end <= section.size && end <= section.file_size)
    {
        return None;
    }
    let bytes = image.read_vaddr(address, 16)?;
    let Ok(bytes) = <[u8; 16]>::try_from(bytes) else {
        return None;
    };
    let library = image_library(image)?;
    let names = library.guids.get(&bytes)?;
    let first = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
    let second = u16::from_le_bytes([bytes[4], bytes[5]]);
    let third = u16::from_le_bytes([bytes[6], bytes[7]]);
    Some(super::LibraryGuid {
        names: names.iter().map(|name| (*name).to_owned()).collect(),
        value: format!(
            "{first:08x}-{second:04x}-{third:04x}-{:02x}{:02x}-{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}",
            bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15]
        ),
        bytes,
    })
}

/// The declarations an image is linked against.
fn image_library(image: &Image) -> Option<&'static Library> {
    if image.byte_order() != Some(object::Endianness::Little) {
        return None;
    }
    Some(match (image.format, image.isa) {
        (Format::Pe | Format::Coff, Isa::I386) => windows().target("i686-w64-mingw32"),
        (Format::Pe | Format::Coff, Isa::X86_64) => windows().target("x86_64-w64-mingw32"),
        (Format::Elf, Isa::X86_64) => linux().target("x86_64-linux-gnu"),
        (Format::Elf, Isa::AArch64) => linux().target("aarch64-linux-gnu"),
        (Format::MachO, Isa::X86_64 | Isa::AArch64) => macos_library(),
        _ => return None,
    })
}

pub(super) fn for_image(name: &str, image: &Image) -> Option<&'static Prototype> {
    match image.format {
        Format::Elf => image_library(image)?.prototype(super::undecorated(name, false)),
        Format::Pe | Format::Coff => {
            let qualified = qualified_name(name, image)?;
            let (_, prototype) = resolved_windows_import(image_library(image)?, qualified)?;
            Some(prototype)
        }
        _ => None,
    }
}

pub(super) fn common(name: &str) -> Option<&'static Prototype> {
    linux().target("x86_64-linux-gnu").prototype(name)
}

/// Gives a prototype without parameter names those of the same Linux declaration.
pub(super) fn inherit_parameter_names(name: &str, prototype: &mut Prototype) {
    if prototype.parameter_names.is_empty()
        && let Some(source) = common(name)
        && prototype.params == source.params
        && source.parameter_names.len() == prototype.params.len()
        && source.parameter_names.iter().any(|name| !name.is_empty())
    {
        prototype.parameter_names = source.parameter_names.clone();
    }
}

fn resolved_windows_import<'a>(
    target: &'a Library,
    qualified: &str,
) -> Option<(&'static str, &'a Prototype)> {
    let name = windows_import_name(target, qualified)?;
    target.prototype(name).map(|prototype| (name, prototype))
}

fn qualified_name<'a>(name: &'a str, image: &'a Image) -> Option<&'a str> {
    if name.contains('!') {
        return Some(name);
    }
    // A name alone cannot establish which DLL exports a Windows declaration.
    image.qualified_import(name)
}

pub fn library_functions(image: &Image, dll: &str) -> Vec<&'static str> {
    let Some(target) = image_library(image).filter(|_| image.format == Format::Pe) else {
        return Vec::new();
    };
    target
        .imports
        .iter()
        .filter_map(|(qualified, _)| qualified.split_once('!'))
        .filter(|(library, _)| library.eq_ignore_ascii_case(dll))
        .map(|(_, name)| name)
        .collect()
}

pub fn i386_import(image: &Image, name: &str) -> Option<(vlk_types::types::Convention, u16)> {
    if image.isa != Isa::I386 {
        return None;
    }
    // The variant for code that passes its argument in a register.
    if image.format == Format::Elf && name == "___tls_get_addr" {
        return Some((vlk_types::types::Convention::Regparm, 0));
    }
    let qualified = qualified_name(name, image)?;
    let target = image_library(image)?;
    let (name, prototype) = resolved_windows_import(target, qualified)?;
    let convention = match target.conventions.as_ref()?.get().get(name).copied() {
        Some("c") => vlk_types::types::Convention::Cdecl,
        Some("stdcall") => vlk_types::types::Convention::Stdcall,
        _ => return None,
    };
    if convention == vlk_types::types::Convention::Cdecl {
        return Some((convention, 0));
    }
    let mut bytes = 0u16;
    for ty in &prototype.params {
        let size = match ty {
            CType::Pointer(_) => 4,
            CType::Int { bytes, .. } => u16::from(*bytes),
            CType::Named(name) if name == "float" => 4,
            CType::Named(name) if name == "double" => 8,
            _ => {
                let (bits, _) = ty.integer()?;
                let Ok(bytes) = u16::try_from(bits / 8) else {
                    return None;
                };
                bytes
            }
        };
        let total = size
            .checked_add(3)
            .and_then(|size| bytes.checked_add(size & !3))?;
        bytes = total;
    }
    Some((convention, bytes))
}

fn windows_import_name(target: &Library, name: &str) -> Option<&'static str> {
    let (dll, function) = name.split_once('!')?;
    if function.starts_with('#') {
        return None;
    }
    let dll = dll.to_ascii_lowercase();
    let qualified = format!("{dll}!{function}");
    if let Some(name) = target.imports.get(qualified.as_str()) {
        return Some(name);
    }
    // The legacy CRT exports time with the target's native time_t width.
    if dll == "msvcrt.dll" && function == "time" {
        let declaration = match target.typedefs.get("time_t").copied() {
            Some("long") => "_time32",
            Some("long long") => "_time64",
            _ => return None,
        };
        return Some(declaration);
    }
    let host = if dll.starts_with("api-ms-win-crt-") && dll.ends_with("-l1-1-0.dll") {
        "ucrtbase.dll"
    } else if dll.starts_with("api-ms-win-core-") && dll.ends_with(".dll") {
        "kernel32.dll"
    } else if dll.starts_with("api-ms-win-security-") && dll.ends_with(".dll") {
        "advapi32.dll"
    } else {
        dll.as_str()
    };
    let qualified = format!("{host}!{function}");
    target.imports.get(qualified.as_str()).copied()
}

pub(super) fn of(name: &str) -> Option<&'static Prototype> {
    macos_library().prototype(name)
}

/// The records the library of one image declares.
#[derive(Clone, Copy, Default)]
pub struct LibraryRecords(Option<&'static Library>);

impl LibraryRecords {
    pub fn of(image: &Image) -> Self {
        Self(image_library(image))
    }

    /// Whether the library declares the record as `definition` lays it out.
    pub fn declares(&self, definition: &Definition) -> bool {
        self.0
            .and_then(|library| library.record(definition.name.as_str()))
            .is_some_and(|record| {
                !record.opaque
                    && definition.contains.is_empty()
                    && definition.size == record.size
                    && definition.alignment == Some(record.align)
                    && definition
                        .fields
                        .iter()
                        .map(String::as_str)
                        .eq(record.fields.iter().map(|field| field.name))
                    && record.fields.iter().all(|field| {
                        definition.members.contains(&format!(
                            "{};",
                            super::parse_type(field.ty).declaration(field.name)
                        ))
                    })
            })
    }
}

/// The record that `ty` is, or that it points to or holds elements of.
pub fn record_name(ty: &CType) -> Option<&str> {
    match ty {
        CType::Pointer(target) | CType::Array(target) => record_name(target),
        ty => ty.record(),
    }
}

fn record_dependencies(ty: &CType, pending: &mut Vec<String>) {
    match ty {
        CType::Function { params, ret, .. } => {
            record_dependencies(ret, pending);
            for param in params {
                record_dependencies(param, pending);
            }
        }
        CType::Pointer(target) | CType::Array(target) => record_dependencies(target, pending),
        _ => {
            if let Some(name) = record_name(ty) {
                pending.push(name.to_owned());
            }
        }
    }
}

/// Add only records reached by typed values, without replacing debug types.
pub fn apply_records(ir: &mut FunctionIr, image: &Image) {
    let params = ir.declaration.params.iter().map(|param| &param.ty);
    let stack_params = ir.declaration.stack_params.iter().map(|param| &param.ty);
    let types = params
        .chain(stack_params)
        .chain(ir.types.value_types.values())
        .chain([&ir.declaration.ret_type]);
    let mut pending = Vec::new();
    for ty in types {
        record_dependencies(ty, &mut pending);
    }
    // The renderer also checks existing definitions against header records.
    if pending.is_empty() && ir.types.definitions.is_empty() {
        return;
    }
    let Some(library) = image_library(image) else {
        return;
    };
    let mut visited = FxHashSet::default();
    while let Some(name) = pending.pop() {
        if !visited.insert(name.clone()) {
            continue;
        }
        if ir
            .types
            .definitions
            .iter()
            .any(|definition| definition.name == name)
            || ir
                .types
                .members
                .iter()
                .any(|member| format!("struct {}", member.structure) == name)
        {
            for member in &ir.types.members {
                if name.strip_prefix("struct ") == Some(member.structure.as_str()) {
                    record_dependencies(&member.ty, &mut pending);
                }
            }
            continue;
        }
        let Some(record) = library.record(name.as_str()) else {
            continue;
        };
        if record.opaque {
            continue;
        }
        let mut members = Vec::new();
        let mut fields = Vec::new();
        let mut offset = 0;
        for field in &record.fields {
            let Field {
                offset: at,
                name: field_name,
                ty: text,
                width,
            } = *field;
            if at > offset {
                members.push(format!("uint8_t gap_0x{offset:x}[0x{:x}];", at - offset));
            }
            let ty = super::parse_type(text);
            record_dependencies(&ty, &mut pending);
            members.push(format!("{};", ty.declaration(field_name)));
            fields.push(field_name.to_owned());
            ir.types.members.push(Member {
                structure: name[7..].to_owned(),
                offset: at as i64,
                name: field_name.to_owned(),
                ty,
                width,
            });
            offset = at.saturating_add(width);
        }
        if offset < record.size {
            members.push(format!(
                "uint8_t gap_0x{offset:x}[0x{:x}];",
                record.size - offset
            ));
        }
        ir.types.definitions.push(Definition {
            name,
            members,
            fields,
            contains: Vec::new(),
            size: record.size,
            alignment: Some(record.align),
            compatible_with: vec![Convention::of(image.isa, image.format, false)],
        });
    }
}

#[cfg(test)]
mod tests;
