//! An array parameter is written as the pointer it decays to, and a typedef is used
//! only where its width and sign agree between Linux on x86-64 and `AArch64` and macOS
//! on arm64.

use rustc_hash::FxHashMap;
use std::sync::{LazyLock, OnceLock};

use vlk_base::target::LongDouble;
use vlk_ir::ir::{Call, Stmt};
use vlk_loader::loader::Image;
use vlk_types::types::{CType, Convention};

mod by_name;
mod control;
pub mod effects;
mod generated;
pub mod headers;
mod lines;
pub mod optional;
pub mod syscalls;
mod tables;
pub use generated::variable;
use tables::{
    ANDROID, APPLE, DEMANGLED, LIBRARY, PAIR_RUNTIME, QUAD_LIBRARY, QUAD_RUNTIME, RUNTIME, SWIFT,
};

#[derive(Clone)]
pub struct LibraryVariable {
    pub name: String,
    pub ty: CType,
    pub size: u64,
    /// The header that declares it, unless none does with default feature macros.
    pub header: Option<&'static str>,
}

#[derive(Debug, Clone, serde::Serialize)]
#[serde(rename_all = "camelCase")]
pub struct LibraryRecord {
    /// The C structure tag, including `struct`.
    pub name: String,
    pub size: u64,
    pub alignment: u64,
    /// Whether the library withholds the structure definition.
    pub opaque: bool,
    /// Supported fields in byte offset order; omitted bytes remain padding.
    pub fields: Vec<LibraryField>,
}

#[derive(Debug, Clone, serde::Serialize)]
#[serde(rename_all = "camelCase")]
pub struct LibraryField {
    pub name: String,
    pub offset: u64,
    pub width: u64,
    pub c_type: String,
    pub function: Option<LibraryFunction>,
}

#[derive(Debug, Clone, serde::Serialize)]
#[serde(rename_all = "camelCase")]
pub struct LibraryFunction {
    pub parameters: Vec<String>,
    pub return_type: String,
    /// The calling convention: c, stdcall, fastcall, thiscall, or win64.
    pub calling_convention: String,
    pub variadic: bool,
}

/// A header-defined IID or CLSID found as sixteen little-endian GUID bytes.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct LibraryGuid {
    /// All matching header identifiers, in alphabetical order.
    pub names: Vec<String>,
    pub value: String,
    /// The bytes as stored in Windows data.
    pub bytes: [u8; 16],
}

/// Recognizes an IID or CLSID entirely within a read-only Windows data section.
#[must_use]
pub fn guid_at(image: &Image, address: u64) -> Option<LibraryGuid> {
    generated::guid_at(image, address)
}

#[must_use]
pub fn record(name: &str, image: &Image) -> Option<LibraryRecord> {
    generated::record(name, image)
}

pub use control::{exits_with_status, moves_control, never_returns};
pub use generated::{LibraryRecords, apply_records, i386_import, library_functions, record_name};

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Prototype {
    pub params: Vec<CType>,
    pub parameter_names: Vec<String>,
    pub ret: CType,
    pub variadic: bool,
    /// The position among the integer arguments of the format string whose
    /// conversions count the variadic arguments.
    pub format: Option<usize>,
    /// Its format string's conversions read input, through pointers.
    pub scans: bool,
}

fn is_list(ty: &CType) -> bool {
    matches!(ty, CType::Named(name) if name == "va_list")
}

impl Prototype {
    #[must_use]
    pub fn fixed(&self) -> usize {
        self.params.iter().filter(|ty| !ty.is_sse_float()).count()
    }

    #[must_use]
    pub fn floats(&self) -> usize {
        self.params.iter().filter(|ty| ty.is_sse_float()).count()
    }

    /// The types of the arguments as a call passes them. What it passes for a
    /// `va_list` is an address, whatever the ABI makes of the type.
    pub fn passed_params(&self) -> impl Iterator<Item = &CType> {
        static ADDRESS: LazyLock<CType> = LazyLock::new(|| CType::pointer_to(CType::Void));
        self.params
            .iter()
            .map(|ty| if is_list(ty) { &*ADDRESS } else { ty })
    }

    /// Those of the integer and pointer arguments.
    pub fn integer_params(&self) -> impl Iterator<Item = &CType> {
        self.passed_params().filter(|ty| !ty.is_sse_float())
    }

    /// The arguments it takes as pointers, one bit for each.
    #[must_use]
    pub fn pointers(&self) -> u32 {
        self.passed_params()
            .enumerate()
            .take(32)
            .filter(|(_, ty)| ty.is_pointer())
            .fold(0, |bits, (position, _)| bits | 1 << position)
    }

    /// The position of the parameter that is a `va_list`.
    #[must_use]
    pub fn list(&self) -> Option<usize> {
        self.params.iter().position(is_list)
    }

    /// It returns a 32-bit integer, which leaves the upper half of the
    /// return register unspecified.
    #[must_use]
    pub fn narrow_return(&self) -> bool {
        self.ret.integer().is_some_and(|(bits, _)| bits == 32)
    }
}

/// Standard library counterparts that accept the same fixed parameters and a `va_list`.
pub fn va_list_counterpart(name: &str) -> Option<(&'static str, &'static str)> {
    const PAIRS: &[(&str, &str, &str)] = &[
        ("printf", "vprintf", "stdio.h"),
        ("fprintf", "vfprintf", "stdio.h"),
        ("sprintf", "vsprintf", "stdio.h"),
        ("snprintf", "vsnprintf", "stdio.h"),
        ("scanf", "vscanf", "stdio.h"),
        ("fscanf", "vfscanf", "stdio.h"),
        ("sscanf", "vsscanf", "stdio.h"),
        ("wprintf", "vwprintf", "wchar.h"),
        ("fwprintf", "vfwprintf", "wchar.h"),
        ("swprintf", "vswprintf", "wchar.h"),
        ("wscanf", "vwscanf", "wchar.h"),
        ("fwscanf", "vfwscanf", "wchar.h"),
        ("swscanf", "vswscanf", "wchar.h"),
        ("dprintf", "vdprintf", "stdio.h"),
        ("asprintf", "vasprintf", "stdio.h"),
        ("syslog", "vsyslog", "syslog.h"),
    ];
    for &(variadic, counterpart, header) in PAIRS {
        if name == variadic {
            return Some((counterpart, header));
        }
    }
    None
}

type Table = FxHashMap<&'static str, Prototype>;

fn table(declarations: &'static [&'static str]) -> Table {
    declarations
        .iter()
        .map(|declaration| parse(declaration))
        .collect()
}

/// What Linux declares on a 64-bit machine serves the targets without declarations of their own.
fn library(name: &str) -> Option<&'static Prototype> {
    static TABLE: OnceLock<Table> = OnceLock::new();
    let table = TABLE.get_or_init(|| {
        let mut table = table(LIBRARY);
        for (name, prototype) in &mut table {
            generated::inherit_parameter_names(name, prototype);
        }
        table
    });
    table.get(name).or_else(|| generated::common(name))
}

fn android_table() -> &'static Table {
    static TABLE: OnceLock<Table> = OnceLock::new();
    TABLE.get_or_init(|| table(ANDROID))
}

fn apple(name: &str) -> Option<&'static Prototype> {
    static TABLE: OnceLock<Table> = OnceLock::new();
    generated::apple(name).or_else(|| TABLE.get_or_init(|| table(APPLE)).get(name))
}

fn swift(name: &str) -> Option<&'static Prototype> {
    static TABLE: OnceLock<Table> = OnceLock::new();
    TABLE.get_or_init(|| table(SWIFT)).get(name)
}

fn runtime_table() -> &'static Table {
    static TABLE: OnceLock<Table> = OnceLock::new();
    TABLE.get_or_init(|| table(RUNTIME))
}

fn unprototyped_runtime_table() -> &'static Table {
    static TABLE: OnceLock<Table> = OnceLock::new();
    TABLE.get_or_init(|| {
        runtime_table()
            .iter()
            .map(|(name, prototype)| {
                let mut prototype = prototype.clone();
                prototype.params.clear();
                prototype.format = None;
                (*name, prototype)
            })
            .collect()
    })
}

fn parse(declaration: &'static str) -> (&'static str, Prototype) {
    let open = declaration.find('(').expect("a parameter list");
    let (head, rest) = declaration.split_at(open);
    let list = rest[1..]
        .strip_suffix(')')
        .expect("a closed parameter list");
    let at = head.rfind([' ', '*']).map_or(0, |at| at + 1);
    let (ret, name) = head.split_at(at);
    let mut params = Vec::new();
    let mut variadic = false;
    let mut format = None;
    for piece in split_parameters(list) {
        match piece {
            "void" | "" => {}
            "..." => variadic = true,
            _ => {
                let ty = match piece.strip_suffix("format") {
                    Some(ty) => {
                        format = Some(
                            params
                                .iter()
                                .filter(|ty: &&CType| !ty.is_sse_float())
                                .count(),
                        );
                        ty
                    }
                    None => piece,
                };
                params.push(parse_type(ty));
            }
        }
    }
    (
        name,
        Prototype {
            params,
            parameter_names: Vec::new(),
            ret: parse_type(ret),
            variadic,
            format,
            scans: name.contains("scanf"),
        },
    )
}

fn split_parameters(list: &str) -> Vec<&str> {
    let mut depth = 0_u32;
    let mut start = 0;
    let mut pieces = Vec::new();
    for (at, c) in list.char_indices() {
        match c {
            '(' => depth = depth.saturating_add(1),
            ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                pieces.push(list[start..at].trim());
                start = at + 1;
            }
            _ => {}
        }
    }
    pieces.push(list[start..].trim());
    pieces
}

/// `const char *` as the pointer to `const char` it is.
pub fn parse_type(text: &str) -> CType {
    let text = text.trim();
    if let Some(open) = text.find("(*") {
        let head = text[..open].trim();
        let rest = &text[open + 1..];
        let pointers = rest.bytes().take_while(|byte| *byte == b'*').count();
        if let Some(list) = rest[pointers..]
            .strip_prefix(")(")
            .and_then(|s| s.strip_suffix(')'))
        {
            let (result, convention) =
                if let Some(result) = head.strip_suffix("__attribute__((stdcall))") {
                    (result, vlk_types::types::Convention::Stdcall)
                } else if let Some(result) = head.strip_suffix("__attribute__((ms_abi))") {
                    (result, vlk_types::types::Convention::Win64)
                } else if let Some(result) = head.strip_suffix("__attribute__((fastcall))") {
                    (result, vlk_types::types::Convention::Fastcall)
                } else if let Some(result) = head.strip_suffix("__attribute__((thiscall))") {
                    (result, vlk_types::types::Convention::Thiscall)
                } else {
                    (head, vlk_types::types::Convention::Cdecl)
                };
            let mut params = Vec::new();
            let mut variadic = false;
            for param in split_parameters(list) {
                match param {
                    "" | "void" => {}
                    "..." => variadic = true,
                    param => params.push(parse_type(param)),
                }
            }
            let mut ty = CType::Function {
                params,
                ret: Box::new(parse_type(result)),
                variadic,
                convention,
            };
            for _ in 0..pointers {
                ty = CType::pointer_to(ty);
            }
            return ty;
        }
    }
    match text.strip_suffix('*') {
        Some(target) => CType::pointer_to(parse_type(target)),
        None if text == "void" => CType::Void,
        None => CType::Named(text.to_owned()),
    }
}

/// The name a library function goes by without the decorations its
/// symbol carries: `@plt` or a version, and Mach-O's `$` variants.
fn undecorated(name: &str, macho: bool) -> &str {
    let name = name.split('@').next().unwrap_or(name);
    if !macho {
        return name;
    }
    name.split('$').next().unwrap_or(name)
}

#[must_use]
pub fn of(name: &str, macho: bool) -> Option<&'static Prototype> {
    let name = undecorated(name, macho);
    let c_name = if macho {
        name.strip_prefix('_').unwrap_or(name)
    } else {
        name
    };
    let prefixed = (c_name != name).then_some(name);
    for candidate in [c_name].into_iter().chain(prefixed) {
        let candidate = DEMANGLED
            .iter()
            .find(|(demangled, _)| *demangled == candidate)
            .map_or(candidate, |(_, mangled)| mangled);
        if macho && let Some(prototype) = generated::of(candidate).or_else(|| apple(candidate)) {
            return Some(prototype);
        }
        if let Some(prototype) = library(candidate).or_else(|| swift(candidate)) {
            return Some(prototype);
        }
    }
    None
}

/// Look up a declaration only in the library for the input's format and target.
pub fn for_image(name: &str, image: &Image) -> Option<&'static Prototype> {
    if let Some(prototype) = generated::for_image(name, image) {
        return Some(prototype);
    }
    if image.android
        && let Some(prototype) = android_table().get(undecorated(name, false))
    {
        return Some(prototype);
    }
    let macho = image.format == vlk_base::target::Format::MachO;
    of(name, macho).or_else(|| runtime_symbol(name, macho))
}

/// The declaration of the runtime function of the symbol `name`, which Mach-O puts an
/// underscore before.
#[must_use]
pub fn runtime_symbol(name: &str, macho: bool) -> Option<&'static Prototype> {
    let plain = name.strip_prefix('_').filter(|_| macho);
    plain.and_then(runtime).or_else(|| runtime(name))
}

#[must_use]
pub fn runtime(name: &str) -> Option<&'static Prototype> {
    let name = name.strip_prefix("__rustc::").unwrap_or(name);
    runtime_table().get(name)
}

impl Prototype {
    /// With each quad as a `long double` of `format`.
    fn with_quads_as(&self, format: LongDouble) -> Self {
        let written = |ty: &CType| match ty {
            ty if ty.is_quad() => CType::long_double(format),
            ty => ty.clone(),
        };
        Self {
            params: self.params.iter().map(written).collect(),
            ret: written(&self.ret),
            ..self.clone()
        }
    }
}

/// The declaration of a function of the compiler's runtime that takes or returns floats of
/// 16 bytes. `PowerPC` names one on quads with `kf`, and with `tf` as others do one on the
/// other format it has.
#[must_use]
pub fn wide_float_runtime(name: &str, isa: vlk_base::target::Isa) -> Option<Prototype> {
    static QUADS: OnceLock<Table> = OnceLock::new();
    static PAIRS: OnceLock<Table> = OnceLock::new();
    let name = undecorated(name, false);
    let quads = QUADS.get_or_init(|| table(QUAD_RUNTIME));
    if isa != vlk_base::target::Isa::PowerPc64 {
        return quads.get(name).cloned();
    }
    if let Some(prototype) = PAIRS.get_or_init(|| table(PAIR_RUNTIME)).get(name) {
        return Some(prototype.clone());
    }
    if name.contains("kf") {
        return quads.get(name.replacen("kf", "tf", 1).as_str()).cloned();
    }
    let prototype = quads.get(name)?;
    Some(prototype.with_quads_as(LongDouble::Pair))
}

/// The declaration of a function of the C library that takes or returns `long double`,
/// with the type of its `format`. C names one of `<math.h>` like the function on `double`
/// with an `l` after it, and gives it the same parameters but for that type.
#[must_use]
pub fn long_double_library(name: &str, format: LongDouble) -> Option<Prototype> {
    static TABLE: OnceLock<Table> = OnceLock::new();
    let name = undecorated(name, false);
    if let Some(prototype) = TABLE.get_or_init(|| table(QUAD_LIBRARY)).get(name) {
        return Some(prototype.with_quads_as(format));
    }
    let header = headers::header(headers::Platform::Linux, headers::Declared::Function, name);
    let double = of(name.strip_suffix('l')?, false).filter(|_| header == Some("math.h"))?;
    let widened = |ty: &CType| match ty {
        CType::Pointer(target) if target.precision().is_some() => {
            CType::pointer_to(CType::long_double(format))
        }
        ty if ty.precision().is_some() => CType::long_double(format),
        ty => ty.clone(),
    };
    Some(Prototype {
        params: double.params.iter().map(widened).collect(),
        ret: widened(&double.ret),
        ..double.clone()
    })
}

/// The slot that holds the address `through` loads.
pub fn pointer_slot(isa: vlk_base::target::Isa, through: &vlk_ir::ir::Expr) -> Option<u64> {
    let vlk_ir::ir::Expr::Load { addr, width, .. } = through else {
        return None;
    };
    if *width != vlk_arch::arch::pointer_bytes(isa) {
        return None;
    }
    let vlk_ir::ir::Expr::Const(slot, _) = addr.as_ref() else {
        return None;
    };
    Some(*slot)
}

pub fn import_name<'a>(image: &'a Image, through: &vlk_ir::ir::Expr) -> Option<&'a str> {
    let slot = pointer_slot(image.isa, through)?;
    if image
        .import_addends
        .get(&slot)
        .is_some_and(|addend| *addend != 0)
    {
        return None;
    }
    image.imports.get(&slot).map(String::as_str)
}

/// The name of the function a call of `target` reaches, or of the import whose slot it goes
/// `through`.
pub fn called_name<'a>(
    image: &'a Image,
    target: Option<u64>,
    through: Option<&vlk_ir::ir::Expr>,
) -> Option<&'a str> {
    match target {
        Some(target) => image.functions.get(&target)?.name.as_deref(),
        None => import_name(image, through?),
    }
}

/// The prototype of the function a call reaches: an import, through its
/// linkage stub or its slot, or a runtime function the binary defines.
pub fn called(image: &Image, stmt: &Stmt) -> Option<&'static Prototype> {
    let Call {
        target, through, ..
    } = stmt.call()?;
    if let Some(through) = through {
        return import_name(image, through).and_then(|name| for_image(name, image));
    }
    let target = target.as_ref()?;
    let function = image.functions.get(target)?;
    let name = function.name.as_deref()?;
    if function.is_import_stub() {
        for_image(name, image)
    } else if image.go_code(*target) && name.starts_with("runtime.") {
        unprototyped_runtime_table().get(name)
    } else {
        runtime(name)
    }
}

pub fn scalar_call_output<'a>(stmt: &'a Stmt, ret: &CType) -> Option<&'a vlk_ir::ir::CallOutput> {
    if ret.is_sse_float() {
        let Call { convention, .. } = stmt.call()?;
        let register = convention.float_result()?;
        stmt.call_outputs()
            .iter()
            .find(|output| output.register == register)
    } else if ret.integer().is_some() || ret.is_pointer() {
        stmt.primary_call_output()
    } else {
        None
    }
}

/// The type that says more of a value two uses give a type: a pointer to
/// something rather than to nothing in particular; otherwise the first.
#[must_use]
pub fn preferred(first: CType, second: &CType) -> CType {
    if void_pointer(&first) && second.is_pointer() {
        second.clone()
    } else {
        first
    }
}

/// `void *` or `const void *`, which say only that a value is a pointer.
#[must_use]
pub fn void_pointer(ty: &CType) -> bool {
    match ty {
        CType::Pointer(target) => match target.as_ref() {
            CType::Void => true,
            CType::Named(name) => name == "const void",
            _ => false,
        },
        _ => false,
    }
}

/// The C library whose rules a program's formats follow.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum Dialect {
    /// The C standard, POSIX and the GNU C library.
    #[default]
    Posix,
    /// Microsoft's C runtimes, which add the `I`, `I32` and `I64` lengths
    /// and the `h` and `w` lengths of characters and strings.
    Microsoft,
}

impl Dialect {
    /// The dialect of the C runtime `image` uses: Microsoft's in a PE
    /// image, unless it imports from the POSIX runtime of Cygwin or MSYS2.
    #[must_use]
    pub fn of(image: &Image) -> Self {
        let posix_runtime = ["cygwin1.dll", "msys-2.0.dll"]
            .iter()
            .any(|dll| image.imports_from(dll));
        if image.format == vlk_base::target::Format::Pe && !posix_runtime {
            Self::Microsoft
        } else {
            Self::Posix
        }
    }
}

/// How wide a value a conversion takes is: the target's data model gives
/// the bytes of each.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Width {
    /// `int`, and every narrower type, which the default argument
    /// promotions widen to it.
    Int,
    Long,
    /// `long long` and `intmax_t`.
    LongLong,
    /// A pointer, `size_t` or `ptrdiff_t`.
    Pointer,
    Double,
    LongDouble,
}

impl Width {
    #[must_use]
    pub fn bytes(self, model: vlk_arch::arch::DataModel) -> u8 {
        match self {
            Self::Int => 4,
            Self::Long => model.long,
            Self::LongLong | Self::Double => 8,
            Self::Pointer => model.pointer,
            Self::LongDouble => model.long_double,
        }
    }
}

/// The argument a conversion of a format string takes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Conversion {
    pub ty: CType,
    pub width: Width,
}

impl Conversion {
    #[must_use]
    pub fn floating(&self) -> bool {
        matches!(self.width, Width::Double | Width::LongDouble)
    }
}

fn named(name: &str) -> CType {
    CType::Named(name.to_owned())
}

fn pointer_to_named(name: &str) -> Conversion {
    Conversion {
        ty: CType::pointer_to(named(name)),
        width: Width::Pointer,
    }
}

/// The integer type the length modifier `length` gives a conversion,
/// signed or unsigned, as C defines them; `q` and, for integers, `L` are
/// the GNU C library's spellings of `ll`.
fn integer_type(length: &str, signed: bool) -> Option<(&'static str, Width)> {
    Some(match (length, signed) {
        ("w8", true) => ("int8_t", Width::Int),
        ("w8", false) => ("uint8_t", Width::Int),
        ("w16", true) => ("int16_t", Width::Int),
        ("w16", false) => ("uint16_t", Width::Int),
        ("w32", true) => ("int32_t", Width::Int),
        ("w32", false) => ("uint32_t", Width::Int),
        ("w64", true) => ("int64_t", Width::LongLong),
        ("w64", false) => ("uint64_t", Width::LongLong),
        ("I", true) => ("ptrdiff_t", Width::Pointer),
        ("I", false) => ("size_t", Width::Pointer),
        ("I32", true) => ("int32_t", Width::Int),
        ("I32", false) => ("uint32_t", Width::Int),
        ("I64", true) => ("int64_t", Width::LongLong),
        ("I64", false) => ("uint64_t", Width::LongLong),
        ("hh", true) => ("signed char", Width::Int),
        ("hh", false) => ("unsigned char", Width::Int),
        ("h", true) => ("short", Width::Int),
        ("h", false) => ("unsigned short", Width::Int),
        ("", true) => ("int", Width::Int),
        ("", false) => ("unsigned int", Width::Int),
        ("l", true) => ("long", Width::Long),
        ("l", false) => ("unsigned long", Width::Long),
        ("ll" | "q" | "L", true) => ("long long", Width::LongLong),
        ("ll" | "q" | "L", false) => ("unsigned long long", Width::LongLong),
        ("j", true) => ("intmax_t", Width::LongLong),
        ("j", false) => ("uintmax_t", Width::LongLong),
        ("z", true) => ("ssize_t", Width::Pointer),
        ("t", true) => ("ptrdiff_t", Width::Pointer),
        ("z" | "t", false) => ("size_t", Width::Pointer),
        _ => return None,
    })
}

/// The argument of `printf` conversion `letter` with length modifier
/// `length`, after the default argument promotions, as C, POSIX and the
/// GNU C library define it, or Microsoft's runtimes under `dialect`;
/// `None` for a conversion none of them defines.
fn printed(letter: char, length: &str, dialect: Dialect) -> Option<Conversion> {
    let microsoft = dialect == Dialect::Microsoft;
    Some(match letter {
        // The promotions make a narrower value an `int` or `unsigned int`.
        'd' | 'i' | 'o' | 'u' | 'x' | 'X' | 'b' | 'B' => {
            let signed = matches!(letter, 'd' | 'i');
            let (name, width) = match (integer_type(length, signed)?, length) {
                (_, "" | "hh" | "h" | "w8" | "w16") if signed => ("int", Width::Int),
                (_, "" | "hh" | "h" | "w8" | "w16") => ("unsigned int", Width::Int),
                (found, _) => found,
            };
            Conversion {
                ty: named(name),
                width,
            }
        }
        'n' => pointer_to_named(integer_type(length, true)?.0),
        'a' | 'A' | 'e' | 'E' | 'f' | 'F' | 'g' | 'G' => match length {
            "" | "l" => Conversion {
                ty: named("double"),
                width: Width::Double,
            },
            "L" => Conversion {
                ty: named("long double"),
                width: Width::LongDouble,
            },
            _ => return None,
        },
        'c' if length.is_empty() || (microsoft && length == "h") => Conversion {
            ty: named("int"),
            width: Width::Int,
        },
        'c' if length == "l" || (microsoft && length == "w") => Conversion {
            ty: named("wint_t"),
            width: Width::Int,
        },
        'C' if length.is_empty() => Conversion {
            ty: named("wint_t"),
            width: Width::Int,
        },
        's' if length.is_empty() || (microsoft && length == "h") => pointer_to_named("const char"),
        's' if length == "l" || (microsoft && length == "w") => pointer_to_named("const wchar_t"),
        'S' if length.is_empty() => pointer_to_named("const wchar_t"),
        // `%@` takes an object, in the formats of Core Foundation and Foundation.
        'p' | '@' if length.is_empty() => Conversion {
            ty: CType::pointer_to(CType::Void),
            width: Width::Pointer,
        },
        _ => return None,
    })
}

/// The pointer `scanf` conversion `letter` with length modifier `length`
/// stores through, as C, POSIX and the GNU C library define it. `allocates`
/// is POSIX's `m`, which stores the address of memory it allocates. Under
/// `dialect`, Microsoft's runtimes add `h` and `w` for characters. `None`
/// for a conversion none of them defines.
fn scanned(letter: char, length: &str, allocates: bool, dialect: Dialect) -> Option<Conversion> {
    let microsoft = dialect == Dialect::Microsoft;
    Some(match letter {
        'd' | 'i' | 'n' => pointer_to_named(integer_type(length, true)?.0),
        'o' | 'u' | 'x' | 'X' | 'b' => pointer_to_named(integer_type(length, false)?.0),
        'a' | 'A' | 'e' | 'E' | 'f' | 'F' | 'g' | 'G' => pointer_to_named(match length {
            "" => "float",
            "l" => "double",
            "L" => "long double",
            _ => return None,
        }),
        'c' | 's' | '[' => {
            let character = match length {
                "" => named("char"),
                "l" => named("wchar_t"),
                "h" if microsoft => named("char"),
                "w" if microsoft => named("wchar_t"),
                _ => return None,
            };
            let stored = if allocates {
                CType::pointer_to(character)
            } else {
                character
            };
            Conversion {
                ty: CType::pointer_to(stored),
                width: Width::Pointer,
            }
        }
        'p' if length.is_empty() => Conversion {
            ty: CType::pointer_to(CType::pointer_to(CType::Void)),
            width: Width::Pointer,
        },
        _ => return None,
    })
}

/// The number of the argument that the digits and `$` next in `chars` name, past
/// which it moves.
fn argument_number(chars: &mut std::iter::Peekable<std::str::Chars<'_>>) -> Option<usize> {
    let mut ahead = chars.clone();
    let mut digits = String::new();
    while let Some(digit) = ahead.next_if(char::is_ascii_digit) {
        digits.push(digit);
    }
    if digits.is_empty() || ahead.next() != Some('$') {
        return None;
    }
    *chars = ahead;
    Some(digits.parse().unwrap_or(usize::MAX))
}

/// The arguments in the order the call passes them. A format numbers all of
/// them, each at least once, or none.
fn in_order(found: Vec<(Option<usize>, Conversion)>) -> Option<Vec<Conversion>> {
    if found.iter().all(|(number, _)| number.is_none()) {
        return Some(
            found
                .into_iter()
                .map(|(_, conversion)| conversion)
                .collect(),
        );
    }
    let mut numbered = std::collections::BTreeMap::new();
    for (number, conversion) in found {
        let width = conversion.width;
        if numbered.entry(number?).or_insert(conversion).width != width {
            return None;
        }
    }
    numbered
        .keys()
        .copied()
        .eq(1..=numbered.len())
        .then(|| numbered.into_values().collect())
}

/// The arguments the conversions of `format` take, in order: a `printf`
/// format, or a `scanf` one when `scans` is set, under the rules of
/// `dialect`. Each `*` width or precision of `printf` takes an `int`; `%%`,
/// a `scanf` conversion that `*` suppresses and the GNU C library's `%m` of
/// `printf` take none. `None` where a conversion is not one the dialect
/// defines, so what the arguments after it are is unknown, and where the
/// conversions number their arguments but not all of them.
#[must_use]
pub fn conversions(format: &str, scans: bool, dialect: Dialect) -> Option<Vec<Conversion>> {
    let mut found = Vec::new();
    let mut chars = format.chars().peekable();
    while let Some(c) = chars.next() {
        if c != '%' {
            continue;
        }
        if chars.peek() == Some(&'%') {
            chars.next();
            continue;
        }
        let number = argument_number(&mut chars);
        let mut length = String::new();
        let mut suppressed = false;
        let mut allocates = false;
        // Flags, width and precision, then the length, up to the conversion.
        let letter = loop {
            let Some(next) = chars.next() else {
                return in_order(found);
            };
            match next {
                '*' if scans => suppressed = true,
                '*' => found.push((
                    argument_number(&mut chars),
                    Conversion {
                        ty: CType::Named("int".to_owned()),
                        width: Width::Int,
                    },
                )),
                'm' if scans => allocates = true,
                'h' | 'l' | 'q' | 'j' | 'z' | 't' | 'L' => length.push(next),
                // Microsoft's integer lengths, `I` alone or with its bits.
                'I' if dialect == Dialect::Microsoft => {
                    length.push(next);
                    let bits: String = chars.clone().take(2).collect();
                    if matches!(bits.as_str(), "32" | "64") {
                        length.push_str(&bits);
                        chars.nth(1);
                    }
                }
                // The GNU C library's flag for the locale's digits.
                'I' => {}
                // C23's exact width, whose digits are part of the modifier.
                'w' => {
                    length.push(next);
                    while let Some(digit) = chars.next_if(char::is_ascii_digit) {
                        length.push(digit);
                    }
                }
                _ if next.is_ascii_alphabetic() || matches!(next, '[' | '@') => break next,
                '-' | '+' | ' ' | '#' | '0'..='9' | '.' | '\'' => {}
                _ => return None,
            }
        };
        if letter == '[' {
            // The set runs to the first `]` after an opening `^` and a `]`
            // that would otherwise close it at once.
            if chars.peek() == Some(&'^') {
                chars.next();
            }
            if chars.peek() == Some(&']') {
                chars.next();
            }
            for c in chars.by_ref() {
                if c == ']' {
                    break;
                }
            }
        }
        if suppressed || (letter == 'm' && !scans) {
            continue;
        }
        let conversion = if scans {
            scanned(letter, &length, allocates, dialect)?
        } else {
            printed(letter, &length, dialect)?
        };
        found.push((number, conversion));
    }
    in_order(found)
}

/// The arguments of the conversions of `format` that a call under
/// `convention` passes, in their order. On 32-bit RISC-V, where the caller
/// passes the address of a `long double`, it is a pointer. `None` where a
/// conversion is unknown.
#[must_use]
pub fn placed_conversions(
    format: &str,
    scans: bool,
    dialect: Dialect,
    convention: Convention,
    model: vlk_arch::arch::DataModel,
) -> Option<Vec<Conversion>> {
    let mut found = conversions(format, scans, dialect)?;
    if convention == Convention::Ilp32 && model.long_double > 8 {
        for conversion in &mut found {
            if conversion.width == Width::LongDouble {
                *conversion = Conversion {
                    ty: CType::pointer_to(conversion.ty.clone()),
                    width: Width::Pointer,
                };
            }
        }
    }
    Some(found)
}

/// The types of [`placed_conversions`], none where those are unknown.
#[must_use]
pub fn conversion_types(
    format: &str,
    scans: bool,
    dialect: Dialect,
    convention: Convention,
    model: vlk_arch::arch::DataModel,
) -> Vec<CType> {
    placed_conversions(format, scans, dialect, convention, model)
        .unwrap_or_default()
        .into_iter()
        .map(|conversion| conversion.ty)
        .collect()
}

#[cfg(test)]
mod tests;
