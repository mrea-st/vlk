//! Runs the printed C of real functions beside the IR interpreter on the
//! same functions as lifted, before any pass: the interpreter on the lifted
//! code stands for the machine code, so a difference is a fault of the
//! passes, of structuring, typing or rendering, or of the harness.
//!
//! Both sides see the same world. Memory nothing wrote holds the image's
//! loaded data at its own addresses, and elsewhere the trial's hash. Every
//! call leaving the function is recorded and returns the values the
//! interpreter gives a call of its ordinal: on the C side each callee is an
//! absolute symbol at its binary address, where nothing is mapped, so the
//! call faults into a recorder that returns to the caller.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use vlk::eval::{self, Data, DataRange, Outcome, trials};
use vlk::ir::{Expr, FunctionIr, Stmt};
use vlk::service::Binary;
use vlk::target::Isa;
use vlk::types::{AbiLocation, CType, Convention, Passing};

use crate::support::execution::{bound_globals, cache, compiler, replace_c_identifier};

/// The bounds every integer parameter takes once, beside the hashed trials.
pub const BOUNDARIES: u64 = 5;
/// Where the imports are bound: each slot holds an address here, where
/// nothing is mapped, so a call through it faults into the recorder.
pub const IMPORTS: u64 = 0x4000_0000_0000;
/// The most bytes of a string argument either side reads.
pub const STRING: usize = 256;
/// Where pointer parameters point, each to its own part.
pub const REGION: u64 = crate::support::execution::REGION;
pub const LEVEL: &str = "-O1";
pub const BATCH: usize = 24;

/// What a host needs to catch calls: its register access, and the prefix
/// of its symbols in the messages of its linker.
pub struct Host {
    pub header: &'static str,
    pub prefix: &'static str,
}

pub fn host() -> Option<Host> {
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        Some(Host {
            header: include_str!("oracle/macos_aarch64.h"),
            prefix: "_",
        })
    } else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
        Some(Host {
            header: include_str!("oracle/macos_x86_64.h"),
            prefix: "_",
        })
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        Some(Host {
            header: include_str!("oracle/linux_x86_64.h"),
            prefix: "",
        })
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        Some(Host {
            header: include_str!("oracle/linux_aarch64.h"),
            prefix: "",
        })
    } else {
        None
    }
}

/// The host passes integer and float arguments each in their own run of
/// registers, and on Apple's `AArch64` the further arguments of a variadic
/// call on the stack.
fn host_integer_registers() -> usize {
    if cfg!(target_arch = "x86_64") { 6 } else { 8 }
}

/// The callees that return a structure at an address the binary's call
/// passes in a register of its own, by address, where the host's call passes
/// that address as its first argument: such a structure is larger than
/// System V x86-64 returns in registers.
fn result_addresses(ir: &FunctionIr) -> BTreeSet<u64> {
    let Some(register) = ir
        .convention
        .indirect_result()
        .filter(|_| cfg!(target_arch = "x86_64"))
    else {
        return BTreeSet::new();
    };
    ir.callee_composites
        .iter()
        .chain(&ir.callee_signatures)
        .filter(|(_, signature)| {
            let result = signature
                .abi
                .as_ref()
                .ok()
                .and_then(|abi| abi.result.as_ref());
            result.is_some_and(|result| {
                matches!(result.passing, Passing::Indirect { pointer, .. }
                    if pointer == AbiLocation::Register(register))
            })
        })
        .map(|(target, _)| *target)
        .collect()
}

fn variadic_on_stack() -> bool {
    cfg!(all(target_os = "macos", target_arch = "aarch64"))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Integer { bits: u32, signed: bool },
    Pointer,
    Float { bits: u32 },
}

impl Kind {
    fn of(ty: &CType) -> Option<Self> {
        if ty.is_pointer() || matches!(ty, CType::Array(_)) {
            return Some(Self::Pointer);
        }
        if ty.is_sse_float() {
            return match ty.to_string().as_str() {
                "float" => Some(Self::Float { bits: 32 }),
                "double" => Some(Self::Float { bits: 64 }),
                _ => None,
            };
        }
        if !crate::support::execution::integer(ty) {
            return None;
        }
        let (bits, signed) = match ty {
            CType::Int { bytes, signed } => (u32::from(*bytes) * 8, *signed),
            _ => ty.integer()?,
        };
        Some(Self::Integer { bits, signed })
    }

    fn bits(self) -> u32 {
        match self {
            Self::Integer { bits, .. } | Self::Float { bits } => bits,
            Self::Pointer => 64,
        }
    }
}

fn mask(bits: u32) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else {
        (1 << bits) - 1
    }
}

/// The shape of a call as the printed code makes it: the widths of its
/// integer arguments, and of its float ones when the IR names them.
#[derive(Debug, Clone, Default)]
pub struct Site {
    pub integers: Vec<u32>,
    /// Which integer arguments vlk finds undefined at the call.
    pub undefined: Vec<bool>,
    pub floats: Option<Vec<u32>>,
}

#[derive(Debug, Clone)]
pub struct Callee {
    pub address: u64,
    /// The integer arguments it reads as strings.
    pub strings: u32,
    /// How many arguments it names, when it takes further ones.
    pub named: Option<usize>,
    /// The width of each integer parameter its declaration names, which
    /// is all a caller must pass.
    pub widths: Vec<u32>,
    /// The width of the integer its declaration returns.
    pub ret: Option<u32>,
}

/// The widths of the integers a declaration outside the printed code gives
/// a function, 64 where it gives none: its parameters, and what it returns.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Widths {
    pub params: Vec<u32>,
    pub ret: Option<u32>,
}

/// How much of the register a function returning `ty` leaves its result
/// in it defines: nothing where it returns nothing.
fn returned_bits(ty: &CType) -> Option<u32> {
    match Kind::of(ty) {
        _ if *ty == CType::Void => Some(0),
        Some(Kind::Integer { bits, .. }) => Some(bits),
        _ => None,
    }
}

/// What the debug information or the mangled name of a function declares.
fn declared_widths(image: &vlk::loader::Image, address: u64, name: &str) -> Widths {
    let bits = |ty: &CType| match Kind::of(ty) {
        Some(Kind::Integer { bits, .. }) => bits,
        _ => 64,
    };
    if let Some(types) = vlk::loader::dwarf::function_types(image, address)
        && types.param_aggregate_sizes.iter().all(Option::is_none)
        && types.ret_aggregate_size.is_none()
        && !types.params.iter().any(|(_, ty)| {
            ty.as_ref()
                .is_none_or(|ty| matches!(Kind::of(ty), None | Some(Kind::Float { .. })))
        })
    {
        return Widths {
            params: types
                .params
                .iter()
                .map(|(_, ty)| ty.as_ref().map_or(64, bits))
                .collect(),
            ret: types.ret.as_ref().map(bits),
        };
    }
    Widths {
        params: mangled_widths(name),
        ret: None,
    }
}

/// The widths of the integer parameters a demangled C++ name lists, none
/// for a function that may be a member: the name does not tell a namespace
/// from a class, whose functions take the object first.
pub fn mangled_widths(name: &str) -> Vec<u32> {
    let Some((function, rest)) = name.split_once('(') else {
        return Vec::new();
    };
    let Some(params) = rest.strip_suffix(')') else {
        return Vec::new();
    };
    if function.contains(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        || params.contains(['(', '<', '['])
    {
        return Vec::new();
    }
    let widths: Vec<Option<u32>> = params
        .split(", ")
        .map(|param| match param {
            "bool" | "char" | "signed char" | "unsigned char" => Some(8),
            "short" | "unsigned short" => Some(16),
            "int" | "unsigned int" => Some(32),
            "long" | "unsigned long" | "long long" | "unsigned long long" => Some(64),
            _ if param.ends_with(['*', '&']) => Some(64),
            // A float takes no integer register, and a class may take several.
            _ => None,
        })
        .collect();
    widths
        .into_iter()
        .collect::<Option<_>>()
        .unwrap_or_default()
}

#[derive(Clone)]
pub struct Case {
    pub label: String,
    pub address: u64,
    pub lifted: FunctionIr,
    pub sites: BTreeMap<u64, Site>,
    /// The instructions of its calls to functions that do not return.
    pub ends: BTreeSet<u64>,
    /// The binary register and the kind of each parameter.
    pub params: Vec<(u16, Kind)>,
    /// Which parameters a declaration outside the printed code makes as
    /// narrow as the printed one.
    pub proved: Vec<bool>,
    pub ret: Option<Kind>,
    /// The printed code with its definition named `vlk_function`.
    pub code: String,
    /// The callees it names, by the address their calls go to.
    pub callees: BTreeMap<String, u64>,
    /// The parameters the printed code declares for each callee it names,
    /// by address.
    pub declared: BTreeMap<u64, Declared>,
    /// The callees the host passes the address of their result first.
    pub result_addresses: BTreeSet<u64>,
    /// The width of the integer each callee it names returns, by address,
    /// where narrower than a register: as the printed code or the header
    /// it includes declares it, and whether a declaration outside the
    /// printed code does too.
    pub narrow_returns: BTreeMap<u64, (u32, bool)>,
    /// The image's data objects it names as a header declares them, such
    /// as a library's stream copied into the image, by address.
    pub objects: BTreeMap<String, u64>,
    pub param_types: Vec<String>,
    pub ret_type: String,
}

/// Why a function is not compared, or how it compared.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    Agree { trials: usize },
    Disagree { detail: String },
    NotComparable(String),
}

pub struct Unit {
    pub path: PathBuf,
    pub eval_convention: eval::Convention<'static>,
    /// The hashed argument registers of each trial, and those the
    /// convention sets on entry.
    pub rows: Vec<Vec<(u16, u64)>>,
    pub entry: Vec<(u16, u64)>,
    /// The machine registers no parameter takes, which a second run sets
    /// to other values.
    pub others: Vec<u16>,
    pub group: &'static str,
    pub convention: Convention,
    pub data: Data,
    /// The data with the frame below the entry stack pointer filled, to
    /// tell a run that reads frame memory nothing wrote.
    pub framed: Data,
    pub constants: Vec<Range<u64>>,
    pub sizes: BTreeMap<u64, u64>,
    pub callees: BTreeMap<String, Callee>,
    pub names: BTreeMap<u64, String>,
    /// How many instructions of each function the lifter does not model.
    pub unsupported: BTreeMap<u64, usize>,
    /// The functions settled before running, by label.
    pub settled: Vec<(String, u64, Verdict)>,
    pub cases: Vec<Case>,
}

pub fn label(path: &Path, function: &vlk::loader::Function) -> String {
    format!(
        "{} {} {}",
        path.display(),
        vlk::addr::format(function.addr),
        function.name.as_deref().unwrap_or("-")
    )
}

/// The loaded data of the image, as both sides hold it: relocated bytes,
/// zero past what the file holds, and in each import slot an address
/// where nothing is mapped.
/// How much of the frame below the entry stack pointer `framed` fills.
const FRAME: u64 = 0x1_0000;

fn framed(data: &Data, isa: Isa) -> Data {
    let top = eval::stack_top(isa);
    let mut ranges = data.ranges().to_vec();
    ranges.push(DataRange {
        start: top - FRAME,
        bytes: (top - FRAME..top)
            .map(|address| eval::hash(crate::support::execution::OTHER_SEED, address) as u8)
            .collect(),
        read_only: false,
    });
    Data::new(ranges)
}

fn image_data(binary: &Binary, imports: &BTreeMap<u64, u64>) -> Data {
    let image = binary.image();
    let sections: Vec<&vlk::loader::Section> = if image.sections.iter().any(|s| s.loaded) {
        image
            .sections
            .iter()
            .filter(|section| section.loaded)
            .collect()
    } else {
        image
            .load_segments
            .iter()
            .filter(|segment| segment.loaded)
            .collect()
    };
    let mut ranges: Vec<DataRange> = Vec::new();
    let mut covered: Vec<Range<u64>> = Vec::new();
    for section in sections {
        if section.size == 0 || section.size > 1 << 28 {
            continue;
        }
        let range = section.vaddr..section.vaddr + section.size;
        // Sections the loader lays over one another keep the first.
        if covered
            .iter()
            .any(|other| other.start < range.end && range.start < other.end)
        {
            continue;
        }
        let backed = image.section_file_size(section);
        let mut bytes = image
            .read_vaddr(section.vaddr, backed)
            .map(<[u8]>::to_vec)
            .unwrap_or_else(|| vec![0; backed as usize]);
        bytes.resize(section.size as usize, 0);
        let pointer = vlk::arch::pointer_bytes(image.isa) as usize;
        for (&slot, &bound) in imports.range(range.clone()) {
            let at = (slot - section.vaddr) as usize;
            if at + pointer <= bytes.len() {
                bytes[at..at + pointer].copy_from_slice(&bound.to_le_bytes()[..pointer]);
            }
        }
        covered.push(range);
        ranges.push(DataRange {
            start: section.vaddr,
            bytes,
            read_only: section.read_only || section.executable,
        });
    }
    Data::new(ranges)
}

/// The string arguments a callee reads: those its analysis finds it
/// reading as strings, and the `const char *` parameters of its library
/// prototype.
fn string_arguments(binary: &Binary, address: Option<u64>, name: &str) -> u32 {
    let mut strings = address.map_or(0, |address| {
        vlk::analysis::summary::parameter_kinds(binary.program(), address).strings
    });
    if let Some(prototype) = vlk::prototypes::for_image(name, binary.image()) {
        for (position, ty) in prototype.integer_params().enumerate() {
            if position < 32 && ty.to_string() == "const char *" {
                strings |= 1 << position;
            }
        }
    }
    strings
}

/// Prepares the functions of the binary at `path` for running, reported
/// under `label_path`: all of them, or those `only` names by name or by
/// address in hexadecimal.
pub fn prepare(path: &Path, label_path: &Path, only: Option<&BTreeSet<String>>) -> Unit {
    let mut binary = Binary::open(path).unwrap_or_else(|error| panic!("{error}"));
    let image = binary.image();
    let isa = image.isa;
    let convention = Convention::of(isa, image.format, image.go);
    let group = crate::common::fixture_group(label_path, image);
    let functions: Vec<vlk::loader::Function> = image.functions.values().cloned().collect();
    let attempted: Vec<&vlk::loader::Function> = functions
        .iter()
        .filter(|function| {
            only.is_none_or(|only| {
                only.contains(&format!("0x{:x}", function.addr))
                    || function
                        .name
                        .as_ref()
                        .is_some_and(|name| only.contains(name))
            })
        })
        .collect();
    let excluded = if !matches!(isa, Isa::X86_64 | Isa::AArch64)
        || image.byte_order() == Some(object::Endianness::Big)
    {
        Some("a 32-bit or big-endian ISA (first version)")
    } else if image.go {
        Some("Go's internal convention (first version)")
    } else {
        None
    };
    if let Some(reason) = excluded {
        return Unit {
            path: label_path.to_owned(),
            eval_convention: trials::convention(image),
            rows: Vec::new(),
            entry: Vec::new(),
            others: Vec::new(),
            group,
            convention,
            data: Data::default(),
            framed: Data::default(),
            constants: Vec::new(),
            sizes: BTreeMap::new(),
            callees: BTreeMap::new(),
            names: BTreeMap::new(),
            unsupported: BTreeMap::new(),
            settled: attempted
                .iter()
                .map(|function| {
                    (
                        label(label_path, function),
                        function.addr,
                        Verdict::NotComparable(reason.to_owned()),
                    )
                })
                .collect(),
            cases: Vec::new(),
        };
    }

    let symbols = binary.symbols();
    let mut callees: BTreeMap<String, Callee> = BTreeMap::new();
    let mut names: BTreeMap<u64, String> = BTreeMap::new();
    for (&address, name) in &symbols.functions {
        let name = vlk::types::sanitize(name);
        names.insert(address, name.clone());
        callees.entry(name).or_insert(Callee {
            address,
            strings: 0,
            named: None,
            widths: Vec::new(),
            ret: None,
        });
    }
    let mut bound = BTreeMap::new();
    let slots: BTreeMap<u64, String> = symbols
        .import_slots
        .iter()
        .map(|(slot, name)| (*slot, vlk::types::sanitize(name)))
        .collect();
    for (index, (slot, name)) in slots.iter().enumerate() {
        let address = IMPORTS + 0x10 * index as u64;
        bound.insert(*slot, address);
        names.entry(address).or_insert_with(|| name.clone());
        callees.entry(name.clone()).or_insert(Callee {
            address,
            strings: 0,
            named: None,
            widths: Vec::new(),
            ret: None,
        });
    }
    for function in &functions {
        let name = format!("sub_{:x}", function.addr);
        names.entry(function.addr).or_insert_with(|| name.clone());
        callees.entry(name).or_insert(Callee {
            address: function.addr,
            strings: 0,
            named: None,
            widths: Vec::new(),
            ret: None,
        });
    }
    let described = |prototype: &vlk::prototypes::Prototype| {
        (
            prototype.variadic,
            prototype.params.len(),
            Widths {
                params: prototype
                    .integer_params()
                    .map(|ty| Kind::of(ty).map_or(64, Kind::bits))
                    .collect(),
                ret: returned_bits(&prototype.ret),
            },
        )
    };
    let library: BTreeMap<String, (bool, usize, Widths)> = symbols
        .library_prototypes
        .iter()
        .map(|(name, prototype)| (vlk::types::sanitize(name), described(prototype)))
        .collect();
    let variadic: BTreeMap<u64, usize> = symbols
        .variadic_functions
        .iter()
        .map(|(address, named)| (*address, *named))
        .collect();
    let function_addresses: BTreeSet<u64> = functions.iter().map(|f| f.addr).collect();
    for (name, callee) in &mut callees {
        let known = function_addresses
            .contains(&callee.address)
            .then_some(callee.address);
        callee.strings = string_arguments(&binary, known, name);
        // The symbols name an import as the object format spells it, the
        // printed code as C does.
        let prototype = library
            .get(name)
            .cloned()
            .or_else(|| vlk::prototypes::for_image(name, binary.image()).map(described));
        callee.named = prototype
            .as_ref()
            .and_then(|(variadic, named, _)| variadic.then_some(*named))
            .or_else(|| variadic.get(&callee.address).copied());
        let widths = prototype.map_or_else(
            || {
                let function = functions.iter().find(|f| Some(f.addr) == known);
                let name = function.and_then(|function| function.name.as_deref());
                declared_widths(binary.image(), callee.address, name.unwrap_or(""))
            },
            |(_, _, widths)| widths,
        );
        callee.widths = widths.params;
        callee.ret = widths.ret;
    }
    let data = image_data(&binary, &bound);
    let image = binary.image();
    let constants = image.constant_sections.clone();
    let sizes = image.data_sizes.clone();
    let eval_convention = trials::convention(image);
    let rows = (0..trials::TRIALS)
        .map(|trial| trials::registers(image, trial))
        .collect();
    let entry = trials::entry_state(image);
    let others = (0..vlk::ir::TEMP_BASE)
        .filter(|index| {
            *index != vlk::arch::stack_pointer(isa)
                && crate::support::execution::machine_register(&vlk::ir::reg_name(isa, *index, 64))
        })
        .collect();

    let mut settled = Vec::new();
    let mut cases = Vec::new();
    let mut unsupported = BTreeMap::new();
    for function in attempted {
        let label = label(label_path, function);
        let lifted = vlk::analysis::lifted_ir(binary.program(), function).ok();
        if let Some(lifted) = &lifted {
            let count = lifted
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .filter(|stmt| matches!(stmt, Stmt::Unsupported { .. }))
                .count();
            unsupported.insert(function.addr, count);
        }
        match case(&mut binary, function, lifted, &label, &callees) {
            Ok(case) => cases.push(case),
            Err(reason) => settled.push((label, function.addr, Verdict::NotComparable(reason))),
        }
    }
    Unit {
        path: label_path.to_owned(),
        eval_convention,
        rows,
        entry,
        others,
        group,
        convention,
        framed: framed(&data, isa),
        data,
        constants,
        sizes,
        callees,
        names,
        unsupported,
        settled,
        cases,
    }
}

fn case(
    binary: &mut Binary,
    function: &vlk::loader::Function,
    lifted: Option<FunctionIr>,
    label: &str,
    callees: &BTreeMap<String, Callee>,
) -> Result<Case, String> {
    const UNPRINTED: &str = "does not lift or print";
    let Some(lifted) = lifted else {
        return Err(UNPRINTED.to_owned());
    };
    let Ok(analysis) = binary.analysis(function.addr, None) else {
        return Err(UNPRINTED.to_owned());
    };
    let optimized = analysis.ir.clone();
    let Ok(rendered) = binary.decompile_with_dependencies(function.addr, None, None) else {
        return Err(UNPRINTED.to_owned());
    };
    // An import stub prints no definition; its callers print the import.
    if !rendered.code.contains("/* vlk pseudo-C: ") {
        return Err("prints no definition".to_owned());
    }
    if !rendered.segment_bases.is_empty() {
        return Err("reads a segment base".to_owned());
    }
    if optimized.variadic {
        return Err("takes further arguments (first version)".to_owned());
    }
    if !optimized.stack_params.is_empty() {
        return Err("takes stack arguments (first version)".to_owned());
    }
    if crate::support::execution::returns_several(&rendered.code) {
        return Err("returns a structure (first version)".to_owned());
    }
    let ret = match &optimized.ret_type {
        CType::Void => None,
        ty => match Kind::of(ty) {
            Some(kind) => Some(kind),
            None => return Err("returns a structure (first version)".to_owned()),
        },
    };
    let mut params = Vec::new();
    for param in &optimized.params {
        match Kind::of(&param.ty) {
            Some(kind) => params.push((param.index, kind)),
            None => return Err("takes an argument the harness cannot pass".to_owned()),
        }
    }
    if params.len() > 16 {
        return Err("takes more than 16 arguments".to_owned());
    }

    let own = function_name(&rendered.code, function.addr)
        .ok_or_else(|| "the printed definition is not found".to_owned())?;
    let code = rename_definition(&rendered.code, &own)
        .ok_or_else(|| "the printed definition is not found".to_owned())?;
    let code = bound_globals(&code);
    let inline: BTreeSet<&str> = rendered
        .inline_functions
        .iter()
        .map(|inline| inline.function.as_str())
        .collect();
    let names = identifiers(&code);
    let host = if cfg!(target_arch = "x86_64") {
        Some(Isa::X86_64)
    } else if cfg!(target_arch = "aarch64") {
        Some(Isa::AArch64)
    } else {
        None
    };
    if ["asm", "__asm", "__asm__"]
        .iter()
        .any(|keyword| names.contains(*keyword))
        && host != Some(binary.image().isa)
    {
        return Err("prints inline assembly of an ISA the host does not run".to_owned());
    }
    let used: BTreeMap<String, u64> = names
        .iter()
        .filter_map(|name| Some((name.clone(), callees.get(name)?.address)))
        .collect();
    let objects: BTreeMap<String, u64> = binary
        .image()
        .data_symbols
        .iter()
        .filter_map(|(address, symbol)| {
            let name = symbol.split('@').next().unwrap_or(symbol);
            (names.contains(name) && !used.contains_key(name) && !declares(&code, name))
                .then(|| (name.to_owned(), *address))
        })
        .collect();
    if used.keys().any(|name| inline.contains(name.as_str())) {
        return Err("a substituted library function and a real call share a name".to_owned());
    }

    let mut sites = BTreeMap::new();
    for stmt in optimized.blocks.iter().flat_map(|block| &block.stmts) {
        if let Stmt::Call {
            at: Some(at),
            args: Some(args),
            floats_named,
            convention,
            ..
        } = stmt
        {
            let floats = convention.float_arguments();
            let is_float =
                |arg: &Expr| matches!(arg, Expr::Reg { index, .. } if floats.contains(index));
            let width = |arg: &Expr| vlk::ir::semantics::width(arg).min(64);
            let (integers, float_args): (Vec<&Expr>, Vec<&Expr>) = if *floats_named {
                let named = args.iter().take_while(|arg| !is_float(arg)).count();
                (
                    args[..named].iter().collect(),
                    args[named..].iter().collect(),
                )
            } else {
                (args.iter().collect(), Vec::new())
            };
            sites.insert(
                *at,
                Site {
                    undefined: integers
                        .iter()
                        .map(|arg| {
                            matches!(
                                arg,
                                Expr::Apply {
                                    op: vlk::ir::Operation::Undefined,
                                    ..
                                }
                            )
                        })
                        .collect(),
                    integers: integers.into_iter().map(width).collect(),
                    floats: floats_named.then(|| float_args.into_iter().map(width).collect()),
                },
            );
        }
    }

    let mut lifted = lifted;
    let convention = Convention::of(lifted.isa, binary.image().format, false);
    if let Some(kind) = ret {
        // A float comes back in the first register that passes one, where
        // the convention returns it in a register at all.
        let register = match kind {
            Kind::Float { .. } => convention
                .float_arguments()
                .first()
                .copied()
                .filter(|register| convention.results().contains(register))
                .ok_or_else(|| "returns a float in no register the convention names".to_owned())?,
            _ => *convention
                .results()
                .first()
                .ok_or_else(|| "returns a value in no register the convention names".to_owned())?,
        };
        for stmt in lifted.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            if let Stmt::Ret { value, .. } = stmt {
                *value = Expr::reg(register, 64);
            }
        }
    }
    let outside = declared_widths(
        binary.image(),
        function.addr,
        function.name.as_deref().unwrap_or(""),
    );
    let mut integers = outside.params.iter();
    let proved = params
        .iter()
        .map(|(_, kind)| {
            !matches!(kind, Kind::Float { .. }) && integers.next() == Some(&kind.bits())
        })
        .collect();
    // The lifter ends a call that does not return with a trap.
    let ends = lifted
        .blocks
        .iter()
        .flat_map(|block| block.stmts.windows(2))
        .filter_map(|pair| match pair {
            [Stmt::Call { at: Some(at), .. }, Stmt::Trap { .. }] => Some(*at),
            _ => None,
        })
        .collect();
    Ok(Case {
        label: label.to_owned(),
        address: function.addr,
        lifted,
        sites,
        ends,
        proved,
        params,
        ret,
        narrow_returns: used
            .iter()
            .filter_map(|(name, address)| {
                let proved = callees.get(name).and_then(|callee| callee.ret);
                let bits = match declaration(&code, name) {
                    Some(declared) => declared.ret?,
                    None => vlk::prototypes::for_image(name, binary.image())
                        .and_then(|prototype| returned_bits(&prototype.ret))?,
                };
                (bits < 64).then_some((*address, (bits, proved == Some(bits))))
            })
            .collect(),
        declared: used
            .iter()
            .filter_map(|(name, address)| Some((*address, declaration(&code, name)?)))
            .collect(),
        result_addresses: result_addresses(&optimized),
        code,
        callees: used,
        objects,
        param_types: optimized
            .params
            .iter()
            .map(|param| param.ty.to_string())
            .collect(),
        ret_type: optimized.ret_type.to_string(),
    })
}

/// The parameters a printed declaration gives a callee.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Declared {
    /// The width of each integer parameter, in order.
    pub integers: Vec<u32>,
    /// The width of each float parameter, in order.
    pub floats: Vec<u32>,
    /// Whether a call may pass more: the declaration has no prototype or
    /// takes further arguments.
    pub further: bool,
    /// The width of the integer it returns, where narrower than a register,
    /// and 0 where it returns nothing: it defines only those bits.
    pub ret: Option<u32>,
}

/// The parameters the printed code's declaration of `name` gives.
pub fn declaration(code: &str, name: &str) -> Option<Declared> {
    let opened = |line: &str| {
        [' ', '*'].iter().find_map(|before| {
            line.find(&format!("{before}{name}("))
                .map(|at| at + name.len() + 2)
        })
    };
    let (line, opened) = code
        .lines()
        .filter(|line| !line.starts_with(char::is_whitespace) && line.ends_with(");"))
        .find_map(|line| Some((line, opened(line)?)))?;
    let inner = line[opened..].strip_suffix(");")?;
    let returned = line[..opened - name.len() - 1]
        .rsplit(';')
        .next()
        .unwrap_or_default()
        .trim();
    let mut declared = Declared {
        ret: (!returned.contains('*'))
            .then(|| integer_width(returned.trim_start_matches("static ")))
            .filter(|width| *width < 64),
        ..Declared::default()
    };
    let mut params = Vec::new();
    let (mut depth, mut start) = (0, 0);
    for (at, ch) in inner.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth -= 1,
            ',' if depth == 0 => {
                params.push(inner[start..at].trim());
                start = at + 1;
            }
            _ => {}
        }
    }
    params.push(inner[start..].trim());
    match params.as_slice() {
        [""] => {
            declared.further = true;
            return Some(declared);
        }
        ["void"] => return Some(declared),
        _ => {}
    }
    for param in params {
        if param == "..." {
            declared.further = true;
            continue;
        }
        if param.contains('*') {
            declared.integers.push(64);
            continue;
        }
        let words: Vec<&str> = param.split_whitespace().collect();
        let ty = words[..words.len().saturating_sub(1).max(1)].join(" ");
        match ty.trim_start_matches("const ") {
            "float" => declared.floats.push(32),
            "double" => declared.floats.push(64),
            ty => declared.integers.push(integer_width(ty)),
        }
    }
    Some(declared)
}

/// The bits an integer type of that spelling holds; 64 for any other.
fn integer_width(ty: &str) -> u32 {
    match ty {
        "int8_t" | "uint8_t" | "char" | "signed char" | "unsigned char" | "bool" | "_Bool" => 8,
        "int16_t" | "uint16_t" | "short" | "unsigned short" => 16,
        "int32_t" | "uint32_t" | "int" | "unsigned" | "unsigned int" => 32,
        "void" => 0,
        _ => 64,
    }
}

/// The name the printed definition of the function at `address` has: the
/// identifier before the parameters on the first line after its marker
/// that opens a body.
fn function_name(code: &str, address: u64) -> Option<String> {
    let marker = format!("@ {} */", vlk::addr::format(address));
    let mut lines = code.lines();
    lines.find(|line| line.starts_with("/* vlk pseudo-C: ") && line.ends_with(&marker))?;
    let line = lines.find(|line| line.ends_with('{') && line.contains('('))?;
    let before = &line[..line.find('(')?];
    let start = before
        .rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .map_or(0, |at| at + 1);
    let name = &before[start..];
    (!name.is_empty()).then(|| name.to_owned())
}

/// The code with the function's own definition named `vlk_function`; every
/// other use of its name is a call or its address, which the callee table
/// catches.
fn rename_definition(code: &str, name: &str) -> Option<String> {
    let mut out = String::new();
    let mut after_marker = false;
    let mut renamed = false;
    for line in code.lines() {
        if line.starts_with("/* vlk pseudo-C: ") {
            after_marker = true;
        } else if after_marker
            && !renamed
            && line.ends_with('{')
            && line.contains(&format!("{name}("))
        {
            let replaced = replace_c_identifier(line, name, "vlk_function");
            renamed = replaced != line;
            out.push_str(&replaced);
            out.push('\n');
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    renamed.then_some(out)
}

/// The identifiers of the code outside comments and literals.
fn identifiers(code: &str) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    let bytes = code.as_bytes();
    let mut index = 0;
    while index < bytes.len() {
        let rest = &code[index..];
        if rest.starts_with("/*") {
            index += rest.find("*/").map_or(rest.len(), |end| end + 2);
        } else if rest.starts_with("//") {
            index += rest.find('\n').unwrap_or(rest.len());
        } else if bytes[index] == b'"' || bytes[index] == b'\'' {
            let quote = bytes[index];
            index += 1;
            while index < bytes.len() && bytes[index] != quote {
                index += if bytes[index] == b'\\' { 2 } else { 1 };
            }
            index += 1;
        } else if bytes[index].is_ascii_alphabetic() || bytes[index] == b'_' {
            let end = rest
                .find(|ch: char| !ch.is_ascii_alphanumeric() && ch != '_')
                .unwrap_or(rest.len());
            // A member's name is no callee.
            let member =
                code[..index].trim_end().ends_with('.') || code[..index].trim_end().ends_with("->");
            if !member {
                found.insert(rest[..end].to_owned());
            }
            index += end;
        } else {
            index += 1;
        }
    }
    found
}

/// The translation unit of one function: its callees bound to the callee
/// table's symbols once the prelude declares them, and an entry that calls
/// it with the trial's arguments.
pub fn translation_unit(case: &Case, index: usize) -> String {
    let function = format!("vlk_function_{index}");
    let code = replace_c_identifier(&case.code, "vlk_function", &function);
    const PRELUDE_END: &str = "/* end vlk prelude */\n";
    let (prelude, body) = code.split_once(PRELUDE_END).unwrap_or(("", &code));
    let mut text = String::from(prelude);
    text.push_str(PRELUDE_END);
    // A callee keeps the type its declaration gives it and is reached
    // through a pointer to its address, which nothing maps, so that its
    // calls fault into the recorder. A pointer needs no symbol, which a
    // position-independent executable could not reach at a fixed address,
    // and the empty assembly hides the address from the compiler, which
    // would otherwise take a call to address zero for one that never runs.
    for (name, address) in &case.callees {
        // A function that calls itself is a callee its own definition declares.
        let declared = if *address == case.address {
            text.push_str(&own_prototype(body, &function));
            &function
        } else {
            name
        };
        // A structure may share the callee's name, as `struct stat` does,
        // and keeps it: only a call of the name is the callee then.
        let bound = if tags(body, name) {
            format!("{name}(...) (*vlk_address_{name}())(__VA_ARGS__)")
        } else {
            format!("{name} (*vlk_address_{name}())")
        };
        writeln!(
            text,
            "typedef __typeof__({declared}) vlk_callee_{name};\n\
             static inline vlk_callee_{name} *vlk_address_{name}(void) {{ uintptr_t address = 0x{address:x}ULL; __asm__(\"\" : \"+r\"(address)); return (vlk_callee_{name} *)address; }}\n\
             #undef {name}\n#define {bound}"
        )
        .expect("writing to a String");
    }
    // An object a header declares is the image's, at its address.
    for (name, address) in &case.objects {
        writeln!(
            text,
            "typedef __typeof__({name}) vlk_object_{name};\n#undef {name}\n#define {name} (*(vlk_object_{name} *)(uintptr_t)0x{address:x}ULL)"
        )
        .expect("writing to a String");
    }
    text.push_str(body);
    let arguments: Vec<String> = case
        .params
        .iter()
        .zip(&case.param_types)
        .enumerate()
        .map(|(position, ((_, kind), ty))| match kind {
            Kind::Integer { .. } => format!("({ty})vlk_a[{position}]"),
            Kind::Pointer => format!("({ty})(uintptr_t)vlk_a[{position}]"),
            Kind::Float { .. } => format!(
                "({{ {ty} vlk_f; __builtin_memcpy(&vlk_f, &vlk_a[{position}], sizeof vlk_f); vlk_f; }})"
            ),
        })
        .collect();
    let call = format!("{function}({})", arguments.join(", "));
    writeln!(
        text,
        "\nunsigned long long vlk_entry_{index}(const unsigned long long *vlk_a) {{"
    )
    .expect("writing to a String");
    if case.ret.is_some() {
        writeln!(
            text,
            "    {} vlk_r = {call};\n    unsigned long long vlk_bits = 0;\n    __builtin_memcpy(&vlk_bits, &vlk_r, sizeof vlk_r < 8 ? sizeof vlk_r : 8);\n    return vlk_bits;\n}}",
            case.ret_type
        )
        .expect("writing to a String");
    } else {
        writeln!(text, "    {call};\n    return 0;\n}}").expect("writing to a String");
    }
    text
}

/// The declaration the definition of `function` in `body` gives it.
fn own_prototype(body: &str, function: &str) -> String {
    body.lines()
        .find(|line| line.ends_with('{') && line.contains(&format!("{function}(")))
        .and_then(|line| line.strip_suffix('{'))
        .map(|line| format!("{};\n", line.trim_end()))
        .unwrap_or_default()
}

/// Whether `code` names a structure, union or enumeration `name`.
fn tags(code: &str, name: &str) -> bool {
    let identifier = |c: char| c.is_ascii_alphanumeric() || c == '_';
    ["struct ", "union ", "enum "].iter().any(|keyword| {
        code.match_indices(&format!("{keyword}{name}"))
            .any(|(at, tag)| !code[at + tag.len()..].starts_with(identifier))
    })
}

/// The callees as absolute symbols at their binary addresses, the table
/// of their string arguments, the result keys, and the entries.
pub fn callee_unit(unit: &Unit, entries: &[usize]) -> String {
    let mut text = String::from("#include <stdint.h>\n");
    text.push_str("struct vlk_callee { uint64_t address; uint32_t strings; uint32_t result; };\n");
    text.push_str("const struct vlk_callee vlk_callees[] = {\n");
    let mut addresses = BTreeMap::new();
    for callee in unit.callees.values() {
        let strings = addresses.entry(callee.address).or_insert(0u32);
        *strings |= callee.strings;
    }
    for (address, strings) in &addresses {
        let result = u32::from(
            entries
                .iter()
                .any(|entry| unit.cases[*entry].result_addresses.contains(address)),
        );
        let strings = strings << result;
        writeln!(text, "    {{0x{address:x}ULL, 0x{strings:x}, {result}}},")
            .expect("writing to a String");
    }
    text.push_str("    {0, 0, 0}\n};\n");
    writeln!(
        text,
        "const unsigned vlk_callee_count = {};",
        addresses.len()
    )
    .expect("writing to a String");
    // Two integer results, then two float ones, keyed as the interpreter
    // keys the registers it sets; a convention with fewer leaves zeros.
    let results = unit.convention.results();
    let floats = unit.convention.float_arguments();
    let (float_results, integer_results): (Vec<u16>, Vec<u16>) = results
        .iter()
        .partition(|register| floats.contains(register));
    let key = |registers: &[u16], at: usize| {
        registers
            .get(at)
            .map_or(0, |register| 0x2_0000 + u64::from(*register))
    };
    let keys: Vec<String> = [
        key(&integer_results, 0),
        key(&integer_results, 1),
        key(&float_results, 0),
        key(&float_results, 1),
    ]
    .iter()
    .map(|key| format!("0x{key:x}ULL"))
    .collect();
    writeln!(
        text,
        "const uint64_t vlk_result_keys[4] = {{{}}};",
        keys.join(", ")
    )
    .expect("writing to a String");
    for index in entries {
        writeln!(
            text,
            "unsigned long long vlk_entry_{index}(const unsigned long long *);"
        )
        .expect("writing to a String");
    }
    text.push_str("unsigned long long (*const vlk_entries[])(const unsigned long long *) = {\n");
    for index in entries {
        writeln!(text, "    [{index}] = vlk_entry_{index},").expect("writing to a String");
    }
    text.push_str("};\n");
    text
}

/// The inputs of one trial: the seed the hash takes, the arguments as the
/// C entry takes them, and the registers the interpreter starts with.
#[derive(Debug, Clone)]
pub struct Trial {
    pub seed: u64,
    pub arguments: Vec<u64>,
    pub registers: Vec<(u16, u64)>,
}

const FLOATS: [f64; 12] = [
    0.0, 1.0, -1.0, 0.5, 2.0, 3.25, -7.5, 100.0, 1e-3, 1e10, -0.0, 12345.678,
];

fn extend(value: u64, bits: u32, signed: bool) -> u64 {
    let value = value & mask(bits);
    if signed && bits < 64 && value >> (bits - 1) & 1 == 1 {
        value | !mask(bits)
    } else {
        value
    }
}

pub fn trials(case: &Case, rows: &[Vec<(u16, u64)>], entry: &[(u16, u64)]) -> Vec<Trial> {
    let count = trials::TRIALS + BOUNDARIES;
    (0..count)
        .map(|seed| {
            let mut arguments = Vec::new();
            let mut registers = Vec::new();
            for (position, (register, kind)) in case.params.iter().enumerate() {
                let garbage = eval::hash(seed, 0x3000 + position as u64) & !0xffff_ffff;
                let (argument, value) = match *kind {
                    Kind::Pointer => {
                        let pointer = REGION + 0x2000 + 0x2000 * (position as u64 % 6);
                        (pointer, pointer)
                    }
                    Kind::Float { bits } => {
                        let pick =
                            FLOATS[eval::hash(seed, position as u64) as usize % FLOATS.len()];
                        let value = if bits == 32 {
                            u64::from((pick as f32).to_bits())
                        } else {
                            pick.to_bits()
                        };
                        (value, value)
                    }
                    Kind::Integer { bits, signed } => {
                        let raw = if seed < trials::TRIALS {
                            rows[seed as usize]
                                .iter()
                                .find(|(index, _)| index == register)
                                .map_or_else(|| eval::hash(seed, u64::from(*register)), |row| row.1)
                        } else {
                            let bits = bits.min(64);
                            let bound = match seed - trials::TRIALS {
                                0 => 0,
                                1 => 1,
                                2 => mask(bits),
                                3 => 1 << (bits - 1),
                                _ => mask(bits - 1),
                            };
                            if bits <= 32 { bound | garbage } else { bound }
                        };
                        // The caller extends an integer narrower than 32
                        // bits to 32; the bits above a 32-bit one are left
                        // as they come.
                        let value = if bits < 32 {
                            extend(raw, bits, signed) & 0xffff_ffff | raw & !0xffff_ffff
                        } else {
                            raw
                        };
                        (raw, value)
                    }
                };
                arguments.push(argument);
                registers.push((*register, value));
            }
            registers.extend_from_slice(entry);
            Trial {
                seed,
                arguments,
                registers,
            }
        })
        .collect()
}

/// A call as the interpreter makes it.
#[derive(Debug, Clone)]
pub struct IrCall {
    pub at: Option<u64>,
    pub target: Option<u64>,
    pub integers: Vec<u64>,
    pub floats: Vec<u64>,
    pub stack: Vec<u64>,
    /// The bytes of each string argument up to its end, or up to the first
    /// byte of the frame nothing wrote, which has no defined value; and
    /// whether the string ended there.
    pub strings: BTreeMap<usize, (Vec<u8>, bool)>,
}

#[derive(Debug, Clone)]
pub struct IrRun {
    pub outcome: Outcome,
    pub calls: Vec<IrCall>,
    /// The starts of the blocks it entered.
    pub blocks: BTreeSet<u64>,
    /// The first stack byte it read that nothing wrote, as a callee the
    /// oracle stands in for would have through a pointer.
    pub undefined: Option<u64>,
    /// The pages, by `eval::TOUCHED_PAGE`, it read or wrote.
    pub touched: BTreeSet<u64>,
}

impl IrRun {
    /// Whether the run reads, writes or calls an address in `ranges`.
    pub fn reaches(&self, ranges: &[Range<u64>]) -> bool {
        ranges.iter().any(|range| {
            let pages = range.start / eval::TOUCHED_PAGE..range.end.div_ceil(eval::TOUCHED_PAGE);
            self.touched.range(pages).next().is_some()
                || self
                    .calls
                    .iter()
                    .any(|call| call.target.is_some_and(|target| range.contains(&target)))
        })
    }
}

/// Which bits above an integer narrower than its register a run changes:
/// the convention leaves them undefined in a parameter and in what a call
/// returns.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Flip {
    None,
    /// Those a declaration outside the printed code makes narrow.
    Proved,
    /// Those only the printed code makes narrow as well.
    All,
}

pub fn interpret(
    unit: &Unit,
    data: &Data,
    case: &Case,
    trial: &Trial,
    registers: &[(u16, u64)],
    flip: Flip,
) -> IrRun {
    let mut registers = registers.to_vec();
    if flip != Flip::None {
        for ((register, kind), proved) in case.params.iter().zip(&case.proved) {
            if let Kind::Integer { bits, .. } = kind
                && (*proved || flip == Flip::All)
                && let Some((_, value)) = registers.iter_mut().find(|(index, _)| index == register)
            {
                // The caller extends one narrower than 32 bits to 32.
                *value ^= !mask((*bits).max(32));
            }
        }
    }
    let isa = case.lifted.isa;
    let top = eval::stack_top(isa);
    let stack = top - vlk::arch::STACK_SPAN..top + vlk::arch::STACK_SPAN;
    let integers = unit.convention.arguments();
    let floats = unit.convention.float_arguments();
    let offset = unit.convention.stack_arguments().unwrap_or(0) - unit.convention.pushed_by_call();
    let sp = vlk::arch::stack_pointer(isa);
    let strings: BTreeMap<u64, u32> = unit
        .callees
        .values()
        .filter(|callee| callee.strings != 0)
        .map(|callee| (callee.address, callee.strings))
        .collect();
    let setup = eval::Setup {
        seed: trial.seed,
        convention: eval::Convention {
            arguments: unit.eval_convention.arguments,
            clobbered: unit.eval_convention.clobbered,
        },
        registers: &registers,
        memory: &[],
        step_limit: trials::STEP_LIMIT,
    };
    let mut calls = Vec::new();
    let mut watched = Watched {
        blocks: BTreeSet::new(),
        undefined: None,
        touched: BTreeSet::new(),
        flip,
        narrow_returns: &case.narrow_returns,
        on_call: |call: &eval::Call, at: Option<u64>, state: &dyn eval::CallState| {
            let word = |address: u64| {
                (0..8).fold(0u64, |word, byte| {
                    word | u64::from(state.byte(address.wrapping_add(byte))) << (8 * byte)
                })
            };
            let base = state.register(sp).wrapping_add(offset as u64);
            let mut read = BTreeMap::new();
            let mask = call
                .target
                .and_then(|target| strings.get(&target))
                .copied()
                .unwrap_or(0);
            for (position, register) in integers.iter().enumerate() {
                if mask >> position & 1 == 0 {
                    continue;
                }
                let pointer = state.register(*register);
                let mut bytes = Vec::new();
                let mut ended = false;
                for at in 0..STRING as u64 {
                    let address = pointer.wrapping_add(at);
                    if stack.contains(&address) && !state.written(address) {
                        break;
                    }
                    let byte = state.byte(address);
                    bytes.push(byte);
                    if byte == 0 {
                        ended = true;
                        break;
                    }
                }
                read.insert(position, (bytes, ended));
            }
            calls.push(IrCall {
                at,
                target: call.target,
                integers: integers
                    .iter()
                    .map(|index| state.register(*index))
                    .collect(),
                floats: floats.iter().map(|index| state.register(*index)).collect(),
                stack: (0..8)
                    .map(|slot| word(base.wrapping_add(8 * slot)))
                    .collect(),
                strings: read,
            });
        },
    };
    let outcome = eval::run_with_data(&case.lifted, &setup, data, &mut watched);
    let (blocks, undefined, touched) = (watched.blocks, watched.undefined, watched.touched);
    IrRun {
        outcome,
        calls,
        blocks,
        undefined,
        touched,
    }
}

/// The calls a run makes, to `on_call`, the blocks it enters, the first
/// stack byte it reads that nothing wrote and the pages it touches.
struct Watched<'a, F> {
    on_call: F,
    flip: Flip,
    narrow_returns: &'a BTreeMap<u64, (u32, bool)>,
    blocks: BTreeSet<u64>,
    undefined: Option<u64>,
    touched: BTreeSet<u64>,
}

impl<F: FnMut(&eval::Call, Option<u64>, &dyn eval::CallState)> eval::Observer for Watched<'_, F> {
    fn call(&mut self, call: &eval::Call, at: Option<u64>, state: &dyn eval::CallState) {
        (self.on_call)(call, at, state);
    }

    fn result(&mut self, target: Option<u64>, _: u16, value: u64) -> u64 {
        match target.and_then(|target| self.narrow_returns.get(&target)) {
            Some((bits, proved))
                if self.flip == Flip::All || self.flip == Flip::Proved && *proved =>
            {
                value ^ !mask(*bits)
            }
            _ => value,
        }
    }

    fn block(&mut self, start: u64) {
        self.blocks.insert(start);
    }

    fn undefined_read(&mut self, address: u64) {
        self.undefined = Some(address);
    }

    fn touched(&mut self, pages: BTreeSet<u64>) {
        self.touched = pages;
    }
}

/// A call as the compiled code makes it.
#[derive(Debug, Clone, Default)]
pub struct CCall {
    pub target: u64,
    pub integers: Vec<u64>,
    pub floats: Vec<u64>,
    pub stack: Vec<u64>,
    pub strings: BTreeMap<usize, Vec<u8>>,
    /// The bytes integer arguments point to in the program's own data.
    pub pointees: BTreeMap<usize, Vec<u8>>,
}

#[derive(Debug, Clone, Default)]
pub struct CRun {
    pub top: u64,
    pub calls: Vec<CCall>,
    /// `v` and the value, or how the run stopped and where.
    pub end: (String, u64),
    pub returned_pointee: Option<Vec<u8>>,
    pub written: BTreeMap<u64, u8>,
    /// The addresses of the binary that something else holds in the
    /// program's process.
    pub occupied: Vec<Range<u64>>,
}

fn hex(word: &str) -> Result<u64, String> {
    u64::from_str_radix(word, 16).map_err(|_| format!("`{word}` is not a hexadecimal value"))
}

fn bytes(text: &str) -> Result<Vec<u8>, String> {
    if !text.len().is_multiple_of(2) || !text.is_ascii() {
        return Err(format!("`{text}` is not hexadecimal bytes"));
    }
    (0..text.len() / 2)
        .map(|at| {
            u8::from_str_radix(&text[2 * at..2 * at + 2], 16)
                .map_err(|_| format!("`{text}` is not hexadecimal bytes"))
        })
        .collect()
}

/// The runs the program sent, one per trial, each a frame of its length
/// and its records; a trial it did not finish ends as `stopped`, and a
/// frame that does not read as records gives the reason.
pub fn parse(output: &str, count: usize) -> Result<Vec<CRun>, String> {
    let mut runs = Vec::new();
    let mut rest = output;
    while let Some(header) = rest.strip_prefix("= ") {
        let Some((length, after)) = header.split_once('\n') else {
            break;
        };
        let length = usize::try_from(hex(length)?).map_err(|error| error.to_string())?;
        // A frame the program did not finish sending ends the output.
        let Some(frame) = after.get(..length) else {
            break;
        };
        runs.push(parse_run(frame)?);
        rest = &after[length..];
    }
    if !rest.is_empty() && !rest.starts_with("= ") {
        return Err("the program sent output outside a frame".to_owned());
    }
    while runs.len() < count {
        runs.push(CRun {
            end: ("stopped".to_owned(), 0),
            ..CRun::default()
        });
    }
    Ok(runs)
}

fn parse_run(frame: &str) -> Result<CRun, String> {
    let mut run = CRun::default();
    let Some(records) = frame.strip_suffix(".\n") else {
        return Err("a frame does not end its run".to_owned());
    };
    for line in records.lines() {
        let mut words = line.split(' ');
        let tag = words.next().unwrap_or_default();
        let words: Vec<&str> = words.collect();
        let word = |at: usize| {
            words
                .get(at)
                .copied()
                .ok_or_else(|| format!("the record `{line}` is short"))
        };
        match tag {
            "o" => run.occupied.push(hex(word(0)?)?..hex(word(1)?)?),
            "h" => run.top = hex(word(0)?)?,
            "c" => {
                let values = words
                    .iter()
                    .map(|word| hex(word))
                    .collect::<Result<Vec<u64>, String>>()?;
                if values.len() < 26 {
                    return Err(format!("the record `{line}` is short"));
                }
                run.calls.push(CCall {
                    target: values[0],
                    integers: values[2..10].to_vec(),
                    floats: values[10..18].to_vec(),
                    stack: values[18..26].to_vec(),
                    ..CCall::default()
                });
            }
            "s" | "p" => {
                let position =
                    usize::try_from(hex(word(0)?)?).map_err(|error| error.to_string())?;
                let text = bytes(words.get(1).copied().unwrap_or_default())?;
                let call = run
                    .calls
                    .last_mut()
                    .ok_or_else(|| format!("the record `{line}` follows no call"))?;
                if tag == "s" {
                    call.strings.insert(position, text);
                } else {
                    call.pointees.insert(position, text);
                }
            }
            "q" => run.returned_pointee = Some(bytes(words.first().copied().unwrap_or_default())?),
            "w" => {
                let start = hex(word(0)?)?;
                for (offset, byte) in bytes(words.get(1).copied().unwrap_or_default())?
                    .into_iter()
                    .enumerate()
                {
                    run.written.insert(start + offset as u64, byte);
                }
            }
            "overflow" => return Err("the records of a run outgrew the driver's buffer".to_owned()),
            _ => {
                let at = match words.first() {
                    Some(word) => hex(word)?,
                    None => 0,
                };
                run.end = (tag.to_owned(), at);
            }
        }
    }
    Ok(run)
}

/// How one trial compared.
#[derive(Debug, Clone)]
pub enum Compared {
    /// Both finished alike, with these values counted equal only after
    /// canonicalization.
    Agree(Vec<&'static str>),
    Differ(String),
    /// They differ only in bits above a type nothing but the printed code
    /// says is narrow.
    Unknown(String),
    Skip(String),
}

/// What makes values equal that differ in undefined bits alone.
const NARROW: &str = "bits above a narrow type";

struct Context<'a> {
    unit: &'a Unit,
    case: &'a Case,
    top: u64,
    canonical: Vec<&'static str>,
    trial: &'a Trial,
    /// The runs with the bits above narrow types changed.
    flipped: [std::cell::OnceCell<IrRun>; 2],
}

/// How a value of the machine code and one of the program compare where
/// they are not the same.
enum Above {
    /// They differ in bits the convention leaves undefined.
    Undefined,
    /// Or would, were the printed code right that the type is narrow.
    Unknown,
    Differ,
}

impl Context<'_> {
    /// Why the register `seen` reads from a run holds other bits, `differing`,
    /// in the program. Bits that change with those above a narrow type are
    /// its garbage passed on, unless they lie within the narrow type: the
    /// function then moved them down, and so reads them.
    fn above(&self, differing: u64, seen: impl Fn(&IrRun) -> Option<u64>, value: u64) -> Above {
        let narrowest = self
            .case
            .params
            .iter()
            .filter_map(|(_, kind)| match kind {
                Kind::Integer { bits, .. } if *bits < 64 => Some((*bits).max(32)),
                _ => None,
            })
            .chain(self.case.narrow_returns.values().map(|(bits, _)| *bits))
            .min();
        let Some(narrowest) = narrowest.filter(|bits| differing & mask(*bits) == 0) else {
            return Above::Differ;
        };
        debug_assert!(narrowest < 64);
        for (run, flip, found) in [
            (&self.flipped[0], Flip::Proved, Above::Undefined),
            (&self.flipped[1], Flip::All, Above::Unknown),
        ] {
            let run = run.get_or_init(|| {
                interpret(
                    self.unit,
                    &self.unit.data,
                    self.case,
                    self.trial,
                    &self.trial.registers,
                    flip,
                )
            });
            if seen(run).is_some_and(|other| differing & !(value ^ other) == 0) {
                return found;
            }
        }
        Above::Differ
    }

    fn ir_stack(&self, value: u64) -> bool {
        let top = eval::stack_top(self.case.lifted.isa);
        (top - vlk::arch::STACK_SPAN..top + vlk::arch::STACK_SPAN).contains(&value)
    }

    fn host_stack(&self, value: u64) -> bool {
        (self.top.saturating_sub(1 << 26)..self.top).contains(&value)
    }

    /// Whether the binary's `ir` and the program's `c` name the same thing:
    /// the same value, a place in either's frame, the same constant data
    /// where the printed code holds it itself, or the same callee.
    fn same_pointer(&mut self, ir: u64, c: u64, pointee: Option<&[u8]>) -> bool {
        if ir == c {
            return true;
        }
        if self.ir_stack(ir) && self.host_stack(c) {
            self.canonical.push("frame address");
            return true;
        }
        // A frame address with the same value added on both sides, such as
        // a callee's result: the two differ as the two stacks' tops do,
        // give or take the frames' layouts.
        let shift = eval::stack_top(self.case.lifted.isa).wrapping_sub(self.top);
        if shift.wrapping_add(1 << 20) >= 1 << 21
            && ir.wrapping_sub(c).wrapping_sub(shift).wrapping_add(1 << 16) < 1 << 17
        {
            self.canonical.push("frame address plus a value");
            return true;
        }
        // A string literal ends in a terminator the image's bytes need not
        // have, as a string with its length kept apart does not.
        if let Some(pointee) = pointee.map(|pointee| pointee.strip_suffix(&[0]).unwrap_or(pointee))
            && !pointee.is_empty()
            && self.constant(ir)
        {
            let length = self
                .unit
                .sizes
                .get(&ir)
                .map_or(pointee.len(), |size| pointee.len().min(*size as usize));
            if (0..length as u64)
                .all(|offset| self.unit.data.byte(ir + offset) == Some(pointee[offset as usize]))
            {
                self.canonical.push("constant data");
                return true;
            }
        }
        if let (Some(a), Some(b)) = (self.unit.names.get(&ir), self.unit.names.get(&c))
            && a == b
        {
            self.canonical.push("callee alias");
            return true;
        }
        false
    }

    fn constant(&self, address: u64) -> bool {
        self.unit
            .constants
            .iter()
            .any(|range| range.contains(&address))
            || self
                .unit
                .data
                .range(address)
                .is_some_and(|range| range.read_only)
    }

    fn same_value(&mut self, ir: u64, c: u64, bits: u32, pointee: Option<&[u8]>) -> bool {
        (ir ^ c) & mask(bits) == 0 || (bits == 64 && self.same_pointer(ir, c, pointee))
    }

    fn initial(&self, address: u64) -> u8 {
        self.unit
            .data
            .byte(address)
            .unwrap_or(eval::hash(self.trial.seed, address) as u8)
    }
}

fn shown(value: u64) -> String {
    format!("0x{value:x}")
}

/// Compares one trial of the interpreter with the compiled code. A
/// difference in a trial whose machine code read stack memory nothing
/// wrote shows nothing: the machine leaves those bytes undefined, and the
/// compiled code reads its own.
pub fn compare(unit: &Unit, case: &Case, trial: &Trial, ir: &IrRun, c: &CRun) -> Compared {
    match compare_run(unit, case, trial, ir, c) {
        Compared::Differ(_) if ir.undefined.is_some() => {
            Compared::Skip("reads stack memory nothing wrote".to_owned())
        }
        compared => compared,
    }
}

fn compare_run(unit: &Unit, case: &Case, trial: &Trial, ir: &IrRun, c: &CRun) -> Compared {
    let (value, trapped, memory) = match &ir.outcome {
        Outcome::Unknown(reason) => {
            return Compared::Skip(format!("the interpreter stopped: {reason}"));
        }
        Outcome::Return { value, memory, .. } => (Some(*value), false, memory),
        Outcome::Trap { memory, .. } => (None, true, memory),
    };
    if ir.reaches(&c.occupied) {
        return Compared::Skip("touches image data the host cannot map there".to_owned());
    }
    match c.end.0.as_str() {
        "conflict" => {
            return Compared::Skip("touches image data the host cannot map there".to_owned());
        }
        "unreachable" => return Compared::Skip("reaches memory no page can map".to_owned()),
        "timeout" => return Compared::Skip("ran past its limit".to_owned()),
        "calls" if ir.calls.len() > 1000 => {
            return Compared::Skip("makes more than 1000 calls".to_owned());
        }
        _ => {}
    }
    let mut context = Context {
        unit,
        case,
        top: c.top,
        canonical: Vec::new(),
        trial,
        flipped: Default::default(),
    };
    let ended = matches!((&c.end.0[..], trapped), ("v", false) | ("trap", true));
    if !ended {
        return Compared::Differ(format!(
            "the interpreter {} and the program {}",
            if trapped {
                "traps".to_owned()
            } else {
                format!("returns {}", shown(value.unwrap_or(0)))
            },
            match &c.end.0[..] {
                "v" => format!("returns {}", shown(c.end.1)),
                "trap" => format!("traps at {}", shown(c.end.1)),
                other => other.to_owned(),
            }
        ));
    }
    if let Some(difference) = compare_calls(&mut context, ir, c) {
        return difference;
    }
    if let (Some(value), Some(kind)) = (value, case.ret) {
        let bits = match kind {
            Kind::Float { bits } => bits,
            _ => kind.bits(),
        };
        let same = match kind {
            Kind::Float { bits } => {
                let nan = |bits_of: u64| match bits {
                    32 => f32::from_bits(bits_of as u32).is_nan(),
                    _ => f64::from_bits(bits_of).is_nan(),
                };
                (value ^ c.end.1) & mask(bits) == 0 || nan(value) && nan(c.end.1)
            }
            _ => context.same_value(value, c.end.1, bits, c.returned_pointee.as_deref()),
        };
        if !same {
            let detail = format!(
                "returns {} where the interpreter returns {}",
                shown(c.end.1 & mask(bits)),
                shown(value & mask(bits))
            );
            let seen = |run: &IrRun| match run.outcome {
                Outcome::Return { value, .. } => Some(value),
                _ => None,
            };
            let above = match kind {
                Kind::Float { .. } => Above::Differ,
                _ => context.above((value ^ c.end.1) & mask(bits), seen, value),
            };
            match above {
                Above::Undefined => context.canonical.push(NARROW),
                Above::Unknown => return Compared::Unknown(detail),
                Above::Differ => return Compared::Differ(detail),
            }
        }
    }
    let addresses: BTreeSet<u64> = memory.keys().chain(c.written.keys()).copied().collect();
    let final_ir = |context: &Context, address: u64| {
        memory
            .get(&address)
            .copied()
            .unwrap_or_else(|| context.initial(address))
    };
    let final_c = |context: &Context, address: u64| {
        c.written
            .get(&address)
            .copied()
            .unwrap_or_else(|| context.initial(address))
    };
    let mut words: BTreeMap<u64, bool> = BTreeMap::new();
    for address in addresses {
        if final_ir(&context, address) == final_c(&context, address) {
            continue;
        }
        let word = address & !7;
        let equal = match words.get(&word) {
            Some(equal) => *equal,
            None => {
                let read = |final_of: &dyn Fn(&Context, u64) -> u8| {
                    (0..8).fold(0u64, |value, byte| {
                        value | u64::from(final_of(&context, word + byte)) << (8 * byte)
                    })
                };
                let (a, b) = (read(&final_ir), read(&final_c));
                let equal = a != b && context.same_pointer(a, b, None);
                if equal {
                    context.canonical.push("pointer in memory");
                }
                words.insert(word, equal);
                equal
            }
        };
        if !equal {
            return Compared::Differ(format!(
                "leaves {:02x} at {} where the interpreter leaves {:02x}",
                final_c(&context, address),
                shown(address),
                final_ir(&context, address)
            ));
        }
    }
    Compared::Agree(context.canonical)
}

fn compare_calls(context: &mut Context, ir: &IrRun, c: &CRun) -> Option<Compared> {
    for (ordinal, (a, b)) in ir.calls.iter().zip(&c.calls).enumerate() {
        let ordinal = ordinal + 1;
        let target_same = match a.target {
            Some(target) => context.same_pointer(target, b.target, None),
            None => false,
        };
        if !target_same {
            return Some(Compared::Differ(format!(
                "call {ordinal} goes to {} where the interpreter's goes to {}",
                shown(b.target),
                a.target
                    .map_or_else(|| "an unknown place".to_owned(), shown)
            )));
        }
        let Some(site) = a.at.and_then(|at| context.case.sites.get(&at)) else {
            continue;
        };
        let callee = context
            .unit
            .names
            .get(&b.target)
            .and_then(|name| context.unit.callees.get(name));
        let named = callee.and_then(|callee| callee.named);
        // The printed declaration says what the compiled call passes: a
        // narrow parameter leaves the bits above it undefined, and no
        // argument past the last parameter.
        let declared = context.case.declared.get(&b.target);
        // Where the host's arguments start, past the address of the result.
        let first = usize::from(context.case.result_addresses.contains(&b.target));
        let mut host_stack = 0;
        for (position, bits) in site.integers.iter().enumerate() {
            let declared = match declared {
                Some(declared) => match declared.integers.get(position) {
                    Some(width) => Some(*width),
                    None if declared.further => None,
                    None => break,
                },
                None => None,
            };
            let binary = if position < a.integers.len() {
                a.integers[position]
            } else {
                match a.stack.get(position - a.integers.len()) {
                    Some(value) => *value,
                    None => continue,
                }
            };
            let further = named.is_some_and(|named| position >= named);
            let host = if (further && variadic_on_stack())
                || first + position >= host_integer_registers()
            {
                let value = b.stack.get(host_stack).copied();
                host_stack += 1;
                match value {
                    Some(value) => value,
                    None => continue,
                }
            } else {
                b.integers[first + position]
            };
            let pointee = b.pointees.get(&(first + position)).map(Vec::as_slice);
            let bits = callee
                .and_then(|callee| callee.widths.get(position))
                .into_iter()
                .copied()
                .chain(declared)
                .fold(*bits, |bits, declared| bits.min(declared));
            if !context.same_value(binary, host, bits, pointee) {
                let detail = format!(
                    "call {ordinal} passes {} as argument {} where the interpreter passes {}",
                    shown(host & mask(bits)),
                    position + 1,
                    shown(binary & mask(bits))
                );
                // Nothing but vlk says that the machine code passes garbage.
                if site.undefined[position] {
                    return Some(Compared::Unknown(format!("{detail}, undefined in the IR")));
                }
                let seen = |run: &IrRun| {
                    let call = run
                        .calls
                        .get(ordinal - 1)
                        .filter(|call| call.target == a.target)?;
                    call.integers
                        .get(position)
                        .or_else(|| call.stack.get(position - call.integers.len()))
                        .copied()
                };
                match context.above((binary ^ host) & mask(bits), seen, binary) {
                    Above::Undefined => context.canonical.push(NARROW),
                    Above::Unknown => return Some(Compared::Unknown(detail)),
                    Above::Differ => return Some(Compared::Differ(detail)),
                }
            }
        }
        if let Some(floats) = &site.floats
            && !(named.is_some() && variadic_on_stack())
        {
            for (position, bits) in floats.iter().enumerate() {
                let (Some(binary), Some(host)) = (a.floats.get(position), b.floats.get(position))
                else {
                    continue;
                };
                let bits = match declared {
                    Some(declared) => match declared.floats.get(position) {
                        Some(width) => (*bits).min(*width),
                        None if declared.further => *bits,
                        None => break,
                    },
                    None => *bits,
                };
                if (binary ^ host) & mask(bits) != 0 {
                    return Some(Compared::Differ(format!(
                        "call {ordinal} passes {} as float argument {} where the interpreter passes {}",
                        shown(host & mask(bits)),
                        position + 1,
                        shown(binary & mask(bits))
                    )));
                }
            }
        }
        for (position, (bytes, ended)) in &a.strings {
            let host = b
                .strings
                .get(&(first + position))
                .cloned()
                .unwrap_or_default();
            let same = if *ended {
                host == *bytes
            } else {
                host.starts_with(bytes)
            };
            if !same {
                return Some(Compared::Differ(format!(
                    "call {ordinal} passes the string {:?} as argument {} where the interpreter passes {:?}",
                    String::from_utf8_lossy(&host),
                    position + 1,
                    String::from_utf8_lossy(bytes)
                )));
            }
            context.canonical.push("string argument");
        }
    }
    if ir.calls.len() != c.calls.len() {
        return Some(Compared::Differ(format!(
            "the program makes {} calls where the interpreter makes {}",
            c.calls.len(),
            ir.calls.len()
        )));
    }
    None
}

/// Whether two runs of the interpreter agree on what the comparison reads.
fn same_run(case: &Case, a: &IrRun, b: &IrRun) -> bool {
    let bits = case.ret.map_or(0, Kind::bits);
    let outcome = match (&a.outcome, &b.outcome) {
        (
            Outcome::Return {
                value: x,
                memory: m,
                ..
            },
            Outcome::Return {
                value: y,
                memory: n,
                ..
            },
        ) => (x ^ y) & mask(bits) == 0 && m == n,
        (Outcome::Trap { memory: m, .. }, Outcome::Trap { memory: n, .. }) => m == n,
        (Outcome::Unknown(_), Outcome::Unknown(_)) => true,
        _ => false,
    };
    outcome
        && a.calls.len() == b.calls.len()
        && a.calls.iter().zip(&b.calls).all(|(x, y)| {
            let site = x.at.and_then(|at| case.sites.get(&at));
            x.target == y.target
                && x.strings == y.strings
                && site.is_none_or(|site| {
                    site.integers.iter().enumerate().all(|(position, bits)| {
                        x.integers
                            .get(position)
                            .zip(y.integers.get(position))
                            .is_none_or(|(p, q)| (p ^ q) & mask(*bits) == 0)
                    })
                })
        })
}

/// What the checks of one function found.
#[derive(Debug, Clone)]
pub struct Checked {
    pub label: String,
    pub address: u64,
    pub verdict: Verdict,
    pub trials: usize,
    pub canonical: BTreeMap<&'static str, usize>,
    /// Why the trials not compared were left out.
    pub skipped: BTreeMap<String, usize>,
    /// How many of the function's blocks as lifted the compared trials
    /// entered, of how many.
    pub coverage: (usize, usize),
}

pub fn flags() -> Vec<&'static str> {
    let mut flags = crate::support::execution::FLAGS.to_vec();
    // What the printed code leaves undefined holds the same bytes in every
    // run, in a variable as on the stack the driver fills.
    flags.extend([
        "-fno-builtin",
        "-D_FORTIFY_SOURCE=0",
        "-ftrivial-auto-var-init=pattern",
    ]);
    flags
}

fn digest(data: &Data) -> u64 {
    let mut sum = 0xcbf2_9ce4_8422_2325u64;
    for range in data.ranges() {
        for byte in range
            .start
            .to_le_bytes()
            .iter()
            .chain(&range.bytes)
            .chain(&[u8::from(range.read_only)])
        {
            sum = (sum ^ u64::from(*byte)).wrapping_mul(0x100_0000_01b3);
        }
    }
    sum
}

/// Writes what the driver needs of the binary: its data, and the addresses
/// of `code`, its functions and imports.
pub fn write_image(data: &Data, code: &[u64], path: &Path) {
    let mut bytes = (data.ranges().len() as u64).to_le_bytes().to_vec();
    for range in data.ranges() {
        bytes.extend(range.start.to_le_bytes());
        bytes.extend((range.bytes.len() as u64).to_le_bytes());
        bytes.extend(u64::from(range.read_only).to_le_bytes());
        bytes.extend(&range.bytes);
    }
    bytes.extend((code.len() as u64).to_le_bytes());
    bytes.extend(code.iter().flat_map(|address| address.to_le_bytes()));
    std::fs::write(path, bytes).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
}

fn clang(scratch: &Path, arguments: &[&str]) -> std::process::Output {
    crate::support::execution::COMPILATIONS.set(crate::support::execution::COMPILATIONS.get() + 1);
    Command::new(compiler())
        .current_dir(scratch)
        .args(arguments)
        .output()
        .unwrap_or_else(|error| panic!("{}: {error}", compiler().display()))
}

/// Runs `program` on the requests of `input` and gives what it sent, and
/// whether it was killed for running past its time: each run stops itself
/// after a fifth of a second of processor time, and the wall time it is
/// given beyond that bounds a run that waits rather than computes.
pub fn run_program(program: &Path, image: &Path, input: &str) -> (String, bool) {
    use std::io::{Read as _, Write as _};
    let mut child = crate::support::execution::program_command(program)
        .arg(image)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap_or_else(|error| panic!("{}: {error}", program.display()));
    let mut stdin = child.stdin.take().expect("a pipe");
    let mut stdout = child.stdout.take().expect("a pipe");
    let requests = u32::try_from(input.lines().count()).unwrap_or(u32::MAX);
    let input = input.to_owned();
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()).ok());
    let reader = std::thread::spawn(move || {
        let mut output = Vec::new();
        stdout.read_to_end(&mut output).ok();
        output
    });
    let deadline = std::time::Instant::now()
        + std::time::Duration::from_secs(10)
        + std::time::Duration::from_secs(2) * requests;
    let mut killed = false;
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) if std::time::Instant::now() < deadline => {
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            Ok(None) => {
                killed = true;
                child.kill().ok();
                child.wait().ok();
                break;
            }
            Err(error) => panic!("{}: {error}", program.display()),
        }
    }
    writer.join().ok();
    let output = reader.join().unwrap_or_default();
    (String::from_utf8_lossy(&output).into_owned(), killed)
}

/// The driver compiled once for every program the process links.
fn driver_object(host: &Host) -> &'static Path {
    static DRIVER: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    DRIVER.get_or_init(|| {
        let directory = crate::support::execution::scratch_dir("execution-driver");
        std::fs::write(
            directory.join("driver.c"),
            format!("{}\n{}", host.header, include_str!("oracle/driver.c")),
        )
        .expect("writing the driver");
        let compiled = clang(&directory, &[LEVEL, "-w", "-c", "driver.c"]);
        assert!(
            compiled.status.success(),
            "the driver does not compile:\n{}",
            String::from_utf8_lossy(&compiled.stderr)
        );
        directory.join("driver.o")
    })
}

/// Compiles the functions of one batch, each in its own translation unit,
/// and those that compile into one program with the driver; the others
/// with the compiler's first error.
fn build(
    unit: &Unit,
    host: &Host,
    cases: &[(usize, &Case)],
    scratch: &Path,
) -> (Option<PathBuf>, BTreeMap<usize, String>) {
    let flags = flags();
    let mut failures = BTreeMap::new();
    let files: Vec<(usize, String)> = cases
        .iter()
        .map(|(index, case)| {
            let name = format!("f{index}.c");
            std::fs::write(scratch.join(&name), translation_unit(case, *index))
                .unwrap_or_else(|error| panic!("{name}: {error}"));
            (*index, name)
        })
        .collect();
    // The batch compiles at once, and again without the functions that do
    // not when any does not.
    let mut arguments: Vec<&str> = flags.clone();
    arguments.extend(["-c", LEVEL, "-ferror-limit=0"]);
    arguments.extend(files.iter().map(|(_, name)| name.as_str()));
    let first = clang(scratch, &arguments);
    for line in String::from_utf8_lossy(&first.stderr).lines() {
        let Some((file, rest)) = line.split_once(".c:") else {
            continue;
        };
        let Some(index) = file
            .strip_prefix('f')
            .and_then(|index| index.parse::<usize>().ok())
        else {
            continue;
        };
        if let Some((_, message)) = rest
            .split_once(": error: ")
            .or_else(|| rest.split_once(": fatal error: "))
        {
            failures
                .entry(index)
                .or_insert_with(|| format!("the printed C does not compile: {message}"));
        }
    }
    let alive: Vec<&(usize, String)> = files
        .iter()
        .filter(|(index, _)| !failures.contains_key(index))
        .collect();
    if alive.is_empty() {
        return (None, failures);
    }
    if !first.status.success() {
        let mut arguments: Vec<&str> = flags.clone();
        arguments.extend(["-c", LEVEL]);
        arguments.extend(alive.iter().map(|(_, name)| name.as_str()));
        let compiled = clang(scratch, &arguments);
        assert!(
            compiled.status.success(),
            "{} {LEVEL} rejects what it accepted in {}:\n{}",
            compiler().display(),
            scratch.display(),
            String::from_utf8_lossy(&compiled.stderr)
        );
    }
    let mut alive: Vec<usize> = alive.iter().map(|(index, _)| *index).collect();
    let driver = driver_object(host);
    let driver = driver.to_str().expect("a driver path in UTF-8");
    loop {
        std::fs::write(scratch.join("callees.c"), callee_unit(unit, &alive))
            .expect("writing the callees");
        let objects: Vec<String> = alive.iter().map(|index| format!("f{index}.o")).collect();
        let mut arguments: Vec<&str> = vec![LEVEL, "-w", "-o", "program", driver, "callees.c"];
        arguments.extend(objects.iter().map(String::as_str));
        if cfg!(target_os = "linux") {
            arguments.push("-ldl");
        }
        let linked = clang(scratch, &arguments);
        if linked.status.success() {
            break;
        }
        // A name the printed code declares and leaves to its environment,
        // such as the machine's stack pointer, has no definition here.
        let stderr = String::from_utf8_lossy(&linked.stderr);
        let undefined = undefined_symbols(&stderr, host.prefix);
        let before = alive.len();
        alive.retain(|index| {
            let code = &cases
                .iter()
                .find(|(each, _)| each == index)
                .expect("a case of the batch")
                .1
                .code;
            let Some(name) = undefined.iter().find(|name| mentions(code, name)) else {
                return true;
            };
            failures.insert(
                *index,
                format!("names what the printed C leaves undefined: {name}"),
            );
            false
        });
        assert!(
            alive.len() < before,
            "linking the oracle in {} fails:\n{stderr}",
            scratch.display(),
        );
        if alive.is_empty() {
            return (None, failures);
        }
    }
    (Some(scratch.join("program")), failures)
}

/// The names a linker reports undefined, in any of the forms the usual
/// linkers print, without the platform's symbol prefix.
fn undefined_symbols(stderr: &str, prefix: &str) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for line in stderr.lines() {
        let line = line.trim();
        let name = if let Some(rest) = line.strip_prefix('"') {
            rest.split_once("\", referenced from").map(|(name, _)| name)
        } else if let Some((_, rest)) = line.split_once("undefined symbol: ") {
            Some(rest.trim())
        } else if let Some((_, rest)) = line.split_once("undefined reference to `") {
            rest.split_once('\'').map(|(name, _)| name)
        } else {
            None
        };
        if let Some(name) = name {
            names.insert(name.strip_prefix(prefix).unwrap_or(name).to_owned());
        }
    }
    names
}

/// Whether `code` declares `name` itself, as a parameter or a variable:
/// a type before it, and after it what ends a declarator.
fn declares(code: &str, name: &str) -> bool {
    let identifier = |c: char| c.is_ascii_alphanumeric() || c == '_';
    code.match_indices(name).any(|(at, _)| {
        let before = code[..at].trim_end();
        let after = code[at + name.len()..].trim_start();
        !code[..at].ends_with(identifier)
            && !code[at + name.len()..].starts_with(identifier)
            && (before.ends_with(identifier) || before.ends_with('*'))
            && !before.ends_with("return")
            && after.starts_with(['=', ';', ',', ')', '['])
    })
}

/// Whether `code` mentions `name` as a whole identifier.
fn mentions(code: &str, name: &str) -> bool {
    code.match_indices(name).any(|(at, _)| {
        let identifier = |c: char| c.is_ascii_alphanumeric() || c == '_';
        !code[..at].ends_with(identifier) && !code[at + name.len()..].starts_with(identifier)
    })
}

/// Runs and compares every function of a unit: the printed code of each
/// batch compiled together, each function's trials in one process.
pub fn check(unit: &Unit, host: &Host, scratch: &Path) -> Vec<Checked> {
    check_cases(unit, &unit.cases, host, scratch, 1)
}

/// Runs and compares `cases`, functions of `unit`, their batches on
/// `workers` threads.
pub fn check_cases(
    unit: &Unit,
    cases: &[Case],
    host: &Host,
    scratch: &Path,
    workers: usize,
) -> Vec<Checked> {
    std::fs::create_dir_all(scratch)
        .unwrap_or_else(|error| panic!("{}: {error}", scratch.display()));
    let image = scratch.join("image.bin");
    let code: BTreeSet<u64> = unit
        .names
        .keys()
        .copied()
        .chain(unit.callees.values().map(|callee| callee.address))
        .collect();
    write_image(&unit.data, &code.into_iter().collect::<Vec<_>>(), &image);
    let image_digest = digest(&unit.data);
    let indexed: Vec<(usize, &Case)> = cases.iter().enumerate().collect();
    let batches: Vec<&[(usize, &Case)]> = indexed.chunks(BATCH).collect();
    let checked = crate::common::in_parallel_on(workers, &batches, |batch| {
        let directory = scratch.join(format!("b{}", batch[0].0));
        std::fs::create_dir_all(&directory).expect("a batch directory");
        check_batch(unit, host, batch, &directory, &image, image_digest)
    });
    checked.into_iter().flatten().collect()
}

fn check_batch(
    unit: &Unit,
    host: &Host,
    batch: &[(usize, &Case)],
    scratch: &Path,
    image: &Path,
    image_digest: u64,
) -> Vec<Checked> {
    let sources: Vec<String> = batch
        .iter()
        .map(|(index, case)| translation_unit(case, *index))
        .collect();
    let entries: Vec<usize> = batch.iter().map(|(index, _)| *index).collect();
    let program_text = format!(
        "{}\n{}\n{}\n{}",
        sources.join("\n"),
        callee_unit(unit, &entries),
        host.header,
        include_str!("oracle/driver.c")
    );
    let flags = flags();
    let cache = cache::Cache::new(&program_text, &(image_digest, LEVEL), &flags);
    let mut built: Option<(Option<PathBuf>, BTreeMap<usize, String>)> = None;
    let failures: BTreeMap<usize, String> = cache.get_or_compute("oracle syntax", &(), || {
        built
            .get_or_insert_with(|| build(unit, host, batch, scratch))
            .1
            .clone()
    });
    let mut results = Vec::new();
    for (index, case) in batch {
        let mut result = Checked {
            label: case.label.clone(),
            address: case.address,
            verdict: Verdict::NotComparable(String::new()),
            trials: 0,
            canonical: BTreeMap::new(),
            skipped: BTreeMap::new(),
            coverage: (0, case.lifted.blocks.len()),
        };
        if let Some(message) = failures.get(index) {
            result.verdict = Verdict::NotComparable(message.clone());
            results.push(result);
            continue;
        }
        let trials = trials(case, &unit.rows, &unit.entry);
        let mut runs = Vec::new();
        let mut requests = String::new();
        for trial in &trials {
            let run = interpret(unit, &unit.data, case, trial, &trial.registers, Flip::None);
            // A trial the interpreter does not finish is not compared, so
            // the program does not run it.
            if matches!(run.outcome, Outcome::Unknown(_)) {
                runs.push((run, false, false, false));
                continue;
            }
            let mut others = trial.registers.clone();
            for register in &unit.others {
                if !others.iter().any(|(index, _)| index == register) {
                    others.push((
                        *register,
                        eval::hash(
                            crate::support::execution::OTHER_SEED + trial.seed,
                            0x1_0000 + u64::from(*register),
                        ),
                    ));
                }
            }
            let foreign = !same_run(
                case,
                &run,
                &interpret(unit, &unit.data, case, trial, &others, Flip::None),
            );
            let unwritten = !same_run(
                case,
                &run,
                &interpret(
                    unit,
                    &unit.framed,
                    case,
                    trial,
                    &trial.registers,
                    Flip::None,
                ),
            );
            if foreign || unwritten {
                runs.push((run, foreign, unwritten, false));
                continue;
            }
            write!(
                requests,
                "r {index:x} {:x} {:x}",
                trial.seed,
                trial.arguments.len()
            )
            .expect("writing to a String");
            for argument in &trial.arguments {
                write!(requests, " {argument:x}").expect("writing to a String");
            }
            // The run ends at a call the interpreter saw not return.
            let ends: BTreeSet<u64> = run
                .calls
                .iter()
                .filter(|call| call.at.is_some_and(|at| case.ends.contains(&at)))
                .filter_map(|call| call.target)
                .collect();
            write!(requests, " {:x}", ends.len()).expect("writing to a String");
            for target in &ends {
                write!(requests, " {target:x}").expect("writing to a String");
            }
            requests.push('\n');
            runs.push((run, foreign, unwritten, true));
        }
        let sent = runs.iter().filter(|(.., sent)| *sent).count();
        let (output, killed): (String, bool) = if sent == 0 {
            (String::new(), false)
        } else {
            cache.get_or_compute_if(
                "oracle run",
                &(index, &requests),
                || {
                    let program = built
                        .get_or_insert_with(|| build(unit, host, batch, scratch))
                        .0
                        .clone()
                        .expect("a program for a function that compiles");
                    run_program(&program, image, &requests)
                },
                |(output, killed): &(String, bool)| {
                    !killed && !output.lines().any(|line| line.starts_with("timeout"))
                },
            )
        };
        let c_runs = match parse(&output, sent) {
            // The runs a program killed for its time did not send ran past
            // their limit too.
            Ok(runs) if killed => runs
                .into_iter()
                .map(|run| match run.end.0.as_str() {
                    "stopped" => CRun {
                        end: ("timeout".to_owned(), 0),
                        ..run
                    },
                    _ => run,
                })
                .collect(),
            Ok(runs) => runs,
            Err(reason) => {
                result.verdict =
                    Verdict::NotComparable(format!("the program's records do not read: {reason}"));
                results.push(result);
                continue;
            }
        };
        let mut difference = None;
        let mut unknown = None;
        let mut covered: BTreeSet<u64> = BTreeSet::new();
        let unrun = CRun::default();
        let mut c_runs = c_runs.iter();
        for (trial, (run, foreign, unwritten, sent)) in trials.iter().zip(&runs) {
            let c_run = if *sent {
                c_runs.next().unwrap_or(&unrun)
            } else {
                &unrun
            };
            if *foreign {
                *result
                    .skipped
                    .entry("reads a register that is not a parameter".to_owned())
                    .or_default() += 1;
                continue;
            }
            // Frame memory only a callee could have written, or none.
            if *unwritten {
                *result
                    .skipped
                    .entry("reads frame memory nothing wrote".to_owned())
                    .or_default() += 1;
                continue;
            }
            let compared = compare(unit, case, trial, run, c_run);
            if !matches!(compared, Compared::Skip(_)) {
                covered.extend(&run.blocks);
            }
            match compared {
                Compared::Agree(canonical) => {
                    result.trials += 1;
                    for name in canonical {
                        *result.canonical.entry(name).or_default() += 1;
                    }
                }
                Compared::Skip(reason) => *result.skipped.entry(reason).or_default() += 1,
                Compared::Differ(ref detail) | Compared::Unknown(ref detail) => {
                    let arguments: Vec<String> =
                        trial.arguments.iter().map(|value| shown(*value)).collect();
                    let first = match compared {
                        Compared::Unknown(_) => &mut unknown,
                        _ => &mut difference,
                    };
                    first.get_or_insert(format!(
                        "trial {} ({}): {detail}",
                        trial.seed,
                        arguments.join(", ")
                    ));
                }
            }
        }
        result.coverage.0 = covered.len();
        result.verdict = match difference {
            Some(detail) => Verdict::Disagree { detail },
            None if unknown.is_some() => {
                Verdict::NotComparable(format!("{UNKNOWN}: {}", unknown.unwrap_or_default()))
            }
            None if result.trials > 0 => Verdict::Agree {
                trials: result.trials,
            },
            None => Verdict::NotComparable(
                result
                    .skipped
                    .iter()
                    .max_by_key(|(_, count)| **count)
                    .map_or_else(|| "no trial".to_owned(), |(reason, _)| reason.clone()),
            ),
        };
        results.push(result);
    }
    results
}

/// The counts of one set of binaries: N of M comparable functions agree,
/// of T discovered.
#[derive(Debug, Default, Clone)]
pub struct Counts {
    pub agree: usize,
    pub comparable: usize,
    pub discovered: usize,
}

impl Counts {
    fn add(&mut self, verdict: &Verdict) {
        self.discovered += 1;
        match verdict {
            Verdict::Agree { .. } => {
                self.agree += 1;
                self.comparable += 1;
            }
            Verdict::Disagree { .. } => self.comparable += 1,
            Verdict::NotComparable(_) => {}
        }
    }

    pub fn headline(&self) -> String {
        format!(
            "execution: {} of {} functions agree ({} comparable of {} discovered)",
            self.agree, self.comparable, self.comparable, self.discovered
        )
    }
}

/// Why a function whose bits above an unproved narrow type differ is not
/// compared.
const UNKNOWN: &str = "width not known";

/// The reason a function is not compared, without the compiler's message.
pub fn reason(text: &str) -> &str {
    text.split_once(": ").map_or(text, |(reason, _)| reason)
}

/// The report of a set of units: the headline, the counts of each fixture
/// group, the reasons functions are not compared, how often values counted
/// equal only once canonicalized, and every disagreement and printed
/// function that does not compile.
/// A unit, the verdicts settled before running, and those of its runs.
pub type UnitResults<'u> = (&'u Unit, Vec<(String, u64, Verdict)>, Vec<Checked>);

pub fn report(results: &[UnitResults<'_>]) -> (Counts, String) {
    let mut total = Counts::default();
    let mut groups: BTreeMap<&str, Counts> = BTreeMap::new();
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    let mut skipped: BTreeMap<String, usize> = BTreeMap::new();
    let mut canonical: BTreeMap<&str, usize> = BTreeMap::new();
    let mut disagreements = Vec::new();
    let mut uncompiled = Vec::new();
    let mut unknown = Vec::new();
    let mut trials = 0;
    let (mut entered, mut blocks) = (0, 0);
    for (unit, settled, checked) in results {
        let group = groups.entry(unit.group).or_default();
        let verdicts = settled
            .iter()
            .map(|(label, _, verdict)| (label, verdict))
            .chain(
                checked
                    .iter()
                    .map(|checked| (&checked.label, &checked.verdict)),
            );
        for (label, verdict) in verdicts {
            total.add(verdict);
            group.add(verdict);
            match verdict {
                Verdict::Disagree { detail } => disagreements.push(format!("{label}: {detail}")),
                Verdict::NotComparable(text) => {
                    *reasons.entry(reason(text).to_owned()).or_default() += 1;
                    if text.starts_with("the printed C does not compile") {
                        uncompiled.push(format!("{label}: {text}"));
                    } else if text.starts_with(UNKNOWN) {
                        unknown.push(format!("{label}: {text}"));
                    }
                }
                Verdict::Agree { .. } => {}
            }
        }
        for checked in checked {
            trials += checked.trials;
            if !matches!(checked.verdict, Verdict::NotComparable(_)) {
                entered += checked.coverage.0;
                blocks += checked.coverage.1;
            }
            for (name, count) in &checked.canonical {
                *canonical.entry(name).or_default() += count;
            }
            for (name, count) in &checked.skipped {
                *skipped.entry(name.clone()).or_default() += count;
            }
        }
    }
    let mut text = format!("{}\n", total.headline());
    writeln!(text, "trials compared: {trials}").expect("writing to a String");
    writeln!(
        text,
        "blocks the compared trials entered: {entered} of {blocks} in the functions compared"
    )
    .expect("writing to a String");
    text.push_str("\nby fixture group:\n");
    for (group, counts) in &groups {
        writeln!(
            text,
            "  {group}: {} of {} agree ({} discovered)",
            counts.agree, counts.comparable, counts.discovered
        )
        .expect("writing to a String");
    }
    text.push_str("\nnot comparable:\n");
    for (reason, count) in &reasons {
        writeln!(text, "  {reason}: {count}").expect("writing to a String");
    }
    text.push_str("\ntrials not compared:\n");
    for (reason, count) in &skipped {
        writeln!(text, "  {reason}: {count}").expect("writing to a String");
    }
    text.push_str("\nequal once canonicalized (trials):\n");
    for (name, count) in &canonical {
        writeln!(text, "  {name}: {count}").expect("writing to a String");
    }
    writeln!(text, "\ndisagree ({}):", disagreements.len()).expect("writing to a String");
    for line in &disagreements {
        writeln!(text, "  {line}").expect("writing to a String");
    }
    writeln!(
        text,
        "\nthe printed C does not compile ({}):",
        uncompiled.len()
    )
    .expect("writing to a String");
    for line in &uncompiled {
        writeln!(text, "  {line}").expect("writing to a String");
    }
    writeln!(text, "\n{UNKNOWN} ({}):", unknown.len()).expect("writing to a String");
    for line in &unknown {
        writeln!(text, "  {line}").expect("writing to a String");
    }
    (total, text)
}

/// The verdicts of the rewrite validation by fixture and function, as
/// `tests/validate.rs` writes them to `target/validate-verdicts.tsv`: the
/// fixtures validated, and every application checked as a whole; one
/// checked only by its statements was proved by them.
#[derive(Debug, Default)]
pub struct Rewrites {
    pub validated: BTreeSet<String>,
    pub verdicts: BTreeMap<(String, u64), BTreeMap<String, usize>>,
}

impl Rewrites {
    pub fn read(path: &Path) -> Option<Self> {
        let text = std::fs::read_to_string(path).ok()?;
        let mut rewrites = Self::default();
        for line in text.lines() {
            let fields: Vec<&str> = line.split('\t').collect();
            let [tag, function, _, _, verdict] = fields[..] else {
                continue;
            };
            if verdict == "validated" {
                rewrites.validated.insert(tag.to_owned());
                continue;
            }
            let Some(function) = function
                .strip_prefix("0x")
                .and_then(|hex| u64::from_str_radix(hex, 16).ok())
            else {
                continue;
            };
            *rewrites
                .verdicts
                .entry((tag.to_owned(), function))
                .or_default()
                .entry(verdict.to_owned())
                .or_default() += 1;
        }
        Some(rewrites)
    }

    /// Whether every rewrite of the function was proved, and whether one
    /// was refuted; None where its fixture was not validated.
    fn of(&self, tag: &str, function: u64) -> Option<(bool, bool, String)> {
        if !self.validated.contains(tag) {
            return None;
        }
        let verdicts = self.verdicts.get(&(tag.to_owned(), function));
        let count = |name: &str| verdicts.and_then(|map| map.get(name)).copied().unwrap_or(0);
        let all = count("not proved") + count("undecided") + count("unchecked") == 0;
        let shown = format!(
            "{} proved, {} not proved, {} undecided, {} unchecked",
            count("proved"),
            count("not proved"),
            count("undecided"),
            count("unchecked")
        );
        Some((all, count("not proved") > 0, shown))
    }
}

/// One row per function, joining the execution verdict with the rewrite
/// validation, and the summary lines that read the two together.
pub fn correctness(results: &[UnitResults<'_>], rewrites: Option<&Rewrites>) -> (String, String) {
    let mut table = String::from("fixture\taddress\tname\tlift\tsmt\texec\ttrials\tblocks\n");
    let (mut validated, mut proved, mut refuted, mut both) = (0, 0, 0, 0);
    let mut rendering = Vec::new();
    let mut unobserved = Vec::new();
    let mut counts = Counts::default();
    for (unit, settled, checked) in results {
        let tag = unit.path.to_string_lossy();
        let rows = settled
            .iter()
            .map(|(label, address, verdict)| (label, *address, verdict, 0, None))
            .chain(checked.iter().map(|checked| {
                (
                    &checked.label,
                    checked.address,
                    &checked.verdict,
                    checked.trials,
                    Some(checked.coverage),
                )
            }));
        for (label, address, verdict, trials, coverage) in rows {
            counts.add(verdict);
            let name = label.rsplit(' ').next().unwrap_or("-");
            let lift = unit
                .unsupported
                .get(&address)
                .map_or_else(|| "-".to_owned(), ToString::to_string);
            let smt = rewrites.and_then(|rewrites| rewrites.of(&tag, address));
            let exec = match verdict {
                Verdict::Agree { .. } => "agree".to_owned(),
                Verdict::Disagree { .. } => "disagree".to_owned(),
                Verdict::NotComparable(text) => reason(text).to_owned(),
            };
            writeln!(
                table,
                "{tag}\t0x{address:x}\t{name}\t{lift}\t{}\t{exec}\t{trials}\t{}",
                smt.as_ref()
                    .map_or("not run", |(_, _, shown)| shown.as_str()),
                coverage.map_or_else(
                    || "-".to_owned(),
                    |(entered, all)| format!("{entered}/{all}")
                )
            )
            .expect("writing to a String");
            if let Some((all, wrong, _)) = &smt {
                validated += 1;
                proved += usize::from(*all);
                refuted += usize::from(*wrong);
                let agree = matches!(verdict, Verdict::Agree { .. });
                both += usize::from(*all && agree);
                if *all && matches!(verdict, Verdict::Disagree { .. }) {
                    rendering.push(label.clone());
                }
                if *wrong && agree {
                    unobserved.push(label.clone());
                }
            }
        }
    }
    let mut summary = format!("{}\n", counts.headline());
    if rewrites.is_some() {
        writeln!(
            summary,
            "rewrites:  {proved} of {validated} functions have every rewrite proved ({refuted} with a refuted rewrite)\nboth:      {both} functions agree in execution and have every rewrite proved"
        )
        .expect("writing to a String");
        writeln!(
            summary,
            "\ndisagree with every rewrite proved, pointing at rendering or at the lifting and IR semantics the passes share ({}):",
            rendering.len()
        )
        .expect("writing to a String");
        for label in &rendering {
            writeln!(summary, "  {label}").expect("writing to a String");
        }
        writeln!(
            summary,
            "\nproved wrong, not observed: agree with a refuted rewrite ({}):",
            unobserved.len()
        )
        .expect("writing to a String");
        for label in &unobserved {
            writeln!(summary, "  {label}").expect("writing to a String");
        }
    } else {
        summary.push_str("rewrites:  not run (no target/validate-verdicts.tsv)\n");
    }
    (table, summary)
}
