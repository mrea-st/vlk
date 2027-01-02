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
use vlk_arch::arch::RegisterIndex;

use vlk::eval::{self, Data, DataRange, Outcome, trials};
use vlk::ir::{Call, Expr, FunctionIr, Operation, Stmt, StmtKind};
use vlk::service::Binary;
use vlk::target::{Format, Isa};
use vlk::types::abi::{LayoutKind, TypeLayout};
use vlk::types::{
    AbiLocation, AbiPiece, CType, CallKind, Convention, Passing, RegisterClass, ValueAbi,
};
use vlk_arch::arch::DataModel;

mod interface;

use crate::support::execution::{bound_globals, compiler, region_start, replace_c_identifier};
use interface::{Declaration, Program, Returned, places};

/// The bounds every integer parameter takes once, beside the hashed trials.
pub const BOUNDARIES: u64 = 5;
/// How many further trials a variadic function gets, whose integers count up
/// from 2: they may say how many arguments follow.
const COUNTS: u64 = 6;
/// How many of the first trials run again with memory full of addresses, where the binary's
/// are of 64 bits: any other bytes are none that can be followed.
const LINKED_TRIALS: u64 = 3;
/// How many arguments a variadic function gets past those it names.
const FURTHER: usize = 12;
/// Where the imports are bound: each slot holds an address here, where
/// nothing is mapped, so a call through it faults into the recorder.
fn imports(isa: Isa) -> u64 {
    if isa == Isa::I386 {
        0x4000_0000
    } else {
        0x4000_0000_0000
    }
}
/// The most bytes of a string argument either side reads.
pub const STRING: usize = 256;
/// Where the structures passed by address lie, each on its own pages.
fn objects_place(isa: Isa) -> Range<u64> {
    let region = region_start(isa);
    region + 0x10_0000..region + 0x20_0000
}
const OBJECT_SPAN: u64 = 0x1_0000;
/// Where a structure the function returns ends up on both sides.
fn result_place(isa: Isa) -> u64 {
    region_start(isa) + 0x20_0000
}
/// The most words of arguments the driver takes.
const WORDS: usize = 256;
pub const LEVEL: &str = "-O1";
pub const BATCH: usize = 24;

/// What a host needs to catch calls: its register access, and the prefix
/// of its symbols in the messages of its linker.
pub struct Host {
    pub header: &'static str,
    pub prefix: &'static str,
    /// What the compiler needs to build for it.
    pub flags: &'static [&'static str],
}

/// What runs the printed code of a binary for `isa`: code of the host's own,
/// or for i386 that of an x86-64 host as well.
pub fn host(isa: Isa) -> Option<Host> {
    if isa == Isa::I386 {
        return builds_i386().then_some(Host {
            header: include_str!("oracle/linux_i386.h"),
            prefix: "",
            flags: &["-m32"],
        });
    }
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        Some(Host {
            header: include_str!("oracle/macos_aarch64.h"),
            prefix: "_",
            flags: &[],
        })
    } else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
        Some(Host {
            header: include_str!("oracle/macos_x86_64.h"),
            prefix: "_",
            flags: &[],
        })
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        Some(Host {
            header: include_str!("oracle/linux_x86_64.h"),
            prefix: "",
            flags: &[],
        })
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        Some(Host {
            header: include_str!("oracle/linux_aarch64.h"),
            prefix: "",
            flags: &[],
        })
    } else {
        None
    }
}

/// Whether the compiler links 32-bit programs, for which it needs a C
/// library of that width.
fn builds_i386() -> bool {
    static BUILDS: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *BUILDS.get_or_init(|| {
        if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            return false;
        }
        let scratch = crate::support::execution::scratch_dir("execution-i386");
        std::fs::write(
            scratch.join("main.c"),
            "#include <stdio.h>\nint main(void) { return puts(\"\") < 0; }\n",
        )
        .expect("writing a program");
        clang(&scratch, &["-m32", "-o", "main", "main.c"])
            .status
            .success()
    })
}

/// How the program compiled from the printed code of a binary for `isa`
/// passes arguments.
fn host_convention(isa: Isa) -> Convention {
    if isa == Isa::I386 {
        Convention::Cdecl
    } else if cfg!(target_arch = "x86_64") {
        Convention::SysV
    } else if cfg!(target_os = "macos") {
        Convention::AppleArm64
    } else {
        Convention::Aapcs64
    }
}

/// The bytes of a word of the stack: what a call to a function of an x86
/// convention with 32-bit addresses pushes, and else 8. No other binary of
/// 32 bits is run.
fn stack_word(convention: Convention) -> u8 {
    if convention.pushed_by_call() == 4 {
        4
    } else {
        8
    }
}

/// Whether the further arguments of a variadic call are one sequence of
/// words whatever they are, and not the floats in one of their own.
fn one_sequence(convention: Convention) -> bool {
    matches!(
        convention,
        Convention::AppleArm64 | Convention::Win64 | Convention::Cdecl
    )
}

/// The callees that return a structure at an address the binary's call
/// passes in a register of its own, by address, where the host's call passes
/// that address as its first argument: such a structure is larger than
/// System V x86-64 returns in registers.
fn result_addresses(ir: &FunctionIr) -> BTreeSet<u64> {
    let Some(register) = ir
        .declaration
        .convention
        .indirect_result()
        .filter(|_| host_convention(ir.isa).indirect_result().is_none())
    else {
        return BTreeSet::new();
    };
    ir.calls
        .callees
        .iter()
        .flat_map(|(address, callee)| {
            [&callee.composite, &callee.signature]
                .into_iter()
                .flatten()
                .map(move |signature| (address, signature))
        })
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

/// Whether the code reads a third float of what the message `stmt` returns.
fn returns_three_floats(stmt: &Stmt) -> bool {
    let message = stmt.call().filter(|call| call.message.is_some());
    message.is_some_and(|call| {
        let further = call.convention.float_results().iter().skip(2);
        let read = |register: &RegisterIndex| {
            let output = (call.outputs.iter()).find(|output| output.register == *register);
            output.is_some_and(|output| output.dest.index != *register)
        };
        further.into_iter().any(read)
    })
}

/// The variables of `ir` that hold floats: what comes in a float register, and what an
/// operation on floats gives.
fn floating(ir: &FunctionIr) -> BTreeSet<RegisterIndex> {
    let convention = ir.declaration.convention;
    let mut floating: BTreeSet<RegisterIndex> =
        convention.float_arguments().iter().copied().collect();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Assign { dest, value } if is_floating(value, &floating) => {
                floating.insert(dest.index);
            }
            StmtKind::Call(call) => floating.extend(
                (call.outputs.iter())
                    .filter(|output| convention.float_results().contains(&output.register))
                    .map(|output| output.dest.index),
            ),
            _ => {}
        }
    }
    floating
}

fn is_floating(value: &Expr, floating: &BTreeSet<RegisterIndex>) -> bool {
    match value {
        Expr::Reg { index, .. } => floating.contains(index),
        Expr::Apply { op, .. } => op.result_precision().is_some(),
        _ => false,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Integer { bits: u32, signed: bool },
    Pointer,
    Float { bits: u32 },
}

impl Kind {
    fn of(ty: &CType, model: DataModel) -> Option<Self> {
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
            _ => ty.integer_in(model)?,
        };
        Some(Self::Integer { bits, signed })
    }

    fn bits(self) -> u32 {
        match self {
            Self::Integer { bits, .. } | Self::Float { bits } => bits,
            Self::Pointer => 64,
        }
    }

    /// The bits it takes where `convention` passes it.
    fn width(self, convention: Convention) -> u32 {
        match self {
            Self::Pointer => 8 * u32::from(stack_word(convention)),
            _ => self.bits(),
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

/// What the places of arguments hold that a call of the printed code does
/// not pass: an address the driver can map, as one read as a string is.
const UNPASSED: u64 = 0x5ead_beef_5a58;

/// Whether `value`, of which `bits` are read, is what a place holds that a call does not pass.
/// The lowest byte alone may be that of an address.
pub fn unpassed(value: u64, bits: u32) -> bool {
    (value ^ UNPASSED) & mask(bits.max(32)) == 0
}

/// The words of the stack a call on i386 is recorded with, where every
/// argument is.
const STACK_WORDS: usize = 16;

/// `ir`, a function as the compiler reads it before it optimizes, with every
/// call through a pointer passing `UNPASSED` past its own arguments: in each
/// register the driver records and in as many words of the stack. All calls
/// that leave the printed code go through pointers, and what they reach takes
/// no notice of further arguments.
fn with_unpassed(ir: &str, isa: Isa) -> String {
    let further = if isa == Isa::I386 {
        vec![format!("i32 {}", UNPASSED as u32); STACK_WORDS]
    } else {
        [
            vec![format!("double 0x{UNPASSED:016X}"); 8],
            vec![format!("i64 {UNPASSED}"); 16],
        ]
        .concat()
    }
    .join(", ");
    let mut out = String::with_capacity(ir.len());
    for line in ir.lines() {
        match last_argument(line) {
            Some(end) => {
                out.push_str(&line[..end]);
                if !line[..end].ends_with('(') {
                    out.push_str(", ");
                }
                out.push_str(&further);
                out.push_str(&line[end..]);
            }
            None => out.push_str(line),
        }
        out.push('\n');
    }
    out
}

/// Where the arguments end of the call through a pointer that `line` is.
fn last_argument(line: &str) -> Option<usize> {
    let call = line.trim_start();
    let call = match call.strip_prefix('%') {
        Some(result) => result.split_once(" = ")?.1,
        None => call,
    };
    let call = call.strip_prefix("call ")?;
    let start = line.len() - call.len();
    let (mut depth, mut quoted, mut through) = (0, false, false);
    for (at, c) in call.char_indices() {
        match c {
            '"' => quoted = !quoted,
            _ if quoted => {}
            '(' | '[' | '{' | '<' => {
                if depth == 0 && c == '(' {
                    let callee = call[..at].rsplit(' ').next().unwrap_or_default();
                    through = callee.starts_with('%');
                }
                depth += 1;
            }
            ')' | ']' | '}' | '>' => {
                depth -= 1;
                if depth == 0 && through {
                    return Some(start + at);
                }
            }
            // A function of the unit or the C library, or assembly.
            '@' if depth == 0 => return None,
            _ => {}
        }
    }
    None
}

/// The shape of a call as the printed code makes it: the widths of its
/// integer arguments, and of its float ones when the IR names them.
#[derive(Debug, Clone, Default)]
pub struct Site {
    pub integers: Vec<u32>,
    /// Which integer arguments vlk finds undefined at the call.
    pub undefined: Vec<bool>,
    /// Which are 0, as vlk passes for what the call leaves unset and the callee ignores.
    pub zero: Vec<bool>,
    /// The registers whose value on entry each may still be, of those vlk finds unset there.
    pub entered: Vec<BTreeSet<RegisterIndex>>,
    pub floats: Option<Vec<u32>>,
    /// How many arguments the selector of a message names that passes further ones.
    pub named: Option<usize>,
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
    /// Whether what its declaration returns fits in one register.
    pub one_word: bool,
}

/// The widths of the integers a declaration outside the printed code gives
/// a function, 64 where it gives none: its parameters, and what it returns.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Widths {
    pub params: Vec<u32>,
    pub ret: Option<u32>,
    /// Whether what it returns fits in one register.
    pub one_word: bool,
}

fn one_word(ty: &CType, model: DataModel, isa: Isa) -> bool {
    match Kind::of(ty, model) {
        Some(Kind::Integer { bits, .. }) => bits <= 8 * u32::from(vlk::arch::pointer_bytes(isa)),
        Some(Kind::Pointer) => true,
        Some(Kind::Float { .. }) | None => false,
    }
}

/// How much of the register a function returning `ty` leaves its result
/// in it defines: nothing where it returns nothing.
fn returned_bits(ty: &CType, model: DataModel) -> Option<u32> {
    match Kind::of(ty, model) {
        _ if *ty == CType::Void => Some(0),
        Some(Kind::Integer { bits, .. }) => Some(bits),
        _ => None,
    }
}

/// What the debug information or the mangled name of a function declares.
fn declared_widths(image: &vlk::loader::Image, address: u64, name: &str) -> Widths {
    let model = DataModel::of(image.isa, image.format);
    let bits = |ty: &CType| match Kind::of(ty, model) {
        Some(Kind::Integer { bits, .. }) => bits,
        _ => 64,
    };
    if let Some(types) = vlk::loader::dwarf::function_types(image, address)
        && types.param_aggregate_sizes.iter().all(Option::is_none)
        && types.ret_aggregate_size.is_none()
        && !types.params.iter().any(|(_, ty)| {
            ty.as_ref()
                .is_none_or(|ty| matches!(Kind::of(ty, model), None | Some(Kind::Float { .. })))
        })
    {
        return Widths {
            params: types
                .params
                .iter()
                .map(|(_, ty)| ty.as_ref().map_or(64, bits))
                .collect(),
            ret: types.ret.as_ref().map(bits),
            one_word: types
                .ret
                .as_ref()
                .is_some_and(|ty| one_word(ty, model, image.isa)),
        };
    }
    Widths {
        params: mangled_widths(name),
        ..Widths::default()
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

/// A structure or union passed or returned by value.
#[derive(Debug, Clone)]
pub struct Object {
    /// Its type as the printed code names it.
    pub ty: String,
    pub layout: Option<TypeLayout>,
    pub abi: ValueAbi,
}

impl Object {
    fn words(&self) -> usize {
        self.abi.size.div_ceil(8) as usize
    }

    /// The bits of the byte at `offset` that are no padding.
    fn defined(&self, offset: u64) -> u8 {
        (0..8)
            .filter(|bit| {
                let at = offset * 8 + bit;
                self.abi
                    .defined_bits
                    .iter()
                    .any(|(start, count)| (*start..start + count).contains(&at))
            })
            .fold(0, |mask, bit| mask | 1 << bit)
    }
}

/// How the program passes each argument, in the order of the printed
/// parameters.
#[derive(Debug, Clone)]
pub enum Argument {
    /// The next of the case's register parameters.
    Register,
    /// A scalar at this offset from the stack pointer on entry.
    Stack {
        offset: i64,
        kind: Kind,
        ty: String,
    },
    Object(Object),
}

impl Argument {
    fn words(&self) -> usize {
        match self {
            Self::Register | Self::Stack { .. } => 1,
            Self::Object(object) => object.words(),
        }
    }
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
    pub params: Vec<(RegisterIndex, Kind)>,
    /// Which parameters a declaration outside the printed code makes as
    /// narrow as the printed one.
    pub proved: Vec<bool>,
    pub arguments: Vec<Argument>,
    /// How many further arguments the printed definition takes, which the
    /// machine code does not know of.
    pub unknown: usize,
    /// The arguments past those a variadic function names, and where the
    /// binary's callers leave them.
    pub further: Vec<(Kind, AbiLocation)>,
    pub ret: Option<Kind>,
    /// How many bits of its result its declaration or a caller of it
    /// says count, where one does.
    pub ret_bits: Option<u32>,
    /// The structure it returns, which both sides leave at `result_place`.
    pub result: Option<Object>,
    /// The printed code with its definition named `vlk_function`.
    pub code: String,
    /// The callees it names, by the address their calls go to.
    pub callees: BTreeMap<String, u64>,
    /// The parameters the printed code declares for each callee it names,
    /// by address.
    pub declared: BTreeMap<u64, Declared>,
    /// The callees the host passes the address of their result first.
    pub result_addresses: BTreeSet<u64>,
    /// The bytes of the float each callee returns on the x87 stack.
    pub x87_results: BTreeMap<u64, u8>,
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
/// Begins the reason of a function whose printed C the compiler rejects.
pub const UNCOMPILED: &str = "the printed C does not compile";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    Agree { trials: usize },
    Disagree { detail: String },
    NotComparable(String),
}

pub struct Unit {
    pub path: PathBuf,
    pub isa: Isa,
    pub eval_convention: eval::Convention<'static>,
    /// The hashed argument registers of each trial, and those the
    /// convention sets on entry.
    pub rows: Vec<Vec<(RegisterIndex, u64)>>,
    pub entry: Vec<(RegisterIndex, u64)>,
    /// The machine registers no parameter takes, which a second run sets
    /// to other values.
    pub others: Vec<RegisterIndex>,
    pub group: &'static str,
    pub convention: Convention,
    /// Whether the binary passes the further arguments of a variadic call
    /// on the stack whatever registers remain.
    pub further_on_stack: bool,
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
    /// What its functions take and return, by sources outside the analysis.
    pub program: Program,
}

impl Unit {
    fn callee_at(&self, address: u64) -> Option<&Callee> {
        self.callees.get(self.names.get(&address)?)
    }

    /// The integer `call` passes at `position`, in a register or on the stack,
    /// to a callee that names the first `named` of its arguments.
    fn passed(&self, call: &IrCall, named: Option<usize>, position: usize) -> Option<u64> {
        let word = match named {
            Some(named) if self.further_on_stack && position >= named => Some(position - named),
            _ => position.checked_sub(call.integers.len()),
        };
        match word {
            Some(word) => call.stack.get(word).copied(),
            None => call.integers.get(position).copied(),
        }
    }

    /// Whether no declaration of `target` has an integer parameter at `position`, and its
    /// machine code is seen not to read one there.
    fn ignored(&self, target: Option<u64>, position: usize) -> bool {
        let register = self.convention.arguments().get(position);
        target.zip(register).is_some_and(|(target, register)| {
            self.callee_at(target)
                .is_none_or(|callee| callee.widths.len() <= position)
                && self.program.has_code(target)
                && !self
                    .program
                    .reads(target, &self.data)
                    .registers
                    .contains_key(register)
        })
    }

    /// How much of the integer argument at `position` the printed definition
    /// of `target` takes. Whether the machine code reads no more is for the
    /// comparison of that function to tell.
    pub fn printed_bits(&self, target: Option<u64>, position: usize) -> Option<u32> {
        let register = self.convention.arguments().get(position)?;
        let case = self
            .cases
            .iter()
            .find(|case| Some(case.address) == target)?;
        case.params
            .iter()
            .find(|(index, _)| index == register)
            .map(|(_, kind)| kind.bits().max(32))
    }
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
    let entry = eval::entry_stack(isa);
    let mut ranges = data.ranges().to_vec();
    ranges.push(DataRange {
        start: entry - FRAME,
        bytes: (entry - FRAME..entry)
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
        let model = DataModel::of(binary.image().isa, binary.image().format);
        let mut position = 0;
        for ty in &prototype.params {
            let on_stack = binary.image().isa == Isa::I386;
            let float = ty.is_sse_float();
            if !float && position < 32 && ty.to_string() == "const char *" {
                strings |= 1 << position;
            }
            position += match Kind::of(ty, model) {
                Some(kind) if on_stack => kind.width(Convention::Cdecl).div_ceil(32),
                _ if float && !on_stack => 0,
                _ => 1,
            };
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
    let model = DataModel::of(isa, image.format);
    let convention = Convention::of(isa, image.format, image.go);
    let further_on_stack = convention == Convention::AppleArm64;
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
    let excluded = if !matches!(isa, Isa::X86_64 | Isa::AArch64 | Isa::I386)
        || image.byte_order() == Some(object::Endianness::Big)
    {
        Some("an ISA whose word or byte order no host has")
    } else if isa == Isa::I386 && image.format != Format::Elf {
        Some("32-bit code that returns structures as the host does not")
    } else if image.go {
        Some("Go's internal convention (first version)")
    } else {
        None
    };
    if let Some(reason) = excluded {
        return Unit {
            path: label_path.to_owned(),
            isa,
            eval_convention: trials::convention(image),
            rows: Vec::new(),
            entry: Vec::new(),
            others: Vec::new(),
            group,
            convention,
            further_on_stack,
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
            program: Program::new(
                convention,
                BTreeMap::new(),
                BTreeMap::new(),
                Vec::new(),
                Vec::new(),
            ),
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
            one_word: false,
        });
    }
    let mut bound = BTreeMap::new();
    let slots: BTreeMap<u64, String> = symbols
        .import_slots
        .iter()
        .map(|(slot, name)| (*slot, vlk::types::sanitize(name)))
        .collect();
    for (index, (slot, name)) in slots.iter().enumerate() {
        let address = imports(isa) + 0x10 * index as u64;
        bound.insert(*slot, address);
        names.entry(address).or_insert_with(|| name.clone());
        callees.entry(name.clone()).or_insert(Callee {
            address,
            strings: 0,
            named: None,
            widths: Vec::new(),
            ret: None,
            one_word: false,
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
            one_word: false,
        });
    }
    let described = |prototype: &vlk::prototypes::Prototype| {
        (
            prototype.variadic,
            prototype.params.len(),
            Widths {
                params: prototype
                    .integer_params()
                    .map(|ty| Kind::of(ty, model).map_or(64, Kind::bits))
                    .collect(),
                ret: returned_bits(&prototype.ret, model),
                one_word: one_word(&prototype.ret, model, isa),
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
    let mut declarations: BTreeMap<u64, Declaration> = functions
        .iter()
        .map(|function| {
            let name = function.name.as_deref().unwrap_or("");
            let declared = Declaration::of_function(binary.image(), function.addr, name);
            (function.addr, declared)
        })
        .collect();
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
        // On the stack a wide or a float parameter moves those after it,
        // which the declaration tells and the integers alone do not.
        if convention != Convention::Cdecl {
            callee.widths = widths.params;
        }
        callee.ret = widths.ret;
        callee.one_word = widths.one_word;
        let declared = declarations.entry(callee.address).or_default();
        if *declared == Declaration::default()
            && let Some(prototype) = symbols
                .library_prototypes
                .iter()
                .find(|(library, _)| vlk::types::sanitize(library) == *name)
                .map(|(_, prototype)| prototype)
                .or_else(|| vlk::prototypes::for_image(name, binary.image()))
        {
            *declared = Declaration::of_prototype(prototype, model);
        }
    }
    let data = image_data(&binary, &bound);
    let image = binary.image();
    let constants = image.constant_sections.clone();
    let sizes = image.data_sizes.clone();
    let eval_convention = trials::convention(image);
    let rows: Vec<_> = (0..trials::TRIALS)
        .map(|trial| trials::registers(image, trial))
        .collect();
    let entry = trials::entry_state(image);
    let mut all_lifted: BTreeMap<u64, FunctionIr> = functions
        .iter()
        .filter_map(|function| {
            let lifted = vlk::analysis::lifted_ir(binary.program(), function).ok()?;
            Some((function.addr, lifted))
        })
        .collect();
    let program = Program::new(
        convention,
        all_lifted.clone(),
        declarations,
        rows.clone(),
        entry.clone(),
    );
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
        let lifted = all_lifted.remove(&function.addr);
        if let Some(lifted) = &lifted {
            let count = lifted
                .code
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .filter(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. }))
                .count();
            unsupported.insert(function.addr, count);
        }
        match case(
            &mut binary,
            function,
            lifted,
            &label,
            &callees,
            &program,
            &data,
        ) {
            Ok(case) => cases.push(case),
            Err(verdict) => settled.push((label, function.addr, verdict)),
        }
    }
    Unit {
        path: label_path.to_owned(),
        isa,
        eval_convention,
        rows,
        entry,
        others,
        group,
        convention,
        further_on_stack,
        framed: framed(&data, isa),
        data,
        constants,
        sizes,
        callees,
        names,
        unsupported,
        settled,
        cases,
        program,
    }
}

impl From<String> for Verdict {
    fn from(reason: String) -> Self {
        Self::NotComparable(reason)
    }
}

fn case(
    binary: &mut Binary,
    function: &vlk::loader::Function,
    lifted: Option<FunctionIr>,
    label: &str,
    callees: &BTreeMap<String, Callee>,
    program: &Program,
    data: &Data,
) -> Result<Case, Verdict> {
    const UNPRINTED: &str = "does not lift or print";
    let model = DataModel::of(binary.image().isa, binary.image().format);
    let Some(lifted) = lifted else {
        return Err(UNPRINTED.to_owned().into());
    };
    let Ok(analysis) = binary.analysis(function.addr, None) else {
        return Err(UNPRINTED.to_owned().into());
    };
    let optimized = analysis.ir.clone();
    if names_another_convention(&optimized, binary.image().format) {
        return Err(
            "follows another convention than the program's, or calls a function that does"
                .to_owned()
                .into(),
        );
    }
    let Ok(rendered) = binary.decompile_with_dependencies(function.addr, None) else {
        return Err(UNPRINTED.to_owned().into());
    };
    // An import stub prints no definition; its callers print the import.
    if !rendered.code.contains("/* vlk pseudo-C: ") {
        return Err("prints no definition".to_owned().into());
    }
    if !rendered.segment_bases.is_empty() {
        return Err("reads a segment base".to_owned().into());
    }
    let own = function_name(&rendered.code, function.addr)
        .ok_or_else(|| "the printed definition is not found".to_owned())?;
    let code = rename_definition(&rendered.code, &own)
        .ok_or_else(|| "the printed definition is not found".to_owned())?;
    // The types the printed definition gives its parameters.
    let mut printed = definition_parameters(&code).unwrap_or_default();
    let variadic = printed.pop_if(|ty| ty == "...").is_some();
    let signature = optimized
        .declaration
        .signature
        .as_ref()
        .filter(|signature| {
            signature.abi.as_ref().is_ok_and(|abi| {
                abi.arguments
                    .iter()
                    .chain(&abi.result)
                    .any(|value| value.aggregate)
            })
        })
        // One the printed definition does not take its parameters from
        // passes their registers.
        .filter(|signature| {
            !returns_several(&rendered.code)
                && printed.len() == signature.params.len()
                && signature.abi.as_ref().is_ok_and(|abi| {
                    abi.arguments
                        .iter()
                        .zip(&signature.params)
                        .zip(&printed)
                        .all(|((value, (_, ty)), printed)| {
                            !value.aggregate || *printed == ty.to_string()
                        })
                })
        });
    // The convention has nobody pass a piece of its callers what it takes from them.
    if !own_results(&lifted).is_empty() && rendered.code.contains(" on entry */") {
        return Err("reads a register that is not a parameter".to_owned().into());
    }
    let result = match signature {
        Some(signature) => declared_result(signature),
        None => several_results(&rendered.code, &optimized, &own_results(&lifted))
            .or_else(|| result_in_memory(&optimized)),
    };
    let result_register = match &result {
        Some(Object {
            abi:
                ValueAbi {
                    passing:
                        Passing::Indirect {
                            pointer: AbiLocation::Register(register),
                            ..
                        },
                    ..
                },
            ..
        }) if signature.is_none() => Some(*register),
        _ => None,
    };
    let ret = match signature.map_or(&optimized.declaration.ret_type, |signature| &signature.ret) {
        _ if result.is_some() => None,
        CType::Void => None,
        // The C standard has `main` return an `int`, whatever the machine
        // code leaves above it.
        _ if own == "main"
            && code
                .lines()
                .any(|line| line.starts_with("int vlk_function(")) =>
        {
            Kind::of(&CType::I32, model)
        }
        ty => match Kind::of(ty, model) {
            Some(kind) => Some(kind),
            None => return Err("returns a type the harness cannot read".to_owned().into()),
        },
    };
    let declared = program.declared.get(&function.addr);
    if let Some(declared) = declared.filter(|declared| declared.params.is_some())
        && declared.variadic != variadic
    {
        let takes = |further| if further { "further" } else { "no further" };
        return Err(Verdict::Disagree {
            detail: format!(
                "takes {} arguments where its declaration takes {}",
                takes(variadic),
                takes(declared.variadic)
            ),
        });
    }
    let ret_bits = returned_as_used(program, data, function.addr, ret, result.is_some())
        .map_err(|detail| Verdict::Disagree { detail })?;
    let types = vlk::loader::dwarf::function_types(binary.image(), function.addr);
    let (mut params, mut param_types, mut arguments) = (Vec::new(), Vec::new(), Vec::new());
    const UNPASSABLE: &str = "takes an argument the harness cannot pass";
    if let Some(signature) = signature {
        let Ok(abi) = &signature.abi else {
            unreachable!("filtered above");
        };
        for (position, ((_, ty), value)) in signature.params.iter().zip(&abi.arguments).enumerate()
        {
            if value.aggregate {
                let layout = types
                    .as_ref()
                    .and_then(|types| types.param_layouts.get(position)?.as_ref().ok())
                    .cloned();
                arguments.push(Argument::Object(Object {
                    ty: ty.to_string(),
                    layout,
                    abi: value.clone(),
                }));
                continue;
            }
            let (Some(kind), Passing::Direct(pieces)) = (Kind::of(ty, model), &value.passing)
            else {
                return Err(UNPASSABLE.to_owned().into());
            };
            match pieces.as_slice() {
                [
                    AbiPiece {
                        location: AbiLocation::Register(register),
                        ..
                    },
                ] => {
                    params.push((*register, kind));
                    param_types.push(ty.to_string());
                    arguments.push(Argument::Register);
                }
                [
                    AbiPiece {
                        location: AbiLocation::Stack(offset),
                        ..
                    },
                    ..,
                ] => {
                    arguments.push(Argument::Stack {
                        offset: *offset,
                        kind,
                        ty: ty.to_string(),
                    });
                }
                _ => return Err(UNPASSABLE.to_owned().into()),
            }
        }
    } else if let Some(kinds) = declared.and_then(|declared| declared.params.as_ref()) {
        if printed.len() != kinds.len() {
            return Err(Verdict::Disagree {
                detail: format!(
                    "takes {} parameters where its declaration has {}",
                    printed.len(),
                    kinds.len()
                ),
            });
        }
        let convention = if lifted.isa == Isa::I386 {
            lifted.declaration.convention
        } else {
            Convention::of(lifted.isa, binary.image().format, false)
        };
        let packed = convention == Convention::AppleArm64;
        let places = places(convention, packed, kinds);
        for ((place, kind), printed) in places.into_iter().zip(kinds).zip(&printed) {
            // A pointer the declaration calls an integer of its size points
            // where the harness has memory.
            let kind = match kind {
                Kind::Integer { bits, .. }
                    if *bits == Kind::Pointer.width(convention) && printed.ends_with('*') =>
                {
                    Kind::Pointer
                }
                kind => *kind,
            };
            let ty = match kind {
                Kind::Float { bits: 32 } => "float".to_owned(),
                Kind::Float { .. } => "double".to_owned(),
                _ if printed.is_empty() => "void *".to_owned(),
                _ => printed.clone(),
            };
            match place {
                AbiLocation::Register(register) => {
                    params.push((register, kind));
                    param_types.push(ty);
                    arguments.push(Argument::Register);
                }
                AbiLocation::Stack(offset) => {
                    arguments.push(Argument::Stack { offset, kind, ty });
                }
            }
        }
    } else {
        for param in &optimized.declaration.params {
            if Some(param.index) == result_register {
                continue;
            }
            let kind = Kind::of(&param.ty, model).ok_or_else(|| UNPASSABLE.to_owned())?;
            params.push((param.index, kind));
            param_types.push(param.ty.to_string());
        }
        // Those on the stack have their places among the register ones.
        let mut registers = 0;
        for position in 0..params.len() + optimized.declaration.stack_params.len() {
            let stacked = optimized
                .declaration
                .stack_params
                .iter()
                .find(|param| param.position == position);
            match stacked {
                Some(param) => arguments.push(Argument::Stack {
                    offset: param.offset,
                    kind: Kind::of(&param.ty, model)
                        .filter(|kind| kind.bits() <= 64)
                        .ok_or_else(|| UNPASSABLE.to_owned())?,
                    ty: param.ty.to_string(),
                }),
                None if registers < params.len() => {
                    registers += 1;
                    arguments.push(Argument::Register);
                }
                None => return Err(UNPASSABLE.to_owned().into()),
            }
        }
    }
    let objects = arguments
        .iter()
        .rposition(|argument| matches!(argument, Argument::Object(_)))
        .map_or(0, |last| last + 1);
    let further = if variadic {
        let mut registers = params.iter();
        let named = arguments
            .iter()
            .map(|argument| match argument {
                Argument::Register => registers.next().map(|(_, kind)| *kind),
                Argument::Stack { kind, .. } => Some(*kind),
                Argument::Object(_) => None,
            })
            .collect::<Option<Vec<Kind>>>()
            .ok_or_else(|| "takes further arguments after a structure".to_owned())?;
        further_arguments(
            &code,
            program.convention,
            host_convention(lifted.isa),
            named,
        )?
    } else {
        Vec::new()
    };
    if arguments.iter().map(Argument::words).sum::<usize>() + further.len() >= WORDS
        || objects_place(lifted.isa).start + objects as u64 * OBJECT_SPAN
            > objects_place(lifted.isa).end
        || arguments.iter().any(|argument| {
            matches!(argument, Argument::Object(object) if object.abi.size > OBJECT_SPAN)
        })
    {
        return Err("takes more arguments than the harness passes".to_owned().into());
    }

    let code = bound_globals(&code, &rendered.globals, 0);
    let unknown = printed.len().saturating_sub(arguments.len());
    if printed.len() >= arguments.len() {
        let mut registers = param_types.iter_mut();
        for (argument, printed) in arguments.iter_mut().zip(&printed) {
            let ty = match argument {
                Argument::Register => registers.next().expect("a type for each parameter"),
                Argument::Stack { ty, .. } => ty,
                Argument::Object(_) => continue,
            };
            // One declared as a float is converted, not read as other bits.
            if !printed.is_empty() && !matches!(ty.as_str(), "float" | "double") {
                ty.clone_from(printed);
            }
        }
    }
    let names = identifiers(&code);
    let inline: BTreeSet<&str> = rendered
        .inline_functions
        .iter()
        .map(|inline| inline.function.as_str())
        .filter(|name| !names.contains(&format!("__builtin_{name}")))
        .collect();
    let host = if cfg!(target_arch = "x86_64") && lifted.isa == Isa::I386 {
        Some(Isa::I386)
    } else if cfg!(target_arch = "x86_64") {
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
        return Err("prints inline assembly of an ISA the host does not run"
            .to_owned()
            .into());
    }
    if cfg!(all(target_os = "linux", target_arch = "aarch64")) && code.contains("_t)varargs") {
        return Err(
            "takes the address of a list, which is a structure on this host"
                .to_owned()
                .into(),
        );
    }
    let used: BTreeMap<String, u64> = names
        .iter()
        .filter_map(|name| {
            // A callee the image has no function for, as where the linker left
            // a symbol undefined, goes by its address alone.
            let address = callees.get(name).map(|callee| callee.address).or_else(|| {
                let address = name.strip_prefix("sub_")?;
                u64::from_str_radix(address, 16).ok()
            })?;
            Some((name.clone(), address))
        })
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
        return Err(
            "a substituted library function and a real call share a name"
                .to_owned()
                .into(),
        );
    }

    let x87_results = if lifted.isa == Isa::I386 {
        x87_results(&lifted, &optimized)?
    } else {
        BTreeMap::new()
    };
    let unset = unset_on_entry(&optimized);
    let entered = |arg: &Expr| match arg {
        Expr::Reg { index, .. } => unset.get(index).cloned().unwrap_or_default(),
        _ => BTreeSet::new(),
    };
    let floating = floating(&optimized);
    let mut sites = BTreeMap::new();
    for stmt in optimized.code.blocks.iter().flat_map(|block| &block.stmts) {
        if returns_three_floats(stmt) && host_convention(lifted.isa) == Convention::SysV {
            return Err("sends a message whose floats the host returns in memory"
                .to_owned()
                .into());
        }
        if let Some(at) = &stmt.at
            && let Some(Call {
                target,
                args: Some(args),
                floats_named,
                convention,
                message,
                ..
            }) = stmt.call()
        {
            let callee = target.and_then(|target| optimized.callee(target));
            let addressed = callee.is_some_and(|callee| callee.result_address)
                || optimized.called_composite(stmt).is_some_and(|signature| {
                    let abi = signature.abi.as_ref().ok();
                    let result = abi.and_then(|abi| abi.result.as_ref());
                    let pointer = result.map(|result| &result.passing);
                    matches!(pointer, Some(Passing::Indirect { pointer: AbiLocation::Register(register), .. })
                        if convention.indirect_result() == Some(*register))
                });
            let named = message.and_then(|message| {
                use vlk::prototypes::optional::{objects_up_to_null, takes_format};
                let selector = binary.image().objc_selectors.get(&message.selector?)?;
                let named = message.selector_position() + 1 + selector.matches(':').count();
                (takes_format(selector) || objects_up_to_null(selector)).then_some(named)
            });
            // The address of the result, passed last, is in a register no
            // argument takes.
            let args = &args[..args.len() - usize::from(addressed && !args.is_empty())];
            let library = target
                .and_then(|target| binary.image().functions.get(&target)?.name.as_deref())
                .and_then(|name| vlk::prototypes::for_image(name, binary.image()))
                .filter(|prototype| !prototype.variadic);
            let floats = convention.float_arguments();
            let types = callee.and_then(|callee| callee.arguments.as_ref());
            let is_float = |(position, arg): &(usize, &Expr)| {
                matches!(arg, Expr::Reg { index, .. } if floats.contains(index))
                    || types
                        .and_then(|types| types.get(*position))
                        .is_some_and(|ty| ty.precision().is_some())
            };
            // A constant has the width of its parameter, or that of the address or number.
            let width = |(position, arg): (usize, &Expr)| {
                let Expr::Const(value, _) = arg else {
                    return vlk::ir::semantics::width(arg).min(64);
                };
                let place = arg.place();
                if place.is_some_and(|place| binary.image().section_at(place).is_some()) {
                    return u32::from(vlk::arch::pointer_bits(lifted.isa));
                }
                let ty = types.and_then(|types| types.get(position));
                let given = ty.and_then(|ty| match ty.precision() {
                    Some(precision) => Some(u32::from(precision.bits())),
                    None => ty.integer().map(|(bits, _)| bits),
                });
                let word = u32::try_from(*value).is_ok()
                    || lifted.isa == Isa::I386 && i32::try_from(*value as i64).is_ok();
                given.unwrap_or(if word { 32 } else { 64 }).min(64)
            };
            let applies = |arg: &Expr, operation: Operation| matches!(arg, Expr::Apply { op, .. } if *op == operation);
            let undefined = |arg: &Expr| applies(arg, Operation::Undefined);
            let long_double = |arg: &Expr| applies(arg, Operation::LongDouble);
            if lifted.isa == Isa::I386 {
                // By the words of the stack, whatever the arguments are.
                let words = args.iter().enumerate().flat_map(|(position, arg)| {
                    let words = match width((position, arg)) {
                        _ if long_double(arg) => vec![32, 32, 16],
                        bits @ 33.. => vec![32, bits - 32],
                        bits => vec![bits],
                    };
                    words.into_iter().map(move |bits| (bits, undefined(arg)))
                });
                let (integers, undefined): (_, Vec<bool>) = words.unzip();
                sites.insert(
                    *at,
                    Site {
                        integers,
                        zero: vec![false; undefined.len()],
                        entered: Vec::new(),
                        undefined,
                        floats: None,
                        named,
                    },
                );
                continue;
            }
            let integers = if *floats_named {
                match library {
                    Some(prototype) => args.len().saturating_sub(prototype.floats()),
                    None => args
                        .iter()
                        .enumerate()
                        .take_while(|arg| !is_float(arg))
                        .count(),
                }
            } else {
                args.len()
            };
            let zero = |arg: &Expr| matches!(arg, Expr::Const(0, _));
            let positions: Vec<(usize, &Expr)> = args.iter().enumerate().collect();
            let doubles = optimized.calls.double_arguments.get(at);
            // A message passes them in the order its selector names them.
            let (mut integers, mut float_args): (Vec<_>, Vec<_>) = (positions.into_iter())
                .partition(|argument| match message {
                    Some(_) if *floats_named => {
                        !is_float(argument)
                            && !is_floating(argument.1, &floating)
                            && !doubles.is_some_and(|doubles| doubles.contains(&argument.0))
                    }
                    _ => argument.0 < integers,
                });
            // No integer register takes one, and what follows it on the stack is not placed.
            if args.iter().any(long_double) {
                integers.retain(|(_, arg)| !long_double(arg));
                integers.truncate(convention.arguments().len());
                float_args.retain(|(_, arg)| !long_double(arg));
            }
            sites.insert(
                *at,
                Site {
                    undefined: integers.iter().map(|(_, arg)| undefined(arg)).collect(),
                    zero: integers.iter().map(|(_, arg)| zero(arg)).collect(),
                    entered: integers.iter().map(|(_, arg)| entered(arg)).collect(),
                    integers: integers.into_iter().map(width).collect(),
                    floats: floats_named.then(|| float_args.into_iter().map(width).collect()),
                    named,
                },
            );
        }
    }

    let mut lifted = lifted;
    let convention = Convention::of(lifted.isa, binary.image().format, false);
    if let Some(kind) = ret {
        // A float comes back in the first register that passes one, where
        // the convention returns it in a register at all.
        let returned = match (kind, convention) {
            (Kind::Float { .. }, Convention::Cdecl) => None,
            (Kind::Float { .. }, _) => Some(Expr::reg(
                convention
                    .float_arguments()
                    .first()
                    .copied()
                    .filter(|register| convention.results().contains(register))
                    .ok_or_else(|| {
                        "returns a float in no register the convention names".to_owned()
                    })?,
                64,
            )),
            (kind, _) => {
                let own = own_results(&lifted);
                let results = if own.is_empty() {
                    convention.results()
                } else {
                    &own
                };
                let [low, further @ ..] = results else {
                    return Err("returns a value in no register the convention names"
                        .to_owned()
                        .into());
                };
                Some(match further {
                    // The halves of a wide integer.
                    [high, ..]
                        if kind.width(convention) > 8 * u32::from(stack_word(convention)) =>
                    {
                        Expr::bin(
                            vlk::ir::BinOp::Or,
                            Expr::bin(
                                vlk::ir::BinOp::And,
                                Expr::reg(*low, 64),
                                Expr::number(mask(32)),
                            ),
                            Expr::bin(vlk::ir::BinOp::Shl, Expr::reg(*high, 64), Expr::number(32)),
                        )
                    }
                    _ => Expr::reg(*low, 8 * stack_word(convention)),
                })
            }
        };
        for stmt in lifted
            .code
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.stmts)
        {
            if let StmtKind::Ret { value, .. } = &mut stmt.kind {
                match &returned {
                    Some(returned) => value.clone_from(returned),
                    // The lifter reads the float off the x87 stack.
                    None if matches!(value, Expr::Reg { .. }) => {
                        return Err("returns a float the lifter does not find".to_owned().into());
                    }
                    None => {}
                }
            }
        }
    }
    if let Some(Object {
        abi: ValueAbi {
            passing: Passing::Direct(pieces),
            ..
        },
        ..
    }) = &result
    {
        if lifted.isa == Isa::I386 {
            return Err("returns several registers of 32 bits".to_owned().into());
        }
        store_result(&mut lifted, pieces)?;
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
            !matches!(kind, Kind::Float { .. })
                && (signature.is_some() || integers.next() == Some(&kind.bits()))
        })
        .collect();
    // The lifter ends a call that does not return with a trap.
    let ends = lifted
        .code
        .blocks
        .iter()
        .flat_map(|block| block.stmts.windows(2))
        .filter_map(|pair| match pair {
            [
                Stmt {
                    at: Some(at),
                    kind: StmtKind::Call(_),
                },
                Stmt {
                    kind: StmtKind::Trap(_),
                    ..
                },
            ] => Some(*at),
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
        arguments,
        unknown,
        further,
        ret,
        ret_bits,
        result,
        narrow_returns: used
            .iter()
            .filter_map(|(name, address)| {
                let proved = callees.get(name).and_then(|callee| callee.ret);
                let bits = match declaration(&code, name, optimized.isa) {
                    Some(declared) => declared.ret?,
                    None => vlk::prototypes::for_image(name, binary.image())
                        .and_then(|prototype| returned_bits(&prototype.ret, model))?,
                };
                (bits < 64).then_some((*address, (bits, proved == Some(bits))))
            })
            .collect(),
        declared: used
            .iter()
            .filter_map(|(name, address)| {
                Some((*address, declaration(&code, name, optimized.isa)?))
            })
            .collect(),
        result_addresses: result_addresses(&optimized),
        x87_results,
        code,
        callees: used,
        objects,
        param_types,
        ret_type: optimized.declaration.ret_type.to_string(),
    })
}

/// Whether `ir`, x86-64 code, or a function it calls follows the convention of the other
/// platforms: arguments and results are placed and read as the program's own has them.
fn names_another_convention(ir: &FunctionIr, format: Format) -> bool {
    let another = |convention: Convention| {
        matches!(convention, Convention::SysV | Convention::Win64)
            && convention != Convention::of(ir.isa, format, false)
    };
    let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let mut calls = stmts.filter_map(vlk::ir::Stmt::call);
    another(ir.declaration.convention) || calls.any(|call| another(call.convention))
}

/// The bytes of the float each call of `lifted`, i386 code, returns on the
/// x87 stack, by the callee's address; or why its calls are not run.
fn x87_results(lifted: &FunctionIr, optimized: &FunctionIr) -> Result<BTreeMap<u64, u8>, String> {
    let mut results = BTreeMap::new();
    let calls = [lifted, optimized]
        .into_iter()
        .flat_map(|ir| &ir.code.blocks)
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Call(call) => Some(call),
            _ => None,
        });
    for call in calls {
        if call.convention != Convention::Cdecl {
            return Err("calls a function of another convention than C's".to_owned());
        }
        let float = Convention::Cdecl.float_result();
        let result = call
            .outputs
            .iter()
            .find(|output| Some(output.register) == float);
        match (result, call.target) {
            (Some(result), Some(target)) => {
                results.insert(target, result.dest.width / 8);
            }
            (Some(_), None) => {
                return Err("calls a function that returns a float through a pointer".to_owned());
            }
            (None, _) => {}
        }
    }
    Ok(results)
}

/// The arguments to pass a variadic function past those it names, of the
/// classes `code` reads, and where `convention` leaves them.
fn further_arguments(
    code: &str,
    convention: Convention,
    host: Convention,
    mut named: Vec<Kind>,
) -> Result<Vec<(Kind, AbiLocation)>, String> {
    let read: BTreeSet<&str> = code
        .split("va_arg(")
        .skip(1)
        .filter_map(|rest| Some(rest.split_once(')')?.0.split_once(", ")?.1))
        .collect();
    // One as wide as a pointer may be one.
    let bits = 8 * u32::from(stack_word(convention));
    let pointer = |ty: &str| ty.ends_with('*') || bits == 64 && ty == "long long";
    let integer = if read.iter().any(|ty| pointer(ty)) {
        Kind::Pointer
    } else {
        Kind::Integer {
            bits,
            signed: false,
        }
    };
    let double = Kind::Float { bits: 64 };
    // Some conventions pass all of them in one sequence of words, others
    // the floats in one of their own.
    let words = one_sequence(convention);
    let kinds = match (
        read.contains("double"),
        read.iter().any(|ty| *ty != "double"),
    ) {
        (true, true) if words != one_sequence(host) => {
            return Err("takes further arguments in an order the host does not keep".to_owned());
        }
        (true, true) if !words => {
            let floats = named
                .iter()
                .filter(|kind| matches!(kind, Kind::Float { .. }))
                .count();
            let integers = named.len() - floats;
            let count = convention
                .arguments()
                .len()
                .min(host.arguments().len())
                .saturating_sub(integers)
                .min(convention.float_arguments().len().saturating_sub(floats));
            [integer, double].repeat(count)
        }
        (true, false) => vec![double; FURTHER],
        _ => vec![integer; FURTHER],
    };
    let first = named.len();
    let places = if convention == Convention::AppleArm64 {
        let end = places(convention, true, &named)
            .into_iter()
            .zip(&named)
            .filter_map(|(place, kind)| match place {
                AbiLocation::Stack(offset) => Some(offset + i64::from(kind.bits() / 8)),
                AbiLocation::Register(_) => None,
            })
            .max()
            .unwrap_or(0);
        (0..kinds.len() as i64)
            .map(|word| AbiLocation::Stack((end + 7) / 8 * 8 + 8 * word))
            .collect()
    } else {
        named.extend(kinds.iter().map(|kind| if words { integer } else { *kind }));
        places(convention, false, &named).split_off(first)
    };
    Ok(kinds.into_iter().zip(places).collect())
}

/// How many bits of the result of the function at `address`, printed as
/// returning `ret` or a structure, its declaration has or its callers use;
/// or why the printed result cannot be right.
pub fn returned_as_used(
    program: &Program,
    data: &Data,
    address: u64,
    ret: Option<Kind>,
    structure: bool,
) -> Result<Option<u32>, String> {
    let shown = |kind: Kind| match kind {
        Kind::Float { bits } => format!("a {bits}-bit float"),
        Kind::Integer { bits, .. } => format!("a {bits}-bit integer"),
        Kind::Pointer => "a pointer".to_owned(),
    };
    let float = |kind: Kind| matches!(kind, Kind::Float { .. });
    match program.declared.get(&address).and_then(|known| known.ret) {
        Some(Returned::Scalar(declared)) => match ret {
            Some(printed) if float(printed) == float(declared) => Ok(Some(declared.bits())),
            Some(printed) => Err(format!(
                "returns {} where its declaration returns {}",
                shown(printed),
                shown(declared)
            )),
            None => Err(format!(
                "returns {} where its declaration returns {}",
                if structure { "a structure" } else { "nothing" },
                shown(declared)
            )),
        },
        Some(Returned::Nothing) => match ret {
            Some(printed) => Err(format!(
                "returns {} where its declaration returns nothing",
                shown(printed)
            )),
            None => Ok(None),
        },
        Some(Returned::Other) => Ok(None),
        None if structure => Ok(None),
        None => {
            let mut bits = None;
            for as_float in [false, true] {
                let Some(used) = program.result_use(address, data, as_float) else {
                    continue;
                };
                if ret.is_none_or(|printed| float(printed) != as_float) {
                    return Err(format!(
                        "returns {} where the function at {} uses {}",
                        ret.map_or_else(|| "nothing".to_owned(), shown),
                        vlk::addr::format(used.caller),
                        if as_float {
                            "a float result"
                        } else {
                            "an integer result"
                        },
                    ));
                }
                bits = ret.map(|printed| printed.bits().max(used.bits));
            }
            Ok(bits)
        }
    }
}

fn returns_several(code: &str) -> bool {
    crate::support::execution::returns_several(code)
}

/// The structure or union a declaration has the function return.
fn declared_result(signature: &vlk::types::DeclaredSignature) -> Option<Object> {
    let value = signature.abi.as_ref().ok()?.result.as_ref()?;
    value.aggregate.then(|| Object {
        ty: signature.ret.to_string(),
        layout: None,
        abi: value.clone(),
    })
}

/// The registers the returns of a function as lifted name, where some are none its
/// convention returns in: a sequence that runs as a piece of its callers leaves them values
/// in any register.
fn own_results(lifted: &FunctionIr) -> Vec<RegisterIndex> {
    let returned = lifted.code.blocks.iter().find_map(|block| {
        let StmtKind::Ret { value, .. } = &block.stmts.last()?.kind else {
            return None;
        };
        Some(match value {
            Expr::Apply {
                op: vlk::ir::Operation::Results,
                args,
            } => &args[..],
            value => std::slice::from_ref(value),
        })
    });
    let registers: Option<Vec<RegisterIndex>> = returned
        .unwrap_or_default()
        .iter()
        .map(|value| match value {
            Expr::Reg { index, .. } => Some(*index),
            _ => None,
        })
        .collect();
    let convention = lifted.declaration.convention.results();
    registers
        .filter(|registers| registers.iter().any(|index| !convention.contains(index)))
        .unwrap_or_default()
}

/// The structure the printed code makes of the registers the function
/// returns several values in: a member of a register for each, `own` where it names them.
fn several_results(code: &str, ir: &FunctionIr, own: &[RegisterIndex]) -> Option<Object> {
    let members = crate::support::execution::returned_members(code);
    let mut integers = if own.is_empty() {
        ir.declaration.convention.integer_results()
    } else {
        own
    }
    .iter();
    let mut floats = ir.declaration.convention.float_results().iter();
    let mut pieces = Vec::new();
    let (mut size, mut alignment) = (0u64, 1);
    for ty in &members {
        let (registers, class, bytes) = match (ty.vector_bytes(), ty.precision()) {
            (Some(bytes), _) => (
                vlk::arch::vector_slots(ir.isa, *floats.next()?, bytes),
                RegisterClass::Simd,
                8,
            ),
            (_, Some(precision)) => (
                vec![*floats.next()?],
                RegisterClass::Simd,
                u64::from(precision.bits() / 8),
            ),
            _ => (vec![*integers.next()?], RegisterClass::Integer, 8),
        };
        let whole = bytes * registers.len() as u64;
        size = size.next_multiple_of(whole);
        alignment = alignment.max(whole);
        for register in registers {
            pieces.push(AbiPiece {
                low: 0,
                copy: None,
                location: AbiLocation::Register(register),
                object_offset: size,
                bytes,
                class: Some(class),
            });
            size += bytes;
        }
    }
    let ty = code
        .lines()
        .filter(|line| line.starts_with("struct vlk_results") && line.ends_with(") {"))
        .find_map(|line| line.split(' ').nth(1))?;
    Some(Object {
        ty: format!("struct {ty}"),
        layout: None,
        abi: ValueAbi {
            aggregate: true,
            size: size.next_multiple_of(alignment),
            alignment,
            defined_bits: pieces
                .iter()
                .map(|piece| (8 * piece.object_offset, 8 * piece.bytes))
                .collect(),
            passing: Passing::Direct(pieces),
        },
    })
}

/// The structure the printed code returns by value where the machine code takes the address
/// for it in a register of its own. What it holds is read as far as either side writes it.
fn result_in_memory(ir: &FunctionIr) -> Option<Object> {
    let pointer = ir.declaration.convention.indirect_result()?;
    let ty = &ir.declaration.ret_type;
    ty.structure()?;
    let mut params = ir.declaration.params.iter();
    params.any(|param| param.index == pointer).then(|| Object {
        ty: ty.to_string(),
        layout: None,
        abi: ValueAbi {
            aggregate: true,
            size: OBJECT_SPAN,
            alignment: 8,
            defined_bits: vec![(0, 8 * OBJECT_SPAN)],
            passing: Passing::Indirect {
                pointer: AbiLocation::Register(pointer),
                returned_pointer: None,
            },
        },
    })
}

/// Has every return leave the registers of a returned structure at
/// `result_place`, where the program leaves the structure.
fn store_result(lifted: &mut FunctionIr, pieces: &[AbiPiece]) -> Result<(), String> {
    let place = result_place(lifted.isa);
    let mut stores = Vec::new();
    for piece in pieces {
        let AbiLocation::Register(register) = piece.location else {
            return Err("returns a structure on the stack".to_owned());
        };
        for at in 0..piece.bytes {
            stores.push(Stmt::store(
                Expr::number(place + piece.object_offset + at),
                Expr::bin(
                    vlk::ir::BinOp::Shr,
                    Expr::reg(register + (at / 8) as RegisterIndex, 64),
                    Expr::number(8 * (at % 8)),
                ),
                1,
            ));
        }
    }
    for block in &mut lifted.code.blocks {
        if let Some(Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        }) = block.stmts.last_mut()
        {
            *value = Expr::number(0);
            let at = block.stmts.len() - 1;
            block.stmts.splice(at..at, stores.iter().cloned());
        }
    }
    Ok(())
}

/// The type of each parameter of the printed definition, empty where the
/// name stands within it.
fn definition_parameters(code: &str) -> Option<Vec<String>> {
    let line = code
        .lines()
        .find(|line| line.ends_with(") {") && line.contains("vlk_function("))?;
    let (_, inner) = line.strip_suffix(") {")?.split_once("vlk_function(")?;
    if inner.is_empty() || inner == "void" {
        return Some(Vec::new());
    }
    Some(
        split_parameters(inner)
            .into_iter()
            .map(|param| {
                let ty = param.trim_end_matches(|c: char| c.is_ascii_alphanumeric() || c == '_');
                if param.contains(['(', '[']) {
                    String::new()
                } else {
                    ty.trim_end().to_owned()
                }
            })
            .collect(),
    )
}

/// The parameters of a list, split at the commas outside parentheses.
fn split_parameters(list: &str) -> Vec<&str> {
    let mut params = Vec::new();
    let (mut depth, mut start) = (0, 0);
    for (at, ch) in list.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth -= 1,
            ',' if depth == 0 => {
                params.push(list[start..at].trim());
                start = at + 1;
            }
            _ => {}
        }
    }
    params.push(list[start..].trim());
    params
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
    /// All of them in order, as the host places them.
    pub kinds: Vec<Kind>,
    /// Whether it returns a structure.
    pub structure: bool,
}

impl Declared {
    /// The width of each integer argument, or where the host passes every
    /// argument on the stack in words of 32 bits, that of each word.
    fn widths(&self, isa: Isa) -> Vec<u32> {
        if isa != Isa::I386 {
            return self.integers.clone();
        }
        self.kinds
            .iter()
            .map(|kind| kind.width(Convention::Cdecl))
            .flat_map(|bits| std::iter::repeat_n(bits.min(32), bits.div_ceil(32) as usize))
            .collect()
    }
}

/// The parameters the printed code's declaration of `name` gives where the host compiles it
/// for a program that runs code of `isa`.
pub fn declaration(code: &str, name: &str, isa: Isa) -> Option<Declared> {
    let sysv = host_convention(isa) == Convention::SysV;
    let before = std::iter::once("").chain(code.lines());
    let compiled = before
        .zip(code.lines())
        .filter(|(before, _)| sysv || *before != "#if defined(__x86_64__) && !defined(_WIN32)")
        .map(|(_, line)| line);
    let opened = |line: &str| {
        [' ', '*'].iter().find_map(|before| {
            line.find(&format!("{before}{name}("))
                .map(|at| at + name.len() + 2)
        })
    };
    let (line, opened) = compiled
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
        structure: !returned.contains('*')
            && ["struct ", "union "]
                .iter()
                .any(|tag| returned.contains(tag)),
        ..Declared::default()
    };
    let params = split_parameters(inner);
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
            declared.kinds.push(Kind::Pointer);
            continue;
        }
        let words: Vec<&str> = param.split_whitespace().collect();
        let ty = words[..words.len().saturating_sub(1).max(1)].join(" ");
        let bits = match ty.trim_start_matches("const ") {
            "float" => Err(32),
            "double" => Err(64),
            ty => Ok(integer_width(ty)),
        };
        match bits {
            Ok(bits) => {
                declared.integers.push(bits);
                declared.kinds.push(Kind::Integer {
                    bits,
                    signed: false,
                });
            }
            Err(bits) => {
                declared.floats.push(bits);
                declared.kinds.push(Kind::Float { bits });
            }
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
    let line = super::after_attribute(line);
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

/// The identifiers of the code outside comments, literals and the names of headers.
pub fn identifiers(code: &str) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    let bytes = code.as_bytes();
    let mut index = 0;
    // The word after `struct` names a type, not what a callee is called.
    let mut tag = false;
    while index < bytes.len() {
        let rest = &code[index..];
        if rest.starts_with("/*") {
            index += rest.find("*/").map_or(rest.len(), |end| end + 2);
        } else if rest.starts_with("//") || rest.starts_with("#include") {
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
            if !member && !tag {
                found.insert(rest[..end].to_owned());
            }
            tag = matches!(&rest[..end], "struct" | "union" | "enum");
            index += end;
        } else {
            index += 1;
        }
    }
    found
}

/// The code with the image's address in place of each literal it computes on as a number,
/// as the literal of the program lies elsewhere. The notes above the code tell the address
/// of one whose text is found at no other.
fn place_literals(code: &str) -> String {
    let mut addresses: BTreeMap<&str, Option<&str>> = BTreeMap::new();
    for line in code.lines() {
        let note = line
            .strip_prefix("/* ref: ")
            .and_then(|note| note.strip_suffix(" */"));
        if let Some((address, text)) = note.and_then(|note| note.split_once(' '))
            && text.starts_with('"')
        {
            addresses
                .entry(text)
                .and_modify(|known| *known = None)
                .or_insert(Some(address));
        }
    }
    let mut placed = code.to_owned();
    for (text, address) in addresses {
        if let Some(address) = address {
            placed = placed.replace(
                &format!("(uintptr_t){text}"),
                &format!("(uintptr_t){address}ULL"),
            );
        }
    }
    placed
}

/// The translation unit of one function: its callees bound to the callee
/// table's symbols once the prelude declares them, and an entry that calls
/// it with the trial's arguments.
pub fn translation_unit(case: &Case, index: usize) -> String {
    let function = format!("vlk_function_{index}");
    let code = replace_c_identifier(&case.code, "vlk_function", &function);
    // The recorder reads the arguments of every call where the host's convention has them.
    let code = place_literals(&code.replace("__attribute__((ms_abi))", ""));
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
    // Where the host's own `va_list` is no pointer into the arguments, the
    // function takes them as Windows passes them.
    let windows_list = cfg!(all(target_arch = "x86_64", not(windows)))
        && case.lifted.declaration.convention == Convention::Win64
        && !case.further.is_empty();
    if windows_list {
        for name in ["va_list", "va_start", "va_end", "va_copy"] {
            writeln!(text, "#undef {name}\n#define {name} __builtin_ms_{name}")
                .expect("writing to a String");
        }
        writeln!(
            text,
            "#define {function} __attribute__((ms_abi)) {function}"
        )
        .expect("writing to a String");
    }
    text.push_str(body);
    if windows_list {
        writeln!(text, "\n#undef {function}").expect("writing to a String");
    }
    let scalar = |word: usize, kind: Kind, ty: &str| match kind {
        Kind::Integer { .. } => format!("({ty})vlk_a[{word}]"),
        Kind::Pointer => format!("({ty})(uintptr_t)vlk_a[{word}]"),
        Kind::Float { .. } => format!(
            "({{ {ty} vlk_f; __builtin_memcpy(&vlk_f, &vlk_a[{word}], sizeof vlk_f); vlk_f; }})"
        ),
    };
    // The words of the arguments in registers come first, then the others'.
    let mut registers = case.params.iter().zip(&case.param_types).enumerate();
    let mut word = case.params.len();
    let mut arguments = Vec::new();
    for argument in &case.arguments {
        arguments.push(match argument {
            Argument::Register => {
                let (position, ((_, kind), ty)) = registers.next().expect("a parameter for each");
                scalar(position, *kind, ty)
            }
            Argument::Stack { kind, ty, .. } => scalar(word, *kind, ty),
            Argument::Object(object) => format!(
                "({{ {} vlk_s; __builtin_memcpy(&vlk_s, &vlk_a[{word}], sizeof vlk_s); vlk_s; }})",
                object.ty
            ),
        });
        if !matches!(argument, Argument::Register) {
            word += argument.words();
        }
    }
    arguments.extend(std::iter::repeat_n("0".to_owned(), case.unknown));
    for (kind, _) in &case.further {
        let ty = match kind {
            Kind::Integer { bits: 32, .. } => "unsigned",
            Kind::Integer { .. } => "unsigned long long",
            Kind::Pointer => "void *",
            Kind::Float { .. } => "double",
        };
        arguments.push(scalar(word, *kind, ty));
        word += 1;
    }
    let call = format!("{function}({})", arguments.join(", "));
    writeln!(
        text,
        "\nunsigned long long vlk_entry_{index}(const unsigned long long *vlk_a) {{"
    )
    .expect("writing to a String");
    if let Some(result) = &case.result {
        writeln!(
            text,
            "    {ty} vlk_r = {call};\n    __builtin_memcpy((void *)(uintptr_t)0x{:x}ULL, &vlk_r, sizeof vlk_r);\n    return 0;\n}}",
            result_place(case.lifted.isa),
            ty = result.ty
        )
        .expect("writing to a String");
    } else if case.ret.is_some() {
        writeln!(
            text,
            "    __typeof__({call}) vlk_r = {call};\n    unsigned long long vlk_bits = 0;\n    __builtin_memcpy(&vlk_bits, &vlk_r, sizeof vlk_r < 8 ? sizeof vlk_r : 8);\n    return vlk_bits;\n}}"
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
pub fn callee_unit(unit: &Unit, entries: &[usize], cases: &[(usize, &Case)]) -> String {
    let mut text = String::from("#include <stdint.h>\n");
    text.push_str("struct vlk_callee { uint64_t address; uint32_t strings; uint32_t result; };\n");
    text.push_str("const struct vlk_callee vlk_callees[] = {\n");
    let mut addresses = BTreeMap::new();
    for callee in unit.callees.values() {
        let strings = addresses.entry(callee.address).or_insert(0u32);
        *strings |= callee.strings;
    }
    for (_, case) in cases {
        for address in case.callees.values() {
            addresses.entry(*address).or_default();
        }
    }
    // No callee throws, so no run comes to a landing pad.
    text.insert_str(
        0,
        "unsigned long long vlk_exception_value(void) { __builtin_trap(); }\n",
    );
    for (address, strings) in &addresses {
        let used = || cases.iter().filter(|(index, _)| entries.contains(index));
        let further = used().any(|(_, case)| case.result_addresses.contains(address));
        let structure = unit.isa == Isa::I386
            && used().any(|(_, case)| {
                let declared = case.declared.get(address);
                declared.is_some_and(|declared| declared.structure)
            });
        let float = used().find_map(|(_, case)| case.x87_results.get(address));
        let result = match float {
            _ if further || structure => 1,
            Some(bytes) => *bytes,
            None => 0,
        };
        let strings = strings << u32::from(further);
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
    let (float_results, integer_results): (Vec<RegisterIndex>, Vec<RegisterIndex>) = results
        .iter()
        .partition(|register| floats.contains(register));
    let x87_result: Vec<RegisterIndex> = (unit.isa == Isa::I386)
        .then(|| unit.convention.float_result())
        .flatten()
        .into_iter()
        .collect();
    let key = |registers: &[RegisterIndex], at: usize| {
        registers
            .get(at)
            .map_or(0, |register| 0x2_0000 + u64::from(*register))
    };
    let keys: Vec<String> = [
        key(&integer_results, 0),
        key(&integer_results, 1),
        key(&float_results, 0).max(key(&x87_result, 0)),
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
    pub registers: Vec<(RegisterIndex, u64)>,
    /// The words of memory it starts with: the arguments on the stack, and
    /// the structures passed by address.
    pub memory: Vec<(u64, u64)>,
}

pub const FLOATS: [f64; 12] = [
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

/// The argument at `position` of a trial as the program takes it, and as
/// the caller leaves it in its place; `hashed` is the value a trial past
/// the bounds takes.
fn scalar(
    isa: Isa,
    seed: u64,
    position: usize,
    kind: Kind,
    hashed: impl Fn() -> u64,
) -> (u64, u64) {
    match kind {
        Kind::Pointer => {
            let pointer = region_start(isa) + 0x2000 + 0x2000 * (position as u64 % 6);
            (pointer, pointer)
        }
        Kind::Float { bits } => {
            let pick = FLOATS[eval::hash(seed, position as u64) as usize % FLOATS.len()];
            let value = if bits == 32 {
                u64::from((pick as f32).to_bits())
            } else {
                pick.to_bits()
            };
            (value, value)
        }
        Kind::Integer { bits, signed } => {
            let garbage = eval::hash(seed, 0x3000 + position as u64) & !0xffff_ffff;
            let raw = if seed < trials::TRIALS {
                hashed()
            } else {
                let bits = bits.min(64);
                let bound = match seed - trials::TRIALS {
                    0 => 0,
                    1 => 1,
                    2 => mask(bits),
                    3 => 1 << (bits - 1),
                    4 => mask(bits - 1),
                    past => past - BOUNDARIES + 2,
                };
                if bits <= 32 { bound | garbage } else { bound }
            };
            // The caller extends an integer narrower than 32 bits to 32;
            // the bits above a 32-bit one are left as they come.
            let value = if bits < 32 {
                extend(raw, bits, signed) & 0xffff_ffff | raw & !0xffff_ffff
            } else {
                raw
            };
            (raw, value)
        }
    }
}

/// Writes the scalars a value of `layout` holds from the byte `at` on; of
/// a union, those of its first member. `position` counts them.
fn fill(isa: Isa, layout: &TypeLayout, seed: u64, at: u64, position: &mut usize, bytes: &mut [u8]) {
    let kind = match &layout.kind {
        LayoutKind::Array { element, count } => {
            for index in 0..*count {
                fill(
                    isa,
                    element,
                    seed,
                    at + index * element.size,
                    position,
                    bytes,
                );
            }
            return;
        }
        LayoutKind::Struct(fields) => {
            for field in fields.iter().filter(|field| field.bit_size.is_none()) {
                fill(
                    isa,
                    &field.layout,
                    seed,
                    at + field.bit_offset / 8,
                    position,
                    bytes,
                );
            }
            return;
        }
        LayoutKind::Union(fields) => {
            if let Some(field) = fields.first() {
                fill(
                    isa,
                    &field.layout,
                    seed,
                    at + field.bit_offset / 8,
                    position,
                    bytes,
                );
            }
            return;
        }
        LayoutKind::Boolean => Kind::Integer {
            bits: 1,
            signed: false,
        },
        LayoutKind::Pointer => Kind::Pointer,
        LayoutKind::Float(precision) if layout.size <= 8 => Kind::Float {
            bits: u32::from(precision.bits()),
        },
        LayoutKind::Integer if layout.size <= 8 => Kind::Integer {
            bits: 8 * layout.size as u32,
            signed: false,
        },
        LayoutKind::Float(_)
        | LayoutKind::LongDouble
        | LayoutKind::Vector
        | LayoutKind::Integer => return,
    };
    let key = 0x4000 + *position as u64;
    let (value, _) = scalar(isa, seed, *position, kind, || eval::hash(seed, key));
    *position += 1;
    let (start, value) = (at as usize, value & mask(kind.bits()));
    if let Some(place) = bytes.get_mut(start..start + layout.size as usize) {
        place.copy_from_slice(&value.to_le_bytes()[..layout.size as usize]);
    }
}

fn word(bytes: &[u8]) -> u64 {
    bytes
        .iter()
        .take(8)
        .rev()
        .fold(0, |word, byte| word << 8 | u64::from(*byte))
}

impl Trial {
    fn place(&mut self, isa: Isa, location: AbiLocation, bytes: &[u8]) {
        for (index, part) in bytes.chunks(8).enumerate() {
            match location {
                AbiLocation::Register(register) => {
                    self.registers
                        .push((register + index as RegisterIndex, word(part)));
                }
                AbiLocation::Stack(offset) => {
                    let start = eval::entry_stack(isa).wrapping_add(offset as u64);
                    self.memory.push((start + 8 * index as u64, word(part)));
                }
            }
        }
    }

    /// Passes the structure `object`, the argument at `position`.
    fn pass(&mut self, isa: Isa, position: usize, object: &Object) {
        let size = object.abi.size as usize;
        let mut bytes: Vec<u8> = (0..object.abi.size)
            .map(|at| eval::hash(self.seed, 0x5000 + 0x1000 * position as u64 + at) as u8)
            .collect();
        if let Some(layout) = &object.layout {
            fill(isa, layout, self.seed, 0, &mut (8 * position), &mut bytes);
        }
        self.arguments.extend(bytes.chunks(8).map(word));
        match &object.abi.passing {
            Passing::Direct(pieces) => {
                for piece in pieces {
                    let start = (piece.object_offset as usize).min(size);
                    let end = (start + piece.bytes as usize).min(size);
                    self.place(isa, piece.location, &bytes[start..end]);
                }
            }
            Passing::Indirect { pointer, .. } => {
                let address = objects_place(isa).start + OBJECT_SPAN * position as u64;
                for (index, part) in bytes.chunks(8).enumerate() {
                    self.memory.push((address + 8 * index as u64, word(part)));
                }
                self.place(isa, *pointer, &address.to_le_bytes());
            }
        }
    }

    fn name(&self) -> String {
        let linked = if self.seed & eval::LINKED == 0 {
            ""
        } else {
            " with linked memory"
        };
        format!("trial {}{linked}", self.seed & !eval::LINKED)
    }
}

pub fn trials(
    case: &Case,
    rows: &[Vec<(RegisterIndex, u64)>],
    entry: &[(RegisterIndex, u64)],
) -> Vec<Trial> {
    let isa = case.lifted.isa;
    let counts = if case.further.is_empty() { 0 } else { COUNTS };
    let linked = if vlk::arch::pointer_bits(isa) == 64 {
        LINKED_TRIALS
    } else {
        0
    };
    (0..trials::TRIALS + BOUNDARIES + counts)
        .map(|seed| (seed, 0))
        .chain((0..linked).map(|seed| (seed, eval::LINKED)))
        .map(|(seed, memory)| {
            let mut trial = Trial {
                seed,
                arguments: Vec::new(),
                registers: Vec::new(),
                memory: Vec::new(),
            };
            for (position, (register, kind)) in case.params.iter().enumerate() {
                let (argument, value) = scalar(isa, seed, position, *kind, || {
                    rows[seed as usize]
                        .iter()
                        .find(|(index, _)| index == register)
                        .map_or_else(|| eval::hash(seed, u64::from(*register)), |row| row.1)
                });
                trial.arguments.push(argument);
                trial.registers.push((*register, value));
            }
            for (index, argument) in case.arguments.iter().enumerate() {
                match argument {
                    Argument::Register => {}
                    Argument::Stack { offset, kind, .. } => {
                        let position = case.params.len() + index;
                        let (argument, _) = scalar(isa, seed, position, *kind, || {
                            eval::hash(seed, 0x6000 + position as u64)
                        });
                        let value = match *kind {
                            Kind::Integer { bits, signed } => extend(argument, bits, signed),
                            _ => argument,
                        };
                        trial.arguments.push(argument);
                        trial.place(isa, AbiLocation::Stack(*offset), &value.to_le_bytes());
                    }
                    Argument::Object(object) => trial.pass(isa, index, object),
                }
            }
            if let Some(Object {
                abi:
                    ValueAbi {
                        passing: Passing::Indirect { pointer, .. },
                        ..
                    },
                ..
            }) = &case.result
            {
                trial.place(isa, *pointer, &result_place(isa).to_le_bytes());
            }
            for (index, (kind, place)) in case.further.iter().enumerate() {
                let hashed = eval::hash(seed, 0x7000 + index as u64);
                let value = match kind {
                    Kind::Integer { .. } => hashed,
                    _ => scalar(isa, seed, 0x100 + index, *kind, || hashed).0,
                };
                trial.arguments.push(value);
                trial.place(isa, *place, &value.to_le_bytes());
            }
            // System V has the caller say in `al` how many vector registers
            // it passes arguments in.
            if !case.further.is_empty() && case.lifted.declaration.convention == Convention::SysV {
                trial.registers.push((0, 8));
            }
            trial.registers.extend_from_slice(entry);
            // The words on the stack may overlap where they are packed.
            trial.memory.sort_by_key(|(address, _)| *address);
            trial.seed |= memory;
            trial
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
    /// The words of the result the machine code leaves as it was entered with.
    pub unset: Vec<Range<u64>>,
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
    /// None of them, but every bit of a register a call changes and returns nothing in.
    Unreliable,
}

pub fn interpret(
    unit: &Unit,
    data: &Data,
    case: &Case,
    trial: &Trial,
    registers: &[(RegisterIndex, u64)],
    flip: Flip,
) -> IrRun {
    let mut registers = registers.to_vec();
    if matches!(flip, Flip::Proved | Flip::All) {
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
    let integers = unit.convention.arguments();
    let floats = unit.convention.float_arguments();
    let first = unit.convention.stack_arguments().unwrap_or(0);
    // A callee jumped to finds the stack as this function does, with no address pushed.
    let returning: BTreeSet<u64> = case
        .lifted
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| matches!(&stmt.kind, StmtKind::Call(call) if call.kind == CallKind::Invoke))
        .filter_map(|stmt| stmt.at)
        .collect();
    let sp = vlk::arch::stack_pointer(isa);
    let size = u64::from(stack_word(unit.convention));
    let slots = if size == 4 { STACK_WORDS } else { 8 };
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
            clobbered: unit.program.clobbered,
        },
        registers: &registers,
        memory: &trial.memory,
        step_limit: trials::STEP_LIMIT,
    };
    let mut calls = Vec::new();
    let mut watched = Watched {
        blocks: BTreeSet::new(),
        undefined: None,
        touched: BTreeSet::new(),
        flip,
        narrow_returns: &case.narrow_returns,
        one_word: unit
            .callees
            .values()
            .filter(|callee| callee.one_word)
            .map(|callee| callee.address)
            .collect(),
        first: unit.convention.results().first().copied(),
        halves: (isa == Isa::I386).then(|| unit.convention.results()),
        seed: trial.seed,
        ordinal: 0,
        on_call: |call: &eval::Call, at: Option<u64>, state: &dyn eval::CallState| {
            let pushed = if at.is_some_and(|at| returning.contains(&at)) {
                unit.convention.pushed_by_call()
            } else {
                0
            };
            let base = state.register(sp).wrapping_add_signed(first - pushed);
            let words: Vec<u64> = (0..slots as u64)
                .map(|slot| {
                    let address = base.wrapping_add(size * slot);
                    (0..size).fold(0, |word, byte| {
                        word | u64::from(state.byte(address.wrapping_add(byte))) << (8 * byte)
                    })
                })
                .collect();
            let passed: Vec<u64> = integers
                .iter()
                .map(|index| state.register(*index))
                .collect();
            // Without argument registers the words of the stack are the
            // integer arguments.
            let pointers = if passed.is_empty() {
                &words[..8]
            } else {
                &passed[..]
            };
            let mut read = BTreeMap::new();
            let mask = call
                .target
                .and_then(|target| strings.get(&target))
                .copied()
                .unwrap_or(0);
            for (position, &pointer) in pointers.iter().enumerate() {
                if mask >> position & 1 == 0 {
                    continue;
                }
                let mut bytes = Vec::new();
                let mut ended = false;
                for at in 0..STRING as u64 {
                    let address = pointer.wrapping_add(at);
                    if eval::in_stack(address, isa) && !state.written(address) {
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
                integers: passed,
                floats: floats.iter().map(|index| state.register(*index)).collect(),
                stack: words,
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
        unset: Vec::new(),
        touched,
    }
}

/// The calls a run makes, to `on_call`, the blocks it enters, the first
/// stack byte it reads that nothing wrote and the pages it touches.
struct Watched<'a, F> {
    on_call: F,
    flip: Flip,
    narrow_returns: &'a BTreeMap<u64, (u32, bool)>,
    /// The callees declared to return their result in the register `first` alone.
    one_word: BTreeSet<u64>,
    first: Option<RegisterIndex>,
    /// The registers of the halves of a 64-bit result, which the lifter has a
    /// call return whole in the first.
    halves: Option<&'static [RegisterIndex]>,
    seed: u64,
    ordinal: u64,
    blocks: BTreeSet<u64>,
    undefined: Option<u64>,
    touched: BTreeSet<u64>,
}

impl<F: FnMut(&eval::Call, Option<u64>, &dyn eval::CallState)> eval::Observer for Watched<'_, F> {
    fn call(&mut self, call: &eval::Call, at: Option<u64>, state: &dyn eval::CallState) {
        self.ordinal += 1;
        (self.on_call)(call, at, state);
    }

    fn result(&mut self, target: Option<u64>, register: RegisterIndex, value: u64) -> u64 {
        if self.first != Some(register)
            && target.is_some_and(|target| self.one_word.contains(&target))
        {
            return self.unreliable();
        }
        let value = match self.halves {
            Some([low, high, ..]) if *low == register => {
                let high = eval::hash(self.seed ^ self.ordinal, 0x2_0000 + u64::from(*high));
                value & mask(32) | high << 32
            }
            _ => value,
        };
        match target.and_then(|target| self.narrow_returns.get(&target)) {
            Some((bits, proved))
                if self.flip == Flip::All || self.flip == Flip::Proved && *proved =>
            {
                value ^ !mask(*bits)
            }
            _ => value,
        }
    }

    fn unreliable(&self) -> u64 {
        if self.flip == Flip::Unreliable {
            u64::MAX
        } else {
            0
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
    /// The bytes the pointers written there point to in the program's own
    /// data.
    pub written_pointees: BTreeMap<u64, Vec<u8>>,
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
                    stack: values[18..].to_vec(),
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
            "q" => run.returned_pointee = Some(bytes(words.get(1).copied().unwrap_or_default())?),
            "m" => {
                let text = bytes(words.get(1).copied().unwrap_or_default())?;
                run.written_pointees.insert(hex(word(0)?)?, text);
            }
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

const UNMAPPED: &str = "reaches memory no page can map";

const TAKEN: &str = "touches memory the host has something else at";

const PASSED_UNSET: &str = "argument unset on entry";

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
    /// Whether `value` is what the register of the argument at `position` held on entry, where
    /// the function has no parameter in it.
    fn held_on_entry(&self, position: usize, value: u64, bits: u32) -> bool {
        let register = self.unit.convention.arguments().get(position);
        register.is_some_and(|register| {
            let key = 0x1_0000 + u64::from(*register);
            let set = |(index, _): &(RegisterIndex, u64)| index == register;
            !self.trial.registers.iter().any(set)
                && (eval::hash(self.trial.seed, key) ^ value) & mask(bits) == 0
        })
    }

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
        eval::in_stack(value, self.case.lifted.isa)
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
        let address = mask(u32::from(vlk::arch::pointer_bits(self.case.lifted.isa)));
        if (ir ^ c) & !address != 0 {
            return false;
        }
        if self.ir_stack(ir) && self.host_stack(c) {
            self.canonical.push("frame address");
            return true;
        }
        // A frame address with the same value added on both sides, such as
        // a callee's result: the two differ as the two stacks' tops do,
        // give or take the frames' layouts.
        let shift = eval::stack_top(self.case.lifted.isa).wrapping_sub(self.top);
        if shift.wrapping_add(1 << 20) & address >= 1 << 21
            && ir.wrapping_sub(c).wrapping_sub(shift).wrapping_add(1 << 16) & address < 1 << 17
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
        // Even a part of an address in the frame depends on where the frame is.
        let whole = bits >= u32::from(vlk::arch::pointer_bits(self.case.lifted.isa))
            || self.ir_stack(ir) && self.host_stack(c);
        (ir ^ c) & mask(bits) == 0 || (whole && self.same_pointer(ir, c, pointee))
    }

    fn initial(&self, address: u64) -> u8 {
        self.unit
            .data
            .byte(address)
            .unwrap_or_else(|| eval::initial(self.trial.seed, address))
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
        return Compared::Skip(TAKEN.to_owned());
    }
    // Whether a page can lie there depends on the processor of the host.
    if ir.reaches(std::slice::from_ref(&(1 << 47..u64::MAX))) {
        return Compared::Skip(UNMAPPED.to_owned());
    }
    match c.end.0.as_str() {
        "conflict" => {
            return Compared::Skip(TAKEN.to_owned());
        }
        "unreachable" => return Compared::Skip(UNMAPPED.to_owned()),
        "killed" => return Compared::Skip("ran past its limit".to_owned()),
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
                "timeout" => "does not end".to_owned(),
                other => other.to_owned(),
            }
        ));
    }
    if let Some(difference) = compare_calls(&mut context, ir, c) {
        return difference;
    }
    if let (Some(value), Some(kind)) = (value, case.ret) {
        let bits = case.ret_bits.unwrap_or(kind.bits());
        // The caller of the printed function converts what it returns.
        let returned = match kind {
            Kind::Integer { bits, signed } => extend(c.end.1, bits, signed),
            _ => c.end.1,
        };
        let same = match kind {
            Kind::Float { bits } => {
                let nan = |bits_of: u64| match bits {
                    32 => f32::from_bits(bits_of as u32).is_nan(),
                    _ => f64::from_bits(bits_of).is_nan(),
                };
                (value ^ returned) & mask(bits) == 0 || nan(value) && nan(returned)
            }
            _ => context.same_value(value, returned, bits, c.returned_pointee.as_deref()),
        };
        if !same {
            let detail = format!(
                "returns {} where the interpreter returns {}",
                shown(returned & mask(bits)),
                shown(value & mask(bits))
            );
            let seen = |run: &IrRun| match run.outcome {
                Outcome::Return { value, .. } => Some(value),
                _ => None,
            };
            let above = match kind {
                Kind::Float { .. } => Above::Differ,
                _ => context.above((value ^ returned) & mask(bits), seen, value),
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
    let result = result_place(unit.isa);
    let size = u64::from(vlk::arch::pointer_bytes(unit.isa));
    for address in addresses {
        let defined = match &case.result {
            // The callee's own copy of a structure passed by address.
            _ if objects_place(unit.isa).contains(&address) => continue,
            _ if ir.unset.iter().any(|word| word.contains(&address)) => continue,
            // The machine code leaves the byte undefined, and the printed code clears it.
            Some(_)
                if (result..result + OBJECT_SPAN).contains(&address)
                    && !memory.contains_key(&address)
                    && c.written.get(&address) == Some(&0) =>
            {
                continue;
            }
            Some(object) if (result..result + object.abi.size).contains(&address) => {
                object.defined(address - result)
            }
            _ => u8::MAX,
        };
        if (final_ir(&context, address) ^ final_c(&context, address)) & defined == 0 {
            continue;
        }
        let word = address & !(size - 1);
        let equal = match words.get(&word) {
            Some(equal) => *equal,
            None => {
                let read = |final_of: &dyn Fn(&Context, u64) -> u8| {
                    (0..size).fold(0u64, |value, byte| {
                        value | u64::from(final_of(&context, word + byte)) << (8 * byte)
                    })
                };
                let (a, b) = (read(&final_ir), read(&final_c));
                let equal = a != b && {
                    let pointee = c.written_pointees.get(&word).map(Vec::as_slice);
                    context.same_pointer(a, b, pointee)
                };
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
        let site = a.at.and_then(|at| context.case.sites.get(&at));
        let isa = context.unit.isa;
        let host_convention = host_convention(isa);
        let mut covered = (0, 0);
        for want in wanted(context.unit, context.case, a.target, site) {
            let covers = if want.float {
                &mut covered.1
            } else {
                &mut covered.0
            };
            *covers = (*covers).max(want.position + 1);
            let first = want.word();
            if let Some(first) = first {
                covered.0 = covered.0.max(first + want.bits.div_ceil(32) as usize);
            }
            let Some(binary) = want.of(a) else { continue };
            let named = format!(
                "{}argument {}",
                if want.float { "float " } else { "" },
                want.position + 1
            );
            let host = match want.host(context.case, b) {
                Some(host) if !unpassed(host, want.bits) => host,
                _ if (binary ^ UNPASSED) & mask(want.bits) == 0 => continue,
                _ => {
                    return Some(Compared::Differ(format!(
                        "call {ordinal} passes no {named} where the interpreter passes {}",
                        shown(binary & mask(want.bits))
                    )));
                }
            };
            let same = if want.float {
                (binary ^ host) & mask(want.bits) == 0
            } else {
                let pointee = b.pointees.get(&first.unwrap_or(want.position));
                let pointee = pointee.map(Vec::as_slice);
                context.same_value(binary, host, want.bits, pointee)
            };
            if same {
                continue;
            }
            let detail = format!(
                "call {ordinal} passes {} as {named} where the interpreter passes {}",
                shown(host & mask(want.bits)),
                shown(binary & mask(want.bits))
            );
            let seen = |run: &IrRun| {
                run.calls
                    .get(ordinal - 1)
                    .filter(|call| call.target == a.target)
                    .and_then(|call| want.of(call))
            };
            let above = if want.float {
                Above::Differ
            } else {
                context.above((binary ^ host) & mask(want.bits), seen, binary)
            };
            match above {
                Above::Undefined => context.canonical.push(NARROW),
                Above::Unknown => return Some(Compared::Unknown(detail)),
                Above::Differ => return Some(Compared::Differ(detail)),
            }
        }
        let Some(site) = site else { continue };
        let callee = context.unit.callee_at(b.target);
        let named = (site.named).or_else(|| callee.and_then(|callee| callee.named));
        // The printed declaration says what the compiled call passes: a
        // narrow parameter leaves the bits above it undefined, and no
        // argument past the last parameter.
        let declared = context.case.declared.get(&b.target);
        let declared_widths = declared.map(|declared| declared.widths(isa));
        // Where the host's arguments start, past the address of the result.
        let first = usize::from(context.case.result_addresses.contains(&b.target));
        // On i386 a position is that of a word, not of a parameter.
        let kinds: Vec<Kind> = declared
            .filter(|_| isa != Isa::I386)
            .into_iter()
            .flat_map(|declared| std::iter::repeat_n(&Kind::Pointer, first).chain(&declared.kinds))
            .copied()
            .collect();
        for (position, bits) in site.integers.iter().enumerate() {
            let declared = match declared.zip(declared_widths.as_ref()) {
                Some((declared, widths)) => match widths.get(position) {
                    Some(width) => Some(*width),
                    None if declared.further => None,
                    None => break,
                },
                None => None,
            };
            let further = named.is_some_and(|named| position >= named);
            if position < covered.0 && !further {
                continue;
            }
            let Some(binary) = context.unit.passed(a, named, position) else {
                continue;
            };
            let in_registers = host_convention.arguments().len();
            let word = match named {
                Some(named) if further && host_convention == Convention::AppleArm64 => {
                    Some(position - named.min(in_registers - first))
                }
                // The word of the result's address comes first on both stacks.
                _ if in_registers == 0 => Some(position),
                _ => (first + position).checked_sub(in_registers),
            };
            let place = host_place(host_convention, &kinds, false, first + position);
            let host = if let Some(place @ AbiLocation::Stack(_)) = place {
                let CCall {
                    integers,
                    floats,
                    stack,
                    ..
                } = b;
                match read_place(host_convention, place, integers, floats, stack, *bits) {
                    Some(value) => value,
                    None => continue,
                }
            } else if let Some(word) = word {
                match b.stack.get(word) {
                    Some(value) => *value,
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
                if site.zero[position] && context.unit.ignored(a.target, position) {
                    continue;
                }
                if unpassed(host, bits) && !site.undefined[position] {
                    return Some(Compared::Differ(format!(
                        "call {ordinal} passes no argument {} where the interpreter passes {}",
                        position + 1,
                        shown(binary & mask(bits))
                    )));
                }
                let detail = format!(
                    "call {ordinal} passes {} as argument {} where the interpreter passes {}",
                    shown(host & mask(bits)),
                    position + 1,
                    shown(binary & mask(bits))
                );
                // Nothing but vlk says that the machine code passes garbage, unless it is what
                // the register held before the function ran.
                if site.undefined[position] {
                    if context.held_on_entry(position, binary, bits) {
                        context.canonical.push(PASSED_UNSET);
                        continue;
                    }
                    return Some(Compared::Unknown(format!("{detail}, undefined in the IR")));
                }
                let unit = context.unit;
                let seen = |run: &IrRun| {
                    let call = run
                        .calls
                        .get(ordinal - 1)
                        .filter(|call| call.target == a.target)?;
                    unit.passed(call, named, position)
                };
                match context.above((binary ^ host) & mask(bits), seen, binary) {
                    Above::Undefined => context.canonical.push(NARROW),
                    Above::Unknown => return Some(Compared::Unknown(detail)),
                    Above::Differ
                        if context
                            .unit
                            .printed_bits(a.target, position)
                            .is_some_and(|bits| (binary ^ host) & mask(bits) == 0) =>
                    {
                        return Some(Compared::Unknown(detail));
                    }
                    Above::Differ => return Some(Compared::Differ(detail)),
                }
            }
        }
        if let Some(floats) = &site.floats
            && !(named.is_some() && host_convention == Convention::AppleArm64)
        {
            for (position, bits) in floats.iter().enumerate().skip(covered.1) {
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

/// An argument a call must pass, whatever the analysis finds it passing.
struct Want {
    /// Among the integer or the float arguments.
    position: usize,
    float: bool,
    bits: u32,
    /// Where the binary's caller leaves it, a stack place as the callee
    /// finds it.
    place: AbiLocation,
    /// The kinds of the arguments up to and with it, by which the host
    /// places it.
    before: Vec<Kind>,
    convention: Convention,
}

fn read_place(
    convention: Convention,
    place: AbiLocation,
    integers: &[u64],
    floats: &[u64],
    stack: &[u64],
    bits: u32,
) -> Option<u64> {
    match place {
        AbiLocation::Register(register) => {
            let at =
                |registers: &[RegisterIndex]| registers.iter().position(|each| *each == register);
            match at(convention.arguments()) {
                Some(at) => integers.get(at).copied(),
                None => floats.get(at(convention.float_arguments())?).copied(),
            }
        }
        AbiLocation::Stack(offset) => {
            let offset = usize::try_from(offset - convention.stack_arguments()?).ok()?;
            let size = usize::from(stack_word(convention));
            let word = |at: usize| stack.get(at).copied();
            let low = word(offset / size)? >> (8 * (offset % size));
            Some(match word(offset / size + 1) {
                Some(high) if size == 4 && bits > 32 => low | high << 32,
                _ => low,
            })
        }
    }
}

/// Where the program passes the integer or the float at `position` among those of a printed
/// declaration.
fn host_place(
    host: Convention,
    kinds: &[Kind],
    float: bool,
    position: usize,
) -> Option<AbiLocation> {
    let (at, _) = kinds
        .iter()
        .enumerate()
        .filter(|(_, kind)| matches!(kind, Kind::Float { .. }) == float)
        .nth(position)?;
    let packed = host == Convention::AppleArm64;
    places(host, packed, &kinds[..=at]).pop()
}

impl Want {
    fn of(&self, call: &IrCall) -> Option<u64> {
        read_place(
            self.convention,
            self.place,
            &call.integers,
            &call.floats,
            &call.stack,
            self.bits,
        )
    }

    /// The first word it takes of a stack that holds every argument.
    fn word(&self) -> Option<usize> {
        match self.place {
            AbiLocation::Stack(offset) if self.convention == Convention::Cdecl => {
                usize::try_from(offset / 4 - 1).ok()
            }
            _ => None,
        }
    }

    /// What the program's call passes, none where the printed declaration
    /// has no such parameter.
    fn host(&self, case: &Case, call: &CCall) -> Option<u64> {
        let host = host_convention(case.lifted.isa);
        let printed = case.declared.get(&call.target);
        let kinds = match printed {
            Some(printed) if !printed.kinds.is_empty() || !printed.further => &printed.kinds,
            _ => &self.before,
        };
        let place = host_place(host, kinds, self.float, self.position)?;
        read_place(
            host,
            place,
            &call.integers,
            &call.floats,
            &call.stack,
            self.bits,
        )
    }
}

/// The arguments a call to `target` must pass: those its declaration has,
/// or where it has none, those its machine code was seen to read. One the
/// binary's call leaves undefined and the callee is not seen to read is
/// none of them.
fn wanted(unit: &Unit, case: &Case, target: Option<u64>, site: Option<&Site>) -> Vec<Want> {
    let Some(target) = target else {
        return Vec::new();
    };
    if case.result_addresses.contains(&target) {
        return Vec::new();
    }
    let program = &unit.program;
    let convention = unit.convention;
    let declared = program.declared.get(&target);
    let declared = declared.filter(|declared| declared.ret != Some(Returned::Other));
    let read = |register: RegisterIndex| {
        program
            .reads(target, &unit.data)
            .registers
            .get(&register)
            .copied()
    };
    let word = |bits| Kind::Integer {
        bits,
        signed: false,
    };
    let (kinds, observed) = match declared.and_then(|declared| declared.params.clone()) {
        Some(kinds) => (kinds, false),
        None if convention == Convention::Win64 => {
            // A position is an integer's or a float's.
            let registers = convention.arguments().iter();
            let kinds: Vec<Option<Kind>> = registers
                .zip(convention.float_arguments())
                .map(|(integer, float)| {
                    read(*integer)
                        .map(word)
                        .or_else(|| read(*float).map(|bits| Kind::Float { bits: bits.max(32) }))
                })
                .collect();
            let count = kinds
                .iter()
                .rposition(Option::is_some)
                .map_or(0, |last| last + 1);
            let kinds = kinds[..count].iter().map(|kind| kind.unwrap_or(word(0)));
            (kinds.collect(), true)
        }
        None => {
            let count = |registers: &[RegisterIndex]| {
                registers
                    .iter()
                    .rposition(|register| read(*register).is_some())
                    .map_or(0, |last| last + 1)
            };
            let integers = convention.arguments();
            let floats = convention.float_arguments();
            let kinds = integers[..count(integers)]
                .iter()
                .map(|register| word(read(*register).unwrap_or(0)))
                .chain(floats[..count(floats)].iter().map(|register| Kind::Float {
                    bits: read(*register).map_or(0, |bits| bits.max(32)),
                }));
            (kinds.collect(), true)
        }
    };
    let packed = unit.further_on_stack;
    let mut counts = (0, 0);
    places(convention, packed, &kinds)
        .into_iter()
        .enumerate()
        .filter_map(|(index, place)| {
            let kind = kinds[index];
            let float = matches!(kind, Kind::Float { .. });
            let count = if float { &mut counts.1 } else { &mut counts.0 };
            let position = *count;
            *count += 1;
            let undefined = !observed
                && !float
                && site.is_some_and(|site| site.undefined.get(position) == Some(&true));
            let seen = || match place {
                AbiLocation::Register(register) => read(register).is_some(),
                AbiLocation::Stack(_) => false,
            };
            (kind.bits() > 0 && (!undefined || seen())).then(|| Want {
                position,
                float,
                bits: kind.width(convention),
                place,
                before: kinds[..=index].to_vec(),
                convention,
            })
        })
        .collect()
}

/// The registers each variable of `ir` may hold the entry value of, of those the code sets to
/// the undefined value before its first instruction.
fn unset_on_entry(ir: &FunctionIr) -> BTreeMap<RegisterIndex, BTreeSet<RegisterIndex>> {
    let mut held: BTreeMap<RegisterIndex, BTreeSet<RegisterIndex>> = BTreeMap::new();
    let entry = ir.code.blocks.iter().take(1).flat_map(|block| &block.stmts);
    for stmt in entry.take_while(|stmt| stmt.at.is_none()) {
        if let StmtKind::Assign {
            dest,
            value:
                Expr::Apply {
                    op: Operation::Undefined,
                    ..
                },
        } = &stmt.kind
        {
            let register = ir.code.variable_registers.get(&dest.index);
            held.entry(dest.index)
                .or_default()
                .insert(register.copied().unwrap_or(dest.index));
        }
    }
    loop {
        let mut changed = false;
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            if let StmtKind::Assign {
                dest,
                value: Expr::Reg { index, .. },
            } = &stmt.kind
                && let Some(registers) = held.get(index).cloned()
            {
                let copy = held.entry(dest.index).or_default();
                let before = copy.len();
                copy.extend(registers);
                changed |= copy.len() > before;
            }
        }
        if !changed {
            return held;
        }
    }
}

/// Whether two runs of the interpreter agree on what the comparison reads.
fn same_run(unit: &Unit, case: &Case, a: &IrRun, b: &IrRun) -> bool {
    same_run_passing(unit, case, [a, b], None)
}

/// Whether two runs agree, but for arguments that are what a register held on entry: in the
/// second run the value `entered` gives, where vlk finds that register unset.
fn same_run_passing(
    unit: &Unit,
    case: &Case,
    [a, b]: [&IrRun; 2],
    entered: Option<(RegisterIndex, u64)>,
) -> bool {
    let unset = |site: Option<&Site>, position: usize, bits: u32, passed: u64| {
        let registers = site.and_then(|site| site.entered.get(position));
        entered.is_some_and(|(register, value)| {
            (passed ^ value) & mask(bits) == 0
                && registers.is_some_and(|registers| registers.contains(&register))
        })
    };
    let bits = case
        .ret_bits
        .unwrap_or_else(|| case.ret.map_or(0, Kind::bits));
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
            let callee = x.target.and_then(|target| unit.callee_at(target));
            let named = (site.and_then(|site| site.named))
                .or_else(|| callee.and_then(|callee| callee.named));
            x.target == y.target
                && x.strings == y.strings
                && wanted(unit, case, x.target, site).iter().all(|want| {
                    want.of(x).is_none_or(|value| {
                        want.of(y).is_none_or(|other| {
                            (value ^ other) & mask(want.bits) == 0
                                || !want.float && unset(site, want.position, want.bits, other)
                        })
                    })
                })
                && site.is_none_or(|site| {
                    site.integers.iter().enumerate().all(|(position, bits)| {
                        site.undefined[position]
                            || site.zero[position] && unit.ignored(x.target, position)
                            || unit
                                .passed(x, named, position)
                                .zip(unit.passed(y, named, position))
                                .is_none_or(|(p, q)| {
                                    (p ^ q) & mask(*bits) == 0
                                        || unset(Some(site), position, *bits, q)
                                })
                    })
                })
        })
}

/// The further word of the result where the machine code leaves `register` as
/// it was entered with, `value` in the run `other`, and which is all that tells
/// the two runs apart. The word is then undefined.
fn unset_word(
    unit: &Unit,
    case: &Case,
    [run, other]: [&IrRun; 2],
    register: RegisterIndex,
    value: u64,
) -> Option<Range<u64>> {
    let Passing::Direct(pieces) = &case.result.as_ref()?.abi.passing else {
        return None;
    };
    let place = pieces.iter().skip(1).find_map(|piece| {
        let at = result_place(unit.isa) + piece.object_offset;
        (piece.location == AbiLocation::Register(register)).then_some(at..at + piece.bytes)
    })?;
    let Outcome::Return { memory, .. } = &other.outcome else {
        return None;
    };
    let kept = place
        .clone()
        .zip(value.to_le_bytes())
        .all(|(address, byte)| memory.get(&address) == Some(&byte));
    (kept && same_run_without(unit, case, [run, other], std::slice::from_ref(&place)))
        .then_some(place)
}

/// The further words of the result, in parts of `size` bytes, that differ where the
/// frame or a register a call changed held something else, and are all that tells the two
/// runs apart: the machine code makes them of what nothing defines.
fn undefined_parts(
    unit: &Unit,
    case: &Case,
    runs: [&IrRun; 2],
    size: Option<u64>,
) -> Vec<Range<u64>> {
    let (
        Some(Object {
            abi:
                ValueAbi {
                    passing: Passing::Direct(pieces),
                    ..
                },
            ..
        }),
        [
            Outcome::Return { memory: a, .. },
            Outcome::Return { memory: b, .. },
        ],
    ) = (&case.result, runs.map(|run| &run.outcome))
    else {
        return Vec::new();
    };
    let words: Vec<Range<u64>> = pieces
        .iter()
        .skip(1)
        .flat_map(|piece| {
            let at = result_place(unit.isa) + piece.object_offset;
            let part = size.unwrap_or(piece.bytes);
            (at..at + piece.bytes)
                .step_by(part as usize)
                .map(move |start| start..start + part)
        })
        .filter(|word| {
            word.clone()
                .any(|address| a.get(&address) != b.get(&address))
        })
        .collect();
    if same_run_without(unit, case, runs, &words) {
        words
    } else {
        Vec::new()
    }
}

/// Whether two runs agree on what the comparison reads but for the bytes in
/// `places`.
fn same_run_without(unit: &Unit, case: &Case, runs: [&IrRun; 2], places: &[Range<u64>]) -> bool {
    let [a, b] = runs.map(|run| {
        let mut run = run.clone();
        if let Outcome::Return { memory, .. } = &mut run.outcome {
            memory.retain(|address, _| !places.iter().any(|place| place.contains(address)));
        }
        run
    });
    same_run(unit, case, &a, &b)
}

/// What the checks of one function found.
#[derive(Debug, Clone)]
pub struct Checked {
    pub label: String,
    pub address: u64,
    pub verdict: Verdict,
    pub trials: usize,
    pub canonical: BTreeMap<&'static str, usize>,
    /// Whether an argument is what a register held on entry that vlk finds unset there.
    pub passes_unset: bool,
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
    static DRIVERS: [std::sync::OnceLock<PathBuf>; 2] = [const { std::sync::OnceLock::new() }; 2];
    let further = usize::from(!host.flags.is_empty());
    DRIVERS[further].get_or_init(|| {
        let directory =
            crate::support::execution::scratch_dir(&format!("execution-driver-{further}"));
        std::fs::write(
            directory.join("driver.c"),
            format!("{}\n{}", host.header, include_str!("oracle/driver.c")),
        )
        .expect("writing the driver");
        let compiled = clang(
            &directory,
            &[host.flags, &[LEVEL, "-w", "-c", "driver.c"]].concat(),
        );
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
    let mut flags = flags();
    flags.extend(host.flags);
    let mut failures = BTreeMap::new();
    for (index, case) in cases {
        std::fs::write(
            scratch.join(format!("f{index}.c")),
            translation_unit(case, *index),
        )
        .unwrap_or_else(|error| panic!("f{index}.c: {error}"));
    }
    let named = |indices: &[usize], extension: &str| -> Vec<String> {
        indices
            .iter()
            .map(|index| format!("f{index}.{extension}"))
            .collect()
    };
    // The functions compile at once, and again without those that do not
    // when any does not.
    let mut alive: Vec<usize> = cases.iter().map(|(index, _)| *index).collect();
    for (from, language, stage) in [
        (
            "c",
            "c",
            &["-S", "-emit-llvm", "-Xclang", "-disable-llvm-passes"][..],
        ),
        ("ll", "ir", &["-c"]),
    ] {
        let compile = |indices: &[usize]| {
            let mut command = Command::new(compiler());
            command.args(&flags).args([LEVEL, "-ferror-limit=0"]);
            crate::common::compiler::for_many_files(command.args(stage), language)
                .current_dir(scratch)
                .args(named(indices, from))
                .output()
                .unwrap_or_else(|error| panic!("{}: {error}", compiler().display()))
        };
        if !compile(&alive).status.success() {
            alive.retain(|index| {
                let compiled = compile(&[*index]);
                if !compiled.status.success() {
                    let stderr = String::from_utf8_lossy(&compiled.stderr);
                    let message = stderr
                        .lines()
                        .find_map(|line| line.split_once("error: "))
                        .map_or(&*stderr, |(_, message)| message);
                    // An integer in the binary's system, a pointer or a wider one in this one.
                    let other_type = ["'pthread_t ", "'pthread_key_t *"]
                        .iter()
                        .any(|ty| cfg!(target_os = "macos") && message.contains(ty));
                    let reason = if other_type {
                        "the host declares a type of pthread.h otherwise".to_owned()
                    } else {
                        format!("{UNCOMPILED}: {message}")
                    };
                    failures.insert(*index, reason);
                }
                compiled.status.success()
            });
        }
        if alive.is_empty() {
            return (None, failures);
        }
        if from == "c" {
            for file in named(&alive, "ll") {
                let path = scratch.join(&file);
                let ir = std::fs::read_to_string(&path)
                    .unwrap_or_else(|error| panic!("{file}: {error}"));
                std::fs::write(&path, with_unpassed(&ir, unit.isa))
                    .unwrap_or_else(|error| panic!("{file}: {error}"));
            }
        }
    }
    let driver = driver_object(host);
    let driver = driver.to_str().expect("a driver path in UTF-8");
    loop {
        std::fs::write(scratch.join("callees.c"), callee_unit(unit, &alive, cases))
            .expect("writing the callees");
        let objects = named(&alive, "o");
        let mut arguments: Vec<&str> = vec![LEVEL, "-w", "-o", "program", driver, "callees.c"];
        arguments.extend(host.flags);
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
    let indexed: Vec<(usize, &Case)> = cases.iter().enumerate().collect();
    let batches: Vec<&[(usize, &Case)]> = indexed.chunks(BATCH).collect();
    let checked = crate::common::in_parallel_on(workers, &batches, |batch| {
        let directory = scratch.join(format!("b{}", batch[0].0));
        std::fs::create_dir_all(&directory).expect("a batch directory");
        check_batch(unit, host, batch, &directory, &image)
    });
    checked.into_iter().flatten().collect()
}

fn check_batch(
    unit: &Unit,
    host: &Host,
    batch: &[(usize, &Case)],
    scratch: &Path,
    image: &Path,
) -> Vec<Checked> {
    let (program, failures) = build(unit, host, batch, scratch);
    let mut results = Vec::new();
    for (index, case) in batch {
        let mut result = Checked {
            label: case.label.clone(),
            address: case.address,
            verdict: Verdict::NotComparable(String::new()),
            trials: 0,
            canonical: BTreeMap::new(),
            passes_unset: false,
            skipped: BTreeMap::new(),
            coverage: (0, case.lifted.code.blocks.len()),
        };
        if let Some(message) = failures.get(index) {
            result.verdict = Verdict::NotComparable(message.clone());
            results.push(result);
            continue;
        }
        let trials = trials(case, &unit.rows, &unit.entry);
        let mut difference = None;
        let mut runs = Vec::new();
        let mut requests = String::new();
        for trial in &trials {
            let mut run = interpret(unit, &unit.data, case, trial, &trial.registers, Flip::None);
            // A trial the interpreter does not finish is not compared, so
            // the program does not run it.
            if matches!(run.outcome, Outcome::Unknown(_)) {
                runs.push((run, false, false, false));
                continue;
            }
            let unread = |register: RegisterIndex| {
                !trial.registers.iter().any(|(index, _)| *index == register)
            };
            let mut unset = Vec::new();
            let hidden = unit
                .convention
                .arguments()
                .iter()
                .chain(unit.convention.float_arguments())
                .copied()
                .chain(unit.convention.indirect_result())
                .filter(|register| unread(*register))
                .find(|register| {
                    let mut registers = trial.registers.clone();
                    let key = 0x1_0000 + u64::from(*register);
                    let value = !eval::hash(trial.seed, key);
                    registers.push((*register, value));
                    let other = interpret(unit, &unit.data, case, trial, &registers, Flip::None);
                    if same_run(unit, case, &run, &other) {
                        return false;
                    }
                    if same_run_passing(unit, case, [&run, &other], Some((*register, value))) {
                        result.passes_unset = true;
                        return false;
                    }
                    let word = unset_word(unit, case, [&run, &other], *register, value);
                    let found = word.is_some();
                    unset.extend(word);
                    !found
                });
            if let Some(register) = hidden {
                difference.get_or_insert(format!(
                    "{}: reads {}, which is no parameter",
                    trial.name(),
                    vlk::ir::reg_name(case.lifted.isa, register, 64)
                ));
                runs.push((run, true, false, false));
                continue;
            }
            run.unset = unset;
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
            let other = interpret(unit, &unit.data, case, trial, &others, Flip::None);
            let foreign = !same_run_without(unit, case, [&run, &other], &run.unset);
            let framed = interpret(
                unit,
                &unit.framed,
                case,
                trial,
                &trial.registers,
                Flip::None,
            );
            let mut unwritten = !same_run(unit, case, &run, &framed);
            if unwritten {
                let words = undefined_parts(unit, case, [&run, &framed], None);
                unwritten = words.is_empty();
                run.unset.extend(words);
            }
            if case.result.is_some() {
                let other = interpret(
                    unit,
                    &unit.data,
                    case,
                    trial,
                    &trial.registers,
                    Flip::Unreliable,
                );
                let bytes = undefined_parts(unit, case, [&run, &other], Some(1));
                run.unset.extend(bytes);
            }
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
            let program = program
                .as_ref()
                .expect("a program for a function that compiles");
            run_program(program, image, &requests)
        };
        let c_runs = match parse(&output, sent) {
            // A program killed for its time says nothing of the runs it did
            // not send.
            Ok(runs) if killed => runs
                .into_iter()
                .map(|run| match run.end.0.as_str() {
                    "stopped" => CRun {
                        end: ("killed".to_owned(), 0),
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
                    result.passes_unset |= canonical.contains(&PASSED_UNSET);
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
                        "{} ({}): {detail}",
                        trial.name(),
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
            "execution: {} of {} functions compared, {} differ",
            self.comparable,
            self.discovered,
            self.comparable - self.agree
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
    let mut passing_unset = Vec::new();
    let mut disagreements = Vec::new();
    let mut uncompiled = Vec::new();
    let mut unknown = Vec::new();
    let mut trials = 0;
    let (mut entered, mut blocks) = (0, 0);
    let (mut cases, mut undeclared) = (0, 0);
    for (unit, settled, checked) in results {
        cases += unit.cases.len();
        undeclared += unit
            .cases
            .iter()
            .filter(|case| {
                let known = unit.program.declared.get(&case.address);
                known.is_none_or(|known| *known == Declaration::default())
            })
            .count();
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
                    if text.starts_with(UNCOMPILED) {
                        uncompiled.push(format!("{label}: {text}"));
                    } else if text.starts_with(UNKNOWN) {
                        unknown.push(format!("{label}: {text}"));
                    }
                }
                Verdict::Agree { .. } => {}
            }
        }
        let unset = checked.iter().filter(|checked| checked.passes_unset);
        passing_unset.extend(unset.map(|checked| checked.label.clone()));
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
    writeln!(
        text,
        "functions run whose interface nothing declares: {undeclared} of {cases}"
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
    writeln!(
        text,
        "\npass a register unset on entry ({}):",
        passing_unset.len()
    )
    .expect("writing to a String");
    for label in &passing_unset {
        writeln!(text, "  {label}").expect("writing to a String");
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
/// fixtures validated, every fact refuted, and every application checked as a
/// whole; one checked only by its statements was proved by them.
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
        let none = BTreeMap::new();
        let verdicts = self
            .verdicts
            .get(&(tag.to_owned(), function))
            .unwrap_or(&none);
        let all = verdicts.keys().all(|verdict| verdict == "proved");
        let refuted = ["not proved", "fact refuted"]
            .iter()
            .any(|verdict| verdicts.contains_key(*verdict));
        let shown = if verdicts.is_empty() {
            "0 proved".to_owned()
        } else {
            let counts: Vec<String> = verdicts
                .iter()
                .map(|(verdict, count)| format!("{count} {verdict}"))
                .collect();
            counts.join(", ")
        };
        Some((all, refuted, shown))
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
                Verdict::NotComparable(text) => {
                    text.split_whitespace().collect::<Vec<_>>().join(" ")
                }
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
