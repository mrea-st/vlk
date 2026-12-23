//! Where each calling convention passes values, held against what the
//! compiler does: functions of random signatures copy their arguments to
//! fixed memory and return a value from it. Each runs with the arguments
//! where [`Abi::place`] puts them. A target the compiler cannot build for is
//! skipped.

use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

use crate::common;

use vlk::eval;
use vlk::program::Program;
use vlk::target::{FloatAbi, Format, Isa};
use vlk::types::abi::{LayoutField, LayoutKind, TypeLayout};
use vlk::types::{Abi, AbiLocation, AbiPiece, Convention, Passing, Precision, ValueAbi};

/// Where the functions leave their arguments, one every 64 bytes.
const TAKEN: u64 = 0x10_0000;
/// The value they return.
const GIVEN: u64 = 0x20_0000;
/// Where a caller has room for a result in memory.
const ROOM: u64 = 0x30_0000;
/// Values passed by reference.
const REFERENCED: u64 = 0x40_0000;
const SIGNATURES: usize = 120;

struct Target {
    name: &'static str,
    flags: &'static [&'static str],
    attribute: &'static str,
    abi: Abi,
    /// The alignment of a 64-bit scalar.
    wide_alignment: u64,
    /// The size and alignment of a `long double` that is no `double`.
    long_double: Option<(u64, u64)>,
    /// Whether the compiler has a 128-bit integer.
    int128: bool,
    variadic: bool,
}

const fn abi(convention: Convention, format: Format) -> Abi {
    Abi {
        convention,
        format,
        floats: FloatAbi::Double,
        big_endian: false,
        wide_uses_registers: true,
    }
}

const fn target(name: &'static str, flags: &'static [&'static str], abi: Abi) -> Target {
    Target {
        name,
        flags,
        attribute: "",
        abi,
        wide_alignment: 8,
        long_double: None,
        int128: false,
        variadic: true,
    }
}

const fn i386(
    name: &'static str,
    flags: &'static [&'static str],
    attribute: &'static str,
    abi: Abi,
) -> Target {
    Target {
        attribute,
        wide_alignment: match abi.format {
            Format::Coff => 8,
            _ => 4,
        },
        long_double: match abi.format {
            Format::Coff => None,
            Format::MachO => Some((16, 16)),
            _ => Some((12, 4)),
        },
        variadic: attribute.is_empty(),
        ..target(name, flags, abi)
    }
}

const LINUX32: &[&str] = &["--target=i386-linux-gnu"];
const WINDOWS32: &[&str] = &["--target=i686-pc-windows-msvc"];

const TARGETS: &[Target] = &[
    Target {
        long_double: Some((16, 16)),
        int128: true,
        ..target(
            "x86_64",
            &["--target=x86_64-linux-gnu"],
            abi(Convention::SysV, Format::Elf),
        )
    },
    Target {
        long_double: Some((16, 16)),
        int128: true,
        ..target(
            "x86_64-apple",
            &["--target=x86_64-apple-macos13"],
            abi(Convention::SysV, Format::MachO),
        )
    },
    Target {
        int128: true,
        ..target(
            "x86_64-windows",
            &["--target=x86_64-pc-windows-msvc"],
            abi(Convention::Win64, Format::Coff),
        )
    },
    Target {
        long_double: Some((16, 16)),
        int128: true,
        ..target(
            "aarch64",
            &["--target=aarch64-linux-gnu"],
            abi(Convention::Aapcs64, Format::Elf),
        )
    },
    Target {
        int128: true,
        ..target(
            "arm64-apple",
            &["--target=arm64-apple-macos13"],
            abi(Convention::AppleArm64, Format::MachO),
        )
    },
    Target {
        int128: true,
        ..target(
            "arm64-windows",
            &["--target=aarch64-pc-windows-msvc"],
            abi(Convention::Aapcs64, Format::Coff),
        )
    },
    target(
        "arm-hard",
        &["--target=armv7-linux-gnueabihf", "-marm"],
        abi(Convention::Aapcs32, Format::Elf),
    ),
    target(
        "arm-soft",
        &["--target=armv7-linux-gnueabi", "-marm"],
        Abi {
            floats: FloatAbi::Soft,
            ..abi(Convention::Aapcs32, Format::Elf)
        },
    ),
    target(
        "armeb",
        &["--target=armebv7-linux-gnueabihf", "-marm"],
        Abi {
            big_endian: true,
            ..abi(Convention::Aapcs32, Format::Elf)
        },
    ),
    Target {
        long_double: Some((16, 16)),
        int128: true,
        ..target(
            "riscv64",
            &[
                "--target=riscv64-unknown-elf",
                "-march=rv64gc",
                "-mabi=lp64d",
            ],
            abi(Convention::Lp64, Format::Elf),
        )
    },
    Target {
        long_double: Some((16, 16)),
        int128: true,
        ..target(
            "riscv64-single",
            &[
                "--target=riscv64-unknown-elf",
                "-march=rv64gc",
                "-mabi=lp64f",
            ],
            Abi {
                floats: FloatAbi::Single,
                ..abi(Convention::Lp64, Format::Elf)
            },
        )
    },
    Target {
        long_double: Some((16, 16)),
        int128: true,
        ..target(
            "riscv64-soft",
            &[
                "--target=riscv64-unknown-elf",
                "-march=rv64gc",
                "-mabi=lp64",
            ],
            Abi {
                floats: FloatAbi::Soft,
                ..abi(Convention::Lp64, Format::Elf)
            },
        )
    },
    Target {
        long_double: Some((16, 16)),
        ..target(
            "riscv32",
            &[
                "--target=riscv32-unknown-elf",
                "-march=rv32gc",
                "-mabi=ilp32d",
            ],
            abi(Convention::Ilp32, Format::Elf),
        )
    },
    Target {
        long_double: Some((16, 16)),
        ..target(
            "riscv32-soft",
            &[
                "--target=riscv32-unknown-elf",
                "-march=rv32gc",
                "-mabi=ilp32",
            ],
            Abi {
                floats: FloatAbi::Soft,
                ..abi(Convention::Ilp32, Format::Elf)
            },
        )
    },
    target(
        "mipsel",
        &[
            "--target=mipsel-linux-gnu",
            "-march=mips32r2",
            "-mno-abicalls",
            "-G0",
        ],
        abi(Convention::O32, Format::Elf),
    ),
    target(
        "mips",
        &[
            "--target=mips-linux-gnu",
            "-march=mips32r2",
            "-mno-abicalls",
            "-G0",
        ],
        Abi {
            big_endian: true,
            ..abi(Convention::O32, Format::Elf)
        },
    ),
    Target {
        long_double: Some((16, 16)),
        int128: true,
        ..target(
            "mips64el",
            &[
                "--target=mips64el-linux-gnuabi64",
                "-march=mips64r2",
                "-mno-abicalls",
                "-G0",
            ],
            abi(Convention::N64, Format::Elf),
        )
    },
    Target {
        long_double: Some((16, 16)),
        int128: true,
        ..target(
            "mips64",
            &[
                "--target=mips64-linux-gnuabi64",
                "-march=mips64r2",
                "-mno-abicalls",
                "-G0",
            ],
            Abi {
                big_endian: true,
                ..abi(Convention::N64, Format::Elf)
            },
        )
    },
    target(
        "powerpc",
        &["--target=powerpc-linux-gnu", "-mlong-double-64"],
        Abi {
            big_endian: true,
            ..abi(Convention::PowerPc, Format::Elf)
        },
    ),
    Target {
        long_double: Some((16, 16)),
        int128: true,
        ..target(
            "powerpc64le",
            &["--target=powerpc64le-linux-gnu", "-mabi=ibmlongdouble"],
            abi(Convention::Elfv2, Format::Elf),
        )
    },
    Target {
        long_double: Some((16, 16)),
        int128: true,
        ..target(
            "powerpc64",
            &[
                "--target=powerpc64-linux-gnu",
                "-mabi=elfv2",
                "-mabi=ibmlongdouble",
            ],
            Abi {
                big_endian: true,
                ..abi(Convention::Elfv2, Format::Elf)
            },
        )
    },
    i386("i386", LINUX32, "", abi(Convention::Cdecl, Format::Elf)),
    i386(
        "i386-apple",
        &["--target=i386-apple-macos10.13"],
        "",
        abi(Convention::Cdecl, Format::MachO),
    ),
    i386(
        "i386-windows",
        WINDOWS32,
        "",
        abi(Convention::Cdecl, Format::Coff),
    ),
    i386(
        "i386-stdcall",
        WINDOWS32,
        "__stdcall",
        abi(Convention::Stdcall, Format::Coff),
    ),
    i386(
        "i386-fastcall",
        WINDOWS32,
        "__fastcall",
        abi(Convention::Fastcall, Format::Coff),
    ),
    i386(
        "i386-fastcall-linux",
        LINUX32,
        "__attribute__((fastcall))",
        abi(Convention::Fastcall, Format::Elf),
    ),
    i386(
        "i386-regparm",
        LINUX32,
        "__attribute__((regparm(3)))",
        abi(Convention::Regparm, Format::Elf),
    ),
];

/// The sequence that makes the signatures and the values.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(1);
        eval::hash(0x51_7c_c1_b7, self.0)
    }

    fn below(&mut self, limit: u64) -> u64 {
        self.next() % limit
    }
}

/// A type with its C spelling around a name.
#[derive(Clone)]
struct Type {
    before: String,
    after: String,
    layout: TypeLayout,
    signed: bool,
}

impl Type {
    fn declare(&self, name: &str) -> String {
        format!("{} {name}{}", self.before, self.after)
    }
}

fn scalar(target: &Target, random: &mut Random, unnamed: bool) -> Type {
    let of = |before: &str, size: u64, alignment: u64, kind: LayoutKind| Type {
        before: before.to_owned(),
        after: String::new(),
        layout: TypeLayout {
            size,
            alignment: Some(alignment),
            kind,
            trivial: true,
        },
        signed: before.starts_with("signed"),
    };
    let word = vlk::arch::pointer_bytes(isa(target));
    let float = |name, precision: Precision| {
        let size = u64::from(precision.bits() / 8);
        let alignment = if size == 8 { target.wide_alignment } else { 4 };
        of(name, size, alignment, LayoutKind::Float(precision))
    };
    loop {
        return match random.below(13) {
            0 if !unnamed => of("signed char", 1, 1, LayoutKind::Integer),
            1 if !unnamed => of("signed short", 2, 2, LayoutKind::Integer),
            2 if !unnamed => of("unsigned char", 1, 1, LayoutKind::Integer),
            3 | 4 => of("signed int", 4, 4, LayoutKind::Integer),
            5 | 6 => of(
                "signed long long",
                8,
                target.wide_alignment,
                LayoutKind::Integer,
            ),
            7 => of("void *", word.into(), word.into(), LayoutKind::Pointer),
            8 if !unnamed => float("float", Precision::Single),
            9 | 10 => float("double", Precision::Double),
            11 if target.int128 => of("signed __int128", 16, 16, LayoutKind::Integer),
            12 => match target.long_double {
                Some((size, alignment)) => {
                    of("long double", size, alignment, LayoutKind::LongDouble)
                }
                None => continue,
            },
            _ => continue,
        };
    }
}

/// A structure or union of up to four members.
fn composite(target: &Target, random: &mut Random, depth: u8) -> Type {
    let union = random.below(8) == 0;
    // One in three has members of a single type, as homogeneous ones do.
    let alike = (random.below(3) == 0).then(|| scalar(target, random, false));
    let mut fields = Vec::new();
    let mut body = String::new();
    let (mut end, mut alignment) = (0u64, 1u64);
    for index in 0..=random.below(4) {
        let mut member = match &alike {
            Some(ty) => ty.clone(),
            None if depth == 0 && random.below(5) == 0 => composite(target, random, 1),
            None => scalar(target, random, false),
        };
        if random.below(5) == 0 {
            let count = 1 + random.below(3);
            member.after = format!("[{count}]");
            member.layout = TypeLayout {
                size: member.layout.size * count,
                alignment: member.layout.alignment,
                kind: LayoutKind::Array {
                    element: Box::new(member.layout),
                    count,
                },
                trivial: true,
            };
        }
        let aligned = member.layout.alignment.expect("an alignment");
        let offset = if union {
            0
        } else {
            end.next_multiple_of(aligned)
        };
        alignment = alignment.max(aligned);
        write!(body, "{}; ", member.declare(&format!("m{index}"))).expect("a string");
        end = end.max(offset + member.layout.size);
        fields.push(LayoutField {
            bit_offset: offset * 8,
            bit_size: None,
            defined: true,
            layout: member.layout,
        });
    }
    let mut attribute = "";
    if random.below(10) == 0 {
        attribute = "__attribute__((aligned(16))) ";
        alignment = 16;
    }
    let (keyword, kind) = if union {
        ("union", LayoutKind::Union(fields))
    } else {
        ("struct", LayoutKind::Struct(fields))
    };
    Type {
        before: format!("{keyword} {attribute}{{ {body}}}"),
        after: String::new(),
        layout: TypeLayout {
            size: end.next_multiple_of(alignment),
            alignment: Some(alignment),
            kind,
            trivial: true,
        },
        signed: false,
    }
}

struct Signature {
    arguments: Vec<Type>,
    named: Option<usize>,
    result: Option<Type>,
}

fn signature(target: &Target, random: &mut Random) -> Signature {
    let count = 1 + random.below(12) as usize;
    let named = (target.variadic && random.below(4) == 0).then(|| 1 + random.below(3) as usize);
    let count = count.max(named.unwrap_or(0));
    let small = |random: &mut Random, unnamed| {
        loop {
            let ty = if random.below(3) == 0 {
                composite(target, random, 0)
            } else {
                scalar(target, random, unnamed)
            };
            if ty.layout.size <= 64 {
                return ty;
            }
        }
    };
    let arguments = (0..count)
        .map(|index| small(random, named.is_some_and(|named| index + 1 >= named)))
        .collect();
    let result = (random.below(5) != 0).then(|| small(random, false));
    Signature {
        arguments,
        named,
        result,
    }
}

fn source(target: &Target, signatures: &[Signature]) -> String {
    let mut text = String::new();
    for (number, signature) in signatures.iter().enumerate() {
        let mut define = |name: &str, ty: &Type| {
            writeln!(
                text,
                "typedef {};\n_Static_assert(sizeof({name}) == {} && _Alignof({name}) == {}, \"{name}\");",
                ty.declare(name),
                ty.layout.size,
                ty.layout.alignment.expect("an alignment"),
            )
            .expect("a string");
        };
        for (index, ty) in signature.arguments.iter().enumerate() {
            define(&format!("t{number}_{index}"), ty);
        }
        let result = match &signature.result {
            Some(ty) => {
                define(&format!("r{number}"), ty);
                format!("r{number}")
            }
            None => "void".to_owned(),
        };
        let named = signature.named.unwrap_or(signature.arguments.len());
        let mut parameters: Vec<_> = (0..named)
            .map(|index| format!("t{number}_{index} a{index}"))
            .collect();
        if signature.named.is_some() {
            parameters.push("...".to_owned());
        }
        writeln!(
            text,
            "{result} {} f{number}({}) {{",
            target.attribute,
            parameters.join(", ")
        )
        .expect("a string");
        if signature.named.is_some() {
            writeln!(
                text,
                "__builtin_va_list list; __builtin_va_start(list, a{});",
                named - 1
            )
            .expect("a string");
        }
        for index in 0..signature.arguments.len() {
            let value = if index < named {
                format!("a{index}")
            } else {
                format!("__builtin_va_arg(list, t{number}_{index})")
            };
            writeln!(
                text,
                "*(volatile t{number}_{index} *){:#x} = {value};",
                TAKEN + index as u64 * 64
            )
            .expect("a string");
        }
        if signature.result.is_some() {
            writeln!(text, "return *(r{number} *){GIVEN:#x};").expect("a string");
        }
        text.push_str("}\n");
    }
    text
}

/// The bytes of a value of the type in memory: floats are numbers.
fn value(target: &Target, layout: &TypeLayout, random: &mut Random) -> Vec<u8> {
    let mut bytes = vec![0; layout.size as usize];
    fill(target, layout, random, &mut bytes);
    bytes
}

fn fill(target: &Target, layout: &TypeLayout, random: &mut Random, bytes: &mut [u8]) {
    let number = random.below(1 << 20) as i32 - (1 << 19);
    let little = match &layout.kind {
        LayoutKind::Struct(fields) | LayoutKind::Union(fields) => {
            for field in fields {
                let start = (field.bit_offset / 8) as usize;
                let end = start + field.layout.size as usize;
                fill(target, &field.layout, random, &mut bytes[start..end]);
            }
            return;
        }
        LayoutKind::Array { element, .. } => {
            for bytes in bytes.chunks_mut(element.size as usize) {
                fill(target, element, random, bytes);
            }
            return;
        }
        LayoutKind::Float(Precision::Single) => (number as f32).to_le_bytes().to_vec(),
        LayoutKind::Float(Precision::Double) => f64::from(number).to_le_bytes().to_vec(),
        LayoutKind::LongDouble if x87(target) => {
            let mut bytes = (random.next() | 1 << 63).to_le_bytes().to_vec();
            bytes.extend((0x3fff_u16 + (number as u16 & 0xff)).to_le_bytes());
            bytes.resize(layout.size as usize, 0);
            bytes
        }
        LayoutKind::LongDouble if elfv2(target) => {
            // The larger double comes first, whatever the byte order.
            for (part, bytes) in [f64::from(number), 0.5].iter().zip(bytes.chunks_mut(8)) {
                bytes.copy_from_slice(&if target.abi.big_endian {
                    part.to_be_bytes()
                } else {
                    part.to_le_bytes()
                });
            }
            return;
        }
        _ => bytes.iter().map(|_| random.next() as u8).collect(),
    };
    bytes.copy_from_slice(&little);
    if target.abi.big_endian {
        bytes.reverse();
    }
}

fn isa(target: &Target) -> Isa {
    match target.abi.convention {
        Convention::SysV | Convention::Win64 => Isa::X86_64,
        Convention::Aapcs64 => Isa::AArch64,
        Convention::Aapcs32 => Isa::Arm32,
        Convention::Lp64 => Isa::RiscV64,
        Convention::Ilp32 => Isa::RiscV32,
        Convention::O32 => Isa::Mips32,
        Convention::N64 => Isa::Mips64,
        Convention::PowerPc => Isa::PowerPc,
        Convention::Elfv2 => Isa::PowerPc64,
        _ => Isa::I386,
    }
}

fn x87(target: &Target) -> bool {
    matches!(isa(target), Isa::X86_64 | Isa::I386)
}

fn elfv2(target: &Target) -> bool {
    target.abi.convention == Convention::Elfv2
}

fn number(target: &Target, bytes: &[u8]) -> u64 {
    let place = |value: u64, byte: &u8| value << 8 | u64::from(*byte);
    if target.abi.big_endian {
        bytes.iter().fold(0, place)
    } else {
        bytes.iter().rev().fold(0, place)
    }
}

/// Whether the target's float registers hold a single as a double.
fn widens(target: &Target, piece: &AbiPiece) -> bool {
    piece.bytes == 4
        && piece.class == Some(vlk::types::RegisterClass::Simd)
        && isa(target).powerpc()
}

/// The registers and memory a call finds.
#[derive(Default)]
struct State {
    registers: std::collections::BTreeMap<u16, u64>,
    memory: std::collections::BTreeMap<u64, u8>,
}

impl State {
    fn put(&mut self, target: &Target, location: AbiLocation, bytes: &[u8]) {
        let base = eval::stack_top(isa(target));
        match location {
            AbiLocation::Register(register) => {
                self.registers.insert(register, number(target, bytes));
            }
            AbiLocation::Stack(offset) => {
                let start = base.wrapping_add_signed(offset);
                self.memory.extend((start..).zip(bytes.iter().copied()));
            }
        }
    }

    fn pass(&mut self, target: &Target, place: &ValueAbi, bytes: &[u8], signed: bool, at: u64) {
        let word = u64::from(vlk::arch::pointer_bytes(isa(target)));
        let pieces = match &place.passing {
            Passing::Direct(pieces) => pieces,
            Passing::Indirect { pointer, .. } => {
                self.memory.extend((at..).zip(bytes.iter().copied()));
                let mut address = at.to_le_bytes()[..word as usize].to_vec();
                if target.abi.big_endian {
                    address.reverse();
                }
                self.put(target, *pointer, &address);
                return;
            }
        };
        for piece in pieces {
            let start = piece.object_offset as usize;
            let bytes = &bytes[start..start + piece.bytes as usize];
            let AbiLocation::Register(register) = piece.location else {
                self.put(target, piece.location, bytes);
                continue;
            };
            let raw = number(target, bytes);
            let bits = piece.bytes * 8;
            let unused = !(u64::MAX >> (64 - bits)).wrapping_shl(u32::from(piece.low) * 8);
            let mut filled = raw << (piece.low * 8);
            if widens(target, piece) {
                filled = f64::from(f32::from_bits(raw as u32)).to_bits();
            } else if piece.class == Some(vlk::types::RegisterClass::Simd) {
                let before = self.registers.get(&register).copied();
                filled |= unused & before.unwrap_or(u64::MAX);
            } else if place.aggregate {
                filled |= unused & 0xa5a5_a5a5_a5a5_a5a5;
            } else if signed && raw >> (bits - 1) & 1 == 1 {
                filled |= unused;
            }
            if let Some(AbiLocation::Register(copy)) = piece.copy {
                self.registers.insert(copy, filled);
                filled = !filled;
            }
            self.registers.insert(register, filled);
        }
    }
}

/// Whether two objects have the same bits where the type has any.
fn same(target: &Target, place: &ValueAbi, left: &[u8], right: &[u8]) -> bool {
    place.defined_bits.iter().all(|&(offset, count)| {
        (offset..offset + count).all(|bit| {
            let byte = (bit / 8) as usize;
            let shift = if target.abi.big_endian {
                7 - bit % 8
            } else {
                bit % 8
            };
            (left[byte] ^ right[byte]) >> shift & 1 == 0
        })
    })
}

fn returned(
    target: &Target,
    place: &ValueAbi,
    (registers, memory): &eval::State,
    bytes: usize,
) -> Option<Vec<u8>> {
    let mut found = vec![0; bytes];
    let pieces = match &place.passing {
        Passing::Direct(pieces) => pieces,
        Passing::Indirect {
            returned_pointer, ..
        } => {
            if returned_pointer.is_some_and(|register| registers.get(&register) != Some(&ROOM)) {
                return None;
            }
            for (address, byte) in (ROOM..).zip(&mut found) {
                *byte = memory.get(&address).copied().unwrap_or(0);
            }
            return Some(found);
        }
    };
    for piece in pieces {
        let AbiLocation::Register(register) = piece.location else {
            return None;
        };
        let mut value = *registers.get(&register)?;
        if widens(target, piece) {
            value = u64::from((f64::from_bits(value) as f32).to_bits());
        }
        let mut bytes = (value >> (piece.low * 8)).to_le_bytes()[..piece.bytes as usize].to_vec();
        if target.abi.big_endian {
            bytes.reverse();
        }
        let start = piece.object_offset as usize;
        found[start..start + bytes.len()].copy_from_slice(&bytes);
    }
    Some(found)
}

fn words(target: &Target, memory: &std::collections::BTreeMap<u64, u8>) -> Vec<(u64, u64)> {
    let mut words = std::collections::BTreeMap::<u64, [u8; 8]>::new();
    for (address, byte) in memory {
        words.entry(address & !7).or_insert([0xc3; 8])[(address & 7) as usize] = *byte;
    }
    words
        .into_iter()
        .map(|(address, bytes)| (address, number(target, &bytes)))
        .collect()
}

fn check(
    target: &Target,
    program: &Program,
    name: &str,
    signature: &Signature,
    random: &mut Random,
) -> Result<(), String> {
    let layouts: Vec<_> = signature
        .arguments
        .iter()
        .map(|ty| ty.layout.clone())
        .collect();
    let result = signature.result.as_ref().map(|ty| &ty.layout);
    let places = target
        .abi
        .place(&layouts, signature.named, result)
        .map_err(|issue| issue.to_string())?;
    let mut state = State::default();
    if target.abi.convention == Convention::SysV {
        state.registers.insert(0, 8);
    }
    let values: Vec<_> = layouts
        .iter()
        .map(|layout| value(target, layout, random))
        .collect();
    for (index, (place, bytes)) in places.arguments.iter().zip(&values).enumerate() {
        let at = REFERENCED + index as u64 * 64;
        state.pass(target, place, bytes, signature.arguments[index].signed, at);
    }
    let given = result.map(|layout| value(target, layout, random));
    if let (Some(place), Some(bytes)) = (&places.result, &given) {
        if let Passing::Indirect { .. } = place.passing {
            state.pass(target, place, &vec![0; bytes.len()], false, ROOM);
        }
        state.memory.extend((GIVEN..).zip(bytes.iter().copied()));
    }
    let function = program
        .image()
        .functions
        .values()
        .find(|function| {
            function.name.as_deref().is_some_and(|found| {
                found.trim_start_matches(['_', '@']).split('@').next() == Some(name)
            })
        })
        .ok_or("no such function")?;
    let mut ir = vlk::ir::FunctionIr::single_block(isa(target), Vec::new());
    ir.big_endian = target.abi.big_endian;
    ir.blocks = vlk::lift::lift_for_execution(
        program,
        function.addr,
        function.size.ok_or("no size")?,
        &Default::default(),
    )
    .map_err(|error| error.to_string())?;
    let registers: Vec<_> = state.registers.into_iter().collect();
    let after = eval::state_after(
        &ir,
        &eval::Setup {
            seed: 1,
            convention: eval::Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers: &registers,
            memory: &words(target, &state.memory),
            step_limit: 100_000,
        },
    )?;
    for (index, (place, bytes)) in places.arguments.iter().zip(&values).enumerate() {
        let taken: Vec<u8> = (TAKEN + index as u64 * 64..)
            .take(bytes.len())
            .map(|address| after.1.get(&address).copied().unwrap_or(0))
            .collect();
        if !same(target, place, bytes, &taken) {
            return Err(format!("argument {index} of {:?}", places.arguments));
        }
    }
    if let (Some(place), Some(bytes)) = (&places.result, &given)
        && !returned(target, place, &after, bytes.len())
            .is_some_and(|found| same(target, place, bytes, &found))
    {
        return Err(format!("the result, {place:?}"));
    }
    Ok(())
}

fn build(target: &Target, path: &Path, text: &str) -> bool {
    std::fs::write(path, text).expect("the source is written");
    let (compiler, every_target) = common::compiler::cross();
    let output = Command::new(compiler)
        .args(target.flags)
        .args([
            "-O1",
            "-fno-pic",
            "-fomit-frame-pointer",
            "-fno-stack-protector",
            "-fno-vectorize",
            "-fno-slp-vectorize",
            "-Wno-everything",
            "-ffreestanding",
            "-c",
        ])
        .arg(path)
        .arg("-o")
        .arg(path.with_extension("o"))
        .output();
    match output {
        Ok(output) if output.status.success() => true,
        Ok(output) if every_target => {
            panic!(
                "{}: {}",
                target.name,
                String::from_utf8_lossy(&output.stderr)
            )
        }
        _ => {
            vlk_base::skip_test(format!("{}: no compiler on PATH", target.name));
            false
        }
    }
}

#[test]
fn values_go_where_the_compiler_passes_them() {
    let scratch = common::root().join("target/argument-places");
    std::fs::create_dir_all(&scratch).expect("the scratch directory");
    let wrong: Vec<String> = common::in_parallel(TARGETS, |target| {
        let mut random = Random(0);
        let signatures: Vec<_> = (0..SIGNATURES)
            .map(|_| signature(target, &mut random))
            .collect();
        let path = scratch.join(format!("{}.c", target.name));
        if !build(target, &path, &source(target, &signatures)) {
            return Vec::new();
        }
        let image = vlk::lift::load(&path.with_extension("o"))
            .unwrap_or_else(|error| panic!("{}: {error}", target.name));
        let program = Program::new(image);
        signatures
            .iter()
            .enumerate()
            .filter_map(|(number, signature)| {
                let name = format!("f{number}");
                check(target, &program, &name, signature, &mut random)
                    .err()
                    .map(|error| format!("{} {name}: {error}", target.name))
            })
            .collect()
    })
    .concat();
    assert!(
        wrong.is_empty(),
        "{} wrong\n{}",
        wrong.len(),
        wrong.join("\n")
    );
}
