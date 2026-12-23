//! Functions of the test sources, built for every target, run as their source
//! says. Each function's meaning is written here in Rust, from the C source, and
//! the arguments are placed where the target's calling convention puts them:
//! the code as lifted, before any pass, must give the source's result and write
//! the source's bytes in the target's byte order. The recompile comparisons
//! run the printed C of most functions against the IR; for the functions they
//! leave out, those that call or take arguments on the stack, the printed C,
//! compiled and run on this host, must give the source's result here.

use crate::common;
use crate::support::execution;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use object::{Object, ObjectSymbol};
use vlk::eval::{self, Outcome, trials};
use vlk::loader::ArmMode;
use vlk::service::Binary;
use vlk::target::{Format, Isa};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ty {
    I8,
    U8,
    U16,
    I32,
    U32,
    Long,
    ULong,
    I64,
    U64,
    Bool,
    Pointer,
}

impl Ty {
    fn signed(self) -> bool {
        matches!(self, Self::I8 | Self::I32 | Self::Long | Self::I64)
    }
}

/// What the calling convention of a target says about passing integers.
struct Abi {
    isa: Isa,
    big_endian: bool,
    /// The width of a general register.
    register_bits: u32,
    long_bits: u32,
    pointer_bits: u32,
    arguments: Vec<u16>,
    clobbered: &'static [u16],
    /// Where the first argument passed on the stack lies above the stack
    /// pointer, and how many bytes each takes.
    stack: u64,
    slot: u64,
}

impl Abi {
    fn of(image: &vlk::loader::Image) -> Self {
        let isa = image.isa;
        let windows = matches!(image.format, Format::Pe | Format::Coff);
        let register_bits = match isa {
            Isa::I386 | Isa::Arm32 | Isa::Mips32 | Isa::PowerPc | Isa::RiscV32 => 32,
            // Wasm values are i32 or i64, each a value of its own.
            _ => 64,
        };
        let pointer_bits = u32::from(vlk::arch::pointer_bytes(isa)) * 8;
        let (stack, slot) = match isa {
            // The return address, and on Windows the four registers' home.
            Isa::X86_64 if windows => (8 + 32, 8),
            Isa::X86_64 => (8, 8),
            Isa::I386 => (4, 4),
            // Past the 16 bytes the o32 caller keeps for the four in registers.
            Isa::Mips32 => (16, 4),
            // Past the back chain and the saved link register.
            Isa::PowerPc => (8, 4),
            // Past the back chain, the saves of the condition and link
            // registers and of the TOC pointer, and the eight doublewords
            // kept for the arguments in registers.
            Isa::PowerPc64 => (96, 8),
            Isa::Arm32 | Isa::RiscV32 => (0, 4),
            _ => (0, 8),
        };
        // The registers in the order of the target's convention, by the numbers
        // that lifted code gives them.
        let arguments = match isa {
            // rcx, rdx, r8, r9.
            Isa::X86_64 if windows => vec![1, 2, 8, 9],
            // rdi, rsi, rdx, rcx, r8, r9.
            Isa::X86_64 => vec![7, 6, 2, 1, 8, 9],
            Isa::I386 => vec![],
            // r0 to r3.
            Isa::Arm32 => (0..4).collect(),
            // $a0 to $a3 of o32, to $a7 of n64, after $v0 and $v1.
            Isa::Mips32 => (2..6).collect(),
            Isa::Mips64 => (2..10).collect(),
            // x0 to x7, a0 to a7, r3 to r10.
            Isa::AArch64 | Isa::RiscV32 | Isa::RiscV64 | Isa::PowerPc | Isa::PowerPc64 => {
                (0..8).collect()
            }
            // Locals.
            Isa::Wasm32 => (0..16).collect(),
            Isa::Unsupported => unreachable!("no fixture"),
        };
        Self {
            isa,
            big_endian: image.byte_order() == Some(object::Endianness::Big),
            register_bits,
            long_bits: if windows || pointer_bits == 32 {
                32
            } else {
                64
            },
            pointer_bits,
            arguments,
            clobbered: trials::convention(image).clobbered,
            stack,
            slot,
        }
    }

    fn bits(&self, ty: Ty) -> u32 {
        match ty {
            Ty::I8 | Ty::U8 | Ty::Bool => 8,
            Ty::U16 => 16,
            Ty::I32 | Ty::U32 => 32,
            Ty::Long | Ty::ULong => self.long_bits,
            Ty::I64 | Ty::U64 => 64,
            Ty::Pointer => self.pointer_bits,
        }
    }

    fn c_type(&self, ty: Ty) -> &'static str {
        match (ty, self.bits(ty)) {
            (Ty::I8, _) => "int8_t",
            (Ty::U8, _) => "uint8_t",
            (Ty::Bool, _) => "_Bool",
            (Ty::U16, _) => "uint16_t",
            (Ty::I32, _) | (Ty::Long, 32) => "int32_t",
            (Ty::U32, _) | (Ty::ULong, 32) => "uint32_t",
            (Ty::I64 | Ty::Long, _) => "int64_t",
            (Ty::U64 | Ty::ULong | Ty::Pointer, _) => "uint64_t",
        }
    }

    /// Whether a value of the type is passed and returned in one register.
    fn fits(&self, ty: Ty) -> bool {
        self.bits(ty) <= self.register_bits
    }

    /// The register value a caller passes for `value` of type `ty`: a narrow
    /// integer extended to 32 bits as its type says, then to the register's
    /// width as the convention says.
    fn register(&self, ty: Ty, value: u64) -> u64 {
        let bits = self.bits(ty);
        let value = if bits < 32 {
            mask(extend(value, bits, ty.signed()), 32)
        } else {
            value
        };
        if self.register_bits == 32 || bits > 32 {
            return value;
        }
        match self.isa {
            // A 32-bit value is kept sign-extended whatever its type.
            Isa::Mips64 | Isa::RiscV64 => extend(value, 32, true),
            Isa::PowerPc64 => extend(value, 32, ty.signed()),
            // The upper half is left undefined: the callee may not read it.
            Isa::X86_64 | Isa::AArch64 => value | 0x5a5a_5a5a_0000_0000,
            _ => value,
        }
    }

    /// Whether a function that returns a `ty` leaves `value`, one of that
    /// type, in the register `returned` holds. The callee extends a narrow
    /// result as a caller extends an argument, except where the convention
    /// leaves the bits above it undefined.
    fn returns(&self, ty: Ty, value: u64, returned: u64) -> bool {
        if matches!(self.isa, Isa::X86_64 | Isa::I386 | Isa::AArch64) {
            let bits = self.bits(ty);
            return mask(returned, bits) == mask(value, bits);
        }
        let value = self.register(ty, mask(value, self.bits(ty)));
        mask(returned, self.register_bits) == value
    }
}

/// Every instruction set and byte order the test sources are built for, by
/// whether it is big-endian.
const TARGETS: &[(Isa, bool)] = &[
    (Isa::AArch64, false),
    (Isa::X86_64, false),
    (Isa::I386, false),
    (Isa::Arm32, false),
    (Isa::Arm32, true),
    (Isa::Mips32, false),
    (Isa::Mips32, true),
    (Isa::Mips64, false),
    (Isa::Mips64, true),
    (Isa::PowerPc, true),
    (Isa::PowerPc64, false),
    (Isa::RiscV32, false),
    (Isa::RiscV64, false),
    (Isa::Wasm32, false),
];

/// What the checks of one build found.
struct Checked {
    target: (Isa, bool),
    failures: Vec<String>,
    /// How many functions ran.
    functions: usize,
}

/// Fails with what went wrong, or when a target had no function to run.
fn assert_checked(checked: Vec<Checked>) {
    for target in TARGETS {
        let functions: usize = checked
            .iter()
            .filter(|build| build.target == *target)
            .map(|build| build.functions)
            .sum();
        assert_ne!(functions, 0, "no function ran for {target:?}");
    }
    let failures: Vec<String> = checked
        .into_iter()
        .flat_map(|build| build.failures)
        .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

fn mask(value: u64, bits: u32) -> u64 {
    if bits >= 64 {
        value
    } else {
        value & ((1 << bits) - 1)
    }
}

fn extend(value: u64, bits: u32, signed: bool) -> u64 {
    if !signed || bits >= 64 {
        return mask(value, bits);
    }
    let shift = 64 - bits;
    (((value << shift) as i64) >> shift) as u64
}

fn signed(value: u64, bits: u32) -> i64 {
    extend(value, bits, true) as i64
}

/// The source's result for the arguments, each given in its type's bits.
type Oracle = fn(&[u64], &Abi) -> u64;

struct Function {
    source: &'static str,
    name: &'static str,
    params: &'static [Ty],
    result: Ty,
    oracle: Oracle,
}

const fn function(
    source: &'static str,
    name: &'static str,
    params: &'static [Ty],
    result: Ty,
    oracle: Oracle,
) -> Function {
    Function {
        source,
        name,
        params,
        result,
        oracle,
    }
}

fn i32s(args: &[u64]) -> Vec<i32> {
    args.iter().map(|value| *value as i32).collect()
}

fn sign(value: i64) -> u64 {
    value.signum() as u64
}

use Ty::{Bool, I8, I32, I64, Long, U8, U16, U32, U64, ULong};

const FUNCTIONS: &[Function] = &[
    function("l0_arith", "add3", &[I32, I32, I32], I32, |a, _| {
        let a = i32s(a);
        a[0].wrapping_add(a[1]).wrapping_add(a[2]) as u64
    }),
    function("l0_arith", "scale", &[I32], I32, |a, _| {
        (a[0] as i32).wrapping_mul(7).wrapping_add(3) as u64
    }),
    function("l0_arith", "pick", &[I32, I32], I32, |a, _| {
        (a[0] as i32).max(a[1] as i32) as u64
    }),
    function("l0_arith", "negate", &[I32], I32, |a, _| {
        (a[0] as i32).wrapping_neg() as u64
    }),
    function("l1_branch", "classify", &[I32], I32, |a, _| {
        sign(i64::from(a[0] as i32))
    }),
    function("l1_branch", "clamp", &[I32, I32, I32], I32, |a, _| {
        let a = i32s(a);
        (if a[0] < a[1] {
            a[1]
        } else if a[0] > a[2] {
            a[2]
        } else {
            a[0]
        }) as u64
    }),
    function("l1_branch", "sign_of", &[I32], I32, |a, _| {
        sign(i64::from(a[0] as i32))
    }),
    function("l6_abi", "tail_target", &[I32], I32, |a, _| {
        (a[0] as i32).wrapping_mul(3).wrapping_add(1) as u64
    }),
    function("l6_abi", "six_args", &[I32; 6], I32, |a, _| {
        i32s(a).into_iter().fold(0i32, i32::wrapping_add) as u64
    }),
    function("l6_abi", "wide_add", &[U64, U64], U64, |a, _| {
        a[0].wrapping_add(a[1])
    }),
    function("calls", "twice", &[I32], I32, |a, _| {
        (a[0] as i32).wrapping_mul(2) as u64
    }),
    // A square past an int is undefined, and a compiler may take the result
    // for one that is not negative.
    function("calls", "square", &[I8], I32, |a, _| {
        i32::from(a[0] as i8).pow(2) as u64
    }),
    function("calls", "sum9", &[Long; 9], Long, |a, _| {
        a.iter().fold(0u64, |sum, value| sum.wrapping_add(*value))
    }),
    function("integers", "narrow_add", &[I8, I8], I8, |a, _| {
        (a[0] as i8).wrapping_add(a[1] as i8) as u64
    }),
    function("integers", "widen_mul", &[U8, U8], U16, |a, _| a[0] * a[1]),
    function("integers", "mixed_sign", &[I32, U32], I64, |a, _| {
        i64::from(a[0] as i32).wrapping_sub(a[1] as i64) as u64
    }),
    function("integers", "in_range", &[I32, I32, I32], Bool, |a, _| {
        let a = i32s(a);
        u64::from(a[0] >= a[1] && a[0] <= a[2])
    }),
    function("integers", "rotate_left", &[U32, U32], U32, |a, _| {
        u64::from((a[0] as u32).rotate_left(a[1] as u32 & 31))
    }),
    function("integers", "popcount", &[U32], I32, |a, _| {
        u64::from(a[0].count_ones())
    }),
    function("integers", "byte_swap", &[U32], U32, |a, _| {
        u64::from((a[0] as u32).swap_bytes())
    }),
    function("integers", "min3", &[I32, I32, I32], I32, |a, _| {
        let a = i32s(a);
        a[0].min(a[1]).min(a[2]) as u64
    }),
    function("integers", "labs_value", &[Long], Long, |a, abi| {
        signed(a[0], abi.long_bits).wrapping_abs() as u64
    }),
    function("integers", "mul_high", &[U64, U64], U64, |a, _| {
        ((u128::from(a[0]) * u128::from(a[1])) >> 64) as u64
    }),
    function("divmod_a64", "udiv3", &[U32], U32, |a, _| a[0] / 3),
    function("divmod_a64", "udiv10", &[U32], U32, |a, _| a[0] / 10),
    function("divmod_a64", "udiv64", &[U32], U32, |a, _| a[0] / 64),
    function("divmod_a64", "hdiv3", &[U64], U64, |a, _| a[0] / 3),
    function("divmod_a64", "hdiv10", &[U64], U64, |a, _| a[0] / 10),
    function("divmod_a64", "sdiv3", &[I32], I32, |a, _| {
        ((a[0] as i32) / 3) as u64
    }),
    function("divmod_a64", "sdiv10", &[I32], I32, |a, _| {
        ((a[0] as i32) / 10) as u64
    }),
    function("divmod_a64", "sdiv16", &[I32], I32, |a, _| {
        ((a[0] as i32) / 16) as u64
    }),
    function("divmod_a64", "ldiv16", &[I64], I64, |a, _| {
        ((a[0] as i64) / 16) as u64
    }),
    function("divmod_a64", "smod3", &[I32], I32, |a, _| {
        ((a[0] as i32) % 3) as u64
    }),
    function("divmod_a64", "umod3", &[U32], U32, |a, _| a[0] % 3),
    function("divmod_a64", "umod10", &[U32], U32, |a, _| a[0] % 10),
    function("divmod_a64", "smod10", &[I32], I32, |a, _| {
        ((a[0] as i32) % 10) as u64
    }),
    function("divmod_a64", "lmod10", &[I64], I64, |a, _| {
        ((a[0] as i64) % 10) as u64
    }),
    function("divmod_a64", "umod10b", &[U64], U64, |a, _| a[0] % 10),
    function("divmod_a64", "lmod16", &[I64], I64, |a, _| {
        ((a[0] as i64) % 16) as u64
    }),
    function("divmod_a64", "smod4", &[I32], I32, |a, _| {
        ((a[0] as i32) % 4) as u64
    }),
    function("divmod_a64", "negate", &[I32], I32, |a, _| {
        (a[0] as i32).wrapping_neg() as u64
    }),
    function("divmod_a64", "is_neg", &[I32], I32, |a, _| {
        u64::from((a[0] as i32) < 0)
    }),
    function("divmod_a64", "is_zero", &[I32], I32, |a, _| {
        u64::from(a[0] == 0)
    }),
    function("divmod_a64", "is_pos", &[I32], I32, |a, _| {
        u64::from((a[0] as i32) > 0)
    }),
    function("divmod_a64", "lnegate", &[Long], Long, |a, _| {
        a[0].wrapping_neg()
    }),
    function("divmod_a64", "lmod3", &[I64], I64, |a, _| {
        ((a[0] as i64) % 3) as u64
    }),
    function("divmod_a64", "ldiv3", &[I64], I64, |a, _| {
        ((a[0] as i64) / 3) as u64
    }),
    function("divmod_a64", "ldiv10", &[I64], I64, |a, _| {
        ((a[0] as i64) / 10) as u64
    }),
    function("divmod_x64", "l3", &[I64], I64, |a, _| {
        ((a[0] as i64) / 3) as u64
    }),
    function("divmod_x64", "l10", &[I64], I64, |a, _| {
        ((a[0] as i64) / 10) as u64
    }),
    function("divmod_x64", "h3", &[U64], U64, |a, _| a[0] / 3),
    function("divmod_x64", "h10", &[U64], U64, |a, _| a[0] / 10),
    function("divmod_x64", "u64", &[U32], U32, |a, _| a[0] / 3),
    function("divmod_x64", "sdiv16x", &[I32], I32, |a, _| {
        ((a[0] as i32) / 16) as u64
    }),
    function("divmod_x64", "ldiv16x", &[I64], I64, |a, _| {
        ((a[0] as i64) / 16) as u64
    }),
    function("divmod_x64", "umod3x", &[U32], I32, |a, _| a[0] % 3),
    function("divmod_x64", "smod3x", &[I32], I32, |a, _| {
        ((a[0] as i32) % 3) as u64
    }),
    function("divmod_x64", "pmod8x", &[U32], U32, |a, _| a[0] % 8),
    function("divmod_x64", "pmod8s", &[I32], I32, |a, _| {
        ((a[0] as i32) % 8) as u64
    }),
    function("divmod_x64", "pmod16l", &[I64], I64, |a, _| {
        ((a[0] as i64) % 16) as u64
    }),
    function("divmod_x64", "pdiv16l", &[I64], I64, |a, _| {
        ((a[0] as i64) / 16) as u64
    }),
    function("divmod_x64", "lmod10x", &[I64], I64, |a, _| {
        ((a[0] as i64) % 10) as u64
    }),
    function("divmod_x64", "umod10x", &[U64], U64, |a, _| a[0] % 10),
    function("divmod_x64", "pdiv64", &[I32], I32, |a, _| {
        ((a[0] as i32) / 64) as u64
    }),
    function("divmod_x64", "qdiv64", &[I64], I64, |a, _| {
        ((a[0] as i64) / 64) as u64
    }),
    function("divmod_x64", "pdiv10", &[I32], I32, |a, _| {
        ((a[0] as i32) / 10) as u64
    }),
];

/// The values each argument takes: every pair of the first two arguments'
/// values, the further ones fixed, with bits in both halves of a wide one.
fn argument_sets(params: &[Ty], abi: &Abi) -> Vec<Vec<u64>> {
    let choices: Vec<Vec<u64>> = params
        .iter()
        .enumerate()
        .map(|(position, ty)| {
            let bits = abi.bits(*ty);
            let top = 1u64 << (bits - 1);
            let values = match position {
                0 => vec![
                    0,
                    1,
                    7,
                    top - 1,
                    top,
                    u64::MAX,
                    0x1234_5678_9abc_def0,
                    7u64.wrapping_neg(),
                ],
                1 => vec![0, 3, u64::MAX],
                _ => {
                    let prime = [5u64, 11, 13, 17, 19, 23, 29, 31][(position - 2) % 8];
                    vec![prime | (prime << 33)]
                }
            };
            values.into_iter().map(|value| mask(value, bits)).collect()
        })
        .collect();
    let mut sets = vec![Vec::new()];
    for values in choices {
        sets = sets
            .into_iter()
            .flat_map(|set| {
                values.iter().map(move |value| {
                    let mut set = set.clone();
                    set.push(*value);
                    set
                })
            })
            .collect();
    }
    sets
}

/// Memory as the interpreter is given it: 64-bit words at aligned
/// addresses, each stored in the target's byte order.
fn words(bytes: &BTreeMap<u64, u8>, big_endian: bool) -> Vec<(u64, u64)> {
    let mut words: BTreeMap<u64, [u8; 8]> = BTreeMap::new();
    for (address, byte) in bytes {
        words.entry(address & !7).or_default()[(address & 7) as usize] = *byte;
    }
    words
        .into_iter()
        .map(|(address, word)| {
            let value = if big_endian {
                u64::from_be_bytes(word)
            } else {
                u64::from_le_bytes(word)
            };
            (address, value)
        })
        .collect()
}

fn store(bytes: &mut BTreeMap<u64, u8>, address: u64, value: u64, size: u64, big_endian: bool) {
    for offset in 0..size {
        let shift = if big_endian {
            8 * (size - 1 - offset)
        } else {
            8 * offset
        };
        bytes.insert(address + offset, (value >> shift) as u8);
    }
}

/// Runs the lifted code on the arguments, placed in registers and on the
/// stack as the convention says, over `memory`.
fn run(
    ir: &vlk::ir::FunctionIr,
    abi: &Abi,
    params: &[Ty],
    args: &[u64],
    memory: &BTreeMap<u64, u8>,
    constants: &eval::Data,
) -> Outcome {
    let top = eval::entry_stack(abi.isa);
    let mut registers: Vec<(u16, u64)> = Vec::new();
    let mut memory = memory.clone();
    let mut slot = 0;
    for ((ty, value), position) in params.iter().zip(args).zip(0..) {
        let value = abi.register(*ty, *value);
        if let Some(register) = abi.arguments.get(position) {
            registers.push((*register, value));
        } else {
            store(
                &mut memory,
                top + abi.stack + slot * abi.slot,
                value,
                abi.slot,
                abi.big_endian,
            );
            slot += 1;
        }
    }
    if let Some(link) = vlk::arch::link_register(abi.isa) {
        registers.push((link, 0x20_0000));
    }
    let memory = words(&memory, abi.big_endian);
    let setup = eval::Setup {
        convention: eval::Convention {
            arguments: &abi.arguments,
            clobbered: abi.clobbered,
        },
        registers: &registers,
        memory: &memory,
        step_limit: 10_000,
        ..Default::default()
    };
    eval::run_with_data(ir, &setup, constants, &mut eval::Unobserved)
}

/// The read-only data of the image, which the lifted code reads its
/// constants from.
fn constants(image: &vlk::loader::Image) -> eval::Data {
    let mut ranges: Vec<eval::DataRange> = Vec::new();
    for section in image.sections.iter().filter(|section| {
        section.loaded
            && section.read_only
            && section.size > 0
            && (section.vaddr + section.size <= FIRST || section.vaddr >= SECOND + 0x100)
    }) {
        if ranges.iter().any(|range| {
            range.start < section.vaddr + section.size
                && section.vaddr < range.start + range.bytes.len() as u64
        }) {
            continue;
        }
        let mut bytes = image
            .read_vaddr(section.vaddr, image.section_file_size(section))
            .map(<[u8]>::to_vec)
            .unwrap_or_default();
        bytes.resize(section.size as usize, 0);
        ranges.push(eval::DataRange {
            start: section.vaddr,
            bytes,
            read_only: true,
        });
    }
    eval::Data::new(ranges)
}

/// Library routines a compiler may call in place of a function's own code,
/// by function or by source: a loop that fills, copies or measures bytes, or
/// a division or wide multiplication the target has no instruction for. The
/// test builds link no library, so a build that calls one leaves it
/// undefined, and the function's code is not all there.
const ROUTINES: &[(&str, &[&str])] = &[
    (
        "fill_bytes",
        &[
            "memset",
            "__aeabi_memset",
            "__aeabi_memset4",
            "__aeabi_memset8",
        ],
    ),
    (
        "copy_bytes",
        &[
            "memcpy",
            "memmove",
            "__aeabi_memcpy",
            "__aeabi_memcpy4",
            "__aeabi_memcpy8",
        ],
    ),
    ("string_length", &["strlen"]),
    ("pointer_distance", DIVISION),
    ("divmod_a64", DIVISION),
    ("divmod_x64", DIVISION),
    ("mul_high", &["__multi3"]),
];

const DIVISION: &[&str] = &[
    "__aeabi_idiv",
    "__aeabi_uidiv",
    "__aeabi_idivmod",
    "__aeabi_uidivmod",
    "__aeabi_ldivmod",
    "__aeabi_uldivmod",
    "__divsi3",
    "__udivsi3",
    "__modsi3",
    "__umodsi3",
    "__divdi3",
    "__udivdi3",
    "__moddi3",
    "__umoddi3",
];

/// Whether the build at `fixture` leaves undefined a routine the function
/// `name` of `source` may have been compiled to call.
fn calls_missing_routine(fixture: &Path, source: &str, name: &str) -> bool {
    let routines: Vec<&str> = ROUTINES
        .iter()
        .filter(|(key, _)| *key == source || *key == name)
        .flat_map(|(_, routines)| routines.iter().copied())
        .collect();
    if routines.is_empty() {
        return false;
    }
    let data = std::fs::read(common::fixtures_dir().join(fixture)).expect("the fixture");
    let file = object::File::parse(&*data).expect("an object file");
    file.symbols().chain(file.dynamic_symbols()).any(|symbol| {
        symbol.is_undefined() && symbol.name().is_ok_and(|name| routines.contains(&name))
    })
}

/// The fixtures built from `source`: every target's build that keeps its
/// symbols. Object files are left out, as their calls are relocated.
fn builds(source: &str) -> Vec<std::path::PathBuf> {
    common::fixtures()
        .into_iter()
        .filter(|path| {
            let name = path
                .file_name()
                .and_then(|name| name.to_str())
                .unwrap_or("");
            name.starts_with(&format!("{source}."))
                && !name.contains("stripped")
                && !name.ends_with(".o")
        })
        .collect()
}

/// The code of `name` as lifted, before any pass, with the parameters
/// and convention analysis gives it.
fn lifted(binary: &mut Binary, fixture: &Path, name: &str) -> (u64, vlk::ir::FunctionIr) {
    let function = binary
        .find(name)
        .unwrap_or_else(|error| panic!("{}: {error}", fixture.display()))
        .clone();
    let name = fixture.to_string_lossy();
    if binary.image().isa == Isa::Arm32 {
        let mode = binary.image().arm_mode(function.addr);
        if name.contains(".thumb.") {
            assert_eq!(mode, ArmMode::Thumb, "{name} {:#x}", function.addr);
        } else if name.contains(".arm.") {
            assert_eq!(mode, ArmMode::Arm, "{name} {:#x}", function.addr);
        }
    }
    let mut ir = binary
        .analysis(function.addr, None)
        .unwrap_or_else(|error| panic!("{name}: {error}"))
        .ir
        .clone();
    ir.blocks = vlk::lift::lift(
        binary.program(),
        function.addr,
        function.size.expect("a function of known size"),
        &Default::default(),
    )
    .unwrap_or_else(|error| panic!("{name}: {error}"));
    (function.addr, ir)
}

/// The name the printed C defines its function under, which keeps or drops
/// the symbol's decoration as the target's format has it.
fn defined_name(code: &str) -> &str {
    let line = code
        .lines()
        .find(|line| {
            !line.starts_with([' ', '/', '#'])
                && !line.starts_with("static ")
                && line.trim_end().ends_with('{')
                && line.contains('(')
        })
        .expect("a function definition");
    let head = &line[..line.find('(').expect("a parameter list")];
    head.rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .next()
        .expect("a name")
}

const HEADER: &str = "#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n#include <stdio.h>\n#include <math.h>\n#include <string.h>\n#include <stdlib.h>\n";

/// Every function of the table on every build of its source gives what the
/// source says, for arguments placed as each target's calling convention
/// places them: as lifted, as analyzed, and, where the recompile comparisons
/// leave the function out, as printed.
#[test]
fn every_target_computes_what_the_source_says() {
    let scratch = common::scratch("targets");
    let mut sources: Vec<&str> = FUNCTIONS.iter().map(|function| function.source).collect();
    sources.sort_unstable();
    sources.dedup();
    let fixtures: Vec<_> = sources.iter().flat_map(|source| builds(source)).collect();
    let checked = common::in_parallel(&fixtures, |fixture| {
        let mut failures = Vec::new();
        let mut binary = Binary::open(&common::fixtures_dir().join(fixture))
            .unwrap_or_else(|error| panic!("{}: {error}", fixture.display()));
        let abi = Abi::of(binary.image());
        let constants = constants(binary.image());
        let source = fixture
            .file_name()
            .and_then(|name| name.to_str())
            .and_then(|name| name.split('.').next())
            .expect("a source name");
        let mut functions = 0;
        let mut code = String::new();
        let mut checks = String::new();
        for function in FUNCTIONS
            .iter()
            .filter(|function| function.source == source)
        {
            if !function
                .params
                .iter()
                .chain([&function.result])
                .all(|ty| abi.fits(*ty))
                || calls_missing_routine(fixture, function.source, function.name)
            {
                continue;
            }
            let (address, lifted) = lifted(&mut binary, fixture, function.name);
            let found = binary
                .find(function.name)
                .expect("a found function")
                .clone();
            let analyzed = binary
                .analysis(address, None)
                .unwrap_or_else(|error| panic!("{}: {error}", fixture.display()))
                .ir
                .clone();
            let compared = execution::function_candidates(
                &mut binary,
                fixture,
                &found,
                execution::Mode::Registers,
            )
            .is_ok();
            functions += 1;
            let printed = if compared {
                String::new()
            } else {
                binary
                    .decompile(address, None)
                    .unwrap_or_else(|error| panic!("{}: {error}", fixture.display()))
            };
            let result_bits = abi.bits(function.result);
            for args in argument_sets(function.params, &abi) {
                let expected = mask((function.oracle)(&args, &abi), result_bits);
                for (stage, ir) in [("lifted", &lifted), ("analyzed", &analyzed)] {
                    match run(ir, &abi, function.params, &args, &BTreeMap::new(), &constants) {
                        Outcome::Return { value, .. }
                            if abi.returns(function.result, expected, value) => {}
                        outcome => failures.push(format!(
                            "{} {}{args:x?}: the {stage} code gives {outcome:x?}, the source {expected:#x}",
                            fixture.display(),
                            function.name
                        )),
                    }
                }
                if compared {
                    continue;
                }
                let arguments: Vec<String> = function
                    .params
                    .iter()
                    .zip(&args)
                    .map(|(ty, value)| format!("({}){value:#x}ull", abi.c_type(*ty)))
                    .collect();
                let call = format!("{}({})", defined_name(&printed), arguments.join(", "));
                writeln!(
                    checks,
                    "    if ((uint{bits}_t){call} != {expected:#x}ull) {{ printf(\"%s\\n\", \"{call}\"); failed = 1; }}",
                    bits = result_bits.max(8).next_power_of_two(),
                )
                .expect("writing to a String");
            }
            code.push_str(&printed);
        }
        let target = (abi.isa, abi.big_endian);
        if code.is_empty() {
            return Checked {
                target,
                failures,
                functions,
            };
        }
        let name = fixture.to_string_lossy().replace('/', "-");
        let program = scratch.join(format!("{name}.c"));
        std::fs::write(
            &program,
            format!(
                "{HEADER}{}\nint main(void) {{\n    int failed = 0;\n{checks}    return failed;\n}}\n",
                vlk::render::combine(&code)
            ),
        )
        .expect("the program is written");
        if let Err(error) = common::compiler::compile_and_run(&program) {
            failures.push(format!(
                "{}: the printed C fails: {error}\n{}",
                fixture.display(),
                program.display()
            ));
        }
        Checked {
            target,
            failures,
            functions,
        }
    });
    assert_checked(checked);
}

/// Where pointer arguments point: two buffers, apart.
const FIRST: u64 = 0x10_0000;
const SECOND: u64 = FIRST + 0x100;

/// A run of a function that reads or writes memory: its arguments, the
/// memory it starts with, and what the source says it returns and writes.
struct MemoryRun {
    args: Vec<u64>,
    memory: BTreeMap<u64, u8>,
    result: Option<u64>,
    written: BTreeMap<u64, u8>,
}

struct MemoryFunction {
    source: &'static str,
    name: &'static str,
    params: &'static [Ty],
    result: Option<Ty>,
    run: fn(u64, &Abi) -> MemoryRun,
}

fn ints(abi: &Abi, address: u64, values: &[u64]) -> BTreeMap<u64, u8> {
    let mut bytes = BTreeMap::new();
    for (index, value) in values.iter().enumerate() {
        store(
            &mut bytes,
            address + 4 * index as u64,
            *value,
            4,
            abi.big_endian,
        );
    }
    bytes
}

fn hashed(trial: u64, count: u64) -> Vec<u64> {
    (0..count)
        .map(|key| eval::hash(trial, key) & 0xffff_ffff)
        .collect()
}

fn sum_i32(values: &[u64]) -> u64 {
    values
        .iter()
        .fold(0i32, |sum, value| sum.wrapping_add(*value as i32)) as u64
}

const MEMORY_FUNCTIONS: &[MemoryFunction] = &[
    MemoryFunction {
        source: "l4_memory",
        name: "point_dot",
        params: &[Ty::Pointer, Ty::Pointer],
        result: Some(I32),
        run: |trial, abi| {
            let v = hashed(trial, 4);
            let mut memory = ints(abi, FIRST, &v[..2]);
            memory.extend(ints(abi, SECOND, &v[2..]));
            let product = |a: u64, b: u64| (a as i32).wrapping_mul(b as i32);
            MemoryRun {
                args: vec![FIRST, SECOND],
                memory,
                result: Some(product(v[0], v[2]).wrapping_add(product(v[1], v[3])) as u64),
                written: BTreeMap::new(),
            }
        },
    },
    MemoryFunction {
        source: "l4_memory",
        name: "array_sum",
        params: &[Ty::Pointer, I32],
        result: Some(I32),
        run: |trial, abi| {
            let v = hashed(trial, trial % 6);
            MemoryRun {
                args: vec![FIRST, v.len() as u64],
                memory: ints(abi, FIRST, &v),
                result: Some(sum_i32(&v)),
                written: BTreeMap::new(),
            }
        },
    },
    MemoryFunction {
        source: "memory",
        name: "read_volatile",
        params: &[Ty::Pointer],
        result: Some(I32),
        run: |trial, abi| {
            let v = hashed(trial, 1);
            MemoryRun {
                args: vec![FIRST],
                memory: ints(abi, FIRST, &v),
                result: Some(sum_i32(&[v[0], v[0]])),
                written: BTreeMap::new(),
            }
        },
    },
    MemoryFunction {
        source: "memory",
        name: "swap_ints",
        params: &[Ty::Pointer, Ty::Pointer],
        result: None,
        run: |trial, abi| {
            let v = hashed(trial, 2);
            let mut memory = ints(abi, FIRST, &v[..1]);
            memory.extend(ints(abi, SECOND, &v[1..]));
            let mut written = ints(abi, FIRST, &v[1..]);
            written.extend(ints(abi, SECOND, &v[..1]));
            MemoryRun {
                args: vec![FIRST, SECOND],
                memory,
                result: None,
                written,
            }
        },
    },
    MemoryFunction {
        source: "memory",
        name: "string_length",
        params: &[Ty::Pointer],
        result: Some(ULong),
        run: |trial, _| {
            let length = trial % 9;
            let mut memory: BTreeMap<u64, u8> = (0..length)
                .map(|index| (FIRST + index, b'a' + index as u8))
                .collect();
            memory.insert(FIRST + length, 0);
            MemoryRun {
                args: vec![FIRST],
                memory,
                result: Some(length),
                written: BTreeMap::new(),
            }
        },
    },
    MemoryFunction {
        source: "memory",
        name: "copy_bytes",
        params: &[Ty::Pointer, Ty::Pointer, ULong],
        result: None,
        run: |trial, _| {
            let length = trial % 9;
            let bytes: Vec<u8> = (0..length)
                .map(|index| eval::hash(trial, index) as u8)
                .collect();
            MemoryRun {
                args: vec![SECOND, FIRST, length],
                memory: (FIRST..).zip(bytes.iter().copied()).collect(),
                result: None,
                written: (SECOND..).zip(bytes).collect(),
            }
        },
    },
    MemoryFunction {
        source: "memory",
        name: "fill_bytes",
        params: &[Ty::Pointer, U8, ULong],
        result: None,
        run: |trial, _| {
            let length = trial % 9;
            let value = eval::hash(trial, 0) as u8;
            MemoryRun {
                args: vec![FIRST, u64::from(value), length],
                memory: BTreeMap::new(),
                result: None,
                written: (FIRST..FIRST + length)
                    .map(|address| (address, value))
                    .collect(),
            }
        },
    },
    MemoryFunction {
        source: "memory",
        name: "pointer_distance",
        params: &[Ty::Pointer, Ty::Pointer],
        result: Some(Long),
        run: |trial, _| {
            let count = trial % 8;
            let (begin, end, distance) = if trial % 2 == 0 {
                (FIRST, FIRST + 4 * count, count)
            } else {
                (FIRST + 4 * count, FIRST, count.wrapping_neg())
            };
            MemoryRun {
                args: vec![begin, end],
                memory: BTreeMap::new(),
                result: Some(distance),
                written: BTreeMap::new(),
            }
        },
    },
];

/// Functions that read and write memory, on every build of their source,
/// big-endian ones included: the lifted and the analyzed code read and write
/// each value in the target's byte order, as the source's values are laid
/// out there. The printed C of the little-endian builds runs against the
/// analyzed code in the recompile comparisons; on this host a big-endian
/// build's printed C would read the other order.
#[test]
fn every_target_reads_and_writes_memory_as_the_source_says() {
    let mut sources: Vec<&str> = MEMORY_FUNCTIONS
        .iter()
        .map(|function| function.source)
        .collect();
    sources.sort_unstable();
    sources.dedup();
    let fixtures: Vec<_> = sources.iter().flat_map(|source| builds(source)).collect();
    let checked = common::in_parallel(&fixtures, |fixture| {
        let mut failures = Vec::new();
        let mut binary = Binary::open(&common::fixtures_dir().join(fixture))
            .unwrap_or_else(|error| panic!("{}: {error}", fixture.display()));
        let abi = Abi::of(binary.image());
        let constants = constants(binary.image());
        let source = fixture
            .file_name()
            .and_then(|name| name.to_str())
            .and_then(|name| name.split('.').next())
            .expect("a source name");
        let mut functions = 0;
        for function in MEMORY_FUNCTIONS
            .iter()
            .filter(|function| function.source == source)
        {
            if calls_missing_routine(fixture, function.source, function.name) {
                continue;
            }
            let (address, lifted) = lifted(&mut binary, fixture, function.name);
            let analyzed = binary
                .analysis(address, None)
                .unwrap_or_else(|error| panic!("{}: {error}", fixture.display()))
                .ir
                .clone();
            functions += 1;
            for (trial, (stage, ir)) in (0..12).flat_map(|trial| {
                [
                    (trial, ("lifted", &lifted)),
                    (trial, ("analyzed", &analyzed)),
                ]
            }) {
                let case = (function.run)(trial, &abi);
                let mut expected: BTreeMap<u64, u8> = BTreeMap::new();
                for (address, word) in words(&case.memory, abi.big_endian) {
                    store(&mut expected, address, word, 8, abi.big_endian);
                }
                expected.extend(case.written.iter().map(|(address, byte)| (*address, *byte)));
                let outcome = run(
                    ir,
                    &abi,
                    function.params,
                    &case.args,
                    &case.memory,
                    &constants,
                );
                let agrees = match &outcome {
                    Outcome::Return { value, memory, .. } => {
                        function
                            .result
                            .zip(case.result)
                            .is_none_or(|(ty, result)| abi.returns(ty, result, *value))
                            && *memory == expected
                    }
                    _ => false,
                };
                if !agrees {
                    failures.push(format!(
                        "{} {}{:x?}: the {stage} code gives {outcome:x?}, the source {:x?} writing {:x?}",
                        fixture.display(),
                        function.name,
                        case.args,
                        case.result,
                        case.written
                    ));
                }
            }
        }
        Checked {
            target: (abi.isa, abi.big_endian),
            failures,
            functions,
        }
    });
    assert_checked(checked);
}

/// Functions of a source printed together as one program, and calls whose
/// results the program must give as the source, compiled beside it, does.
struct Program {
    source: &'static str,
    text: &'static str,
    /// The functions printed: those the calls reach. The ones left out read
    /// a table of functions at its address in the image.
    functions: &'static [&'static str],
    /// The function called, its result, and its arguments in each call.
    calls: &'static [(&'static str, Ty, &'static [&'static str])],
    /// The code keeps addresses of its own frame in integers of the target's
    /// width, which on a 32-bit target do not hold an address of this host.
    takes_addresses: bool,
}

/// Builds whose program does not do what the source does: its first function,
/// the builds and the reason. One that comes right fails the test until it is
/// taken out.
const KNOWN: &[(&str, &[&str], &str)] = &[
    (
        "sum_varargs",
        &[
            "compilers/calls.gcc12.elf",
            "compilers/calls.gcc14.elf",
            "compilers/calls.gcc15.elf",
            "metrics/calls.win64.O0.debug.dll",
            "metrics/calls.win64.O2.debug.dll",
            "powerpc64/calls.O2.elf",
        ],
        "the arguments are read through the machine's stack, not by va_arg",
    ),
    (
        "sum_varargs",
        &[
            "mips64/calls.O2.nodebug.elf",
            "mips64be/calls.O2.nodebug.elf",
            "mips64r6/calls.O2.nodebug.elf",
            "mips64r6be/calls.O2.nodebug.elf",
            "powerpc64/calls.O2.nodebug.elf",
            "riscv64/calls.O2.nodebug.elf",
        ],
        "without debug information the function is printed without `...`",
    ),
];

const PROGRAMS: &[Program] = &[
    Program {
        source: "calls",
        text: include_str!("cases/c/calls.c"),
        functions: &[
            "twice",
            "square",
            "apply_pointer",
            "factorial",
            "is_even",
            "is_odd",
            "sum9",
            "call_sum9",
        ],
        calls: &[
            ("factorial", I32, &["0", "1", "5", "12"]),
            ("is_even", I32, &["0", "1", "6", "7"]),
            ("is_odd", I32, &["0", "1", "6", "7"]),
            ("call_sum9", Long, &["0", "100", "-1000"]),
        ],
        takes_addresses: false,
    },
    Program {
        source: "calls",
        text: include_str!("cases/c/calls.c"),
        functions: &["sum_varargs"],
        calls: &[(
            "sum_varargs",
            I32,
            &[
                "0",
                "1, -7",
                "3, 1, 20, 300",
                "9, 1, 2, 3, 4, 5, 6, 7, 8, 9",
            ],
        )],
        takes_addresses: true,
    },
    Program {
        source: "l6_abi",
        text: include_str!("cases/c/l6_abi.c"),
        functions: &["tail_target", "tail_direct", "six_args"],
        calls: &[
            ("tail_direct", I32, &["0", "5", "-9"]),
            ("six_args", I32, &["1, 20, 300, 4000, 50000, 600000"]),
        ],
        takes_addresses: false,
    },
    Program {
        source: "l6_abi",
        text: include_str!("cases/c/l6_abi.c"),
        functions: &["wide_add"],
        calls: &[(
            "wide_add",
            U64,
            &["0xffffffffull, 1", "1ull << 40, 0x80000000u"],
        )],
        takes_addresses: false,
    },
    Program {
        source: "tail_calls",
        text: include_str!("cases/c/tail_calls.c"),
        functions: &["tail_one", "tail_two", "tail_three"],
        calls: &[
            ("tail_two", I32, &["0", "5", "-9"]),
            ("tail_three", I32, &["0", "5", "-9"]),
        ],
        takes_addresses: false,
    },
];

/// Functions that call one another, on every build of their source, printed
/// as one program and run beside the source: arguments, results and tail
/// calls pass between the printed functions as they do between the source's.
#[test]
fn every_target_calls_as_the_source_does() {
    let scratch = common::scratch("target-programs");
    let fixtures: Vec<_> = PROGRAMS
        .iter()
        .flat_map(|program| {
            builds(program.source)
                .into_iter()
                .map(move |path| (program, path))
        })
        .collect();
    let checked = common::in_parallel(&fixtures, |(program, fixture)| {
        let mut binary = Binary::open(&common::fixtures_dir().join(fixture))
            .unwrap_or_else(|error| panic!("{}: {error}", fixture.display()));
        let abi = Abi::of(binary.image());
        let first = program.functions[0];
        if program.takes_addresses && abi.pointer_bits == 32 {
            return Checked {
                target: (abi.isa, abi.big_endian),
                failures: Vec::new(),
                functions: 0,
            };
        }
        let addresses: Vec<u64> = program
            .functions
            .iter()
            .map(|name| {
                binary
                    .find(name)
                    .unwrap_or_else(|error| panic!("{}: {error}", fixture.display()))
                    .addr
            })
            .collect();
        let units: Vec<vlk::render::Unit> = binary
            .decompile_program(&addresses, None)
            .and_then(|results| results.into_iter().collect())
            .unwrap_or_else(|error| panic!("{}: {error}", fixture.display()));
        let mut text = String::from(HEADER);
        for name in program.functions {
            writeln!(text, "#define {name} source_{name}").expect("writing to a String");
        }
        text.push_str(program.text);
        for name in program.functions {
            writeln!(text, "#undef {name}").expect("writing to a String");
        }
        text.push_str(&vlk::render::join(&units));
        text.push_str("\nint main(void) {\n    int failed = 0;\n");
        for (name, result, calls) in program.calls {
            let position = program
                .functions
                .iter()
                .position(|function| function == name)
                .expect("a called function is printed");
            let code = units[position].code();
            let defined = defined_name(&code);
            let bits = abi.bits(*result);
            for arguments in *calls {
                writeln!(
                    text,
                    "    if ((uint{bits}_t){defined}({arguments}) != (uint{bits}_t)source_{name}({arguments})) {{ printf(\"%s\\n\", \"{name}({arguments})\"); failed = 1; }}"
                )
                .expect("writing to a String");
            }
        }
        text.push_str("    return failed;\n}\n");
        let name = fixture.to_string_lossy().replace('/', "-");
        let path = scratch.join(format!("{name}.{first}.c"));
        std::fs::write(&path, text).expect("the program is written");
        let known = KNOWN.iter().find(|(function, builds, _)| {
            *function == first && builds.iter().any(|build| Path::new(build) == fixture)
        });
        let failure = match (common::compiler::compile_and_run(&path), known) {
            (Err(error), None) => Some(format!(
                "{}: {error}\n{}",
                fixture.display(),
                path.display()
            )),
            (Ok(()), Some((.., reason))) => Some(format!(
                "{} {first} is right now; take it out of KNOWN: {reason}",
                fixture.display()
            )),
            _ => None,
        };
        let failures = failure.into_iter().collect();
        Checked {
            target: (abi.isa, abi.big_endian),
            failures,
            functions: program.functions.len(),
        }
    });
    assert_checked(checked);
}
