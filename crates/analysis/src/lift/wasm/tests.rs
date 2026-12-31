//! What the core specification says each operation gives, written here with
//! the host's integer and IEEE 754 arithmetic, against the lifted code of a
//! module that holds one function for each.

use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashSet;
use vlk_eval::eval::{self, Outcome};
use vlk_ir::ir::{FunctionIr, MachineInstruction, Stmt, StmtKind};
use vlk_loader::loader::wasm::Reader;

const I32: u8 = 0x7f;
const I64: u8 = 0x7e;
const F32: u8 = 0x7d;
const F64: u8 = 0x7c;

fn leb(mut value: u32, out: &mut Vec<u8>) {
    while value >= 0x80 {
        out.push(value as u8 | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

fn sized(content: &[u8], out: &mut Vec<u8>) {
    leb(content.len() as u32, out);
    out.extend_from_slice(content);
}

/// A function of a module: the types of its parameters and results, and its
/// code, without the `end` that closes it.
struct Function {
    params: Vec<u8>,
    results: Vec<u8>,
    code: Vec<u8>,
}

/// A module of the functions, each exported as `f` and its number, with one
/// page of memory and the stack pointer.
fn module(functions: &[Function]) -> Vec<u8> {
    module_with(functions, &[0], &[0])
}

/// As `module`, with the contents of a table section and of an element section.
fn module_with(functions: &[Function], tables: &[u8], elements: &[u8]) -> Vec<u8> {
    let mut types = Vec::new();
    let mut indexes = Vec::new();
    let mut exports = Vec::new();
    let mut bodies = Vec::new();
    for list in [&mut types, &mut indexes, &mut exports, &mut bodies] {
        leb(functions.len() as u32, list);
    }
    for (index, function) in functions.iter().enumerate() {
        types.push(0x60);
        sized(&function.params, &mut types);
        sized(&function.results, &mut types);
        leb(index as u32, &mut indexes);
        sized(format!("f{index}").as_bytes(), &mut exports);
        exports.push(0);
        leb(index as u32, &mut exports);
        let mut body = vec![0];
        body.extend_from_slice(&function.code);
        body.push(0x0b);
        sized(&body, &mut bodies);
    }
    // The stack pointer starts at the end of the memory's first page.
    let globals = vec![1, I32, 1, 0x41, 0x80, 0x80, 4, 0x0b];
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    for (id, content) in [
        (1, &types[..]),
        (3, &indexes),
        (4, tables),
        (5, &[1, 0, 1]),
        (6, &globals),
        (7, &exports),
        (9, elements),
        (10, &bodies),
    ] {
        out.push(id);
        sized(content, &mut out);
    }
    out
}

fn loaded(name: &str, functions: &[Function]) -> vlk_program::program::Program {
    loaded_bytes(name, &module(functions))
}

fn loaded_bytes(name: &str, bytes: &[u8]) -> vlk_program::program::Program {
    let directory = std::env::temp_dir().join(format!("vlk-wasm-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a scratch directory");
    let path = directory.join("module.wasm");
    std::fs::write(&path, bytes).expect("the module is written");
    let program = vlk_program::program::Program::new(
        crate::lift::load(&path).unwrap_or_else(|error| panic!("{error}")),
    );
    std::fs::remove_dir_all(&directory).ok();
    program
}

/// Loads the module and lifts each function, by its number.
fn lifted(name: &str, functions: &[Function]) -> Vec<FunctionIr> {
    lifted_of(&loaded(name, functions), functions.len())
}

fn lifted_of(program: &vlk_program::program::Program, count: usize) -> Vec<FunctionIr> {
    (0..count)
        .map(|index| {
            let name = format!("f{index}");
            let function = program
                .image()
                .functions
                .values()
                .find(|function| function.name.as_deref() == Some(&name))
                .expect("an exported function");
            let mut ir = FunctionIr::single_block(program.image().isa, Vec::new());
            *ir.code.blocks = crate::analysis::lifts::lift(
                program,
                function.addr,
                function.size.expect("a body of known size"),
                &FxHashSet::default(),
            )
            .unwrap_or_else(|error| panic!("{name}: {error}"));
            ir
        })
        .collect()
}

fn run(ir: &FunctionIr, arguments: &[u64], memory: &[(u64, u64)]) -> Outcome {
    let registers: Vec<(RegisterIndex, u64)> = (0..)
        .zip(arguments.iter().copied())
        .chain([(vlk_arch::arch::wasm::SP, 0x8000)])
        .collect();
    eval::run(
        ir,
        &eval::Setup {
            registers: &registers,
            memory,
            step_limit: 1000,
            ..Default::default()
        },
    )
}

fn operands(ty: u8) -> Vec<u64> {
    match ty {
        I32 => [
            0,
            1,
            2,
            7,
            31,
            33,
            0x7fff_ffff,
            0x8000_0000,
            0xffff_fff9,
            u32::MAX,
            0x1234_80ff,
        ]
        .map(u64::from)
        .to_vec(),
        I64 => vec![
            0,
            1,
            7,
            63,
            65,
            0x8000_0000,
            0xffff_ffff,
            i64::MAX as u64,
            i64::MIN as u64,
            u64::MAX,
            0x1234_5678_9abc_80ff,
        ],
        F32 => [
            0.0f32,
            -0.0,
            0.5,
            -1.5,
            2.5,
            1.0e-45,
            16_777_217.0,
            -2_147_483_648.0,
            2_147_483_648.0,
            4_294_967_040.0,
            1.0e20,
            f32::INFINITY,
            f32::NEG_INFINITY,
            f32::NAN,
        ]
        .map(|value| u64::from(value.to_bits()))
        .to_vec(),
        _ => [
            0.0f64,
            -0.0,
            0.5,
            -1.5,
            2.5,
            0.1,
            5.0e-324,
            2_147_483_647.5,
            -2_147_483_648.9,
            4_294_967_295.5,
            9_223_372_036_854_775_808.0,
            1.0e300,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
        ]
        .map(f64::to_bits)
        .to_vec(),
    }
}

/// The values the arguments of an operation or its result are read as.
fn f32_of(value: u64) -> f32 {
    f32::from_bits(value as u32)
}
fn f64_of(value: u64) -> f64 {
    f64::from_bits(value)
}

/// `min` and `max` of the specification: a NaN if either operand is one. Of
/// two zeros, `min` gives the negative and `max` the positive, which joining
/// the bits of equal operands does.
macro_rules! extreme {
    ($x:expr, $y:expr, $pick:ident, $join:tt, $from_bits:path) => {{
        let (x, y) = ($x, $y);
        if x.is_nan() || y.is_nan() {
            x + y
        } else if x == y {
            $from_bits(x.to_bits() $join y.to_bits())
        } else {
            x.$pick(y)
        }
    }};
}

/// The type of an operation's operands, how many it takes, the type of its
/// result, and that result, none where the operation traps.
type Meaning = fn(u64, u64) -> Option<u64>;

fn truth(value: bool) -> Option<u64> {
    Some(u64::from(value))
}
fn i32r(value: i32) -> Option<u64> {
    Some(u64::from(value as u32))
}
fn u32r(value: u32) -> Option<u64> {
    Some(u64::from(value))
}
fn f32r(value: f32) -> Option<u64> {
    Some(u64::from(value.to_bits()))
}
fn f64r(value: f64) -> Option<u64> {
    Some(value.to_bits())
}

/// Whether a float, its fraction dropped, is a value of the integer type.
fn in_range(value: f64, signed: bool, bits: i32) -> bool {
    let value = value.trunc();
    if signed {
        value >= -(2f64.powi(bits - 1)) && value < 2f64.powi(bits - 1)
    } else {
        value >= 0.0 && value < 2f64.powi(bits)
    }
}

/// Each operation of the opcodes 0x45 to 0xc4.
#[rustfmt::skip]
const NUMERIC: &[(u8, u8, usize, u8, Meaning)] = &[
    (0x45, I32, 1, I32, |a, _| truth(a as u32 == 0)),
    (0x46, I32, 2, I32, |a, b| truth((a as u32) == (b as u32))),
    (0x47, I32, 2, I32, |a, b| truth((a as u32) != (b as u32))),
    (0x48, I32, 2, I32, |a, b| truth((a as i32) < (b as i32))),
    (0x49, I32, 2, I32, |a, b| truth((a as u32) < (b as u32))),
    (0x4a, I32, 2, I32, |a, b| truth((a as i32) > (b as i32))),
    (0x4b, I32, 2, I32, |a, b| truth((a as u32) > (b as u32))),
    (0x4c, I32, 2, I32, |a, b| truth((a as i32) <= (b as i32))),
    (0x4d, I32, 2, I32, |a, b| truth((a as u32) <= (b as u32))),
    (0x4e, I32, 2, I32, |a, b| truth((a as i32) >= (b as i32))),
    (0x4f, I32, 2, I32, |a, b| truth((a as u32) >= (b as u32))),
    (0x50, I64, 1, I32, |a, _| truth(a == 0)),
    (0x51, I64, 2, I32, |a, b| truth(a == b)),
    (0x52, I64, 2, I32, |a, b| truth(a != b)),
    (0x53, I64, 2, I32, |a, b| truth((a as i64) < (b as i64))),
    (0x54, I64, 2, I32, |a, b| truth(a < b)),
    (0x55, I64, 2, I32, |a, b| truth((a as i64) > (b as i64))),
    (0x56, I64, 2, I32, |a, b| truth(a > b)),
    (0x57, I64, 2, I32, |a, b| truth((a as i64) <= (b as i64))),
    (0x58, I64, 2, I32, |a, b| truth(a <= b)),
    (0x59, I64, 2, I32, |a, b| truth((a as i64) >= (b as i64))),
    (0x5a, I64, 2, I32, |a, b| truth(a >= b)),
    (0x5b, F32, 2, I32, |a, b| truth(f32_of(a) == f32_of(b))),
    (0x5c, F32, 2, I32, |a, b| truth(f32_of(a) != f32_of(b))),
    (0x5d, F32, 2, I32, |a, b| truth(f32_of(a) < f32_of(b))),
    (0x5e, F32, 2, I32, |a, b| truth(f32_of(a) > f32_of(b))),
    (0x5f, F32, 2, I32, |a, b| truth(f32_of(a) <= f32_of(b))),
    (0x60, F32, 2, I32, |a, b| truth(f32_of(a) >= f32_of(b))),
    (0x61, F64, 2, I32, |a, b| truth(f64_of(a) == f64_of(b))),
    (0x62, F64, 2, I32, |a, b| truth(f64_of(a) != f64_of(b))),
    (0x63, F64, 2, I32, |a, b| truth(f64_of(a) < f64_of(b))),
    (0x64, F64, 2, I32, |a, b| truth(f64_of(a) > f64_of(b))),
    (0x65, F64, 2, I32, |a, b| truth(f64_of(a) <= f64_of(b))),
    (0x66, F64, 2, I32, |a, b| truth(f64_of(a) >= f64_of(b))),
    (0x67, I32, 1, I32, |a, _| u32r((a as u32).leading_zeros())),
    (0x68, I32, 1, I32, |a, _| u32r((a as u32).trailing_zeros())),
    (0x69, I32, 1, I32, |a, _| u32r((a as u32).count_ones())),
    (0x6a, I32, 2, I32, |a, b| u32r((a as u32).wrapping_add(b as u32))),
    (0x6b, I32, 2, I32, |a, b| u32r((a as u32).wrapping_sub(b as u32))),
    (0x6c, I32, 2, I32, |a, b| u32r((a as u32).wrapping_mul(b as u32))),
    (0x6d, I32, 2, I32, |a, b| (a as i32).checked_div(b as i32).map(|value| u64::from(value as u32))),
    (0x6e, I32, 2, I32, |a, b| (a as u32).checked_div(b as u32).map(u64::from)),
    (0x6f, I32, 2, I32, |a, b| ((b as u32) != 0).then(|| (a as i32).wrapping_rem(b as i32) as u32).map(u64::from)),
    (0x70, I32, 2, I32, |a, b| (a as u32).checked_rem(b as u32).map(u64::from)),
    (0x71, I32, 2, I32, |a, b| u32r((a as u32) & (b as u32))),
    (0x72, I32, 2, I32, |a, b| u32r((a as u32) | (b as u32))),
    (0x73, I32, 2, I32, |a, b| u32r((a as u32) ^ (b as u32))),
    (0x74, I32, 2, I32, |a, b| u32r((a as u32).wrapping_shl(b as u32))),
    (0x75, I32, 2, I32, |a, b| u32r((a as i32).wrapping_shr(b as u32) as u32)),
    (0x76, I32, 2, I32, |a, b| u32r((a as u32).wrapping_shr(b as u32))),
    (0x77, I32, 2, I32, |a, b| u32r((a as u32).rotate_left((b as u32) % u32::BITS))),
    (0x78, I32, 2, I32, |a, b| u32r((a as u32).rotate_right((b as u32) % u32::BITS))),
    (0x79, I64, 1, I64, |a, _| Some(u64::from(a.leading_zeros()))),
    (0x7a, I64, 1, I64, |a, _| Some(u64::from(a.trailing_zeros()))),
    (0x7b, I64, 1, I64, |a, _| Some(u64::from(a.count_ones()))),
    (0x7c, I64, 2, I64, |a, b| Some(a.wrapping_add(b))),
    (0x7d, I64, 2, I64, |a, b| Some(a.wrapping_sub(b))),
    (0x7e, I64, 2, I64, |a, b| Some(a.wrapping_mul(b))),
    (0x7f, I64, 2, I64, |a, b| (a as i64).checked_div(b as i64).map(|value| value as u64)),
    (0x80, I64, 2, I64, |a, b| a.checked_div(b)),
    (0x81, I64, 2, I64, |a, b| (b != 0).then(|| (a as i64).wrapping_rem(b as i64) as u64)),
    (0x82, I64, 2, I64, |a, b| a.checked_rem(b)),
    (0x83, I64, 2, I64, |a, b| Some(a & b)),
    (0x84, I64, 2, I64, |a, b| Some(a | b)),
    (0x85, I64, 2, I64, |a, b| Some(a ^ b)),
    (0x86, I64, 2, I64, |a, b| Some(a.wrapping_shl(b as u32))),
    (0x87, I64, 2, I64, |a, b| Some((a as i64).wrapping_shr(b as u32) as u64)),
    (0x88, I64, 2, I64, |a, b| Some(a.wrapping_shr(b as u32))),
    (0x89, I64, 2, I64, |a, b| Some(a.rotate_left((b as u32) % u64::BITS))),
    (0x8a, I64, 2, I64, |a, b| Some(a.rotate_right((b as u32) % u64::BITS))),
    (0x8b, F32, 1, F32, |a, _| f32r(f32_of(a).abs())),
    (0x8c, F32, 1, F32, |a, _| f32r(-f32_of(a))),
    (0x8d, F32, 1, F32, |a, _| f32r(f32_of(a).ceil())),
    (0x8e, F32, 1, F32, |a, _| f32r(f32_of(a).floor())),
    (0x8f, F32, 1, F32, |a, _| f32r(f32_of(a).trunc())),
    (0x90, F32, 1, F32, |a, _| f32r(f32_of(a).round_ties_even())),
    (0x91, F32, 1, F32, |a, _| f32r(f32_of(a).sqrt())),
    (0x92, F32, 2, F32, |a, b| f32r(f32_of(a) + f32_of(b))),
    (0x93, F32, 2, F32, |a, b| f32r(f32_of(a) - f32_of(b))),
    (0x94, F32, 2, F32, |a, b| f32r(f32_of(a) * f32_of(b))),
    (0x95, F32, 2, F32, |a, b| f32r(f32_of(a) / f32_of(b))),
    (0x96, F32, 2, F32, |a, b| f32r(extreme!(f32_of(a), f32_of(b), min, |, f32::from_bits))),
    (0x97, F32, 2, F32, |a, b| f32r(extreme!(f32_of(a), f32_of(b), max, &, f32::from_bits))),
    (0x98, F32, 2, F32, |a, b| f32r(f32_of(a).copysign(f32_of(b)))),
    (0x99, F64, 1, F64, |a, _| f64r(f64_of(a).abs())),
    (0x9a, F64, 1, F64, |a, _| f64r(-f64_of(a))),
    (0x9b, F64, 1, F64, |a, _| f64r(f64_of(a).ceil())),
    (0x9c, F64, 1, F64, |a, _| f64r(f64_of(a).floor())),
    (0x9d, F64, 1, F64, |a, _| f64r(f64_of(a).trunc())),
    (0x9e, F64, 1, F64, |a, _| f64r(f64_of(a).round_ties_even())),
    (0x9f, F64, 1, F64, |a, _| f64r(f64_of(a).sqrt())),
    (0xa0, F64, 2, F64, |a, b| f64r(f64_of(a) + f64_of(b))),
    (0xa1, F64, 2, F64, |a, b| f64r(f64_of(a) - f64_of(b))),
    (0xa2, F64, 2, F64, |a, b| f64r(f64_of(a) * f64_of(b))),
    (0xa3, F64, 2, F64, |a, b| f64r(f64_of(a) / f64_of(b))),
    (0xa4, F64, 2, F64, |a, b| f64r(extreme!(f64_of(a), f64_of(b), min, |, f64::from_bits))),
    (0xa5, F64, 2, F64, |a, b| f64r(extreme!(f64_of(a), f64_of(b), max, &, f64::from_bits))),
    (0xa6, F64, 2, F64, |a, b| f64r(f64_of(a).copysign(f64_of(b)))),
    (0xa7, I64, 1, I32, |a, _| u32r(a as u32)),
    (0xa8, F32, 1, I32, |a, _| in_range(f64::from(f32_of(a)), true, 32).then(|| u64::from((f32_of(a) as i32) as u32))),
    (0xa9, F32, 1, I32, |a, _| in_range(f64::from(f32_of(a)), false, 32).then(|| u64::from(f32_of(a) as u32))),
    (0xaa, F64, 1, I32, |a, _| in_range(f64_of(a), true, 32).then(|| u64::from((f64_of(a) as i32) as u32))),
    (0xab, F64, 1, I32, |a, _| in_range(f64_of(a), false, 32).then(|| u64::from(f64_of(a) as u32))),
    (0xac, I32, 1, I64, |a, _| Some(i64::from(a as i32) as u64)),
    (0xad, I32, 1, I64, |a, _| Some(u64::from(a as u32))),
    (0xae, F32, 1, I64, |a, _| in_range(f64::from(f32_of(a)), true, 64).then(|| (f32_of(a) as i64) as u64)),
    (0xaf, F32, 1, I64, |a, _| in_range(f64::from(f32_of(a)), false, 64).then(|| f32_of(a) as u64)),
    (0xb0, F64, 1, I64, |a, _| in_range(f64_of(a), true, 64).then(|| (f64_of(a) as i64) as u64)),
    (0xb1, F64, 1, I64, |a, _| in_range(f64_of(a), false, 64).then(|| f64_of(a) as u64)),
    (0xb2, I32, 1, F32, |a, _| f32r(a as i32 as f32)),
    (0xb3, I32, 1, F32, |a, _| f32r(a as u32 as f32)),
    (0xb4, I64, 1, F32, |a, _| f32r(a as i64 as f32)),
    (0xb5, I64, 1, F32, |a, _| f32r(a as f32)),
    (0xb6, F64, 1, F32, |a, _| f32r(f64_of(a) as f32)),
    (0xb7, I32, 1, F64, |a, _| f64r(a as i32 as f64)),
    (0xb8, I32, 1, F64, |a, _| f64r(a as u32 as f64)),
    (0xb9, I64, 1, F64, |a, _| f64r(a as i64 as f64)),
    (0xba, I64, 1, F64, |a, _| f64r(a as f64)),
    (0xbb, F32, 1, F64, |a, _| f64r(f64::from(f32_of(a)))),
    (0xbc, F32, 1, I32, |a, _| Some(a)),
    (0xbd, F64, 1, I64, |a, _| Some(a)),
    (0xbe, I32, 1, F32, |a, _| Some(a)),
    (0xbf, I64, 1, F64, |a, _| Some(a)),
    (0xc0, I32, 1, I32, |a, _| i32r(i32::from(a as i8))),
    (0xc1, I32, 1, I32, |a, _| i32r(i32::from(a as i16))),
    (0xc2, I64, 1, I64, |a, _| Some(i64::from(a as i8) as u64)),
    (0xc3, I64, 1, I64, |a, _| Some(i64::from(a as i16) as u64)),
    (0xc4, I64, 1, I64, |a, _| Some(i64::from(a as i32) as u64)),
];

/// The saturating conversions, by the number after the 0xfc prefix.
#[rustfmt::skip]
const SATURATING: &[(u8, u8, u8, Meaning)] = &[
    (0, F32, I32, |a, _| Some(u64::from((f32_of(a) as i32) as u32))),
    (1, F32, I32, |a, _| Some(u64::from(f32_of(a) as u32))),
    (2, F64, I32, |a, _| Some(u64::from((f64_of(a) as i32) as u32))),
    (3, F64, I32, |a, _| Some(u64::from(f64_of(a) as u32))),
    (4, F32, I64, |a, _| Some((f32_of(a) as i64) as u64)),
    (5, F32, I64, |a, _| Some(f32_of(a) as u64)),
    (6, F64, I64, |a, _| Some((f64_of(a) as i64) as u64)),
    (7, F64, I64, |a, _| Some(f64_of(a) as u64)),
];

/// Whether two results are the same: any NaN is as good as another.
fn same(ty: u8, a: u64, b: u64) -> bool {
    match ty {
        I32 => a as u32 == b as u32,
        F32 => a as u32 == b as u32 || (f32_of(a).is_nan() && f32_of(b).is_nan()),
        F64 => a == b || (f64_of(a).is_nan() && f64_of(b).is_nan()),
        _ => a == b,
    }
}

#[test]
fn numeric_operations_give_what_the_specification_says() {
    let mut cases: Vec<(String, u8, usize, u8, Vec<u8>, Meaning)> = NUMERIC
        .iter()
        .map(|&(opcode, ty, count, result, meaning)| {
            (
                format!("{opcode:#x}"),
                ty,
                count,
                result,
                vec![opcode],
                meaning,
            )
        })
        .collect();
    cases.extend(SATURATING.iter().map(|&(sub, ty, result, meaning)| {
        (
            format!("0xfc {sub}"),
            ty,
            1,
            result,
            vec![0xfc, sub],
            meaning,
        )
    }));
    let functions: Vec<Function> = cases
        .iter()
        .map(|(_, ty, count, result, code, _)| Function {
            params: vec![*ty; *count],
            results: vec![*result],
            code: (0..*count as u8)
                .flat_map(|local| [0x20, local])
                .chain(code.iter().copied())
                .collect(),
        })
        .collect();
    let mut wrong = Vec::new();
    for ((name, ty, count, result, _, meaning), ir) in
        cases.iter().zip(&lifted("numeric", &functions))
    {
        let seconds = if *count == 2 { operands(*ty) } else { vec![0] };
        for a in operands(*ty) {
            for &b in &seconds {
                let outcome = run(ir, &[a, b][..*count], &[]);
                let agrees = match (meaning(a, b), &outcome) {
                    (Some(expected), Outcome::Return { value, .. }) => {
                        same(*result, *value, expected)
                    }
                    (Some(_), _) => false,
                    // The lifted code of an operation that traps gives no
                    // value C defines, and the interpreter may give any.
                    (None, _) => true,
                };
                if !agrees {
                    wrong.push(format!(
                        "{name}({a:#x}, {b:#x}): {outcome:x?}, not {:x?}",
                        meaning(a, b)
                    ));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A load takes the bytes at the address and the offset, least significant
/// first, and extends them as its name says; a store writes as many of the
/// value's low bytes.
#[test]
fn loads_and_stores_take_the_bytes_the_specification_says() {
    const ADDRESS: u64 = 0x1000;
    const OFFSET: u64 = 8;
    let word = 0xf1e2_d3c4_b5a6_9788u64;
    // The opcode, the value's type, the bytes, and whether they are signed.
    let loads: [(u8, u8, u32, bool); 14] = [
        (0x28, I32, 4, false),
        (0x29, I64, 8, false),
        (0x2a, F32, 4, false),
        (0x2b, F64, 8, false),
        (0x2c, I32, 1, true),
        (0x2d, I32, 1, false),
        (0x2e, I32, 2, true),
        (0x2f, I32, 2, false),
        (0x30, I64, 1, true),
        (0x31, I64, 1, false),
        (0x32, I64, 2, true),
        (0x33, I64, 2, false),
        (0x34, I64, 4, true),
        (0x35, I64, 4, false),
    ];
    let stores: [(u8, u8, u32); 9] = [
        (0x36, I32, 4),
        (0x37, I64, 8),
        (0x38, F32, 4),
        (0x39, F64, 8),
        (0x3a, I32, 1),
        (0x3b, I32, 2),
        (0x3c, I64, 1),
        (0x3d, I64, 2),
        (0x3e, I64, 4),
    ];
    let functions: Vec<Function> = loads
        .iter()
        .map(|&(opcode, ty, ..)| Function {
            params: vec![I32],
            results: vec![ty],
            code: vec![0x20, 0, opcode, 0, OFFSET as u8],
        })
        .chain(stores.iter().map(|&(opcode, ty, _)| Function {
            params: vec![I32, ty],
            results: Vec::new(),
            code: vec![0x20, 0, 0x20, 1, opcode, 0, OFFSET as u8],
        }))
        .collect();
    let lifted = lifted("memory", &functions);
    for ((opcode, ty, bytes, signed), ir) in loads.iter().zip(&lifted) {
        let shift = 64 - 8 * bytes;
        let expected = if *signed {
            ((word << shift) as i64 >> shift) as u64
        } else {
            word << shift >> shift
        };
        match run(ir, &[ADDRESS], &[(ADDRESS + OFFSET, word)]) {
            Outcome::Return { value, .. } if same(*ty, value, expected) => {}
            outcome => panic!("load {opcode:#x}: {outcome:x?}, not {expected:#x}"),
        }
    }
    for ((opcode, _, bytes), ir) in stores.iter().zip(&lifted[loads.len()..]) {
        let expected: BTreeMap<u64, u8> = (ADDRESS + OFFSET..)
            .zip(word.to_le_bytes())
            .take(*bytes as usize)
            .collect();
        match run(ir, &[ADDRESS, word], &[]) {
            Outcome::Return { memory, .. } if memory == expected => {}
            outcome => panic!("store {opcode:#x}: {outcome:x?}, not {expected:x?}"),
        }
    }
}

/// The results an engine gave. Each line of the file has the name of an instruction, the code of
/// a function of three vectors in six halves, which folds what the instruction gives into one
/// number, and that number for each line of operands. The memory at 0x40 holds `words`. A NaN is
/// made zero, as an engine may give any.
#[test]
fn vector_operations_give_what_an_engine_gives() {
    let (mut memory, mut operands, mut cases) = (Vec::new(), Vec::new(), Vec::new());
    let number = |text: &str| u64::from_str_radix(text, 16).expect("a hexadecimal number");
    for line in include_str!("vectors.txt").lines() {
        let mut fields = line.split(' ');
        match fields.next().expect("a name") {
            "words" => {
                memory = (0..)
                    .map(|word| 0x40 + 8 * word)
                    .zip(fields.map(number))
                    .collect()
            }
            "operands" => operands.push(fields.map(number).collect::<Vec<u64>>()),
            name => {
                let code = fields.next().expect("the code");
                let code = (0..code.len() / 2)
                    .map(|byte| number(&code[2 * byte..2 * byte + 2]) as u8)
                    .collect();
                cases.push((name, code, fields.map(number).collect::<Vec<u64>>()));
            }
        }
    }
    let functions: Vec<Function> = cases
        .iter_mut()
        .map(|(_, code, _)| Function {
            params: vec![I64; 6],
            results: vec![I64],
            code: std::mem::take(code),
        })
        .collect();
    let mut wrong = Vec::new();
    for ((name, _, results), ir) in cases.iter().zip(&lifted("engine", &functions)) {
        for (operands, expected) in operands.iter().zip(results) {
            let outcome = run(ir, operands, &memory);
            if !matches!(outcome, Outcome::Return { value, .. } if value == *expected) {
                wrong.push(format!(
                    "{name}{operands:x?}: {outcome:x?}, not {expected:#x}"
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A vector goes through locals, a branch that moves it, a selection, and a call that passes it
/// in two registers and gives it back in two.
#[test]
fn vectors_move_as_their_two_halves() {
    let swap = Function {
        params: vec![V128, I32, V128],
        results: vec![V128],
        // A block of two values, of which the branch carries the upper one past the lower.
        code: [
            &[0x02, V128, 0x20, 0, 0x20, 2, 0x20, 0, 0x20, 1, 0x1b][..],
            &[0x0c, 0, 0x0b],
        ]
        .concat(),
    };
    let caller = Function {
        params: vec![I64, I64, I32],
        results: vec![I64],
        code: [
            &[0x20, 0, 0xfd, 18, 0x20, 2, 0x20, 1, 0xfd, 18, 0x10, 0][..],
            &[0xfd, 29, 1],
        ]
        .concat(),
    };
    let lifted = lifted("halves", &[swap, caller]);
    for (test, expected) in [(1, 6), (0, 5)] {
        let outcome = run(&lifted[0], &[5, 5, test, 6, 6], &[]);
        assert!(
            matches!(outcome, Outcome::Return { value, .. } if value == expected),
            "{outcome:x?}\n{}",
            lifted[0].render()
        );
    }
    let passed = lifted[1]
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .find_map(|stmt| match &stmt.kind {
            StmtKind::Call(call) => Some((call.args.as_ref()?.len(), call.outputs.len())),
            _ => None,
        });
    assert_eq!(passed, Some((5, 2)));
}

/// `memory.copy` moves the bytes as if through a buffer, wherever the two
/// ranges overlap, and `memory.fill` writes the low byte of its value. The
/// other bytes keep what they held.
#[test]
fn bulk_memory_operations_write_what_the_specification_says() {
    let three = |code: &[u8]| Function {
        params: vec![I32; 3],
        results: Vec::new(),
        code: [0x20, 0, 0x20, 1, 0x20, 2]
            .iter()
            .chain(code)
            .copied()
            .collect(),
    };
    let lifted = lifted("bulk", &[three(&[0xfc, 10, 0, 0]), three(&[0xfc, 11, 0])]);
    let initial = |address: u64| address as u8 ^ 0x5a;
    let before: BTreeMap<u64, u8> = (0x1000..0x1040)
        .map(|address| (address, initial(address)))
        .collect();
    let words: Vec<(u64, u64)> = (0x1000..0x1040)
        .step_by(8)
        .map(|address| {
            let bytes = std::array::from_fn(|offset| initial(address + offset as u64));
            (address, u64::from_le_bytes(bytes))
        })
        .collect();
    for (to, from, count) in [
        (0x1000u64, 0x1010u64, 5u64),
        (0x1013, 0x1010, 9),
        (0x1010, 0x1013, 9),
        (0x1010, 0x1010, 9),
        (0x1008, 0x1000, 0),
    ] {
        let mut after = before.clone();
        after.extend((0..count).map(|offset| (to + offset, initial(from + offset))));
        match run(&lifted[0], &[to, from, count], &words) {
            Outcome::Return { memory, .. } if memory == after => {}
            outcome => panic!("copy {to:#x} {from:#x} {count}: {outcome:x?}"),
        }
    }
    for (to, value, count) in [(0x1003u64, 0x1234_56a7u64, 6u64), (0x1003, 1, 0)] {
        let mut after = before.clone();
        after.extend((0..count).map(|offset| (to + offset, value as u8)));
        match run(&lifted[1], &[to, value, count], &words) {
            Outcome::Return { memory, .. } if memory == after => {}
            outcome => panic!("fill {to:#x} {value:#x} {count}: {outcome:x?}"),
        }
    }
}

/// `select` takes its first operand where the condition is not zero, and
/// `br_table` its default past the last case, its index unsigned.
#[test]
fn selections_and_branch_tables_choose_as_the_specification_says() {
    let lifted = lifted(
        "choices",
        &[
            Function {
                params: vec![I64, I64, I32],
                results: vec![I64],
                code: vec![0x20, 0, 0x20, 1, 0x20, 2, 0x1b],
            },
            // Each label leaves its block for the code that follows it; the
            // block of the default carries a value out.
            Function {
                params: vec![I32],
                results: vec![I32],
                code: vec![
                    0x02, 0x40, 0x02, 0x40, 0x02, 0x40, // three blocks
                    0x20, 0, 0x0e, 2, 0, 1, 2, 0x0b, // br_table 0 1, default 2
                    0x41, 10, 0x0f, 0x0b, // return 10
                    0x41, 20, 0x0f, 0x0b, // return 20
                    0x41, 30,
                ],
            },
        ],
    );
    for (condition, expected) in [(0, 9), (1, 5), (0x8000_0000, 5)] {
        match run(&lifted[0], &[5, 9, condition], &[]) {
            Outcome::Return { value, .. } if value == expected => {}
            outcome => panic!("select {condition:#x}: {outcome:x?}"),
        }
    }
    for (index, expected) in [(0, 10), (1, 20), (2, 30), (0xffff_ffff, 30)] {
        match run(&lifted[1], &[index], &[]) {
            Outcome::Return { value, .. } if value as u32 == expected => {}
            outcome => panic!("br_table {index:#x}: {outcome:x?}"),
        }
    }
}

/// The cases of a `br_table` that name one label share its way there, with
/// the value it carries out over one that is dropped.
#[test]
fn cases_of_one_label_share_their_target() {
    let code = vec![
        0x02, I32, 0x02, I32, 0x41, 7, 0x41, 9, 0x20, 0, // 7 and 9 in two blocks
        0x0e, 5, 1, 0, 1, 0, 1, 0, 0x0b, // br_table 1 0 1 0 1, default 0
        0x41, 1, 0x6a, 0x0b, // one more
    ];
    let function = || Function {
        params: vec![I32],
        results: vec![I32],
        code: code.clone(),
    };
    let program = loaded("shared", &[function()]);
    let module = program.image().wasm.as_deref().expect("a module");
    let (_, address) = module.functions[0];
    let size = program.image().functions[&address].size.expect("a size");
    let bytes = program.image().read_vaddr(address, size).expect("the body");
    let (decoded, stop) = super::decode::decode(module, bytes, address);
    assert_eq!(stop, None);
    let targets = decoded
        .iter()
        .map(|d| &d.instruction)
        .find(|instruction| matches!(instruction.op, super::decode::Op::BrTable(..)))
        .map(|instruction| instruction.targets.len());
    assert_eq!(targets, Some(2));
    let ir = lifted("shared-run", &[function()]).remove(0);
    for (index, expected) in [(0, 9), (1, 10), (4, 9), (5, 10), (0xffff_ffff, 10)] {
        match run(&ir, &[index], &[]) {
            Outcome::Return { value, .. } if value as u32 == expected => {}
            outcome => panic!("{index:#x}: {outcome:x?}"),
        }
    }
}

/// A local holds an address in the stack only where every local it is copied
/// from does, however long the chain.
#[test]
fn a_chain_of_locals_holds_a_stack_address_only_from_its_first_link() {
    use super::decode::{Op, Whole};
    // Locals 1 to 9: 9 is the stack pointer or the parameter, and each other
    // one a copy of the next.
    let chain = |first: [u8; 2]| {
        let mut code = Vec::new();
        for local in 1..9 {
            code.extend([0x20, local + 1, 0x21, local]);
        }
        code.extend(first);
        code.extend([0x21, 9]);
        code
    };
    let mut body = vec![1, 9, I32];
    for (name, first, whole) in [("stack", [0x23, 0], true), ("other", [0x20, 0], false)] {
        body.truncate(3);
        body.extend(chain(first));
        body.push(0x0b);
        let mut bytes = Vec::new();
        sized(&body, &mut bytes);
        let program = loaded(
            name,
            &[Function {
                params: vec![I32],
                results: Vec::new(),
                code: Vec::new(),
            }],
        );
        let module = program.image().wasm.as_deref().expect("a module");
        let (_, address) = module.functions[0];
        let (decoded, stop) = super::decode::decode(module, &bytes, address);
        assert_eq!(stop, None, "{name}");
        let mut sets = 0;
        for d in &decoded {
            if matches!(d.instruction.op, Op::LocalSet(_)) {
                assert_eq!(d.instruction.whole == Whole::Yes, whole, "{name}");
                sets += 1;
            }
        }
        assert_eq!(sets, 9);
    }
}

#[test]
fn a_listing_line_exits_after_a_trap_branch_return_or_tail_call() {
    let exits = |bytes: &[u8]| {
        let mut reader = Reader::new(bytes, 0);
        super::exits(&super::decode::operation(&mut reader).unwrap())
    };
    assert!(exits(&[0x00]));
    assert!(exits(&[0x0c, 0x00]));
    assert!(exits(&[0x0e, 0x01, 0x00, 0x01]));
    assert!(exits(&[0x0f]));
    assert!(exits(&[0x12, 0x00]));
    assert!(exits(&[0x13, 0x00, 0x00]));
    assert!(!exits(&[0x0d, 0x00]));
    assert!(!exits(&[0x10, 0x00]));
    assert!(!exits(&[0x11, 0x00, 0x00]));
}

/// Why decoding each function stops, by its number.
fn stops(name: &str, functions: &[Function]) -> Vec<Option<String>> {
    let program = loaded(name, functions);
    let module = program.image().wasm.as_deref().expect("a module");
    module
        .functions
        .iter()
        .map(|(_, address)| {
            let size = program.image().functions[address]
                .size
                .expect("a body size");
            let bytes = program
                .image()
                .read_vaddr(*address, size)
                .expect("the body");
            super::decode::decode(module, bytes, *address).1
        })
        .collect()
}

#[test]
fn a_body_that_breaks_its_operand_stack_is_not_lifted() {
    let function = |results: &[u8], code: &[u8]| Function {
        params: Vec::new(),
        results: results.to_vec(),
        code: code.to_vec(),
    };
    let broken = [
        // Too few values at a return, a branch out and the end.
        function(&[I32, I32], &[0x41, 1, 0x0f]),
        function(&[I32, I32], &[0x41, 1, 0x0c, 0]),
        function(&[I32], &[]),
        // Too many values at the end of the body and of a block.
        function(&[], &[0x41, 1]),
        function(&[], &[0x02, 0x40, 0x41, 1, 0x0b]),
        // A block takes a value from below it, by an operation and by a
        // branch.
        function(&[I32], &[0x41, 1, 0x02, 0x40, 0x1a, 0x0b, 0x41, 1]),
        function(&[I32], &[0x41, 1, 0x02, I32, 0x0c, 0, 0x0b, 0x6a]),
        // An arm of an `if` leaves nothing, and an `if` that leaves a
        // value has no `else`.
        function(&[I32], &[0x41, 1, 0x04, I32, 0x05, 0x41, 2, 0x0b]),
        function(&[I32], &[0x41, 1, 0x04, I32, 0x41, 2, 0x0b]),
    ];
    for (index, stop) in stops("broken", &broken).iter().enumerate() {
        assert!(stop.is_some(), "f{index}");
    }
    let sound = [
        // Values below those a return or a branch carries are dropped, and
        // code that cannot run may take any.
        function(&[I32], &[0x41, 1, 0x41, 2, 0x0f]),
        function(&[I32], &[0x41, 1, 0x41, 2, 0x0c, 0]),
        function(&[I32], &[0x00, 0x6a]),
        function(&[I32], &[0x41, 1, 0x04, I32, 0x41, 2, 0x05, 0x00, 0x0b]),
    ];
    assert_eq!(stops("sound", &sound), vec![None; sound.len()]);
}

/// A function of forty parameters stores the thirty-third in its frame and
/// returns it plus the last; no parameter is the stack pointer.
#[test]
fn parameters_past_the_thirty_second_leave_the_stack_pointer_alone() {
    let frame = [
        &[0x23, 0, 0x41, 16, 0x6b, 0x24, 0][..],
        &[0x23, 0, 0x20, 32, 0x36, 2, 12],
        &[0x23, 0, 0x28, 2, 12, 0x20, 39, 0x6a],
        &[0x23, 0, 0x41, 16, 0x6a, 0x24, 0],
    ]
    .concat();
    let wide = Function {
        params: vec![I32; 40],
        results: vec![I32],
        code: frame,
    };
    let ir = lifted("wide", &[wide]).remove(0);
    let arguments: Vec<u64> = (100..140).collect();
    match run(&ir, &arguments, &[]) {
        Outcome::Return { value, .. } if value as u32 == 132 + 139 => {}
        outcome => panic!("{outcome:x?}"),
    }
}

/// What a caller is told of the arguments has a bit for each of the first 32.
#[test]
fn parameters_past_the_thirty_second_are_not_taken_for_the_first_ones() {
    let mut params = vec![I32; 34];
    params[32] = I64;
    let program = loaded(
        "kinds",
        &[Function {
            params,
            results: vec![I64],
            // The sum of the parameter 32 and what 33 points to.
            code: vec![0x20, 32, 0x20, 33, 0x29, 3, 0, 0x7c],
        }],
    );
    let (_, address) = program.image().wasm.as_deref().expect("a module").functions[0];
    let kinds = crate::analysis::summary::parameter_kinds(&program, address);
    assert_eq!((kinds.pointers, kinds.strings, kinds.wide), (0, 0, 0));
}

#[test]
fn bulk_operations_on_another_memory_do_not_decode() {
    let decodes = |bytes: &[u8]| super::decode::operation(&mut Reader::new(bytes, 0)).is_some();
    for (sound, other) in [
        (&[0xfc, 8, 3, 0][..], &[&[0xfc, 8, 3, 1][..]][..]),
        (&[0xfc, 10, 0, 0], &[&[0xfc, 10, 1, 0], &[0xfc, 10, 0, 1]]),
        (&[0xfc, 11, 0], &[&[0xfc, 11, 1]]),
    ] {
        assert!(decodes(sound), "{sound:x?}");
        for bytes in other {
            assert!(!decodes(bytes), "{bytes:x?}");
        }
    }
}

const V128: u8 = 0x7b;

/// Vectors have no register: what an operation on one leaves is unknown, and
/// the code after it is lifted all the same.
#[test]
fn code_goes_on_after_an_operation_on_vectors() {
    let vectors = Function {
        params: vec![I32],
        results: vec![I32],
        code: [
            &[0x02, V128, 0x20, 0, 0xfd, 17, 0x0b, 0x1a][..],
            &[0x20, 0, 0xfd, 17, 0x20, 0, 0xfd, 17, 0x20, 0, 0xfd, 17],
            &[0xfd, 0x85, 2, 0xfd, 27, 2, 0x1a],
            &[0x20, 0, 0x41, 1, 0x6a],
        ]
        .concat(),
    };
    assert_eq!(stops("vectors", std::slice::from_ref(&vectors)), [None]);
    let ir = lifted("lanes", &[vectors]).remove(0);
    let texts: Vec<&str> = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Unsupported { text, writes, .. } => {
                assert_eq!(writes.as_ref().map(Vec::len), Some(2));
                Some(text.as_str())
            }
            _ => None,
        })
        .collect();
    assert_eq!(texts, ["f32x4.relaxed_madd"]);
    assert!(matches!(
        ir.code.blocks.last().and_then(|block| block.stmts.last()),
        Some(Stmt {
            kind: StmtKind::Ret { .. },
            ..
        })
    ));
}

#[test]
fn giving_up_a_segment_is_shown() {
    let drops = Function {
        params: vec![],
        results: vec![],
        code: vec![0xfc, 9, 3, 0xfc, 13, 1],
    };
    let ir = lifted("drops", &[drops]).remove(0);
    let texts: Vec<&str> = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Unsupported { text, .. } => Some(text.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(texts, ["data.drop 3", "elem.drop 1"]);
}

/// `(if (local.get 0) (then (return (i32.const 7))))`, then a byte no
/// instruction begins with.
#[test]
fn code_before_a_byte_that_does_not_decode_is_lifted() {
    let function = Function {
        params: vec![I32],
        results: vec![I32],
        code: vec![0x20, 0, 0x04, 0x40, 0x41, 7, 0x0f, 0x0b, 0xff, 0x41, 1],
    };
    let ir = lifted("unknown", &[function]).remove(0);
    match run(&ir, &[1], &[]) {
        Outcome::Return { value, .. } if value as u32 == 7 => {}
        outcome => panic!("{outcome:x?}"),
    }
    assert!(!matches!(run(&ir, &[0], &[]), Outcome::Return { .. }));
}

#[test]
fn atomic_operations_give_the_old_value() {
    // i64.atomic.rmw8.add_u
    let add = Function {
        params: vec![I32, I64],
        results: vec![I64],
        code: vec![0x20, 0, 0x20, 1, 0xfe, 0x22, 0, 4],
    };
    // i32.atomic.rmw.cmpxchg
    let exchange = Function {
        params: vec![I32, I32, I32],
        results: vec![I32],
        code: vec![0x20, 0, 0x20, 1, 0x20, 2, 0xfe, 0x48, 2, 4],
    };
    let functions = lifted("atomic", &[add, exchange]);
    let word = 0x1234_5681u64;
    for (function, arguments, old, new) in [
        (0, &[0x1000, 0x1ff][..], 0x81, 0x1234_5680),
        (1, &[0x1000, word, 9], word, 9),
        (1, &[0x1000, 1, 9], word, word),
    ] {
        let after: BTreeMap<u64, u8> = (0x1004..).zip(u64::to_le_bytes(new)).collect();
        match run(&functions[function], arguments, &[(0x1004, word)]) {
            Outcome::Return { value, memory, .. } if value == old && memory == after => {}
            outcome => panic!("f{function} {arguments:x?}: {outcome:x?}"),
        }
    }
}

#[test]
fn the_size_of_the_memory_is_asked_of_the_machine() {
    let function = Function {
        params: vec![I32],
        results: vec![I32],
        code: vec![0x20, 0, 0x40, 0, 0x1a, 0x3f, 0],
    };
    let ir = lifted("pages", &[function]).remove(0);
    let grows: Vec<bool> = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match stmt.kind {
            StmtKind::Machine {
                instruction: MachineInstruction::WasmMemory { grow },
                ..
            } => Some(grow),
            _ => None,
        })
        .collect();
    assert_eq!(grows, [true, false]);
}

#[test]
fn a_thread_waits_at_the_address_past_the_offset() {
    let functions = [
        (vec![I32, I32, I64], [0xfe, 1, 2, 4]),
        (vec![I32, I64, I64], [0xfe, 2, 3, 8]),
        (vec![I32, I32], [0xfe, 0, 2, 4]),
    ]
    .map(|(params, code)| Function {
        code: (0..params.len() as u8)
            .flat_map(|local| [0x20, local])
            .chain(code)
            .collect(),
        params,
        results: vec![I32],
    });
    let machines: Vec<(MachineInstruction, usize, String)> = lifted("wait", &functions)
        .iter()
        .flat_map(|ir| ir.code.blocks.iter().flat_map(|block| &block.stmts))
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Machine {
                instruction,
                inputs,
                ..
            } => Some((*instruction, inputs.len(), format!("{:?}", inputs[0]))),
            _ => None,
        })
        .collect();
    let kinds: Vec<(MachineInstruction, usize)> = machines
        .iter()
        .map(|(instruction, inputs, _)| (*instruction, *inputs))
        .collect();
    assert_eq!(
        kinds,
        [
            (MachineInstruction::WasmWait { bytes: 4 }, 3),
            (MachineInstruction::WasmWait { bytes: 8 }, 3),
            (MachineInstruction::WasmNotify, 2),
        ]
    );
    assert!(
        machines
            .iter()
            .all(|(_, _, address)| address.contains("Add")),
        "{machines:?}"
    );
}

#[test]
fn a_call_through_a_constant_index_names_the_function_the_table_keeps() {
    let function = |results: &[u8], code: &[u8]| Function {
        params: Vec::new(),
        results: results.to_vec(),
        code: code.to_vec(),
    };
    // The second function calls index 1 of the table as its own type; the third, of
    // another type, does what each case has it do.
    let named = |name: &str, called: &[u8], third: &[u8]| {
        let functions = [
            function(&[I32], &[0x41, 7]),
            function(&[I32], called),
            function(&[], third),
        ];
        // One table of four with functions 0 and 2 from index 1.
        let table = [1, 0x70, 0, 4];
        let elements = [1, 0, 0x41, 1, 0x0b, 2, 0, 2];
        let program = loaded_bytes(name, &module_with(&functions, &table, &elements));
        let first = program
            .image()
            .wasm
            .as_ref()
            .and_then(|module| module.functions.first())
            .map(|(_, address)| *address);
        lifted_of(&program, 3)[1]
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .find_map(|stmt| match &stmt.kind {
                StmtKind::Call(call) => Some(call.target.is_some() && call.target == first),
                _ => None,
            })
    };
    let through = |index: u8| [0x41, index, 0x11, 1, 0];
    assert_eq!(named("element", &through(1), &[]), Some(true));
    // The entry of another type and one that is not there.
    assert_eq!(named("element-type", &through(2), &[]), Some(false));
    assert_eq!(named("element-none", &through(3), &[]), Some(false));
    // An index the code does not fix: the byte at 0.
    let loaded = [0x41, 0, 0x2d, 0, 0, 0x11, 1, 0];
    assert_eq!(named("element-loaded", &loaded, &[]), Some(false));
    for (name, changes, found) in [
        ("set", &[0x41, 1, 0xd2, 0, 0x26, 0][..], false),
        ("fill", &[0x41, 1, 0xd0, 0x70, 0x41, 1, 0xfc, 17, 0], false),
        ("grow", &[0xd0, 0x70, 0x41, 1, 0xfc, 15, 0, 0x1a], true),
    ] {
        let found_name = named(&format!("element-{name}"), &through(1), changes);
        assert_eq!(found_name, Some(found), "{name}");
    }
}
