mod common;

use rustc_hash::FxHashSet;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::process::Command;

use vlk::eval;
use vlk::ir::Stmt;
use vlk::loader::ArmMode;
use vlk::service::Binary;
use vlk::target::Isa;

const HEADER: &str = "#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n#include <math.h>\n#include <string.h>\n#include <stdlib.h>\n";

#[test]
fn every_arm32_fixture_function_has_valid_c_syntax() {
    fixture_functions_have_valid_c_syntax("arm32", 109);
}

#[test]
fn every_big_endian_arm32_fixture_function_has_valid_c_syntax() {
    fixture_functions_have_valid_c_syntax("arm32be", 106);
}

#[allow(
    clippy::unwrap_used,
    reason = "The body of both syntax tests, which call it with their fixture set."
)]
fn fixture_functions_have_valid_c_syntax(directory: &str, count: usize) {
    let fixtures: Vec<_> = common::fixtures()
        .into_iter()
        .filter(|path| path.starts_with(directory))
        .collect();
    assert_eq!(fixtures.len(), count);
    let scratch = common::root().join(format!("target/{directory}-syntax"));
    std::fs::create_dir_all(&scratch).unwrap();
    let mut results = String::new();
    let mut failures = Vec::new();
    for fixture in fixtures {
        let mut binary = Binary::open(&common::fixtures_dir().join(&fixture)).unwrap();
        assert_eq!(binary.image().isa, Isa::Arm32);
        let functions: Vec<_> = binary.image().functions.values().cloned().collect();
        assert!(!functions.is_empty(), "{}", fixture.display());
        let mut complete = 0;
        let mut lifted = 0;
        let mut compiled = 0;
        for function in &functions {
            assert_eq!(function.addr & 1, 0);
            let size = function.size.unwrap();
            let Ok(blocks) =
                vlk::lift::lift(binary.program(), function.addr, size, &FxHashSet::default())
            else {
                continue;
            };
            lifted += 1;
            complete += usize::from(
                !blocks
                    .iter()
                    .flat_map(|block| &block.stmts)
                    .any(|stmt| matches!(stmt, Stmt::Unsupported { .. } | Stmt::BrifFlags { .. })),
            );
            let rendered = binary.decompile(function.addr, None, None).unwrap();
            let symbols = vlk::render::callee_names(binary.program());
            let mut callees: BTreeSet<_> = symbols
                .functions
                .iter()
                .filter(|(address, _)| **address != function.addr)
                .map(|(_, name)| name.clone())
                .collect();
            let statements = blocks.iter().flat_map(|block| &block.stmts);
            for stmt in statements {
                if let Stmt::Call {
                    target: Some(target),
                    ..
                } = stmt
                    && *target != function.addr
                    && !symbols.functions.contains_key(target)
                {
                    callees.insert(format!("sub_{target:x}"));
                }
            }
            let declarations: String = callees
                .iter()
                .filter(|name| {
                    !rendered.lines().any(|line| {
                        !line.starts_with(char::is_whitespace)
                            && line.ends_with(';')
                            && line.contains(&format!(" {name}("))
                    })
                })
                .map(|name| format!("extern uint64_t {name}();\n"))
                .collect();
            let source = scratch.join("check.c");
            std::fs::write(&source, format!("{HEADER}{declarations}{rendered}")).unwrap();
            let output = Command::new("clang")
                .args([
                    "-std=c17",
                    "-fsyntax-only",
                    "-Werror=implicit-function-declaration",
                    "-Werror=int-conversion",
                    "-Wno-incompatible-library-redeclaration",
                    "-Wno-unused-value",
                ])
                .arg(&source)
                .output()
                .unwrap();
            if output.status.success() {
                compiled += 1;
            } else {
                failures.push(format!(
                    "{} {}: {}\n{rendered}",
                    fixture.display(),
                    function.name.as_deref().unwrap_or("?"),
                    String::from_utf8_lossy(&output.stderr)
                ));
            }
        }
        assert_eq!(
            lifted,
            functions.len(),
            "{} has functions that do not lift",
            fixture.display()
        );
        writeln!(
            results,
            "{}: functions {}, complete lifts {}, syntax {}/{}, does not lift {}",
            fixture.display(),
            functions.len(),
            complete,
            compiled,
            lifted,
            functions.len() - lifted
        )
        .unwrap();
    }
    std::fs::write(scratch.join("failures.txt"), failures.join("\n")).unwrap();
    let difference = common::check_expected(
        &common::root().join(format!("tests/golden/{directory}.txt")),
        &results,
    );
    assert!(
        failures.is_empty(),
        "{} syntax failures; see {}",
        failures.len(),
        scratch.join("failures.txt").display()
    );
    assert!(difference.is_none(), "{}", difference.unwrap_or_default());
}

#[test]
fn arm32_arithmetic_matches_independent_oracles_and_printed_c() {
    let scratch = common::root().join("target/arm32-semantics");
    std::fs::create_dir_all(&scratch).unwrap();
    for case in ["l0_arith", "l1_branch"] {
        for mode in ["arm", "thumb"] {
            for opt in ["O0", "O2"] {
                let path = common::fixtures_dir().join(format!("arm32/{case}.{mode}.{opt}.elf"));
                let mut binary = Binary::open(&path).unwrap();
                let mut code = String::new();
                let mut assertions = String::new();
                let names: &[&str] = if case == "l0_arith" {
                    &["add3", "scale", "pick", "negate"]
                } else {
                    &["classify", "clamp", "sign_of"]
                };
                for &name in names {
                    let function = binary.find(name).unwrap().clone();
                    assert_eq!(
                        binary.image().arm_mode(function.addr),
                        if mode == "thumb" {
                            ArmMode::Thumb
                        } else {
                            ArmMode::Arm
                        }
                    );
                    let mut ir = binary.analysis(function.addr, None).unwrap().ir.clone();
                    ir.blocks = vlk::lift::lift(
                        binary.program(),
                        function.addr,
                        function.size.unwrap(),
                        &FxHashSet::default(),
                    )
                    .unwrap();
                    code.push_str(&binary.decompile(function.addr, None, None).unwrap());
                    for a in [0u32, 1, 7, 0x7fff_ffff, 0x8000_0000, u32::MAX] {
                        for b in [0u32, 3, u32::MAX] {
                            let expected = match name {
                                "add3" => a.wrapping_add(b).wrapping_add(5),
                                "scale" => a.wrapping_mul(7).wrapping_add(3),
                                "pick" => {
                                    if (a as i32) > (b as i32) {
                                        a
                                    } else {
                                        b
                                    }
                                }
                                "negate" => a.wrapping_neg(),
                                "classify" | "sign_of" => {
                                    if (a as i32) < 0 {
                                        u32::MAX
                                    } else if a == 0 {
                                        0
                                    } else {
                                        1
                                    }
                                }
                                "clamp" => {
                                    if (a as i32) < (b as i32) {
                                        b
                                    } else if (a as i32) > 5 {
                                        5
                                    } else {
                                        a
                                    }
                                }
                                _ => unreachable!(),
                            };
                            let registers = [
                                (0, u64::from(a)),
                                (1, u64::from(b)),
                                (2, 5),
                                (13, 0x100000),
                                (14, 0x200001),
                            ];
                            let setup = eval::Setup {
                                seed: 0,
                                convention: eval::Convention {
                                    arguments: &[0, 1, 2, 3],
                                    clobbered: &[0, 1, 2, 3, 12, 14],
                                },
                                registers: &registers,
                                memory: &[],
                                step_limit: 1000,
                            };
                            let outcome = eval::run(&ir, &setup);
                            assert!(
                                matches!(outcome, eval::Outcome::Return { value, .. } if value == u64::from(expected)),
                                "{mode} {opt} {name}({a}, {b}): {outcome:?}\n{}",
                                ir.render()
                            );
                            let args = match name {
                                "add3" | "clamp" => format!("(int32_t){a}u, (int32_t){b}u, 5"),
                                "pick" => format!("(int32_t){a}u, (int32_t){b}u"),
                                _ => format!("(int32_t){a}u"),
                            };
                            writeln!(
                                assertions,
                                "if ((uint32_t){name}({args}) != {expected}u) return 1;"
                            )
                            .unwrap();
                        }
                    }
                }
                code.push_str(&format!("int main(void) {{\n{assertions}return 0;\n}}\n"));
                let source = scratch.join(format!("{case}.{mode}.{opt}.c"));
                std::fs::write(&source, format!("{HEADER}{}", vlk::render::combine(&code)))
                    .unwrap();
                for level in ["-O0", "-O2"] {
                    let executable = scratch.join(format!("{case}.{mode}.{opt}{level}"));
                    let output = Command::new("clang")
                        .args([
                            "-fwrapv",
                            "-fno-strict-aliasing",
                            "-Werror=implicit-function-declaration",
                            level,
                        ])
                        .arg(&source)
                        .arg("-o")
                        .arg(&executable)
                        .output()
                        .unwrap();
                    assert!(
                        output.status.success(),
                        "{}",
                        String::from_utf8_lossy(&output.stderr)
                    );
                    assert!(
                        Command::new(&executable).status().unwrap().success(),
                        "{mode} {opt} {level}"
                    );
                }
            }
        }
    }
}

#[test]
fn thumb_function_lookup_accepts_the_mode_bit() {
    let mut binary =
        Binary::open(&common::fixtures_dir().join("arm32/l0_arith.thumb.O2.elf")).unwrap();
    let address = binary.find("add3").unwrap().addr;
    assert_eq!(
        binary.find(&format!("0x{:x}", address | 1)).unwrap().addr,
        address
    );
    assert_eq!(
        binary.decompile(address, None, None).unwrap(),
        binary.decompile(address | 1, None, None).unwrap()
    );
    assert_eq!(
        binary.disasm(address, 8).unwrap(),
        binary.disasm(address | 1, 8).unwrap()
    );
}

#[test]
fn arm32_stack_arguments_match_the_interpreter_and_printed_c() {
    let scratch = common::root().join("target/arm32-stack");
    std::fs::create_dir_all(&scratch).unwrap();
    for mode in ["arm", "thumb"] {
        for opt in ["O0", "O2"] {
            let mut binary = Binary::open(
                &common::fixtures_dir().join(format!("arm32/l6_abi.{mode}.{opt}.elf")),
            )
            .unwrap();
            let function = binary.find("six_args").unwrap().clone();
            let mut ir = binary.analysis(function.addr, None).unwrap().ir.clone();
            ir.blocks = vlk::lift::lift(
                binary.program(),
                function.addr,
                function.size.unwrap(),
                &FxHashSet::default(),
            )
            .unwrap();
            let code = binary.decompile(function.addr, None, None).unwrap();
            let mut assertions = String::new();
            for a in [0u32, 7, 0x7fff_ffff, u32::MAX] {
                let values = [a, 2, 3, 5, 11, 13];
                let expected = values
                    .iter()
                    .fold(0u32, |sum, value| sum.wrapping_add(*value));
                let registers = [(0, u64::from(a)), (1, 2), (2, 3), (3, 5)];
                let memory = [(eval::stack_top(Isa::Arm32), 11 | (13 << 32))];
                let setup = eval::Setup {
                    seed: 0,
                    convention: eval::Convention {
                        arguments: &[0, 1, 2, 3],
                        clobbered: &[0, 1, 2, 3, 12, 14],
                    },
                    registers: &registers,
                    memory: &memory,
                    step_limit: 200,
                };
                assert!(
                    matches!(eval::run(&ir, &setup), eval::Outcome::Return { value, .. } if value == u64::from(expected)),
                    "{mode} {opt}\n{}",
                    ir.render()
                );
                writeln!(assertions, "if ((uint32_t)six_args((int32_t){a}u, 2, 3, 5, 11, 13) != {expected}u) return 1;").unwrap();
            }
            let source = scratch.join(format!("{mode}.{opt}.c"));
            std::fs::write(
                &source,
                format!("{HEADER}{code}\nint main(void) {{ {assertions} return 0; }}"),
            )
            .unwrap();
            for level in ["-O0", "-O2"] {
                let executable = scratch.join(format!("{mode}.{opt}{level}"));
                let output = Command::new("clang")
                    .args(["-fwrapv", "-fno-strict-aliasing", level])
                    .arg(&source)
                    .arg("-o")
                    .arg(&executable)
                    .output()
                    .unwrap();
                assert!(
                    output.status.success(),
                    "{}\n{code}",
                    String::from_utf8_lossy(&output.stderr)
                );
                assert!(
                    Command::new(executable).status().unwrap().success(),
                    "{mode} {opt}\n{code}"
                );
            }
        }
    }
}

#[test]
fn indirect_tail_calls_keep_the_argument_before_exchange() {
    for mode in ["arm", "thumb"] {
        for opt in ["O0", "O2"] {
            let mut binary = Binary::open(
                &common::fixtures_dir().join(format!("arm32/l6_abi.{mode}.{opt}.elf")),
            )
            .unwrap();
            let address = binary.find("tail_indirect").unwrap().addr;
            let code = binary.decompile(address, None, None).unwrap();
            assert!(!code.contains("vlk_jump_target"), "{code}");
            assert!(code.contains("uint32_t (*)"), "{code}");
            assert!(!code.contains("0xfffffffe"), "{code}");
            assert!(code.contains("x + 1"), "{code}");
        }
    }
}

#[test]
fn thumb_entry_presence_uses_the_tagged_address() {
    let mut bytes =
        std::fs::read(common::fixtures_dir().join("arm32/l0_arith.thumb.O2.elf")).unwrap();
    assert_eq!(bytes[4], 1);
    bytes[24..28].copy_from_slice(&1u32.to_le_bytes());
    let scratch = common::root().join("target/arm32-entry.elf");
    std::fs::write(&scratch, bytes).unwrap();
    let image = vlk::lift::load(&scratch).unwrap();
    assert_eq!(image.entry, Some(0));
    assert_eq!(image.arm_mode(0), ArmMode::Thumb);
}

/// The product of the low signed halfwords plus, or minus, that of the
/// high ones.
fn dual(left: u32, right: u32, subtract: bool) -> i64 {
    let halves = |value: u32| [i64::from(value as i16), i64::from((value >> 16) as i16)];
    let ([a, b], [c, d]) = (halves(left), halves(right));
    if subtract {
        a * c - b * d
    } else {
        a * c + b * d
    }
}

/// Each lane of `bits` bits of `vector` through `f`.
fn lanes(vector: u64, bits: u32, f: impl Fn(u64) -> u64) -> u64 {
    let mask = u64::MAX >> (64 - bits);
    (0..64 / bits).fold(0, |result, lane| {
        result | (f(vector >> (bits * lane) & mask) & mask) << (bits * lane)
    })
}

/// The lane `value` shifted by the signed low byte of `count` as VSHL and
/// VRSHL do, in exact arithmetic.
fn shifted(value: i128, count: u64, bits: u32, round: bool) -> i128 {
    let count = i32::from(count as u8 as i8).clamp(-(bits as i32) - 1, bits as i32);
    if count >= 0 {
        value << count
    } else {
        let rounding = if round { 1i128 << (-count - 1) } else { 0 };
        (value + rounding) >> -count
    }
}

fn signed_lane(value: u64, bits: u32) -> i128 {
    i128::from((value << (64 - bits)) as i64 >> (64 - bits))
}

/// A value held at the limits of a lane of `bits` bits.
fn saturated(value: i128, bits: u32, signed: bool) -> u64 {
    let (low, high) = if signed {
        (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
    } else {
        (0, (1i128 << bits) - 1)
    };
    value.clamp(low, high) as u64
}

fn absolute_differences(left: u32, right: u32) -> u32 {
    left.to_le_bytes()
        .iter()
        .zip(right.to_le_bytes())
        .map(|(a, b)| u32::from(a.abs_diff(b)))
        .sum()
}

#[test]
fn extend_divide_bitfield_and_vfp_match_printed_c() {
    let scratch = common::root().join("target/arm32-instructions");
    std::fs::create_dir_all(&scratch).unwrap();
    let instructions = [
        "sxtb r0, r0",
        "sxth r0, r0",
        "uxtb r0, r0",
        "uxth r0, r0",
        "sxtb r0, r0, ror #8",
        "sxth r0, r0, ror #16",
        "uxtb r0, r0, ror #24",
        "uxth r0, r0, ror #8",
        "sdiv r0, r0, r1",
        "udiv r0, r0, r1",
        "ubfx r0, r0, #4, #4",
        "vmov s0, r0\nvmov s1, r1\nvadd.f32 s0, s0, s1\nvmov r0, s0",
        "vmov s0, r0\nvmov s1, r1\nvsub.f32 s0, s0, s1\nvmov r0, s0",
        "vmov s0, r0\nvmov s1, r1\nvmla.f32 s0, s0, s1\nvmov r0, s0",
        "vmov s0, r0\nvcvt.f64.f32 d16, s0\nvmov s0, r1\nvcvt.f64.f32 d17, s0\nvadd.f64 d0, d16, d17\nvcvt.f32.f64 s0, d0\nvmov r0, s0",
        "vmov s0, r0\nvcvt.f64.f32 d0, s0\nvcvt.s32.f64 s0, d0\nvmov r0, s0",
        "vmov s0, r0\nvmov s1, r1\nvcmp.f32 s0, s1\nvmrs APSR_nzcv, fpscr\nmov r0, #0\n{it}movlt r0, #1",
        "vmov s0, r0\nvcvt.f64.f32 d0, s0\nvmov s2, r1\nvcvt.f64.f32 d1, s2\nvcmp.f64 d0, d1\nvmrs APSR_nzcv, fpscr\nmov r0, #0\n{it}movlt r0, #1",
        "rev r0, r0",
        "smlad r0, r0, r1, r0",
        "smuad r0, r0, r1",
        "smusdx r0, r0, r1",
        "usad8 r0, r0, r1",
        "usada8 r0, r0, r1, r1",
        "mov r2, r0\nmov r3, r1\nsmlald r2, r3, r0, r1\neor r0, r2, r3",
        "msr APSR_nzcvqg, r0\nmrs r0, APSR\nbic r0, r0, #0x3c0\nbic r0, r0, #0x1f",
        "cmp r0, r1\nmrs r0, APSR\nand r0, r0, #0xf0000000",
        "mov r2, #0\nmsr APSR_nzcvqg, r2\nqadd r0, r0, r1\nmrs r0, APSR\nbic r0, r0, #0x3c0\nbic r0, r0, #0x1f",
        "mov r2, #0\nmsr APSR_nzcvqg, r2\nsmlad r2, r0, r1, r1\nmrs r0, APSR\nbic r0, r0, #0x3c0\nbic r0, r0, #0x1f",
        "mov r2, #0\nmsr APSR_nzcvqg, r2\nssat r2, #9, r0\nmrs r0, APSR\nbic r0, r0, #0x3c0\nbic r0, r0, #0x1f",
        "vmov d0, r0, r1\nvqrshl.s8 d1, d0, d0\nvmov r0, r1, d1\neor r0, r0, r1",
        "vmov d0, r0, r1\nvshl.s16 d1, d0, d0\nvmov r0, r1, d1\neor r0, r0, r1",
        "vmov d0, r0, r1\nvqshl.u32 d1, d0, d0\nvmov r0, r1, d1\neor r0, r0, r1",
        "vmov d0, r0, r1\nvqrdmulh.s16 d1, d0, d0\nvmov r0, r1, d1\neor r0, r0, r1",
        "vmov d0, r0, r1\nvtbx.8 d0, {d0}, d0\nvmov r0, r1, d0\neor r0, r0, r1",
        "vmov d0, r0, r1\nvmull.p8 q1, d0, d0\nvmov r0, r1, d2\neor r0, r0, r1",
        "vmov s0, r0\nvcvt.s32.f32 s0, s0, #16\nvmov r0, s0",
        "vmov s0, r0\nvcvt.f32.u16 s0, s0, #4\nvmov r0, s0",
        "vmov s0, r0\nvcvt.f64.f32 d1, s0\nvcvt.s16.f64 d1, d1, #8\nvmov r0, r1, d1\neor r0, r0, r1",
    ];
    let edges = [
        0u32,
        1,
        255,
        256,
        0x1234_5678,
        0x3f80_0000,
        0x3f80_0001,
        0xbf7f_fffe,
        0xbfc0_0000,
        0x7f80_0000,
        0xff80_0000,
        0x7fff_ffff,
        0x8000_0000,
        u32::MAX,
    ];
    for mode in ["arm", "thumb"] {
        let mut assembly =
            format!(".syntax unified\n.cpu cortex-a15\n.fpu neon-vfpv4\n.{mode}\n.text\n");
        for (index, instruction) in instructions.iter().enumerate() {
            if mode == "thumb" {
                assembly.push_str(".thumb_func\n");
            }
            let instruction =
                instruction.replace("{it}", if mode == "thumb" { "it lt\n" } else { "" });
            writeln!(assembly, ".global case_{index}\n.type case_{index}, %function\ncase_{index}:\n{instruction}\nbx lr\n.size case_{index}, .-case_{index}").unwrap();
        }
        let source = scratch.join(format!("{mode}.s"));
        let object = scratch.join(format!("{mode}.o"));
        std::fs::write(&source, assembly).unwrap();
        let output = Command::new("clang")
            .args(["--target=armv7a-linux-gnueabihf", "-c"])
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let mut binary = Binary::open(&object).unwrap();
        let mut code = String::from(HEADER);
        let mut checks = String::new();
        for index in 0..instructions.len() {
            let name = format!("case_{index}");
            let function = binary.find(&name).unwrap().clone();
            let mut ir = binary.analysis(function.addr, None).unwrap().ir.clone();
            ir.blocks = vlk::lift::lift(
                binary.program(),
                function.addr,
                function.size.unwrap(),
                &FxHashSet::default(),
            )
            .unwrap();
            assert!(
                !ir.blocks
                    .iter()
                    .flat_map(|block| &block.stmts)
                    .any(|stmt| matches!(stmt, Stmt::Unsupported { .. } | Stmt::BrifFlags { .. })),
                "{mode} {name}: {}",
                ir.render()
            );
            let printed = binary.decompile(function.addr, None, None).unwrap();
            assert!(!printed.contains("unsupported"), "{printed}");
            code.push_str(&printed);
            let parameter_count = ir.params.len();
            for &left in &edges {
                for &right in &edges {
                    let a = f32::from_bits(left);
                    let b = f32::from_bits(right);
                    let expected = match index {
                        0 => left as i8 as u32,
                        1 => left as i16 as u32,
                        2 => left & 255,
                        3 => left & 65535,
                        4 => left.rotate_right(8) as i8 as u32,
                        5 => left.rotate_right(16) as i16 as u32,
                        6 => left.rotate_right(24) & 255,
                        7 => left.rotate_right(8) & 65535,
                        8 if right == 0 => 0,
                        8 => (left as i32).wrapping_div(right as i32) as u32,
                        9 if right == 0 => 0,
                        9 => left / right,
                        10 => (left >> 4) & 15,
                        11 => (a + b).to_bits(),
                        12 => (a - b).to_bits(),
                        13 => (a + a * b).to_bits(),
                        14 => ((f64::from(a) + f64::from(b)) as f32).to_bits(),
                        15 => (a as i32) as u32,
                        // LT tests N != V: unordered also satisfies it.
                        16 | 17 => u32::from(a < b || a.is_nan() || b.is_nan()),
                        18 => left.swap_bytes(),
                        19 => (dual(left, right, false) as u32).wrapping_add(left),
                        20 => dual(left, right, false) as u32,
                        21 => dual(left, right.rotate_right(16), true) as u32,
                        22 => absolute_differences(left, right),
                        23 => absolute_differences(left, right).wrapping_add(right),
                        24 => {
                            let total = (u64::from(right) << 32 | u64::from(left))
                                .wrapping_add(dual(left, right, false) as u64);
                            (total ^ (total >> 32)) as u32
                        }
                        25 => left & 0xf80f_0000,
                        26 => {
                            let (difference, overflow) =
                                (left as i32).overflowing_sub(right as i32);
                            u32::from(difference < 0) << 31
                                | u32::from(left == right) << 30
                                | u32::from(left >= right) << 29
                                | u32::from(overflow) << 28
                        }
                        27 => u32::from((left as i32).checked_add(right as i32).is_none()) << 27,
                        28 => {
                            let total = dual(left, right, false) + i64::from(right as i32);
                            u32::from(total != i64::from(total as i32)) << 27
                        }
                        29 => u32::from(!(-256..=255).contains(&(left as i32))) << 27,
                        30..=35 => {
                            let vector = u64::from(right) << 32 | u64::from(left);
                            let result = match index {
                                30 => lanes(vector, 8, |x| {
                                    saturated(shifted(signed_lane(x, 8), x, 8, true), 8, true)
                                }),
                                31 => lanes(vector, 16, |x| {
                                    shifted(signed_lane(x, 16), x, 16, false) as u64
                                }),
                                32 => lanes(vector, 32, |x| {
                                    saturated(shifted(i128::from(x), x, 32, false), 32, false)
                                }),
                                33 => lanes(vector, 16, |x| {
                                    let x = i64::from(x as i16);
                                    ((2 * x * x + (1 << 15)) >> 16).min(0x7fff) as u64
                                }),
                                34 => lanes(vector, 8, |x| {
                                    if x < 8 { vector >> (8 * x) & 255 } else { x }
                                }),
                                _ => (0..4).fold(0, |result, lane| {
                                    let x = vector >> (8 * lane) & 255;
                                    let product = (0..8)
                                        .filter(|bit| x >> bit & 1 == 1)
                                        .fold(0, |product, bit| product ^ x << bit);
                                    result | product << (16 * lane)
                                }),
                            };
                            (result ^ result >> 32) as u32
                        }
                        36 => (a * 65536.0) as i32 as u32,
                        37 => ((left & 0xffff) as f32 / 16.0).to_bits(),
                        38 => {
                            let fixed = (f64::from(a) * 256.0) as i16 as i64 as u64;
                            (fixed ^ fixed >> 32) as u32
                        }
                        _ => unreachable!(),
                    };
                    let expected_nan =
                        (11..=14).contains(&index) && f32::from_bits(expected).is_nan();
                    let registers = [(0, u64::from(left)), (1, u64::from(right))];
                    let setup = eval::Setup {
                        seed: 0,
                        convention: eval::Convention {
                            arguments: &[0, 1, 2, 3],
                            clobbered: &[0, 1, 2, 3, 12, 14],
                        },
                        registers: &registers,
                        memory: &[],
                        step_limit: 1000,
                    };
                    let result = eval::run(&ir, &setup);
                    assert!(
                        matches!(result, eval::Outcome::Return { value, .. } if value == u64::from(expected)
                            || (expected_nan && f32::from_bits(value as u32).is_nan())),
                        "{mode} {name}({left:#x}, {right:#x}): {result:?}, expected {expected:#x}\n{}",
                        ir.render()
                    );
                    let args = if parameter_count == 2 {
                        format!("{left}u, {right}u")
                    } else {
                        format!("{left}u")
                    };
                    let mismatch = if expected_nan {
                        format!(
                            "!isnan(((union {{ uint32_t bits; float value; }}){{ .bits = (uint32_t){name}({args}) }}).value)"
                        )
                    } else {
                        format!("(uint32_t){name}({args}) != {expected}u")
                    };
                    writeln!(checks, "if ({mismatch}) return {};", index + 1).unwrap();
                }
            }
        }
        writeln!(code, "int main(void) {{\n{checks}return 0;\n}}").unwrap();
        let source = scratch.join(format!("{mode}.c"));
        std::fs::write(&source, vlk::render::combine(&code)).unwrap();
        for level in ["-O0", "-O2"] {
            let executable = scratch.join(format!("{mode}{level}"));
            let output = Command::new("clang")
                .args([
                    "-fwrapv",
                    "-ffp-contract=off",
                    "-fno-strict-aliasing",
                    "-Werror=implicit-function-declaration",
                    level,
                ])
                .arg(&source)
                .arg("-o")
                .arg(&executable)
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let status = Command::new(&executable).status().unwrap();
            assert!(status.success(), "{mode} {level}: {status}");
        }
    }
}

#[test]
fn windows_and_ios_thumb_code_decompiles_like_the_elf_build() {
    for (fixture, prefix) in [
        ("arm32/calls.windows.O0.dll", ""),
        ("arm32/calls.windows.O2.dll", ""),
        ("arm32/calls.ios.O2.macho", "_"),
    ] {
        let mut binary = Binary::open(&common::fixtures_dir().join(fixture)).unwrap();
        assert_eq!(binary.image().isa, Isa::Arm32);
        for name in [
            "twice",
            "square",
            "pick_op",
            "apply_table",
            "is_odd",
            "call_sum9",
        ] {
            let address = binary.find(&format!("{prefix}{name}")).unwrap().addr;
            assert_eq!(address & 1, 0, "{fixture} {name}");
            let code = binary.decompile(address, None, None).unwrap();
            assert!(
                !code.contains("unsupported") && !code.contains("vlk_jump_target"),
                "{fixture} {name}:\n{code}"
            );
        }
        if fixture.contains(".O0.") {
            continue;
        }
        let address = binary.find(&format!("{prefix}apply_table")).unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(
            code.contains("square(") && code.contains("twice("),
            "{fixture}:\n{code}"
        );
    }
}

#[test]
fn stripped_code_is_found_from_the_exception_index_in_its_mode() {
    for (stripped, original) in [
        ("calls.arm.O2.stripped.elf", "arm32/calls.arm.O2.elf"),
        ("calls.thumb.O2.stripped.elf", "arm32/calls.thumb.O2.elf"),
        ("calls.arm.O2.be.stripped.elf", "arm32be/calls.arm.O2.elf"),
        (
            "calls.thumb.O2.be.stripped.elf",
            "arm32be/calls.thumb.O2.elf",
        ),
    ] {
        let stripped =
            vlk::lift::load(&common::root().join("tests/raw_fixtures").join(stripped)).unwrap();
        let original = vlk::lift::load(&common::fixtures_dir().join(original)).unwrap();
        let starts: Vec<u64> = original.functions.keys().copied().collect();
        assert!(!starts.is_empty());
        assert_eq!(
            stripped.functions.keys().copied().collect::<Vec<_>>(),
            starts
        );
        for start in starts {
            assert_eq!(
                stripped.arm_mode(start),
                original.arm_mode(start),
                "{start:#x}"
            );
        }
    }
}

#[test]
fn windows_functions_are_found_from_the_exception_directory() {
    let raw = common::root().join("tests/raw_fixtures");
    let load = |path: std::path::PathBuf| vlk::lift::load(&path).unwrap();
    let spans = |image: &vlk::loader::Image| {
        image
            .functions
            .values()
            .map(|function| (function.addr, function.size))
            .collect::<Vec<_>>()
    };
    let unwound = |image: &vlk::loader::Image| {
        image
            .functions
            .values()
            .filter(|function| function.sources.contains(&vlk::loader::NameSource::Unwind))
            .map(|function| (function.addr, function.size))
            .collect::<Vec<_>>()
    };
    // Every 32-bit ARM function has an entry, so the bare image finds them all, in Thumb.
    let bare = load(raw.join("calls.windows.O2.bare.dll"));
    let exported = load(raw.join("calls.windows.O2.dll"));
    assert!(!spans(&exported).is_empty());
    assert_eq!(unwound(&bare), spans(&exported));
    for start in bare.functions.keys() {
        assert_eq!(bare.arm_mode(*start), ArmMode::Thumb, "{start:#x}");
    }
    // AArch64 leaf functions that keep no frame have no entry.
    let bare = load(raw.join("calls.windows.arm64.O2.bare.dll"));
    let exported = spans(&load(raw.join("calls.windows.arm64.O2.dll")));
    let found = unwound(&bare);
    assert!(!found.is_empty());
    for span in found {
        assert!(exported.contains(&span), "{span:x?}");
    }
}

#[test]
fn stripped_code_without_an_exception_index_is_scanned_for_functions_in_their_mode() {
    for (bare, original) in [
        ("vectors.arm.O2.bare.elf", "arm32/vectors.arm.O2.elf"),
        ("vectors.thumb.O2.bare.elf", "arm32/vectors.thumb.O2.elf"),
        ("vectors.arm.O2.be.bare.elf", "arm32be/vectors.arm.O2.elf"),
        (
            "vectors.thumb.O2.be.bare.elf",
            "arm32be/vectors.thumb.O2.elf",
        ),
    ] {
        let bare = vlk::lift::load(&common::root().join("tests/raw_fixtures").join(bare)).unwrap();
        let original = vlk::lift::load(&common::fixtures_dir().join(original)).unwrap();
        let starts: Vec<u64> = original.functions.keys().copied().collect();
        assert!(starts.len() > 30);
        assert_eq!(bare.functions.keys().copied().collect::<Vec<_>>(), starts);
        for start in starts {
            assert_eq!(bare.arm_mode(start), original.arm_mode(start), "{start:#x}");
        }
    }
}

#[test]
fn a_stripped_m_profile_image_finds_its_handlers_and_tail_called_functions() {
    let raw = common::root().join("tests/raw_fixtures");
    let stripped = vlk::lift::load(&raw.join("firmware.cortex-m.O2.stripped.elf")).unwrap();
    let original = vlk::lift::load(&raw.join("firmware.cortex-m.O2.elf")).unwrap();
    let starts: Vec<u64> = original.functions.keys().copied().collect();
    // Among them a function only the tail call just before it reaches, one
    // only a call to the next instruction reaches, and one only a table of
    // pointers names, after a call that does not return; the constant
    // tables among the code start none.
    assert_eq!(starts.len(), 22);
    assert_eq!(
        stripped.functions.keys().copied().collect::<Vec<_>>(),
        starts
    );
    for start in starts {
        assert_eq!(stripped.arm_mode(start), ArmMode::Thumb, "{start:#x}");
    }
}

#[test]
fn a_halfword_table_branch_prints_as_a_switch() {
    let path = common::root().join("tests/raw_fixtures/firmware.cortex-m.O2.elf");
    let mut binary = Binary::open(&path).unwrap();
    let report = binary.find_address("report").unwrap();
    let size = binary.image().functions[&report].size.unwrap();
    let blocks = vlk::lift::lift(binary.program(), report, size, &FxHashSet::default()).unwrap();
    assert!(
        blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .all(|stmt| !matches!(stmt, Stmt::Unsupported { .. })),
    );
    let rendered = binary.decompile(report, None, None).unwrap();
    assert!(rendered.contains("switch ("), "{rendered}");
    assert_eq!(rendered.matches("case ").count(), 16, "{rendered}");
    assert!(!rendered.contains("sub_"), "{rendered}");
}
