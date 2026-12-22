use crate::common;

use std::fmt::Write as _;
use std::process::Command;

use vlk::service::Binary;

const TARGETS: [(&str, &str); 3] = [
    ("i386-linux-gnu", ""),
    ("armv7a-linux-gnueabihf", "-marm"),
    ("armv7a-linux-gnueabihf", "-mthumb"),
];

#[test]
fn declared_word_pairs_compile_and_match_integer_operations() {
    check_word_pairs(/* debug */ true);
}

#[test]
fn inferred_word_pairs_compile_and_match_integer_operations() {
    check_word_pairs(/* debug */ false);
}

fn check_word_pairs(debug: bool) {
    let scratch = common::root().join(if debug {
        "target/pairs32-tests"
    } else {
        "target/pairs32-inferred-tests"
    });
    std::fs::create_dir_all(&scratch).expect("create fixture directory");
    for (target, mode) in TARGETS.into_iter().chain([
        ("riscv32-linux-gnu", "-march=rv32gc"),
        ("powerpc-linux-gnu", "-mhard-float"),
    ]) {
        let riscv = target.starts_with("riscv32");
        let powerpc = target.starts_with("powerpc");
        // The callers here keep only the high word of a result. On a
        // big-endian target that word is in the register a 32-bit result
        // takes, so without debug information nothing tells a 64-bit result.
        if powerpc && !debug {
            continue;
        }
        for level in ["-O0", "-O2"] {
            let tag = format!("{target}{mode}{level}");
            let object = scratch.join(format!("{tag}.o"));
            let mut compiler = Command::new("clang");
            compiler.args([
                "-target",
                target,
                "-c",
                "-fno-inline",
                "-fno-pic",
                "-fno-pie",
                level,
            ]);
            if debug {
                compiler.arg("-g");
            }
            if target.starts_with("i386") {
                compiler.arg("-mno-sse");
            }
            if !mode.is_empty() {
                compiler.arg(mode);
            }
            let output = common::compiler::run(
                compiler
                    .arg(common::root().join("tests/cases/pairs32.c"))
                    .arg("-o")
                    .arg(&object),
                None,
            );
            if riscv && !output.status.success() {
                vlk_base::skip_test("the RV32 word pair check: no compiler for the target on PATH");
                break;
            }
            if powerpc && !output.status.success() {
                vlk_base::skip_test(
                    "the PowerPC word pair check: no compiler for the target on PATH",
                );
                break;
            }
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let helpers = scratch.join(format!("{tag}-helpers.s"));
            let helpers_object = scratch.join(format!("{tag}-helpers.o"));
            let body = if target.starts_with("i386") {
                "mov 4(%esp), %eax\nmov 8(%esp), %edx\nret"
            } else if riscv {
                "ret"
            } else if powerpc {
                "blr"
            } else {
                "bx lr"
            };
            let mut assembly = String::from(".text\n");
            for name in [
                "__udivdi3",
                "__umoddi3",
                "__aeabi_uldivmod",
                "__divdi3",
                "__moddi3",
                "__aeabi_ldivmod",
            ] {
                writeln!(assembly, ".global {name}\n.type {name}, %function\n{name}:\n{body}\n.size {name}, .-{name}").expect("writing to a String succeeds");
            }
            std::fs::write(&helpers, assembly).expect("write helper assembly");
            let output = common::compiler::run(
                Command::new("clang")
                    .args(["-target", target, "-c"])
                    .arg(&helpers)
                    .arg("-o")
                    .arg(&helpers_object),
                None,
            );
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let image = scratch.join(format!("{tag}.so"));
            let output = Command::new("ld.lld")
                .args([
                    "-shared",
                    "-Bsymbolic",
                    "-z",
                    "notext",
                    "-m",
                    if target.starts_with("i386") {
                        "elf_i386"
                    } else if riscv {
                        "elf32lriscv"
                    } else if powerpc {
                        "elf32ppc"
                    } else {
                        "armelf_linux_eabi"
                    },
                ])
                .arg(&object)
                .arg(&helpers_object)
                .arg("-o")
                .arg(&image)
                .output()
                .expect("run fixture compiler");
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let mut binary = Binary::open(&image).expect("open compiled fixture");
            let mut code = String::from(
                "#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n#include <string.h>\n",
            );
            code.push_str("uint64_t __udivdi3(uint64_t a, uint64_t b) {\n    return a / b; }\nuint64_t __umoddi3(uint64_t a, uint64_t b) {\n    return a % b; }\nuint64_t __aeabi_uldivmod(uint64_t a, uint64_t b) {\n    return a / b; }\n");
            code.push_str("int64_t __divdi3(int64_t a, int64_t b) {\n    return a == INT64_MIN && b == -1 ? INT64_MIN : a / b; }\nint64_t __moddi3(int64_t a, int64_t b) {\n    return a == INT64_MIN && b == -1 ? 0 : a % b; }\nint64_t __aeabi_ldivmod(int64_t a, int64_t b) {\n    return __divdi3(a, b); }\n");
            for function in [
                "add64",
                "guarded_sub64",
                "byte64",
                "sub64",
                "mul64",
                "left64",
                "right64",
                "mixed64",
                "call64",
                "split64",
                "call_split64",
                "div64",
                "mod64",
                "guarded_mod64",
                "signed_div64",
                "signed_mod64",
            ] {
                let address = binary.find(function).expect("fixture function exists").addr;
                let printed = binary
                    .decompile(address, None, None)
                    .expect("decompile fixture");
                assert!(
                    !printed.contains("unsupported"),
                    "{tag} {function}: {printed}"
                );
                assert!(
                    printed.contains("uint64_t")
                        || printed.contains("int64_t")
                        || printed.contains("long long"),
                    "{printed}"
                );
                assert!(!printed.contains("vlk_entry_stack_pointer"), "{printed}");
                code.push_str(&printed);
            }
            code.push_str("int main(void) {\n");
            for a in [0u64, 1, 0xffff_ffff, 0x8000_0000_0000_0000, u64::MAX] {
                for b in [0u64, 1, 0xffff_ffff, 0x1234_5678_8765_4321, u64::MAX] {
                    for (function, expected) in [
                        ("add64", a.wrapping_add(b)),
                        ("sub64", a.wrapping_sub(b)),
                        ("byte64", (a.wrapping_add(1) & !255) | (b & 255)),
                        ("guarded_mod64", if b == 0 { a } else { a % b }),
                        (
                            "guarded_sub64",
                            if ((a ^ b) & ((a ^ ((a ^ b) & (1 << 63))).wrapping_sub(b) ^ b))
                                & (1 << 63)
                                != 0
                            {
                                a
                            } else {
                                a.wrapping_sub(b)
                            },
                        ),
                        ("mul64", a.wrapping_mul(b)),
                        ("call64", a.wrapping_add(b) ^ 0x1234_5678_9abc_def0),
                        ("call_split64", a.wrapping_add(28).wrapping_add(b)),
                    ] {
                        // The byte it replaces is the first in memory: on a
                        // big-endian target that is another byte of the value
                        // than the one this little-endian host replaces.
                        if powerpc && function == "byte64" {
                            continue;
                        }
                        let argument_b = if function == "byte64" {
                            u64::from(b as u32)
                        } else {
                            b
                        };
                        writeln!(
                            code,
                            "if ({function}({a}ULL, {argument_b}ULL) != {expected}ULL) return 1;"
                        )
                        .expect("writing to a String succeeds");
                    }
                    let expected = a.wrapping_add(b).wrapping_add(24);
                    if let (Some(quotient), Some(remainder)) = (
                        (a as i64).checked_div(b as i64),
                        (a as i64).checked_rem(b as i64),
                    ) {
                        writeln!(code, "if ((uint64_t)signed_div64((int64_t){a}ULL, (int64_t){b}ULL) != {}ULL || (uint64_t)signed_mod64((int64_t){a}ULL, (int64_t){b}ULL) != {}ULL) return 5;", quotient as u64, remainder as u64).expect("writing to a String succeeds");
                    }
                    if let (Some(quotient), Some(remainder)) = (a.checked_div(b), a.checked_rem(b))
                    {
                        writeln!(code, "if (div64({a}ULL, {b}ULL) != {quotient}ULL || mod64({a}ULL, {b}ULL) != {remainder}ULL) return 4;").expect("writing to a String succeeds");
                    }
                    {
                        writeln!(
                            code,
                            "if (mixed64(7, {a}ULL, 17, {b}ULL) != {expected}ULL) return 2;"
                        )
                        .expect("writing to a String succeeds");
                    }
                }
                for n in [0, 1, 31, 32, 33, 63] {
                    writeln!(code, "if (left64({a}ULL, {n}) != {}ULL || right64({a}ULL, {n}) != {}ULL) return 3;", a << n, a >> n).expect("writing to a String succeeds");
                }
            }
            code.push_str("if (signed_div64(INT64_MIN, -1) != INT64_MIN || signed_mod64(INT64_MIN, -1) != 0) return 6;\nreturn 0;\n}\n");
            let names = vlk::render::callee_names(binary.program());
            for function in [
                "signed_div64",
                "signed_mod64",
                "guarded_mod64",
                "add64",
                "guarded_sub64",
                "byte64",
                "sub64",
                "mul64",
                "left64",
                "right64",
                "mixed64",
                "call64",
                "split64",
                "call_split64",
                "div64",
                "mod64",
            ] {
                let address = binary.find(function).expect("fixture function exists").addr;
                code = code.replace(
                    &format!("{function}("),
                    &format!("{}(", names.functions[&address]),
                );
            }
            let source = scratch.join(format!("{tag}.c"));
            std::fs::write(&source, vlk::render::combine(&code)).expect("write printed C");
            for optimization in ["-O0", "-O2"] {
                let executable = scratch.join(format!("{tag}{optimization}"));
                let output = common::compiler::run(
                    Command::new("clang")
                        .args([
                            "-std=c17",
                            "-Werror",
                            "-Wno-unused-variable",
                            "-fsanitize=undefined",
                            "-fno-sanitize-recover=undefined",
                            optimization,
                        ])
                        .arg(&source)
                        .arg("-o")
                        .arg(&executable),
                    None,
                );
                assert!(
                    output.status.success(),
                    "{tag}: {}\n{code}",
                    String::from_utf8_lossy(&output.stderr)
                );
                let output = Command::new(&executable).output().expect("run printed C");
                assert!(output.status.success(), "{tag}: {output:?}\n{code}");
            }
        }
    }
}

#[test]
fn arm_carry_flags_and_vfp_stack_saves_match_printed_c() {
    let scratch = common::root().join("target/pairs32-instructions");
    std::fs::create_dir_all(&scratch).unwrap();
    for mode in ["arm", "thumb"] {
        let mut assembly =
            format!(".syntax unified\n.cpu cortex-a15\n.fpu neon-vfpv4\n.{mode}\n.text\n");
        if mode == "thumb" {
            assembly.push_str(".thumb_func\n");
        }
        assembly.push_str(".global keep_r4\n.type keep_r4, %function\nkeep_r4:\npush {r4, lr}\nmov r4, #37\npop {r4, pc}\n.size keep_r4, .-keep_r4\n");
        let cases = [
            ("carry_add", "adds r2, r0, r1\nadc r0, r0, r1"),
            ("carry_sub", "subs r2, r0, r1\nsbc r0, r0, r1"),
            (
                "saved_call",
                "push {r4, lr}\nmov r4, r0\nbl keep_r4\nmov r0, r4\npop {r4, pc}",
            ),
            (
                "copy_multiple",
                "push {r4, r5, r6, r7, lr}\nsub sp, sp, #32\nmov r4, sp\nstr r0, [r4]\nstr r1, [r4, #4]\nadd r5, sp, #16\nldm r4!, {r0, r1}\nstmia r5!, {r0, r1}\nsub r5, r5, #8\nldr r0, [r5]\nldr r1, [r5, #4]\neor r0, r0, r1\nadd sp, sp, #32\npop {r4, r5, r6, r7, pc}",
            ),
            (
                "or_complement",
                if mode == "thumb" {
                    "orn r0, r0, r1"
                } else {
                    "mvn r2, r1\norr r0, r0, r2"
                },
            ),
            ("shift_pair", "asrs r1, r1, #1\nrrx r0, r0"),
            ("shift_carry", "lsrs r2, r0, #1\nadc r0, r1, #0"),
            ("rotate_carry", "cmp r1, #1\nrrx r0, r0"),
            ("rotate_flags", "cmp r1, #1\nrrxs r2, r0\nadc r0, r0, #0"),
            ("count_leading", "clz r0, r0"),
            (
                "store_double_same",
                if mode == "thumb" {
                    "sub sp, sp, #8\nstrd r0, r0, [sp]\nldr r0, [sp, #4]\nadd sp, sp, #8"
                } else {
                    "sub sp, sp, #8\nstrd r0, r1, [sp]\nldr r0, [sp]\nadd sp, sp, #8"
                },
            ),
            (
                "load_literal",
                "vldr d7, 1f\nvmov r0, s14\nbx lr\n.p2align 3\n1: .quad 0x8765432112345678",
            ),
            (
                "load_double_literal",
                "ldrd r0, r1, 1f\neor r0, r0, r1\nbx lr\n.p2align 3\n1: .quad 0x8765432112345678",
            ),
            (
                "load_double_alias",
                "adr r2, 1f\nldrd r0, r1, [r2]\neor r0, r0, r1\nbx lr\n.p2align 3\n1: .quad 0x8765432112345678",
            ),
            ("multiply_high", "umull r2, r3, r0, r1\nmov r0, r3"),
            (
                "save_large_frame",
                if mode == "thumb" {
                    "push {r7, lr}\nsub.w sp, sp, #2048\nsub sp, sp, #4\nadd r7, sp, #0\nstr r0, [r7]\nldr r0, [r7]\nadd.w r7, r7, #2048\nadds r7, r7, #4\nmov sp, r7\npop {r7, pc}"
                } else {
                    "push {r7, lr}\nsub sp, sp, #2048\nsub sp, sp, #4\nadd r7, sp, #0\nstr r0, [r7]\nldr r0, [r7]\nadd r7, r7, #2048\nadds r7, r7, #4\nmov sp, r7\npop {r7, pc}"
                },
            ),
            ("multiply_bb", "smulbb r0, r0, r1"),
            ("multiply_bt", "smulbt r0, r0, r1"),
            ("multiply_tb", "smultb r0, r0, r1"),
            ("multiply_tt", "smultt r0, r0, r1"),
            (
                "save_double",
                "vmov s16, r0\nvmov s17, r1\nvpush {d8}\nvmov s16, r2\nvpop {d8}\nvmov r0, s16",
            ),
            (
                "save_single",
                "vmov s17, r0\nvpush {s17}\nvmov s17, r1\nvpop {s17}\nvmov r0, s17",
            ),
        ];
        for (name, body) in cases {
            if mode == "thumb" {
                assembly.push_str(".thumb_func\n");
            }
            writeln!(assembly, ".global {name}\n.type {name}, %function\n{name}:\n{body}\nbx lr\n.size {name}, .-{name}").unwrap();
        }
        let source = scratch.join(format!("{mode}.s"));
        let object = scratch.join(format!("{mode}.o"));
        std::fs::write(&source, assembly).unwrap();
        let output = common::compiler::run(
            Command::new("clang")
                .args(["--target=armv7a-linux-gnueabihf", "-c"])
                .arg(&source)
                .arg("-o")
                .arg(&object),
            None,
        );
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let linked = scratch.join(format!("{mode}.elf"));
        let output = Command::new("ld.lld")
            .args(["-m", "armelf_linux_eabi", "-e", "load_literal"])
            .arg(&object)
            .arg("-o")
            .arg(&linked)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let mut binary = Binary::open(&linked).unwrap();
        let mut code = String::from(
            "#include <stdint.h>\n#include <stdbool.h>\n#include <string.h>\nvoid keep_r4(uint32_t ignored) {\n}\n",
        );
        let mut checks = String::new();
        for (name, _) in cases {
            let address = binary.find(name).unwrap().addr;
            let params = binary.analysis(address, None).unwrap().ir.params.clone();
            let printed = binary.decompile(address, None, None).unwrap();
            if name == "load_literal" {
                assert!(!printed.contains("*(uint64_t *)"), "{printed}");
            }
            assert!(!printed.contains("unsupported"), "{mode}: {printed}");
            assert!(
                !printed.contains("vlk_entry_stack_pointer"),
                "{mode}: {printed}"
            );
            code.push_str(&printed);
            for a in [0u32, 1, 3, 0xffff_ff80, 0x7fff_ffff, 0x8000_0000, u32::MAX] {
                for b in [0u32, 1, 3, 0xffff_ff80, 0x7fff_ffff, 0x8000_0000, u32::MAX] {
                    let expected = match name {
                        "carry_add" => a.wrapping_add(b).wrapping_add(u32::from(
                            u64::from(a) + u64::from(b) > u64::from(u32::MAX),
                        )),
                        "carry_sub" => a.wrapping_sub(b).wrapping_sub(u32::from(a < b)),
                        "copy_multiple" => a ^ b,
                        "or_complement" => a | !b,
                        "shift_pair" => (a >> 1) | (b << 31),
                        "shift_carry" => b.wrapping_add(a & 1),
                        "rotate_carry" => (a >> 1) | (u32::from(b >= 1) << 31),
                        "rotate_flags" => a.wrapping_add(a & 1),
                        "count_leading" => a.leading_zeros(),
                        "load_literal" => 0x1234_5678,
                        "load_double_literal" | "load_double_alias" => 0x9551_1559,
                        "multiply_high" => ((u64::from(a) * u64::from(b)) >> 32) as u32,
                        "multiply_bb" => ((a as i16 as i32) * (b as i16 as i32)) as u32,
                        "multiply_bt" => ((a as i16 as i32) * ((b >> 16) as i16 as i32)) as u32,
                        "multiply_tb" => (((a >> 16) as i16 as i32) * (b as i16 as i32)) as u32,
                        "multiply_tt" => {
                            (((a >> 16) as i16 as i32) * ((b >> 16) as i16 as i32)) as u32
                        }
                        _ => a,
                    };
                    let args: Vec<String> = params
                        .iter()
                        .map(|param| {
                            format!(
                                "{}u",
                                match param.index {
                                    0 => a,
                                    1 => b,
                                    _ => 0x1234_5678,
                                }
                            )
                        })
                        .collect();
                    writeln!(
                        checks,
                        "if ((uint32_t){name}({}) != {expected}u) return 1;",
                        args.join(", ")
                    )
                    .unwrap();
                }
            }
        }
        writeln!(code, "int main(void) {{ {checks} return 0; }}").unwrap();
        let source = scratch.join(format!("{mode}.c"));
        std::fs::write(
            &source,
            format!(
                "#include <stdint.h>\n#include <stdbool.h>\n{}",
                vlk::render::combine(&code)
            ),
        )
        .unwrap();
        for level in ["-O0", "-O2"] {
            let executable = scratch.join(format!("{mode}{level}"));
            let output = common::compiler::run(
                Command::new("clang")
                    .args(["-std=c17", level, "-Werror", "-Wno-unused-variable"])
                    .arg(&source)
                    .arg("-o")
                    .arg(&executable),
                None,
            );
            assert!(
                output.status.success(),
                "{}\n{code}",
                String::from_utf8_lossy(&output.stderr)
            );
            let output = Command::new(&executable).output().unwrap();
            assert!(output.status.success(), "{mode}: {output:?}\n{code}");
        }
    }
}

#[test]
fn arm_import_stubs_use_the_declared_argument_count() {
    let scratch = common::root().join("target/pairs32-imports");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("copy.c");
    std::fs::write(&source, "extern void *memcpy(void *, const void *, unsigned int);\nvoid *copy_known(void *dst, const void *src) { return memcpy(dst, src, 7); }\n").unwrap();
    let object = scratch.join("copy.o");
    let image = scratch.join("copy.so");
    let output = common::compiler::run(
        Command::new("clang")
            .args([
                "--target=armv7a-linux-gnueabihf",
                "-O2",
                "-fno-builtin",
                "-fPIC",
                "-c",
            ])
            .arg(&source)
            .arg("-o")
            .arg(&object),
        None,
    );
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = Command::new("ld.lld")
        .args(["-shared", "-m", "armelf_linux_eabi"])
        .arg(&object)
        .arg("-o")
        .arg(&image)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut binary = Binary::open(&image).unwrap();
    let address = binary.find("copy_known").unwrap().addr;
    let printed = binary.decompile(address, None, None).unwrap();
    assert!(printed.contains("memcpy("), "{printed}");
    assert!(!printed.contains("unsupported"), "{printed}");
    let source = scratch.join("check.c");
    std::fs::write(&source, format!("#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n#include <string.h>\n#undef memcpy\nstatic void *copy_stub(void *dst, const void *src, size_t count) {{ return (uintptr_t)dst == 0x1000 && (uintptr_t)src == 0x2000 && count == 7 ? dst : 0; }}\n#define memcpy copy_stub\n{printed}\nint main(void) {{ return copy_known((void *)0x1000, (void *)0x2000) != (void *)0x1000; }}\n")).unwrap();
    let executable = scratch.join("check");
    let output = common::compiler::run(
        Command::new("clang")
            .args(["-std=c17", "-Werror", "-Wno-int-to-void-pointer-cast"])
            .arg(&source)
            .arg("-o")
            .arg(&executable),
        None,
    );
    assert!(
        output.status.success(),
        "{}\n{printed}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(Command::new(executable).output().unwrap().status.success());
}

#[test]
fn word_runtime_calls_and_indexed_frames_compile_and_run() {
    let scratch = common::root().join("target/pairs32-followup");
    std::fs::create_dir_all(&scratch).unwrap();
    for (target, mode) in TARGETS {
        for level in ["-O0", "-O2"] {
            let tag = format!("{target}{mode}{level}");
            let object = scratch.join(format!("{tag}.o"));
            let mut compiler = Command::new("clang");
            compiler.args([
                "-target",
                target,
                "-c",
                "-fno-inline",
                "-fno-pic",
                level,
                "-fno-vectorize",
                "-fno-slp-vectorize",
            ]);
            if !mode.is_empty() {
                compiler.arg(mode);
            }
            let output = common::compiler::run(
                compiler
                    .arg(common::root().join("tests/cases/word_calls.c"))
                    .arg("-o")
                    .arg(&object),
                None,
            );
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let helpers = scratch.join(format!("{tag}-helpers.c"));
            let helpers_object = scratch.join(format!("{tag}-helpers.o"));
            std::fs::write(&helpers, "unsigned __aeabi_uidiv(unsigned a, unsigned b) { return a / b; }\nint __aeabi_idiv(int a, int b) { return a / b; }\nunsigned __aeabi_uidivmod(unsigned a, unsigned b) { return a / b; }\nint __aeabi_idivmod(int a, int b) { return a / b; }\n").unwrap();
            let mut compiler = Command::new("clang");
            compiler.args(["-target", target, "-c", "-fno-pic"]);
            if !target.starts_with("i386") {
                compiler.arg("-mcpu=cortex-a15");
            }
            if !mode.is_empty() {
                compiler.arg(mode);
            }
            let output =
                common::compiler::run(compiler.arg(&helpers).arg("-o").arg(&helpers_object), None);
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let image = scratch.join(format!("{tag}.so"));
            let output = Command::new("ld.lld")
                .args([
                    "-shared",
                    "-Bsymbolic",
                    "-z",
                    "notext",
                    "-m",
                    if target.starts_with("i386") {
                        "elf_i386"
                    } else {
                        "armelf_linux_eabi"
                    },
                ])
                .arg(&object)
                .arg(&helpers_object)
                .arg("-o")
                .arg(&image)
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let mut binary = Binary::open(&image).unwrap();
            let mut code = String::from("#include <stdint.h>\n#include <stdbool.h>\n");
            code.push_str("uint32_t __aeabi_uidiv(uint32_t a, uint32_t b) {\n    return a / b; }\nint32_t __aeabi_idiv(int32_t a, int32_t b) {\n    return a / b; }\nuint32_t __aeabi_uidivmod(uint32_t a, uint32_t b) {\n    return a / b; }\nint32_t __aeabi_idivmod(int32_t a, int32_t b) {\n    return a / b; }\n");
            for function in [
                "indexed_frame",
                "divide_signed",
                "divide_unsigned",
                "remainder_signed",
                "remainder_unsigned",
                "scalar_words",
                "advancing_buffers",
            ] {
                let address = binary.find(function).unwrap().addr;
                let printed = binary.decompile(address, None, None).unwrap();
                assert!(!printed.contains("unsupported"), "{tag}: {printed}");
                assert!(
                    !printed.contains("vlk_entry_stack_pointer"),
                    "{tag}: {printed}"
                );
                if matches!(function, "indexed_frame" | "advancing_buffers")
                    && !target.starts_with("i386")
                {
                    let source = scratch.join(format!("{tag}-frame.c"));
                    std::fs::write(
                        &source,
                        format!("#include <stdint.h>\n#include <stdbool.h>\n{printed}"),
                    )
                    .unwrap();
                    let object = scratch.join(format!("{tag}-frame.o"));
                    let output = common::compiler::run(
                        Command::new("clang")
                            .args([
                                "-target",
                                target,
                                "-ffreestanding",
                                "-std=c17",
                                "-Werror",
                                "-c",
                            ])
                            .arg(&source)
                            .arg("-o")
                            .arg(&object),
                        None,
                    );
                    assert!(
                        output.status.success(),
                        "{tag}: {}\n{printed}",
                        String::from_utf8_lossy(&output.stderr)
                    );
                } else {
                    code.push_str(&printed);
                }
            }
            code.push_str("int main(void) {\n");
            for n in [0u32, 1, 7, 8, 0x7fff_ffff, u32::MAX] {
                if !target.starts_with("i386") {
                    continue;
                }
                writeln!(
                    code,
                    "if (indexed_frame({n}u) != {}u || advancing_buffers({n}u) != {}u) return 1;",
                    n.wrapping_add(n & 7),
                    n.wrapping_add(n % 120).wrapping_add(n % 9).wrapping_add(3)
                )
                .unwrap();
            }
            code.push_str("if (divide_unsigned(42, 3) != 14 || divide_signed(-42, 3) != -14) return 2; if (remainder_unsigned(42, 5) != 2 || remainder_signed(-42, 5) != -2 || scalar_words(1, 2, 3, 4) != 4) return 3; return 0; }\n");
            let names = vlk::render::callee_names(binary.program());
            for function in [
                "indexed_frame",
                "divide_signed",
                "divide_unsigned",
                "__aeabi_idiv",
                "__aeabi_uidiv",
                "__aeabi_uidivmod",
                "__aeabi_idivmod",
                "remainder_unsigned",
                "remainder_signed",
                "scalar_words",
                "advancing_buffers",
            ] {
                let address = binary.find(function).unwrap().addr;
                code = code.replace(
                    &format!("{function}("),
                    &format!("{}(", names.functions[&address]),
                );
            }
            let source = scratch.join(format!("{tag}.c"));
            std::fs::write(
                &source,
                format!(
                    "#include <stdint.h>\n#include <stdbool.h>\n{}",
                    vlk::render::combine(&code)
                ),
            )
            .unwrap();
            let executable = scratch.join(format!("{tag}-check"));
            let output = common::compiler::run(
                Command::new("clang")
                    .args(["-std=c17", "-O2", "-Werror", "-Wno-unused-variable"])
                    .arg(&source)
                    .arg("-o")
                    .arg(&executable),
                None,
            );
            assert!(
                output.status.success(),
                "{tag}: {}\n{code}",
                String::from_utf8_lossy(&output.stderr)
            );
            let output = Command::new(executable).output().unwrap();
            assert!(output.status.success(), "{tag}: {output:?}\n{code}");
        }
    }
}

#[test]
fn aligned_i386_frame_addresses_use_local_storage() {
    let scratch = common::root().join("target/pairs32-aligned-frame");
    std::fs::create_dir_all(&scratch).unwrap();
    let assembly = scratch.join("aligned.s");
    let mut source = String::from(
        ".text\n.global aligned_frame\n.type aligned_frame, @function\naligned_frame:\npush %ebp\nmov %esp, %ebp\nsub $32, %esp\nmov 8(%ebp), %eax\nand $7, %eax\nlea -13(%ebp), %edx\nand $-4, %edx\nmovb $42, (%edx,%eax)\nmovzbl (%edx,%eax), %eax\nleave\nret\n.size aligned_frame, .-aligned_frame\n",
    );
    source.push_str(".global frame_distance\n.type frame_distance, @function\nframe_distance:\npush %ebp\nmov %esp, %ebp\nsub $32, %esp\nlea -13(%ebp), %eax\nmov %eax, %edx\nand $-4, %edx\nsub %edx, %eax\nleave\nret\n.size frame_distance, .-frame_distance\n");
    std::fs::write(&assembly, source).unwrap();
    let object = scratch.join("aligned.o");
    let output = common::compiler::run(
        Command::new("clang")
            .args(["-target", "i386-linux-gnu", "-c"])
            .arg(&assembly)
            .arg("-o")
            .arg(&object),
        None,
    );
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut binary = Binary::open(&object).unwrap();
    let mut printed = String::new();
    for function in ["aligned_frame", "frame_distance"] {
        let address = binary.find(function).unwrap().addr;
        printed.push_str(&binary.decompile(address, None, None).unwrap());
    }
    assert!(!printed.contains("vlk_entry_stack_pointer"), "{printed}");
    let source = scratch.join("check.c");
    std::fs::write(&source, format!("#include <stdint.h>\n#include <stdbool.h>\n{printed}\nint main(void) {{ for (unsigned n = 0; n < 16; ++n) {{ if (aligned_frame(n) != 42) return 1; }} return frame_distance() != 3; }}\n")).unwrap();
    let executable = scratch.join("check");
    let output = common::compiler::run(
        Command::new("clang")
            .args(["-std=c17", "-Werror", "-O2"])
            .arg(&source)
            .arg("-o")
            .arg(&executable),
        None,
    );
    assert!(
        output.status.success(),
        "{}\n{printed}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        Command::new(executable).output().unwrap().status.success(),
        "{printed}"
    );
}

/// Each argument a `printf` call passes past a 64-bit `long long` or
/// `intmax_t` is read from the word after the pair, as the format's
/// conversions and the convention place them, so the call passes each
/// value the source passes, in its order.
#[test]
fn format_arguments_after_wide_values_take_their_own_places() {
    let scratch = common::root().join("target/pairs32-formats");
    std::fs::create_dir_all(&scratch).unwrap();
    // The parameter each argument after the format passes, by position.
    let calls = [
        ("long_long_then_int", vec![0, 1]),
        ("intmax_then_ints", vec![0, 1, 2]),
        ("int_then_long_long", vec![0, 1, 2]),
        ("long_and_size", vec![0, 1, 2]),
        ("wide_values_then_int", vec![0, 1, 2, 3, 4]),
    ];
    for (target, mode) in TARGETS.into_iter().chain([
        ("riscv32-linux-gnu", "-march=rv32gc"),
        ("powerpc-linux-gnu", "-mhard-float"),
    ]) {
        for level in ["-O0", "-O2"] {
            // Optimized i386 code copies the stack arguments with vector moves
            // through locals, which are not traced back to the parameters.
            if target.starts_with("i386") && level == "-O2" {
                continue;
            }
            let tag = format!("{target}{mode}{level}");
            let object = scratch.join(format!("{tag}.o"));
            let mut compiler = Command::new("clang");
            compiler.args(["-target", target, "-c", "-g", "-fno-pic", "-fno-pie", level]);
            if !mode.is_empty() {
                compiler.arg(mode);
            }
            let output = common::compiler::run(
                compiler
                    .arg(common::root().join("tests/cases/format_calls.c"))
                    .arg("-o")
                    .arg(&object),
                None,
            );
            let optional = target.starts_with("riscv32") || target.starts_with("powerpc");
            if optional && !output.status.success() {
                vlk_base::skip_test(format!(
                    "the {target} format check: no compiler for the target on PATH"
                ));
                break;
            }
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let mut binary = Binary::open(&object).unwrap();
            for (function, expected) in &calls {
                let address = binary.find(function).unwrap().addr;
                let printed = binary.decompile(address, None, None).unwrap();
                let arguments =
                    printf_arguments(&printed).unwrap_or_else(|| panic!("{tag}: {printed}"));
                let parameters = parameter_names(&printed, function)
                    .unwrap_or_else(|| panic!("{tag}: {printed}"));
                // Each argument reads the one parameter the source passes
                // there, directly or through a variable assigned it.
                let read: Vec<Vec<&str>> = arguments
                    .iter()
                    .map(|argument| parameters_read(argument, &printed, &parameters))
                    .collect();
                let wanted: Vec<Vec<&str>> = expected
                    .iter()
                    .map(|position| vec![parameters[*position]])
                    .collect();
                assert_eq!(read, wanted, "{tag} {function}: {printed}");
            }
        }
    }
}

/// The parameters an argument names, and those named where a variable it
/// names is assigned.
fn parameters_read<'a>(argument: &str, printed: &str, parameters: &[&'a str]) -> Vec<&'a str> {
    let words = |text: &str| -> Vec<String> {
        text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .map(str::to_owned)
            .collect()
    };
    let mut read: Vec<&'a str> = words(argument)
        .into_iter()
        .flat_map(|name| {
            let assigned = printed
                .lines()
                .find_map(|line| line.trim().strip_prefix(&format!("{name} = ")).map(words));
            assigned.unwrap_or_else(|| vec![name])
        })
        .filter_map(|name| {
            parameters
                .iter()
                .find(|parameter| **parameter == name)
                .copied()
        })
        .collect();
    read.dedup();
    read
}

/// The names of the parameters `function` is printed with.
fn parameter_names<'a>(printed: &'a str, function: &str) -> Option<Vec<&'a str>> {
    let start = printed.find(&format!(" {function}("))? + function.len() + 2;
    let list = &printed[start..start + printed[start..].find(')')?];
    list.split(',')
        .map(|parameter| parameter.trim().rsplit([' ', '*']).next())
        .collect()
}

/// The arguments of the `printf` call in `printed` after its format, split
/// at the commas outside parentheses.
fn printf_arguments(printed: &str) -> Option<Vec<String>> {
    let call = &printed[printed.find("printf(\"")? + "printf(".len()..];
    let format_end = call[1..].find('"')? + 2;
    let mut depth = 0usize;
    let mut arguments = Vec::new();
    let mut current = String::new();
    for c in call[format_end..].chars() {
        match c {
            '(' => depth += 1,
            ')' if depth == 0 => break,
            ')' => depth -= 1,
            ',' if depth == 0 => {
                arguments.push(std::mem::take(&mut current));
                continue;
            }
            _ => {}
        }
        current.push(c);
    }
    arguments.push(current);
    Some(
        arguments
            .into_iter()
            .map(|argument| argument.trim().to_owned())
            .filter(|argument| !argument.is_empty())
            .collect(),
    )
}

#[test]
fn a_stack_argument_is_declared_after_every_argument_register() {
    let scratch = common::root().join("target/pairs32-stack-arguments");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("input.c");
    std::fs::write(
        &source,
        "int printf(const char *, ...);\n\
         int fifth(int a, int b, int c, int d, int e) { return printf(\"%d\", e); }\n\
         int after_pair(int a, long long b, const char *s) { return printf(\"%d %lld %s\", a, b, s); }\n",
    )
    .unwrap();
    for mode in ["-marm", "-mthumb"] {
        let object = scratch.join(format!("input{mode}.o"));
        let output = common::compiler::run(
            Command::new("clang")
                .args(["-target", "armv7a-linux-gnueabihf", mode, "-O2", "-c"])
                .arg(&source)
                .arg("-o")
                .arg(&object),
            None,
        );
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let mut binary = Binary::open(&object).unwrap();
        for (function, declared, call) in [
            // The fifth word is on the stack: the four registers are taken.
            (
                "fifth",
                "fifth(int32_t a0, int32_t a1, int32_t a2, int32_t a3, int a4)",
                "printf(\"%d\", a4)",
            ),
            // The string after a pair in r2 and r3 is the stack's first word,
            // and nothing past it is an argument; storing it back where it
            // was leaves no statement.
            (
                "after_pair",
                "after_pair(int a0, long long a1, const char *a2)",
                ", a1, a2)",
            ),
        ] {
            let address = binary.find(function).unwrap().addr;
            let printed = binary.decompile(address, None, None).unwrap();
            assert!(printed.contains(declared), "{mode}: {printed}");
            assert!(printed.contains(call), "{mode}: {printed}");
            assert!(!printed.contains("a2 = a2"), "{mode}: {printed}");
        }
    }
}

/// With no caller and no debug information, an i386 function takes two
/// argument words as one 64-bit value when its own code joins them with a
/// carry, and returns edx:eax as one when, at every return, edx holds the
/// high word of the value whose low word is in eax: the carry of the sum,
/// the high word of a widening product, the next word of a load, or the next
/// argument word. The printed functions compute what the compiled ones do.
#[test]
fn i386_word_pairs_are_inferred_from_the_code_alone() {
    let scratch = common::root().join("target/pairs32-uncalled");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("uncalled.c");
    std::fs::write(
        &source,
        "long long add64(long long a, long long b) { return a + b; }\n\
         unsigned long long mix(int x, unsigned long long y, int z) { return y * 3 + x - z; }\n\
         long long neg(long long v) { return -v; }\n\
         long long load(long long *p) { return *p; }\n\
         unsigned long long widen(unsigned a, unsigned b) { return (unsigned long long)a * b; }\n\
         long long same(long long x) { return x; }\n\
         int low_sum(long long a, long long b) { return (int)(a + b); }\n\
         int first(int a, int b) { return a; }\n",
    )
    .unwrap();
    let signatures = [
        ("add64", "uint64_t add64(uint64_t a0, uint64_t a1)"),
        ("mix", "uint64_t mix(uint32_t a0, uint64_t a1, uint32_t a2)"),
        ("neg", "uint64_t neg(uint64_t a0)"),
        ("load", "uint64_t load("),
        ("widen", "uint64_t widen(uint32_t a0, uint32_t a1)"),
        ("same", "uint64_t same(uint64_t a0)"),
        ("low_sum", "int32_t low_sum("),
        ("first", "int32_t first("),
    ];
    for level in ["-O0", "-O2"] {
        let object = scratch.join(format!("uncalled{level}.o"));
        let output = common::compiler::run(
            Command::new("clang")
                .args(["-target", "i386-linux-gnu", "-c", "-fno-pic", level])
                .arg(&source)
                .arg("-o")
                .arg(&object),
            None,
        );
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let mut binary = Binary::open(&object).unwrap();
        let mut printed = String::from("#include <stdint.h>\n#include <stdbool.h>\n");
        for (function, signature) in signatures {
            let address = binary.find(function).unwrap().addr;
            let function = binary.decompile(address, None, None).unwrap();
            assert!(function.contains(signature), "{level}: {function}");
            printed.push_str(&function);
        }
        // `load` is left out: its 32-bit address arithmetic does not hold a
        // host pointer.
        let check = scratch.join(format!("check{level}.c"));
        std::fs::write(
            &check,
            format!(
                "{printed}\nint main(void) {{\n\
                 uint64_t a = 0x00000001ffffffffull, b = 0x0000000200000003ull;\n\
                 return add64(a, b) != 0x0000000400000002ull\n\
                 || mix(5, a, 2) != a * 3 + 3\n\
                 || neg(a) != 0xfffffffe00000001ull\n\
                 || widen(0xffffffffu, 3) != 0x2fffffffdull\n\
                 || same(b) != b;\n}}\n"
            ),
        )
        .unwrap();
        let executable = scratch.join(format!("check{level}"));
        let output = common::compiler::run(
            Command::new("clang")
                .args(["-std=c17", "-Werror", "-O2"])
                .arg(&check)
                .arg("-o")
                .arg(&executable),
            None,
        );
        assert!(
            output.status.success(),
            "{}\n{printed}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            Command::new(executable).output().unwrap().status.success(),
            "{level}: {printed}"
        );
    }
}

/// Without debug information or a caller, what the code leaves in the second
/// result register shows a 64-bit result: the other half of an operation on
/// both words, or a word nothing but the caller can want.
#[test]
fn the_second_result_register_shows_a_64_bit_result() {
    let scratch = common::root().join("target/pairs32-results");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("results.c");
    std::fs::write(
        &source,
        "long long bits(long long a, long long b) { return a ^ b; }\n\
         long long flip(long long a) { return ~a; }\n\
         long long scaled(long long a, int b, long long c) { return a * b - c; }\n\
         long long extend(int a) { return a; }\n\
         long long up(long long a, int n) { return a << n; }\n\
         long long choice(int a) { return a ? 5 : -7; }\n\
         __attribute__((noinline)) long long line(long long a, long long b) { return a * b + 3; }\n\
         long long pass(long long a) { return line(a, 5); }\n\
         long long next(long long a) { return line(a, 5) + 1; }\n\
         long long both(long long a) { return line(a, 7) + line(a, 9); }\n\
         int fold(long long a, long long b) { a ^= b; return (int)a | (int)(a >> 32); }\n\
         int equal(long long a, long long b) { return a == b; }\n\
         int tenth(unsigned a) { return a / 10; }\n",
    )
    .unwrap();
    let wide = [
        "line", "bits", "flip", "scaled", "extend", "up", "choice", "pass", "next", "both",
    ];
    let narrow = ["fold", "equal", "tenth"];
    for target in [
        "i386-linux-gnu",
        "armv7a-linux-gnueabihf",
        "mipsel-linux-gnu",
        "powerpc-linux-gnu",
        "riscv32-linux-gnu",
    ] {
        let object = scratch.join(format!("{target}.o"));
        let output = common::compiler::run(
            Command::new("clang")
                .args(["-target", target, "-c", "-fno-pic", "-O2"])
                .arg(&source)
                .arg("-o")
                .arg(&object),
            None,
        );
        if !output.status.success() {
            vlk_base::skip_test(format!("64-bit results on {target}: no compiler"));
            continue;
        }
        let mut binary = Binary::open(&object).unwrap();
        let mut printed = String::from("#include <stdint.h>\n#include <stdbool.h>\n");
        for (function, words) in wide
            .iter()
            .map(|name| (name, 2))
            .chain(narrow.iter().map(|name| (name, 1)))
        {
            let address = binary.find(function).unwrap().addr;
            let code = binary.decompile(address, None, None).unwrap();
            assert_eq!(
                code.contains(&format!("int64_t {function}(")),
                words == 2,
                "{target}: {code}"
            );
            printed.push_str(&code);
        }
        let check = scratch.join(format!("{target}.c"));
        std::fs::write(
            &check,
            format!(
                "{printed}\nint main(void) {{\n\
                 uint64_t a = 0x00000001ffffffffull, b = 0x0000000200000003ull;\n\
                 return bits(a, b) != (a ^ b) || flip(a) != ~a\n\
                 || scaled(a, -3, b) != a * -3 - b || extend(-2) != -2ull\n\
                 || up(a, 4) != a << 4 || up(a, 40) != a << 40\n\
                 || choice(1) != 5 || choice(0) != -7ull\n\
                 || pass(a) != a * 5 + 3 || next(a) != a * 5 + 4 || both(a) != a * 16 + 6;\n}}\n"
            ),
        )
        .unwrap();
        let executable = scratch.join(target);
        let output = common::compiler::run(
            Command::new("clang")
                .args(["-std=c17", "-O2"])
                .arg(&check)
                .arg("-o")
                .arg(&executable),
            None,
        );
        assert!(
            output.status.success(),
            "{target}: {}\n{printed}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            Command::new(executable).output().unwrap().status.success(),
            "{target}: {printed}"
        );
    }
}
