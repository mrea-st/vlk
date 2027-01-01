use crate::common;
use crate::support::arm_instructions::{self, Case};

use std::fmt::Write as _;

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
    let program = common::Program::default();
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
            let mut flags = vec![
                "-target",
                target,
                "-fno-inline",
                "-fno-pic",
                "-fno-pie",
                level,
                mode,
            ];
            flags.retain(|flag| !flag.is_empty());
            if debug {
                flags.push("-g");
            }
            if target.starts_with("i386") {
                flags.push("-mno-sse");
            }
            let source = include_str!("cases/pairs32.c");
            let Some(object) = common::compiler::object_file("pairs32", &flags, source) else {
                break;
            };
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
            let helpers = common::compiler::assembled_file("pairs32-helpers", target, &assembly);
            let emulation = if target.starts_with("i386") {
                "elf_i386"
            } else if riscv {
                "elf32lriscv"
            } else if powerpc {
                "elf32ppc"
            } else {
                "armelf_linux_eabi"
            };
            let image = common::compiler::link(
                "pairs32-linked",
                &["-shared", "-Bsymbolic", "-z", "notext", "-m", emulation],
                &[&object, &helpers],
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
                let printed = program
                    .decompile(&mut binary, address, None)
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
            let mut code = program.joined(&code);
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

            common::compiler::run_c_with(
                "check-word-pairs",
                &[
                    "-Werror",
                    "-Wno-unused-variable",
                    "-fsanitize=undefined",
                    "-fno-sanitize-recover=undefined",
                ],
                &code,
            );
        }
    }
}

/// The product of the low halfwords.
fn halves(a: u32, b: u32) -> u32 {
    (i32::from(a as i16) * i32::from(b as i16)) as u32
}

const CASES: &[Case] = &[
    Case::new("adds r2, r0, r1\nadc r0, r0, r1", 2, |x| {
        let (sum, carry) = x[0].overflowing_add(x[1]);
        sum.wrapping_add(u32::from(carry))
    }),
    Case::new("subs r2, r0, r1\nsbc r0, r0, r1", 2, |x| {
        let (difference, borrow) = x[0].overflowing_sub(x[1]);
        difference.wrapping_sub(u32::from(borrow))
    }),
    Case::new(
        "push {r4, lr}\nmov r4, r0\nbl keep_r4\nmov r0, r4\npop {r4, pc}",
        1,
        |x| x[0],
    ),
    Case::new(
        "push {r4, r5, r6, r7, lr}\nsub sp, sp, #32\nmov r4, sp\nstr r0, [r4]\nstr r1, [r4, #4]\nadd r5, sp, #16\nldm r4!, {r0, r1}\nstmia r5!, {r0, r1}\nsub r5, r5, #8\nldr r0, [r5]\nldr r1, [r5, #4]\neor r0, r0, r1\nadd sp, sp, #32\npop {r4, r5, r6, r7, pc}",
        2,
        |x| x[0] ^ x[1],
    ),
    Case::new(
        ".if THUMB\norn r0, r0, r1\n.else\nmvn r2, r1\norr r0, r0, r2\n.endif",
        2,
        |x| x[0] | !x[1],
    ),
    Case::new("asrs r1, r1, #1\nrrx r0, r0", 2, |x| x[0] >> 1 | x[1] << 31),
    Case::new("lsrs r2, r0, #1\nadc r0, r1, #0", 2, |x| {
        x[1].wrapping_add(x[0] & 1)
    }),
    Case::new("cmp r1, #1\nrrx r0, r0", 2, |x| {
        x[0] >> 1 | u32::from(x[1] >= 1) << 31
    }),
    Case::new("cmp r1, #1\nrrxs r2, r0\nadc r0, r0, #0", 2, |x| {
        x[0].wrapping_add(x[0] & 1)
    }),
    Case::new("clz r0, r0", 1, |x| x[0].leading_zeros()),
    Case::new(
        "sub sp, sp, #8\n.if THUMB\nstrd r0, r0, [sp]\nldr r0, [sp, #4]\n.else\nstrd r0, r1, [sp]\nldr r0, [sp]\n.endif\nadd sp, sp, #8",
        2,
        |x| x[0],
    ),
    Case::new(
        "vldr d7, 1f\nvmov r0, s14\nbx lr\n.p2align 3\n1: .quad 0x8765432112345678",
        1,
        |_| 0x1234_5678,
    ),
    Case::new(
        "ldrd r0, r1, 1f\neor r0, r0, r1\nbx lr\n.p2align 3\n1: .quad 0x8765432112345678",
        1,
        |_| 0x9551_1559,
    ),
    Case::new(
        "adr r2, 1f\nldrd r0, r1, [r2]\neor r0, r0, r1\nbx lr\n.p2align 3\n1: .quad 0x8765432112345678",
        1,
        |_| 0x9551_1559,
    ),
    Case::new("umull r2, r3, r0, r1\nmov r0, r3", 2, |x| {
        ((u64::from(x[0]) * u64::from(x[1])) >> 32) as u32
    }),
    Case::new(
        "push {r7, lr}\nsub sp, sp, #2048\nsub sp, sp, #4\nadd r7, sp, #0\nstr r0, [r7]\nldr r0, [r7]\nadd r7, r7, #2048\nadds r7, r7, #4\nmov sp, r7\npop {r7, pc}",
        1,
        |x| x[0],
    ),
    Case::new("smulbb r0, r0, r1", 2, |x| halves(x[0], x[1])),
    Case::new("smulbt r0, r0, r1", 2, |x| halves(x[0], x[1] >> 16)),
    Case::new("smultb r0, r0, r1", 2, |x| halves(x[0] >> 16, x[1])),
    Case::new("smultt r0, r0, r1", 2, |x| halves(x[0] >> 16, x[1] >> 16)),
    Case::new(
        "vmov s16, r0\nvmov s17, r1\nvpush {d8}\nvmov s16, r2\nvpop {d8}\nvmov r0, s16",
        3,
        |x| x[0],
    ),
    Case::new(
        "vmov s17, r0\nvpush {s17}\nvmov s17, r1\nvpop {s17}\nvmov r0, s17",
        2,
        |x| x[0],
    ),
];

#[test]
fn arm_carry_flags_and_vfp_stack_saves_match_printed_c() {
    const WORDS: [u32; 7] = [0, 1, 3, 0xffff_ff80, 0x7fff_ffff, 0x8000_0000, u32::MAX];
    // Every case has a second word, which those of one argument leave alone.
    let inputs = |_| {
        WORDS
            .iter()
            .flat_map(|a| WORDS.map(|b| vec![*a, b]))
            .collect()
    };
    for (label, thumb) in [("carry-arm", false), ("carry-thumb", true)] {
        let codes = CASES.iter().map(|case| case.code);
        let keep_r4 = ("keep_r4", "push {r4, lr}\nmov r4, #37\npop {r4, pc}");
        let mut binary = arm_instructions::linked(
            label,
            thumb,
            arm_instructions::ByteOrder::Little,
            codes,
            &[keep_r4],
        );
        let prelude = "void keep_r4(void) {}\n";
        for (case, printed) in CASES.iter().zip(arm_instructions::run_printed(
            &mut binary,
            label,
            prelude,
            CASES,
            inputs,
        )) {
            // A pair of words read as one stays a constant of its half.
            if case.code.starts_with("vldr d7") {
                assert!(!printed.contains("*(uint64_t *)"), "{printed}");
            }
        }
    }
}

#[test]
fn arm_import_stubs_use_the_declared_argument_count() {
    let Some(object) = common::compiler::object_file(
        "arm-imports",
        &[
            "--target=armv7a-linux-gnueabihf",
            "-O2",
            "-fno-builtin",
            "-fPIC",
        ],
        "extern void *memcpy(void *, const void *, unsigned int);\nvoid *copy_known(void *dst, const void *src) { return memcpy(dst, src, 7); }\n",
    ) else {
        return;
    };
    let image = common::compiler::link(
        "arm-imports-linked",
        &["-shared", "-m", "armelf_linux_eabi"],
        &[&object],
    );
    let mut binary = Binary::open(&image).unwrap();
    let address = binary.find("copy_known").unwrap().addr;
    let printed = binary.decompile(address, None).unwrap();
    assert!(printed.contains("memcpy("), "{printed}");
    assert!(!printed.contains("unsupported"), "{printed}");

    common::compiler::run_c_with(
        "arm-import-stubs",
        &["-Werror", "-Wno-int-to-void-pointer-cast"],
        &format!(
            "#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n#include <string.h>\n#undef memcpy\nstatic void *copy_stub(void *dst, const void *src, size_t count) {{ return (uintptr_t)dst == 0x1000 && (uintptr_t)src == 0x2000 && count == 7 ? dst : 0; }}\n#define memcpy copy_stub\n{printed}\nint main(void) {{ return copy_known((void *)0x1000, (void *)0x2000) != (void *)0x1000; }}\n"
        ),
    );
}

#[test]
fn word_runtime_calls_and_indexed_frames_compile_and_run() {
    let program = common::Program::default();
    for (target, mode) in TARGETS {
        for level in ["-O0", "-O2"] {
            let tag = format!("{target}{mode}{level}");
            let mut flags = vec!["-target", target, "-fno-pic", mode];
            flags.retain(|flag| !flag.is_empty());
            let mut source_flags = flags.clone();
            source_flags.extend(["-fno-inline", level, "-fno-vectorize", "-fno-slp-vectorize"]);
            let source = include_str!("cases/word_calls.c");
            let Some(object) = common::compiler::object_file("word-calls", &source_flags, source)
            else {
                continue;
            };
            if !target.starts_with("i386") {
                flags.push("-mcpu=cortex-a15");
            }
            let Some(helpers) = common::compiler::object_file(
                "word-calls-helpers",
                &flags,
                "unsigned __aeabi_uidiv(unsigned a, unsigned b) { return a / b; }\nint __aeabi_idiv(int a, int b) { return a / b; }\nunsigned __aeabi_uidivmod(unsigned a, unsigned b) { return a / b; }\nint __aeabi_idivmod(int a, int b) { return a / b; }\n",
            ) else {
                continue;
            };
            let emulation = if target.starts_with("i386") {
                "elf_i386"
            } else {
                "armelf_linux_eabi"
            };
            let image = common::compiler::link(
                "word-calls-linked",
                &["-shared", "-Bsymbolic", "-z", "notext", "-m", emulation],
                &[&object, &helpers],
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
                let printed = program.decompile(&mut binary, address, None).unwrap();
                assert!(!printed.contains("unsupported"), "{tag}: {printed}");
                assert!(
                    !printed.contains("vlk_entry_stack_pointer"),
                    "{tag}: {printed}"
                );
                code.push_str(&printed);
            }
            code.push_str("int main(void) {\n");
            for n in [0u32, 1, 7, 8, 0x7fff_ffff, u32::MAX] {
                writeln!(
                    code,
                    "if (indexed_frame({n}u) != {}u || advancing_buffers({n}u) != {}u) return 1;",
                    n.wrapping_add(n & 7),
                    n.wrapping_add(n % 120).wrapping_add(n % 9).wrapping_add(3)
                )
                .unwrap();
            }
            code.push_str("if (divide_unsigned(42, 3) != 14 || divide_signed(-42, 3) != -14) return 2; if (remainder_unsigned(42, 5) != 2 || remainder_signed(-42, 5) != -2 || scalar_words(1, 2, 3, 4) != 4) return 3; return 0; }\n");
            let mut code = program.joined(&code);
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
            common::compiler::run_c_with(
                "word-runtime-calls",
                &["-Werror", "-Wno-unused-variable"],
                &format!("#include <stdint.h>\n#include <stdbool.h>\n{code}"),
            );
        }
    }
}

/// The address of an element of a local array is an argument. An index no code bounds may
/// take it past the end of the address space, so that it is reduced to 32 bits.
#[test]
fn an_element_passed_by_address_lies_in_the_printed_array() {
    let program = common::Program::default();
    let source = "\
__attribute__((weak)) void fill(int *p) { for (int k = 0; k < 8; k++) p[k] = k * 3 + 1; }
__attribute__((weak)) int first(int *p) { return p[0]; }
__attribute__((weak)) void set(int *p) { *p = 100; }
int any_index(int i) { int a[8]; fill(a); return first(&a[i]); }
int next_index(int i) { int a[8]; fill(a); return first(&a[i + 1]); }
int masked_index(int i) { int a[8]; fill(a); return first(&a[i & 7]); }
int kept_index(int i) { int a[8]; fill(a); int *p = &a[i]; return first(p) + *p; }
int previous_index(int i) { int a[8]; fill(a); return first(&a[i - 1]); }
int previous_element(int i) { int a[8]; fill(a); return a[i - 1]; }
int beside_scalar(int i) { int n, a[8]; fill(a); n = a[7]; set(&n); return first(&a[i - 1]) + n; }
int two_arrays(int i) {
    int a[8], b[8];
    fill(a);
    fill(b);
    set(&b[7]);
    return first(&a[i - 1]) + first(&b[i - 1]) + first(&b[7]);
}
";
    for (target, emulation) in [
        ("i386-linux-gnu", "elf_i386"),
        ("armv7a-linux-gnueabihf", "armelf_linux_eabi"),
        ("mipsel-linux-gnu", "elf32ltsmip"),
        ("powerpc-linux-gnu", "elf32ppc"),
        ("riscv32-linux-gnu", "elf32lriscv"),
    ] {
        for level in ["-O0", "-O2"] {
            let flags = [
                "-target",
                target,
                "-g",
                level,
                "-fno-pic",
                "-fno-vectorize",
                "-fno-slp-vectorize",
                "-fno-unroll-loops",
            ];
            let Some(object) = common::compiler::object_file("element-address", &flags, source)
            else {
                continue;
            };
            let image = common::compiler::link(
                "element-address-linked",
                &["-m", emulation, "-e", "any_index"],
                &[&object],
            );
            let mut binary = Binary::open(&image).unwrap();
            let mut code = String::new();
            for function in [
                "fill",
                "first",
                "set",
                "any_index",
                "next_index",
                "masked_index",
                "kept_index",
                "previous_index",
                "previous_element",
                "beside_scalar",
                "two_arrays",
            ] {
                let address = binary.find(function).unwrap().addr;
                let printed = program.decompile(&mut binary, address, None).unwrap();
                assert!(
                    !printed.contains("vlk_entry_stack_pointer"),
                    "{target} {level}: {printed}"
                );
                code.push_str(&printed);
            }
            code.push_str(
                "int main(void) { for (int i = 0; i < 8; i++) { int is = i * 3 + 1; if (any_index(i) != is || i > 0 && next_index(i - 1) != is || previous_index(i + 1) != is || previous_element(i + 1) != is || beside_scalar(i + 1) != is + 100 || two_arrays(i + 1) != is + (i == 7 ? 100 : is) + 100 || masked_index(i + 8) != is || kept_index(i) != 2 * is) return i + 1; } return 0; }\n",
            );
            common::compiler::run_c_with(
                "element-address",
                &["-Werror", "-Wno-unused-variable"],
                &format!(
                    "#include <stdint.h>\n#include <stdbool.h>\n{}",
                    program.joined(&code)
                ),
            );
        }
    }
}

/// This host's pointers are wider than the target's: a sum with one keeps all of it, and
/// counts what is added with its sign.
#[test]
fn an_index_below_a_pointer_reaches_the_memory_there() {
    let program = common::Program::default();
    let source = "\
__attribute__((weak)) void fill(int *p) { for (int k = 0; k < 8; k++) p[k] = k * 3 + 1; }
__attribute__((weak)) int first(int *p) { return p[0]; }
__attribute__((weak)) int around(int *p, int i) { return p[i] + p[i - 1]; }
int from_middle(int i) { int a[8]; fill(a); return around(&a[4], i - 4); }
int back(int *p, int n) { while (n-- > 0) p--; return *p; }
int replace(int *p, int i, int v) { int old = p[i]; p[i] = v; return old; }
int byte_below(signed char *p, int i) { return p[8 + i]; }
int distance(int *p, int *q) { return q - p; }
int previous_index(int i) { int a[8]; fill(a); return first(&a[i - 1]); }
int previous_element(int i) { int a[8]; fill(a); return a[i - 1]; }
";
    let check = "\
int main(void) {
    int m[8];
    signed char b[8];
    for (int i = 0; i < 8; i++) { m[i] = i * 3 + 1; b[i] = -i; }
    for (int i = 0; i < 8; i++) {
        int is = i * 3 + 1;
        if (i > 0 && around(m + 4, i - 4) != 2 * is - 3) return 1;
        if (i > 0 && from_middle(i) != 2 * is - 3) return 7;
        if (back(m + 7, 7 - i) != is) return 2;
        if (replace(m + 4, i - 4, 50) != is || replace(m + 4, i - 4, is) != 50) return 3;
        if (byte_below(b, i - 8) != -i) return 4;
        if (distance(m + 4, m + i) != i - 4) return 5;
        if (previous_index(i + 1) != is || previous_element(i + 1) != is) return 6;
    }
    return 0;
}
";
    for (target, emulation) in [
        ("i386-linux-gnu", "elf_i386"),
        // Without a divide instruction, clang calls a library to subtract pointers.
        ("armv7ve-linux-gnueabihf", "armelf_linux_eabi"),
        ("mipsel-linux-gnu", "elf32ltsmip"),
        ("powerpc-linux-gnu", "elf32ppc"),
        ("riscv32-linux-gnu", "elf32lriscv"),
    ] {
        for level in ["-O0", "-O2"] {
            let flags = [
                "-target",
                target,
                "-g",
                level,
                "-fno-pic",
                "-fno-vectorize",
                "-fno-slp-vectorize",
            ];
            let Some(object) = common::compiler::object_file("index-below", &flags, source) else {
                continue;
            };
            let image = common::compiler::link(
                "index-below-linked",
                &["-m", emulation, "-e", "around"],
                &[&object],
            );
            let mut binary = Binary::open(&image).unwrap();
            let mut code = String::new();
            for function in [
                "fill",
                "first",
                "around",
                "from_middle",
                "back",
                "replace",
                "byte_below",
                "distance",
                "previous_index",
                "previous_element",
            ] {
                let address = binary.find(function).unwrap().addr;
                code.push_str(&program.decompile(&mut binary, address, None).unwrap());
            }
            code.push_str(check);
            common::compiler::run_c_with(
                "index-below",
                &["-Werror", "-Wno-unused-variable"],
                &format!(
                    "#include <stdint.h>\n#include <stdbool.h>\n{}",
                    program.joined(&code)
                ),
            );
        }
    }
}

#[test]
fn aligned_i386_frame_addresses_use_local_storage() {
    let mut source = String::from(
        ".text\n.global aligned_frame\n.type aligned_frame, @function\naligned_frame:\npush %ebp\nmov %esp, %ebp\nsub $32, %esp\nmov 8(%ebp), %eax\nand $7, %eax\nlea -13(%ebp), %edx\nand $-4, %edx\nmovb $42, (%edx,%eax)\nmovzbl (%edx,%eax), %eax\nleave\nret\n.size aligned_frame, .-aligned_frame\n",
    );
    source.push_str(".global frame_distance\n.type frame_distance, @function\nframe_distance:\npush %ebp\nmov %esp, %ebp\nsub $32, %esp\nlea -13(%ebp), %eax\nmov %eax, %edx\nand $-4, %edx\nsub %edx, %eax\nleave\nret\n.size frame_distance, .-frame_distance\n");

    let mut binary = common::compiler::assembled("aligned-i386-frame", "i386-linux-gnu", &source);
    let mut printed = String::new();
    for function in ["aligned_frame", "frame_distance"] {
        let address = binary.find(function).unwrap().addr;
        printed.push_str(&binary.decompile(address, None).unwrap());
    }
    assert!(!printed.contains("vlk_entry_stack_pointer"), "{printed}");
    common::compiler::run_c_with(
        "aligned-i386-frame",
        &["-Werror"],
        &format!(
            "#include <stdint.h>\n#include <stdbool.h>\n{printed}\nint main(void) {{ for (unsigned n = 0; n < 16; ++n) {{ if (aligned_frame(n) != 42) return 1; }} return frame_distance() != 3; }}\n"
        ),
    );
}

/// Each argument a `printf` call passes past a 64-bit `long long` or
/// `intmax_t` is read from the word after the pair, as the format's
/// conversions and the convention place them, so the call passes each
/// value the source passes, in its order.
#[test]
fn format_arguments_after_wide_values_take_their_own_places() {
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
            let tag = format!("{target}{mode}{level}");
            let mut flags = vec!["-target", target, "-g", "-fno-pic", "-fno-pie", level, mode];
            flags.retain(|flag| !flag.is_empty());
            let source = include_str!("cases/format_calls.c");
            let Some(mut binary) = common::compiler::object("format-calls", &flags, source) else {
                break;
            };
            for (function, expected) in &calls {
                let address = binary.find(function).unwrap().addr;
                let printed = binary.decompile(address, None).unwrap();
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
    let source_text = "int printf(const char *, ...);\n\
         int fifth(int a, int b, int c, int d, int e) { return printf(\"%d\", e); }\n\
         int after_pair(int a, long long b, const char *s) { return printf(\"%d %lld %s\", a, b, s); }\n";
    for mode in ["-marm", "-mthumb"] {
        let Some(mut binary) = common::compiler::object(
            "stack-argument-declared",
            &["--target=armv7a-linux-gnueabihf", mode, "-O2"],
            source_text,
        ) else {
            continue;
        };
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
            let printed = binary.decompile(address, None).unwrap();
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
    let source_text = "long long add64(long long a, long long b) { return a + b; }\n\
         unsigned long long mix(int x, unsigned long long y, int z) { return y * 3 + x - z; }\n\
         long long neg(long long v) { return -v; }\n\
         long long load(long long *p) { return *p; }\n\
         unsigned long long widen(unsigned a, unsigned b) { return (unsigned long long)a * b; }\n\
         long long same(long long x) { return x; }\n\
         int low_sum(long long a, long long b) { return (int)(a + b); }\n\
         int first(int a, int b) { return a; }\n";
    let signatures = [
        ("add64", "uint64_t add64(uint64_t a0, uint64_t a1)"),
        ("mix", "uint64_t mix(int32_t a0, uint64_t a1, int32_t a2)"),
        ("neg", "uint64_t neg(uint64_t a0)"),
        ("load", "uint64_t load("),
        ("widen", "uint64_t widen(uint32_t a0, uint32_t a1)"),
        ("same", "uint64_t same(uint64_t a0)"),
        ("low_sum", "int32_t low_sum("),
        ("first", "int32_t first("),
    ];
    for level in ["-O0", "-O2"] {
        let Some(mut binary) = common::compiler::object(
            "i386-word-pairs",
            &["--target=i386-linux-gnu", "-fno-pic", level],
            source_text,
        ) else {
            continue;
        };
        let mut printed = String::from("#include <stdint.h>\n#include <stdbool.h>\n");
        for (function, signature) in signatures {
            let address = binary.find(function).unwrap().addr;
            let function = binary.decompile(address, None).unwrap();
            assert!(function.contains(signature), "{level}: {function}");
            printed.push_str(&function);
        }
        // `load` is left out: its 32-bit address arithmetic does not hold a
        // host pointer.

        common::compiler::run_c_with(
            "i386-word-pairs",
            &["-Werror"],
            &format!(
                "{printed}\nint main(void) {{\n\
                 uint64_t a = 0x00000001ffffffffull, b = 0x0000000200000003ull;\n\
                 return add64(a, b) != 0x0000000400000002ull\n\
                 || mix(5, a, 2) != a * 3 + 3\n\
                 || neg(a) != 0xfffffffe00000001ull\n\
                 || widen(0xffffffffu, 3) != 0x2fffffffdull\n\
                 || same(b) != b;\n}}\n"
            ),
        );
    }
}

/// Without debug information a 64-bit result shows in a second result
/// register that holds the other half of an operation on both words or the
/// sign of the first, and in a caller that reads it.
#[test]
fn the_second_result_register_shows_a_64_bit_result() {
    let source = "long long bits(long long a, long long b) { return a ^ b; }\n\
         long long flip(long long a) { return ~a; }\n\
         long long scaled(long long a, int b, long long c) { return a * b - c; }\n\
         long long less(long long a, long long b, long long c) { return a + b - c; }\n\
         long long extend(int a) { return a; }\n\
         __attribute__((noinline)) long long up(long long a, int n) { return a << n; }\n\
         __attribute__((noinline)) long long choice(int a) { return a ? 5 : -7; }\n\
         long long reads(long long a, int n) { return up(a, n) ^ choice(n); }\n\
         __attribute__((noinline)) long long line(long long a, long long b) { return a * b + 3; }\n\
         long long pass(long long a) { return line(a, 5); }\n\
         long long next(long long a) { return line(a, 5) + 1; }\n\
         long long both(long long a) { return line(a, 7) + line(a, 9); }\n\
         int fold(long long a, long long b) { a ^= b; return (int)a | (int)(a >> 32); }\n\
         int equal(long long a, long long b) { return a == b; }\n\
         int tenth(unsigned a) { return a / 10; }\n";
    let wide = [
        "line", "bits", "flip", "scaled", "less", "extend", "up", "choice", "pass", "next", "both",
        "reads",
    ];
    let narrow = ["fold", "equal", "tenth"];
    for target in [
        "i386-linux-gnu",
        "armv7a-linux-gnueabihf",
        "mipsel-linux-gnu",
        "powerpc-linux-gnu",
        "riscv32-linux-gnu",
    ] {
        let Some(mut binary) = common::compiler::object(
            "second-result-register",
            &["-target", target, "-fno-pic", "-O2"],
            source,
        ) else {
            continue;
        };
        let mut printed = String::from("#include <stdint.h>\n#include <stdbool.h>\n");
        for (function, words) in wide
            .iter()
            .map(|name| (name, 2))
            .chain(narrow.iter().map(|name| (name, 1)))
        {
            let address = binary.find(function).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert_eq!(
                code.contains(&format!("int64_t {function}(")),
                words == 2,
                "{target}: {code}"
            );
            printed.push_str(&code);
        }

        common::compiler::run_c(
            "second-result-register",
            &format!(
                "{printed}\nint main(void) {{\n\
                 uint64_t a = 0x00000001ffffffffull, b = 0x0000000200000003ull;\n\
                 return bits(a, b) != (a ^ b) || flip(a) != ~a\n\
                 || scaled(a, -3, b) != a * -3 - b || less(a, b, a + 7) != b - 7 || extend(-2) != -2ull\n\
                 || up(a, 4) != a << 4 || up(a, 40) != a << 40\n\
                 || reads(a, 4) != ((a << 4) ^ 5) || choice(1) != 5 || choice(0) != -7ull\n\
                 || pass(a) != a * 5 + 3 || next(a) != a * 5 + 4 || both(a) != a * 16 + 6;\n}}\n"
            ),
        );
    }
}

/// Where the high word comes first it is in the register of a 32-bit result:
/// a caller that reads that one, after a call of an unknown function too,
/// shows no second word.
#[test]
fn the_first_result_register_is_no_second_word() {
    for (target, second) in [("mips-linux-gnu", "$3"), ("powerpc-linux-gnu", "4")] {
        let Some(mut binary) = common::compiler::object(
            "first-result-register",
            &["-target", target, "-fno-pic", "-O2"],
            &format!(
                "__attribute__((noinline)) int narrow(int a) {{\n\
                 register int left __asm__(\"{second}\") = a ^ 5;\n\
                 __asm__ volatile(\"\" : : \"r\"(left));\n\
                 return a * 3;\n}}\n\
                 int after(void (*f)(void), int a) {{ f(); return narrow(a) + 1; }}\n"
            ),
        ) else {
            continue;
        };
        let address = binary.find("narrow").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(!code.contains("int64_t"), "{target}: {code}");
    }
}

/// A caller that passes both words of one 64-bit object shows that its callee takes one
/// value, also where the call follows a branch.
#[test]
fn a_caller_with_a_branch_shows_a_64_bit_argument() {
    let source = "__attribute__((noinline)) long long made(int n) { return (long long)n * n; }\n\
         __attribute__((noinline)) int straight(int n, long long v) { return n + (int)v + (int)(v >> 32) * 3; }\n\
         __attribute__((noinline)) int branched(int n, long long v) { return n - (int)v + (int)(v >> 32) * 5; }\n\
         int plain(int n) { return straight(n, made(n)) + 1; }\n\
         int chosen(int n) { if (n > 4) return branched(n, made(n)) + 1; return n; }\n";
    let Some(mut binary) = common::compiler::object(
        "caller-with-a-branch",
        &["--target=i386-linux-gnu", "-fno-pic", "-msse2", "-O2"],
        source,
    ) else {
        return;
    };
    for name in ["straight", "branched"] {
        let address = binary.find(name).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains("int64_t a1)"), "{code}");
    }
}

/// Prints `functions` of `source` compiled for `target` and runs what is printed on this
/// machine: each of the checks holds.
pub(crate) fn printed_functions_run(
    name: &str,
    target: &str,
    flags: &[&str],
    source: &str,
    functions: &[&str],
    checks: &str,
) {
    let mut all = vec!["-target", target, "-fno-inline", "-fno-pic", "-O2"];
    all.extend(flags.iter().filter(|flag| !flag.is_empty()));
    let Some(mut binary) = common::compiler::object(name, &all, source) else {
        return;
    };
    let mut printed = String::from(
        "#include <stdint.h>\n#include <stdbool.h>\n#include <string.h>\n#include <math.h>\n",
    );
    for function in functions {
        let address = binary.find(function).expect("the function").addr;
        printed.push_str(&binary.decompile(address, None).expect("prints"));
    }
    write!(
        printed,
        "\nint main(void) {{\n    return !({checks});\n}}\n"
    )
    .expect("write");
    common::compiler::run_c_with(name, &["-ffp-contract=off"], &printed);
}

/// A 64-bit value a loop carries keeps its two words.
#[test]
fn a_wide_value_carried_around_a_loop_is_returned_whole() {
    for (target, mode) in TARGETS.into_iter().chain([
        ("riscv32-linux-gnu", "-march=rv32gc"),
        ("powerpc-linux-gnu", "-mhard-float"),
    ]) {
        printed_functions_run(
            "wide-loop",
            target,
            &[mode],
            "long long looped(long long a, int n) { while (n--) a = a * 3 + n; return a; }\n",
            &["looped"],
            "looped(0x123456789ll, 0) == 0x123456789ll \
             && looped(0x123456789ll, 3) == ((0x123456789ll * 3 + 2) * 3 + 1) * 3",
        );
    }
}

/// Helpers called under a hard-float convention return their floats in float registers.
#[test]
fn hard_float_functions_convert_wide_integers_and_take_floats_where_declared() {
    for (target, flags) in [
        (
            "riscv32-linux-gnu",
            &["-g", "-march=rv32gc", "-mabi=ilp32d"][..],
        ),
        ("powerpc-linux-gnu", &["-g", "-mhard-float"]),
        ("mipsel-linux-gnu", &["-g", "-mhard-float", "-mno-abicalls"]),
        ("mips-linux-gnu", &["-g", "-mhard-float", "-mno-abicalls"]),
    ] {
        printed_functions_run(
            "hard-float",
            target,
            flags,
            "double conv(double a, long long b) { return a + (double)b; }\n\
             double mixed(double a, long long b, int c) { return a * c + (int)(b >> 32); }\n\
             float narrow(float a, long long b, float c) { return a * c + (float)b; }\n",
            &["conv", "mixed", "narrow"],
            "conv(0.5, 0x300000001ll) == 12884901889.5 \
             && mixed(1.5, 0x700000005ll, 4) == 13.0 \
             && narrow(1.5f, 3, 2.0f) == 6.0f",
        );
    }
}

/// The registers show that a function without debug information takes a float beside a
/// 64-bit value. They tell their order under o32 only, where a float after an integer goes
/// in a general register.
#[test]
fn floats_beside_wide_integers_are_parameters_without_debug_information() {
    for (target, flags, float_first) in [
        (
            "riscv32-linux-gnu",
            &["-march=rv32gc", "-mabi=ilp32d"][..],
            false,
        ),
        ("powerpc-linux-gnu", &["-mhard-float"], false),
        ("mipsel-linux-gnu", &["-mhard-float", "-mno-abicalls"], true),
        ("mips-linux-gnu", &["-mhard-float", "-mno-abicalls"], true),
    ] {
        let beside = |name: &str, float: &str, wide: &str| {
            if float_first {
                format!("{name}({float}, {wide})")
            } else {
                format!("{name}({wide}, {float})")
            }
        };
        printed_functions_run(
            "hard-float-stripped",
            target,
            flags,
            "long long sum(double x, long long y) { return (long long)(int)(x * 2) + y; }\n\
             long long square(double x) { long long v = (int)(x * 2); return v * v; }\n\
             float scaled(float x, long long y) { return x * 2 + (float)y; }\n",
            &["sum", "square", "scaled"],
            &format!(
                "(int64_t){} == 0x700000002ll && square(-50000.5) == 10000200001ll && {} == 21474836480.0f",
                beside("sum", "-1.5", "0x700000005ll"),
                beside("scaled", "4294967296.0f", "0x300000000ll"),
            ),
        );
    }
}

/// Under o32 the words of floats in registers leave the general registers unused, and what
/// follows on the stack shows no parameter in one.
#[test]
fn an_argument_on_the_stack_follows_the_words_of_leading_floats() {
    for target in ["mipsel-linux-gnu", "mips-linux-gnu"] {
        printed_functions_run(
            "floats-before-the-stack",
            target,
            &["-mhard-float", "-mno-abicalls"],
            "int two(float a, double b, int c) { return (int)a + (int)b + c; }\n\
             int after(float a, int b, int c, int d, int e) { return (int)a + e * 2; }\n",
            &["two", "after"],
            "two(1.5f, 2.5, 3) == 6 && after(1.5f, 0, 0, 0, 4) == 9",
        );
    }
}

/// The store may go anywhere, but the word on the stack is an argument all the same.
#[test]
fn an_argument_loaded_from_the_stack_after_a_store_is_one() {
    printed_functions_run(
        "stack-after-store",
        "armv7-linux-gnueabi",
        &["-mfloat-abi=soft"],
        "double late(int *to, double x, int y) {\n\
         to[0] = 1; __asm__ volatile(\"\" : : : \"memory\"); to[1] = y; return x + 1; }\n",
        &["late"],
        "({ int to[2]; late((void *)to, 1.5, 7) == 2.5 && to[0] == 1 && to[1] == 7; })",
    );
}

/// The compiler stores the double in the frame and loads its two words.
#[test]
fn a_double_returned_as_its_bits_through_the_frame_is_whole() {
    for (target, flags) in [
        ("riscv32-linux-gnu", &["-march=rv32gc", "-mabi=ilp32d"][..]),
        ("powerpc-linux-gnu", &["-mhard-float"]),
        ("mips-linux-gnu", &["-mhard-float", "-mno-abicalls", "-O0"]),
        ("armv7-linux-gnueabihf", &["-O0"]),
    ] {
        printed_functions_run(
            "double-bits",
            target,
            flags,
            "long long bits(double x) {\n\
             union { double value; long long bits; } both;\n\
             both.value = x + x;\n\
             return both.bits;\n}\n",
            &["bits"],
            "(int64_t)bits(0.1) == 0x3fc999999999999all",
        );
    }
}

/// The carry compares the sum with what the conversion gave, and is added before the signs.
#[test]
fn a_wide_sum_of_a_converted_float_is_whole() {
    printed_functions_run(
        "converted-sum",
        "riscv32-linux-gnu",
        &["-march=rv32gc", "-mabi=ilp32d"],
        "long long late(int z, double y) { return (long long)(int)(y * 2) + z; }\n",
        &["late"],
        "(int64_t)late(-3, -1.5) == -6 && (int64_t)late(0x7fffffff, 1.0) == 0x80000001ll",
    );
}

/// A second word that only the return can be for shows a 64-bit result where no caller tells.
#[test]
fn a_second_word_left_unread_is_returned() {
    for target in [
        "i386-linux-gnu",
        "armv7a-linux-gnueabihf",
        "powerpc-linux-gnu",
        "riscv32-linux-gnu",
    ] {
        printed_functions_run(
            "second-word-left",
            target,
            &["-O0"],
            "long long added(long long *p, int v) { *p += v; return *p; }\n",
            &["added"],
            "added((void *)&(int64_t){ 0x100000001ll }, 1) == 0x100000002ll",
        );
    }
}

/// The zero above an unsigned word is set for the return alone, whatever constants the code
/// after it has.
#[test]
fn a_zero_left_unread_above_a_result_is_returned() {
    for (target, flags) in [
        ("riscv32-linux-gnu", &["-march=rv32gc", "-mabi=ilp32d"][..]),
        ("powerpc-linux-gnu", &["-mhard-float"]),
        ("armv7a-linux-gnueabihf", &[]),
    ] {
        printed_functions_run(
            "zero-above",
            target,
            flags,
            "long long late(unsigned short *p) { p[5] = p[1] >= p[5]; return 0xffffd3ed; }\n",
            &["late"],
            "({ uint16_t p[6] = {0}; late((void *)p) == 0xffffd3ed && sizeof late((void *)p) == 8; })",
        );
    }
}

/// The first word is made of a zero of its own, which is no copy of the second.
#[test]
fn a_zero_above_a_result_made_of_another_zero_is_returned() {
    printed_functions_run(
        "two-zeros",
        "armv7a-linux-gnueabihf",
        &["-mcpu=cortex-a15"],
        "unsigned long long both(unsigned long long *p, unsigned char *t) {\n\
             unsigned long long x = 0xffffffffffc3022f;\n\
             for (short i = 0; i < (x & 7); i++)\n\
                 x = (t[i] / ((*p & 63) + 1)) & (x >> (x & 63));\n\
             return (x & 1) != 0 && *p >= x; }\n",
        &["both"],
        "({ uint64_t p = 5; uint8_t t[2] = {6, 6};\n\
             both((void *)&p, (void *)t) == 1 && sizeof both((void *)&p, (void *)t) == 8; })",
    );
}

/// A caller that compares only the high word reads two, and one that drops the result
/// tells nothing of it.
#[test]
fn a_caller_tells_the_width_of_a_result_by_what_it_reads() {
    for (target, flags) in [
        ("riscv32-linux-gnu", &["-march=rv32gc", "-mabi=ilp32d"][..]),
        ("armv7a-linux-gnueabihf", &[]),
        ("i386-linux-gnu", &[]),
    ] {
        printed_functions_run(
            "told-by-callers",
            target,
            flags,
            "long long shifted(unsigned a, unsigned n) {\n\
             return (unsigned long long)(a + 5) << (n & 63); }\n\
             void negative(unsigned short *p) { if (shifted(p[0], p[1]) < 0) p[2] = 1; }\n\
             long long late(unsigned short *p) { p[5] = p[1] >= p[5]; return 0xffffd3ed; }\n\
             void drops(unsigned short *p) { late(p); p[0] = 1; }\n",
            &["shifted", "late"],
            "({ uint16_t p[6] = {0}; shifted(2, 40) == 7ll << 40 \
             && late((void *)p) == 0xffffd3ed && sizeof late((void *)p) == 8; })",
        );
    }
}

/// The first word of the result is the parameter, which no instruction moves.
#[test]
fn a_parameter_extended_by_a_zero_word_is_returned() {
    for (target, flags) in [
        ("riscv32-linux-gnu", &["-march=rv32gc", "-mabi=ilp32d"][..]),
        ("armv7a-linux-gnueabihf", &[]),
    ] {
        printed_functions_run(
            "extended-parameter",
            target,
            flags,
            "unsigned long long same(unsigned a, unsigned *to) { *to = a * 205 ^ 1; return a; }\n",
            &["same"],
            "({ uint32_t to; same(0x80000001, &to) == 0x80000001 && sizeof same(1, &to) == 8; })",
        );
    }
}

/// The high word of a constant is set for the return alone, though a caller reads the low one.
#[test]
fn a_constant_of_two_words_is_returned_whole() {
    for (target, flags) in [
        (
            "riscv32-linux-gnu",
            &["-O0", "-march=rv32gc", "-mabi=ilp32d"][..],
        ),
        ("armv7a-linux-gnueabihf", &["-O0"]),
        ("mipsel-linux-gnu", &["-O0"]),
        ("i386-linux-gnu", &["-O0"]),
    ] {
        printed_functions_run(
            "wide-constant",
            target,
            flags,
            "long long fixed(void) { return -129; }\n\
             long long none(void) { return 0; }\n\
             int stored(int *p) { *p = 0; return 0; }\n\
             int low(void) { return (int)fixed() + (int)none(); }\n",
            &["fixed", "none", "stored"],
            "fixed() == -129 && sizeof fixed() == 8 && sizeof none() == 8 && sizeof stored(0) == 4",
        );
    }
}

/// Both paths leave the word in the second register, and each copies it.
#[test]
fn a_word_copied_from_the_second_register_is_returned_alone() {
    printed_functions_run(
        "copied-word",
        "armv7a-linux-gnueabihf",
        &["-O2"],
        "int term(int n) { int a = 0, b = 1;\n\
             for (int i = 0; i < n; i++) { int t = a + b; a = b; b = t; } return a; }\n",
        &["term"],
        "term(6) == 8 && sizeof term(0) == 4",
    );
}

/// The low word is loaded through the register that all ones are put in after it.
#[test]
fn a_constant_under_all_ones_is_returned_whole() {
    printed_functions_run(
        "under-ones",
        "powerpc-linux-gnu",
        &["-O2"],
        "long long negative(int *p) { *p = 0; return 0xffffffff0000936all; }\n",
        &["negative"],
        "({ int32_t to; negative((void *)&to) == (int64_t)0xffffffff0000936aull; })",
    );
}

/// The carry goes into a constant high word, or the high word is taken from one.
#[test]
fn a_carry_into_a_constant_high_word_shows_a_wide_result() {
    for (target, flags) in [
        (
            "riscv32-linux-gnu",
            &["-O2", "-march=rv32gc", "-mabi=ilp32d"][..],
        ),
        ("mipsel-linux-gnu", &["-O2"]),
    ] {
        printed_functions_run(
            "constant-high-word",
            target,
            flags,
            "__attribute__((noinline)) long long raised(unsigned a) {\n\
                 return 0x4520b3eaccf96d8fLL + a; }\n\
             int low(int a) { return (int)raised(a) + 1; }\n",
            &["raised"],
            "raised(-1) == 0x4520b3ebccf96d8ell",
        );
    }
}

/// The low words have no form that leaves the condition bits or the carry alone.
#[test]
fn a_word_that_sets_flags_for_nothing_is_returned() {
    printed_functions_run(
        "masked-word",
        "powerpc-linux-gnu",
        &["-O2"],
        "long long masked(int a, int *p) { *p = a; return 0x5b2f & a; }\n\
         long long moved(int a, int *p) { *p = a; return (unsigned)(a >> 3); }\n",
        &["masked", "moved"],
        "({ int32_t to; masked(0x1234f, (void *)&to) == 0x30f && moved(-8, (void *)&to) == 0xffffffff; })",
    );
}

/// The byte of a sum is another value, which borrows for itself.
#[test]
fn a_borrow_of_the_byte_of_a_sum_shows_a_wide_result() {
    for target in ["mipsel-linux-gnu", "powerpc-linux-gnu"] {
        printed_functions_run(
            "byte-borrow",
            target,
            &["-O2"],
            "__attribute__((noinline)) void set(int *p, int a) { p[a & 1] = a; }\n\
             __attribute__((noinline)) long long under(int *p) {\n\
                 signed char c = p[2] - 107; set(p, c); return 0x4520b3eaccf96d8fLL - c; }\n\
             int low(int *p) { return (int)under(p) + 1; }\n",
            &["set", "under"],
            "({ int32_t p[3] = {0, 0, 0x6d00006d}; under((void *)p) == 0x4520b3eaccf96d8dll && p[0] == 2; })",
        );
    }
}

/// The product of an index that is part of an address too has 64 bits.
#[test]
fn a_wide_product_of_an_index_is_whole() {
    printed_functions_run(
        "index-product",
        "i386-linux-gnu",
        &["-O2"],
        "unsigned long long product(unsigned a, char *to) {\n\
             to[a & 7] = 0; to[(a & 3) + 8] = 0; return (unsigned long long)a * 0xaaaaaaabu; }\n",
        &["product"],
        "({ char to[16]; product(-1, (void *)to) == 0xaaaaaaaa55555555ull; })",
    );
}

/// A caller that writes its own byte over the result reads nothing of it.
#[test]
fn a_result_under_a_byte_written_later_is_whole() {
    printed_functions_run(
        "byte-over-result",
        "i386-linux-gnu",
        &["-O1"],
        "unsigned long long fixed(unsigned *to) { *to = 0; return 117; }\n\
         signed char drops(unsigned *to) { if (to) fixed(to); return -1; }\n",
        &["fixed"],
        "({ uint32_t to; fixed((void *)&to) == 117 && sizeof fixed((void *)&to) == 8; })",
    );
}

/// The cases of a switch lead to the return, so its table is read before the result is known.
#[test]
fn the_result_after_a_switch_through_a_table_is_whole() {
    for (target, flags) in [
        (
            "riscv32-linux-gnu",
            &["-O0", "-march=rv32gc", "-mabi=ilp32d"][..],
        ),
        ("armv7a-linux-gnueabihf", &["-O0"]),
        ("mipsel-linux-gnu", &["-O0"]),
        ("powerpc-linux-gnu", &["-O0"]),
        ("i386-linux-gnu", &["-O0"]),
    ] {
        printed_functions_run(
            "wide-after-switch",
            target,
            flags,
            "long long after(unsigned x, int y) {\n\
                 switch (x) { case 1: y = 11; break; case 2: y += 9; break; case 3: y *= 8; break;\n\
                     case 4: y -= 3; break; case 5: y ^= 3; break; case 6: y = 4; break; }\n\
                 return (long long)y << 20; }\n",
            &["after"],
            "sizeof after(1, 2) == 8 && after(3, 0x4000) == 0x2000000000ll && after(9, -1) == -1048576",
        );
    }
}

/// The store may have changed the words of the frame that hold the parameters, or not.
#[test]
fn parameters_kept_in_the_frame_over_a_store_are_declared() {
    for target in [
        "riscv32-linux-gnu",
        "powerpc-linux-gnu",
        "armv7a-linux-gnueabihf",
        "mipsel-linux-gnu",
    ] {
        printed_functions_run(
            "kept-parameters",
            target,
            &["-O0"],
            "long long left(unsigned short *to, int n, int m) { *to = 1; return m - n; }\n",
            &["left"],
            "sizeof left(0, 7, 9) == 8",
        );
    }
}

/// The words of the stack that a quotient or a float is made of are parameters, and what the
/// x87 stack holds is the result, though edx has a word of its own.
#[test]
fn i386_quotients_and_floats_of_stack_words_have_their_parameters() {
    for level in ["-O0", "-O2"] {
        printed_functions_run(
            "stack-words",
            "i386-linux-gnu",
            &[level],
            "unsigned long long quotient(unsigned a, unsigned b) { return a / b; }\n\
             double widened(int unused, unsigned long long a) { return a; }\n",
            &["quotient", "widened"],
            "quotient(43, 6) == 7 && widened(0, 5, 0) == 5.0",
        );
    }
}

/// r0 has what the code stores, and nothing reads d0.
#[test]
fn a_double_is_returned_where_r0_served_a_store() {
    printed_functions_run(
        "double-beside-store",
        "armv7-linux-gnueabihf",
        &[],
        "double kept(unsigned a, int b, unsigned char *to) {\n\
         *to = (a - b) % 1000; return (double)a - (float)b; }\n",
        &["kept"],
        "({ uint8_t to = 0; kept(5, 3, (void *)&to) == 2.0 && to == 2; })",
    );
}

/// r3 is left with the address of the constant that the sum takes, and the caller reads
/// neither register.
#[test]
fn a_double_is_returned_beside_the_address_of_its_constant() {
    printed_functions_run(
        "double-beside-address",
        "powerpc-linux-gnu",
        &["-mhard-float"],
        "double sum(int *to, int a, long long b) { *to = a; return 100.0f + (double)b; }\n\
         int ignores(int *to, int x) { sum(to, x, 3); return x; }\n",
        &["sum"],
        "({ int32_t to = 0; sum((void *)&to, 5, 3) == 103.0 && to == 5; })",
    );
}

/// The remainder a division leaves beside its quotient, and a constant that made another in
/// the lift, are no second word.
#[test]
fn a_second_word_with_another_use_is_no_result() {
    for (target, source) in [
        (
            "i386-linux-gnu",
            "int tenth(int a, int b) { return a / b; }\n",
        ),
        (
            "mipsel-linux-gnu",
            "int tenth(int a, int b) { return b > 3 ? a * 5 : a + 9; }\n",
        ),
    ] {
        let Some(mut binary) = common::compiler::object(
            "second-word-used",
            &["-target", target, "-fno-pic", "-O2"],
            source,
        ) else {
            continue;
        };
        let address = binary.find("tenth").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains("int32_t tenth("), "{target}: {code}");
    }
}

/// A barrier, a hint and a read of the float status leave the registers beside them alone.
#[test]
fn hard_float_functions_with_machine_instructions_take_and_return_pairs() {
    let Some(mut binary) = common::compiler::object(
        "hard-float-machine",
        &["-target", "armv7-linux-gnueabihf", "-O2"],
        "long long fenced(double x, long long y) { __asm__(\"dmb ish\"); return y + (int)x; }\n\
         long long yielding(float f, long long x) { __asm__(\"yield\"); return x + (int)f; }\n\
         double status(double a) {\n\
         unsigned s; __asm__(\"vmrs %0, fpscr\" : \"=r\"(s)); return a * 2 + s; }\n",
    ) else {
        return;
    };
    for (name, declared) in [
        (
            "fenced",
            "uint64_t fenced(uint32_t a0, uint32_t a1, double a2)",
        ),
        ("yielding", "uint64_t yielding("),
        ("status", "double status(double a0)"),
    ] {
        let address = binary.find(name).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains(declared), "{code}");
        assert!(!code.contains("unsupported"), "{code}");
    }
}

/// The conversion sets the rounding of the x87 unit around its store of both words.
#[test]
fn a_double_converted_by_the_x87_unit_is_whole() {
    printed_functions_run(
        "x87-conversion",
        "i386-linux-gnu",
        &["-mno-sse"],
        "long long whole(double x) { return (long long)x; }\n",
        &["whole"],
        "(int64_t)whole(-3e10) == -30000000000ll",
    );
}

/// A constant passed to a division helper keeps its high word where the symbols of the target
/// begin with an underscore.
#[test]
fn a_division_helper_of_a_windows_object_is_declared() {
    let Some(mut binary) = common::compiler::object(
        "windows-division",
        &["-target", "i686-w64-mingw32", "-O2"],
        "long long quotient(long long a, long long b) { return a / b; }\n\
         long long inverse(long long a) { return 1000000007 / a; }\n",
    ) else {
        return;
    };
    let address = binary.find("_inverse").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    let declared = "int64_t (__divdi3)(int64_t, int64_t);";
    assert!(code.contains(declared), "{code}");
}

/// A float register that the code only stores passes a parameter like one that it reads, and
/// the general registers after the words of the floats pass the next, read or not.
#[test]
fn parameters_of_o32_beside_stored_floats_keep_their_places() {
    printed_functions_run(
        "stored-floats",
        "mipsel-linux-gnu",
        &["-O0"],
        "int last(double a, double b, signed char c) { return c + 1; }\n\
         __attribute__((noinline)) int third(float a, int b, int c) { return c - 2; }\n\
         int call(int a) { return third(a, 7, a) + last(a, 2, a); }\n",
        &["last", "third", "call"],
        "last(1, 2, 3) == 4 && third(1, 5, 9) == 7 && call(6) == 11",
    );
}

/// The second word of a parameter that the function only hands on is no padding before the
/// next one of two words.
#[test]
fn a_word_handed_on_before_a_pair_is_a_parameter() {
    let source = "extern int put(int, int, int, int, int);\n\
        __attribute__((noinline)) int deep(unsigned long long s, unsigned long long p, int t) {\n\
            return put(s, (s >> 32) + 1, p, p >> 32, t) + 1; }\n\
        int shallow(unsigned long long s, unsigned long long n, int t) {\n\
            return deep(s & ~0xfffull, (n + (s & 0xfff) + 0xfff) >> 12, t); }\n";
    let flags = ["--target=armv7-linux-gnueabi", "-O2"];
    let Some(mut binary) = common::compiler::object("handed-word", &flags, source) else {
        return;
    };
    let code = common::printed(&mut binary, "shallow");
    assert!(
        code.contains("shallow(int32_t a0, int32_t a1, uint64_t a2, uint32_t a3) {"),
        "{code}"
    );
    assert!(!code.contains("on entry"), "{code}");
}
