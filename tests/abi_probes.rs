//! Small sources whose code depends on a target's calling convention, or on
//! how its code reaches a table, built here for every target. Where this
//! host can run the printed C, it must do what the source does. A target the
//! compiler on PATH cannot build for is skipped.

use crate::common;

use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

use vlk::service::Binary;

pub struct Target {
    pub name: &'static str,
    /// The triple, instruction set and convention.
    pub flags: &'static [&'static str],
    /// The linker's name for the target's executables.
    emulation: &'static str,
    /// Has code hold addresses itself instead of loading them from a table.
    pub fixed: &'static [&'static str],
}

const MIPS_FIXED: &[&str] = &["-fno-pic", "-mno-abicalls", "-G0"];
const FIXED: &[&str] = &["-fno-pic"];

// Without the instruction, a division calls a library the probes do not link.
pub const TARGETS: &[Target] = &[
    Target {
        name: "x86_64",
        flags: &["--target=x86_64-linux-gnu"],
        emulation: "elf_x86_64",
        fixed: FIXED,
    },
    Target {
        name: "aarch64",
        flags: &["--target=aarch64-linux-gnu"],
        emulation: "aarch64linux",
        fixed: FIXED,
    },
    Target {
        name: "i386",
        flags: &["--target=i386-linux-gnu"],
        emulation: "elf_i386",
        fixed: FIXED,
    },
    Target {
        name: "arm32",
        flags: &["--target=armv7-linux-gnueabihf", "-marm", "-mhwdiv=arm"],
        emulation: "armelf_linux_eabi",
        fixed: FIXED,
    },
    Target {
        name: "thumb",
        flags: &["--target=armv7-linux-gnueabihf", "-mthumb", "-mhwdiv=thumb"],
        emulation: "armelf_linux_eabi",
        fixed: FIXED,
    },
    Target {
        name: "mips32",
        flags: &[
            "--target=mipsel-linux-gnu",
            "-march=mips32r2",
            "-mhard-float",
        ],
        emulation: "elf32ltsmip",
        fixed: MIPS_FIXED,
    },
    Target {
        name: "mips32be",
        flags: &["--target=mips-linux-gnu", "-march=mips32r2", "-mhard-float"],
        emulation: "elf32btsmip",
        fixed: MIPS_FIXED,
    },
    Target {
        name: "mips32r6",
        flags: &[
            "--target=mipsel-linux-gnu",
            "-march=mips32r6",
            "-mhard-float",
        ],
        emulation: "elf32ltsmip",
        fixed: MIPS_FIXED,
    },
    Target {
        name: "mips64",
        flags: &[
            "--target=mips64el-linux-gnuabi64",
            "-march=mips64r2",
            "-mabi=64",
            "-mhard-float",
        ],
        emulation: "elf64ltsmip",
        fixed: MIPS_FIXED,
    },
    Target {
        name: "mips64be",
        flags: &[
            "--target=mips64-linux-gnuabi64",
            "-march=mips64r2",
            "-mabi=64",
            "-mhard-float",
        ],
        emulation: "elf64btsmip",
        fixed: MIPS_FIXED,
    },
    Target {
        name: "mips64r6",
        flags: &[
            "--target=mips64el-linux-gnuabi64",
            "-march=mips64r6",
            "-mabi=64",
            "-mhard-float",
        ],
        emulation: "elf64ltsmip",
        fixed: MIPS_FIXED,
    },
    Target {
        name: "powerpc",
        flags: &["--target=powerpc-linux-gnu", "-mhard-float"],
        emulation: "elf32ppc",
        fixed: FIXED,
    },
    Target {
        name: "powerpc64",
        flags: &["--target=powerpc64le-linux-gnu", "-mhard-float"],
        emulation: "elf64lppc",
        fixed: FIXED,
    },
    Target {
        name: "riscv32",
        flags: &[
            "--target=riscv32-unknown-elf",
            "-march=rv32gc",
            "-mabi=ilp32d",
        ],
        emulation: "elf32lriscv",
        fixed: FIXED,
    },
    Target {
        name: "riscv64",
        flags: &[
            "--target=riscv64-unknown-elf",
            "-march=rv64gc",
            "-mabi=lp64d",
        ],
        emulation: "elf64lriscv",
        fixed: FIXED,
    },
];

/// Cases vlk does not get right: the probe, the target, the cases and the
/// reason. One that comes right fails its test until its line is removed.
const KNOWN: &[(&str, &[&str], &[&str], &str)] = &[
    (
        "two words through a pointer",
        &["x86_64", "aarch64", "mips64", "powerpc64", "riscv64"],
        &["uncalled"],
        "the second result of a function nothing calls is dropped",
    ),
    (
        "formats",
        &["i386"],
        &["many"],
        "a parameter is copied to a local before it is passed",
    ),
    (
        "unread registers",
        &["x86_64"],
        &["call"],
        "the arguments on the stack are taken for a structure passed by value, whose code is the same",
    ),
    (
        "further",
        &["powerpc"],
        &["few", "many"],
        "the callee keeps the address of its list, so whether it takes doubles is not known",
    ),
    (
        "further",
        &["i386"],
        &["many -O2"],
        "two integers stored at once are passed as one, which only an i386 callee reads as two",
    ),
    (
        "further",
        &["mips64", "mips64be", "mips64r6"],
        &["many -O2"],
        "the saved global pointer is taken for one more argument",
    ),
];

/// A case of a probe on a target, and what went wrong in it.
type Outcome = (&'static str, &'static str, Result<(), String>);

fn assert_only_known_fail(probe: &str, outcomes: Vec<Outcome>) {
    let mut wrong = String::new();
    for (_, targets, cases, _) in KNOWN.iter().filter(|(name, ..)| *name == probe) {
        for (target, case) in targets
            .iter()
            .flat_map(|target| cases.iter().map(move |case| (target, case)))
        {
            let ran = outcomes.iter().any(|(ran, ..)| ran == target);
            if ran
                && !outcomes
                    .iter()
                    .any(|(ran, of, _)| ran == target && of == case)
            {
                writeln!(wrong, "{probe} {target} {case} is listed, but no case")
                    .expect("writing to a String");
            }
        }
    }
    for (target, case, outcome) in outcomes {
        let known = KNOWN.iter().find(|(name, targets, cases, _)| {
            *name == probe && targets.contains(&target) && cases.contains(&case)
        });
        match (outcome, known) {
            (Err(error), None) => {
                writeln!(wrong, "{probe} {target} {case}: {error}").expect("writing to a String");
            }
            (Ok(()), Some((.., reason))) => {
                writeln!(
                    wrong,
                    "{probe} {target} {case} is right now; take it out of KNOWN: {reason}"
                )
                .expect("writing to a String");
            }
            _ => {}
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

fn ensure(holds: bool, code: &str) -> Result<(), String> {
    if holds { Ok(()) } else { Err(code.to_owned()) }
}

/// Builds `source`, linked when the target's linker is to place it, and
/// opens it; None when there is no linker or only the system's compiler,
/// which need not have the target.
fn build(
    target: &Target,
    probe: &str,
    source: &Path,
    flags: &[&str],
    link: bool,
) -> Option<Binary> {
    let object = source.with_extension(format!("{}.o", target.name));
    let what = format!("{probe} for {}", target.name);
    if link && !common::tool_available("ld.lld", &what) {
        return None;
    }
    let (compiler, promised) = common::compiler::cross();
    let compiled = Command::new(compiler)
        .args(target.flags)
        .args(flags)
        .arg("-c")
        .arg(source)
        .arg("-o")
        .arg(&object)
        .output()
        .expect("the compiler runs");
    if !compiled.status.success() {
        let reason = format!("{what}: {}", String::from_utf8_lossy(&compiled.stderr));
        assert!(!promised, "{reason}");
        vlk_base::skip_test(reason);
        return None;
    }
    if !link {
        return Some(Binary::open(&object).unwrap_or_else(|error| panic!("{error}")));
    }
    let executable = source.with_extension(format!("{}.elf", target.name));
    let linked = Command::new("ld.lld")
        .args(["-m", target.emulation, "--entry=0", "-o"])
        .arg(&executable)
        .arg(&object)
        .output()
        .expect("the linker runs");
    assert!(
        linked.status.success(),
        "{what}: {}",
        String::from_utf8_lossy(&linked.stderr)
    );
    Some(Binary::open(&executable).unwrap_or_else(|error| panic!("{error}")))
}

fn printed(program: &common::Program, binary: &mut Binary, name: &str) -> String {
    let address = binary
        .find(name)
        .unwrap_or_else(|error| panic!("{name}: {error}"))
        .addr;
    program
        .decompile(binary, address, None)
        .unwrap_or_else(|error| panic!("{name}: {error}"))
}

/// Compiles printed functions between `before` and `after`, which has the
/// checks, and runs the program.
fn check(
    path: &Path,
    before: &str,
    functions: &common::Program,
    printed: &[String],
    after: &str,
) -> Result<(), String> {
    let printed = printed.concat();
    let program = format!(
        "#include <math.h>\n#include <stdint.h>\n#include <stdio.h>\n{before}\n{}\n{after}",
        functions.joined(&printed)
    );
    std::fs::write(path, program).expect("the program is written");
    common::compiler::compile_and_run(path)
        .map_err(|error| format!("{}: {error}\n{printed}", path.display()))
}

const WIDENED: &str = "\
typedef unsigned long long u64;
u64 scaled(int x) { return (unsigned)(x * 7); }
u64 plus(int x, int y) { return (unsigned)x + (unsigned)y; }
u64 flip(int x, int y) { return (unsigned)x ^ (unsigned)y; }
u64 shift(int x) { return (unsigned)x >> 4; }
u64 same(int x) { return (unsigned)x; }
u64 extended(int x) { return (long long)x; }
u64 joined(int x, int y) { return ((u64)(unsigned)x << 32) | (unsigned)(y * 7); }
u64 narrow(signed char x, short y) { return (unsigned)(x * 7 + y); }
u64 stacked(u64 a, u64 b, u64 c, u64 d, int x, short y, unsigned z) {
    return (u64)(unsigned)x + (unsigned)(y * 3) + z + a + b + c + d;
}
";

/// A signed argument whose bits a wider result takes without a sign: C
/// would extend it with one, in a register as on the stack.
#[test]
fn signed_arguments_widen_without_their_sign() {
    const NAMES: [&str; 9] = [
        "scaled", "plus", "flip", "shift", "same", "extended", "joined", "narrow", "stacked",
    ];
    let levels: Vec<(&Target, &'static str)> = TARGETS
        .iter()
        .flat_map(|target| ["-O0", "-O2"].map(|level| (target, level)))
        .collect();
    let scratch = common::scratch("widened");
    let outcomes = common::in_parallel(&levels, |(target, level)| {
        let program = common::Program::default();
        let source = scratch.join(format!("{}{level}.c", target.name));
        std::fs::write(&source, WIDENED).expect("the source is written");
        let Some(mut binary) = build(target, "widened", &source, &[level, "-g"], false) else {
            return Vec::new();
        };
        let renamed: String = NAMES
            .iter()
            .map(|name| format!("#define {name} source_{name}\n"))
            .collect();
        let restored: String = NAMES
            .iter()
            .map(|name| format!("#undef {name}\n"))
            .collect();
        NAMES
            .map(|name| {
                let arguments = match name {
                    "plus" | "flip" | "joined" | "narrow" => "x, y",
                    "stacked" => "1, 2, 3, 4, x, y, y",
                    _ => "x",
                };
                let run = check(
                    &scratch.join(format!("{}{level}.{name}.printed.c", target.name)),
                    &format!("{renamed}{WIDENED}{restored}"),
                    &program,
                    &[printed(&program, &mut binary, name)],
                    &format!(
                        "\
int main(void) {{
    static const int values[] = {{0, 1, -1, 100, -100, 32767, -32768, 0x7fffffff, -0x7fffffff - 1}};
    for (int i = 0; i < 9; i++) for (int j = 0; j < 9; j++) {{
        int x = values[i], y = values[j];
        if ((uint64_t){name}({arguments}) != source_{name}({arguments})) {{ printf(\"%d %d\\n\", x, y); return 1; }}
    }}
    return 0;
}}
"
                    ),
                );
                (target.name, name, run)
            })
            .to_vec()
    });
    assert_only_known_fail("widened", outcomes.concat());
}

const FLOATS: &str = "\
__attribute__((noinline)) double scale(double x, int k) { return x * k; }
__attribute__((noinline)) float lerp(float a, float b, float t) { return a + (b - a) * t; }
__attribute__((noinline)) double mixed(int a, double b, int c, float d) { return a * b + c * d; }
double use_scale(double v, int n) { return scale(v, n + 1) + 1.0; }
float use_lerp(float p, float q) { return lerp(q, p, 0.25f) + 1.0f; }
double use_mixed(double v, int n) { return mixed(n, v, n + 2, 0.5f) + 1.0; }
";

/// Functions of a program pass one another integers and floats, each in the
/// place the convention gives it, and return floats. The arguments are sums
/// of few powers of two, so that a fused operation rounds nothing.
#[test]
fn calls_pass_and_return_floats() {
    const NAMES: [&str; 6] = [
        "scale",
        "lerp",
        "mixed",
        "use_scale",
        "use_lerp",
        "use_mixed",
    ];
    let scratch = common::scratch("floats");
    let source = scratch.join("floats.c");
    std::fs::write(&source, FLOATS).expect("the source is written");
    let outcomes = common::in_parallel(TARGETS, |target| {
        let program = common::Program::default();
        let Some(mut binary) = build(target, "floats", &source, &["-O2", "-g"], true) else {
            return Vec::new();
        };
        let code = NAMES.map(|name| printed(&program, &mut binary, name));
        let [_, _, mixed, use_scale, use_lerp, _] = &code;
        let calls = use_scale.contains("scale(v, ")
            && use_lerp.contains("lerp(q, p, ")
            && !code.concat().contains("also returned by the call");
        // Some conventions pass a float as the double its register holds.
        let signature = ["float", "double"]
            .iter()
            .any(|ty| mixed.contains(&format!("double mixed(int a, double b, int c, {ty} d)")));
        let rename: String = NAMES
            .iter()
            .map(|name| format!("#define {name} source_{name}\n"))
            .collect();
        let restore: String = NAMES
            .iter()
            .map(|name| format!("#undef {name}\n"))
            .collect();
        let run = check(
            &scratch.join(format!("{}.c", target.name)),
            &format!("{rename}{FLOATS}{restore}"),
            &program,
            &code,
            "\
int main(void) {
    static const double floats[] = {0.0, 1.5, -2.25, 1024.125};
    static const int integers[] = {0, 1, -3, 1000};
    int failed = 0;
    for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) {
        double v = floats[i], w = floats[j];
        int n = integers[j];
        if (use_scale(v, n) != source_use_scale(v, n)) { printf(\"use_scale(%g, %d)\\n\", v, n); failed = 1; }
        if (use_lerp(v, w) != source_use_lerp(v, w)) { printf(\"use_lerp(%g, %g)\\n\", v, w); failed = 1; }
        if (use_mixed(v, n) != source_use_mixed(v, n)) { printf(\"use_mixed(%g, %d)\\n\", v, n); failed = 1; }
    }
    return failed;
}
",
        );
        vec![
            (target.name, "calls", ensure(calls, &code.concat())),
            (target.name, "signature", ensure(signature, mixed)),
            (target.name, "run", run),
        ]
    });
    assert_only_known_fail("floats", outcomes.concat());
}

/// Unoptimized code keeps its locals in the frame. One given a constant
/// once is still not that constant when its address is passed on: the
/// callee may write it.
#[test]
fn a_local_whose_address_is_passed_on_is_read_from_the_frame() {
    const SOURCE: &str = "int scan(int *);\nint g;\n\
         int changed(void) { int x = 5; scan(&x); return x + g; }\n\
         int kept(void) { int x = 5; g += 1; return x + g; }\n";
    let builds: Vec<(&Target, &'static str, &[&str])> = TARGETS
        .iter()
        .flat_map(|target| {
            [
                (target, "default", &[][..]),
                (target, "fixed", target.fixed),
            ]
        })
        .collect();
    let outcomes = common::in_parallel(&builds, |(target, name, flags)| {
        let program = common::Program::default();
        let scratch = common::scratch(&format!("taken-{name}"));
        let source = scratch.join(format!("{}.c", target.name));
        std::fs::write(&source, SOURCE).expect("the source is written");
        let flags = [&["-O0"][..], *flags].concat();
        let Some(mut binary) = build(target, "taken local", &source, &flags, false) else {
            return Vec::new();
        };
        let code = ["changed", "kept"].map(|name| printed(&program, &mut binary, name));
        let result = common::result_register(binary.image().isa);
        let run = check(
            &scratch.join(format!("{}.printed.c", target.name)),
            &format!("{result} scan(int *x) {{ *x = 40; return 0; }}"),
            &program,
            &code,
            "\
uint32_t g;
int main(void) {
    g = 3;
    if ((int32_t)changed() != 43) { puts(\"changed\"); return 1; }
    if ((int32_t)kept() != 9 || g != 4) { puts(\"kept\"); return 1; }
    return 0;
}
",
        );
        let [changed, kept] = &code;
        let read = ensure(
            changed.contains("scan(") && !changed.contains("return 5 + g") && kept.contains('g'),
            &code.concat(),
        );
        let [text, runs] = match *name {
            "default" => ["default text", "default runs"],
            _ => ["fixed text", "fixed runs"],
        };
        vec![(target.name, text, read), (target.name, runs, run)]
    });
    assert_only_known_fail("taken", outcomes.concat());
}

/// The instructions that jump through the table of case addresses, one or
/// two forms for each instruction set, the cases and the table.
fn case_table(target: &Target) -> Option<(&'static [&'static str], &'static str, &'static str)> {
    const MIPS_CASES: &str = "c0: jr $ra\n li $2, 10\nc1: jr $ra\n li $2, 21\nc2: jr $ra\n li $2, 32\nc3: jr $ra\n li $2, 43\nlast:\n jr $ra\n li $2, -1\n";
    const POWERPC_CASES: &str = "c0: li 3, 10\n blr\nc1: li 3, 21\n blr\nc2: li 3, 32\n blr\nc3: li 3, 43\n blr\nlast: li 3, -1\n blr\n";
    const RISCV_CASES: &str = "c0: li a0, 10\n ret\nc1: li a0, 21\n ret\nc2: li a0, 32\n ret\nc3: li a0, 43\n ret\nlast: li a0, -1\n ret\n";
    Some(match target.name {
        name if name.starts_with("mips32") => (
            &[
                // The index is scaled next to the read.
                " sltiu $3, $4, 4\n beqz $3, last\n nop\n sll $2, $4, 2\n lui $4, %hi(table)\n addiu $4, $4, %lo(table)\n addu $4, $4, $2\n lw $2, 0($4)\n nop\n jr $2\n nop\n",
                // The index is scaled in the block that checks the bound.
                " sltiu $3, $4, 4\n sll $4, $4, 2\n beqz $3, last\n nop\n lui $2, %hi(table)\n addiu $2, $2, %lo(table)\n addu $2, $2, $4\n lw $2, 0($2)\n nop\n jr $2\n nop\n",
            ],
            MIPS_CASES,
            ".4byte",
        ),
        name if name.starts_with("mips64") => (
            &[
                " sltiu $3, $4, 4\n beqz $3, last\n nop\n dsll $2, $4, 3\n lui $4, %highest(table)\n daddiu $4, $4, %higher(table)\n dsll $4, $4, 16\n daddiu $4, $4, %hi(table)\n dsll $4, $4, 16\n daddiu $4, $4, %lo(table)\n daddu $4, $4, $2\n ld $2, 0($4)\n jr $2\n nop\n",
            ],
            MIPS_CASES,
            ".8byte",
        ),
        "powerpc" => (
            &[
                " cmplwi 3, 3\n bgt 0, last\n lis 4, table@ha\n addi 4, 4, table@l\n slwi 3, 3, 2\n lwzx 3, 4, 3\n mtctr 3\n bctr\n",
            ],
            POWERPC_CASES,
            ".4byte",
        ),
        "powerpc64" => (
            &[
                " cmpldi 3, 3\n bgt 0, last\n lis 4, table@ha\n addi 4, 4, table@l\n sldi 3, 3, 3\n ldx 3, 4, 3\n mtctr 3\n bctr\n",
            ],
            POWERPC_CASES,
            ".8byte",
        ),
        "riscv32" => (
            &[
                " li t0, 3\n bltu t0, a0, last\n slli a0, a0, 2\n lui t1, %hi(table)\n addi t1, t1, %lo(table)\n add t1, t1, a0\n lw t1, 0(t1)\n jr t1\n",
            ],
            RISCV_CASES,
            ".4byte",
        ),
        "riscv64" => (
            &[
                " li t0, 3\n bltu t0, a0, last\n slli a0, a0, 3\n lui t1, %hi(table)\n addi t1, t1, %lo(table)\n add t1, t1, a0\n ld t1, 0(t1)\n jr t1\n",
            ],
            RISCV_CASES,
            ".8byte",
        ),
        _ => return None,
    })
}

/// A switch whose table holds the addresses of its cases, as code at a
/// fixed address has it.
#[test]
fn tables_of_case_addresses_are_recovered() {
    let scratch = common::scratch("cases");
    let outcomes = common::in_parallel(TARGETS, |target| {
        let program = common::Program::default();
        let Some((dispatches, cases, word)) = case_table(target) else {
            return Vec::new();
        };
        let mut outcomes = Vec::new();
        for (form, dispatch) in dispatches.iter().enumerate() {
            let source = scratch.join(format!("{}.{form}.s", target.name));
            let options = if target.name.starts_with("mips") {
                ".set noreorder\n.set noat\n"
            } else {
                ""
            };
            std::fs::write(
                &source,
                format!(
                    "{options}.text\n.globl pick\n.type pick,%function\npick:\n{dispatch}{cases}.size pick,.-pick\n.section .rodata\n.balign 8\ntable: {word} c0, c1, c2, c3\n"
                ),
            )
            .expect("the source is written");
            let Some(mut binary) = build(target, "case tables", &source, target.fixed, true) else {
                return Vec::new();
            };
            let code = printed(&program, &mut binary, "pick");
            let shape = ensure(
                code.contains("case 0:")
                    && code.contains("case 3:")
                    && code.contains("return 10;")
                    && code.contains("return 43;")
                    && !code.contains("vlk_jump_target"),
                &code,
            );
            let run = check(
                &source.with_extension("c"),
                "",
                &program,
                &[code],
                "\
int main(void) {
    static const int32_t expected[] = {10, 21, 32, 43, -1, -1};
    for (int i = 0; i < 6; i++)
        if ((int32_t)pick(i) != expected[i]) { printf(\"pick(%d)\\n\", i); return 1; }
    return 0;
}
",
            );
            let [text, runs] = [["next text", "next runs"], ["before text", "before runs"]][form];
            outcomes.extend([(target.name, text, shape), (target.name, runs, run)]);
        }
        outcomes
    });
    assert_only_known_fail("case tables", outcomes.concat());
}

/// The arguments of the call to `say` after the format, without casts and
/// the parentheses they need, each local as the value it is declared with.
fn arguments(code: &str) -> Vec<String> {
    let mut code = code.to_owned();
    while let Some((before, declared)) = code.split_once("uint32_t v")
        && let Some((rest, after)) = declared.split_once(";\n")
        && let Some((number, value)) = rest.split_once(" = ")
        && !value.contains("say(")
    {
        code = format!("{before}{}", after.replace(&format!("v{number}"), value));
    }
    let code = code.as_str();
    let call = code
        .lines()
        .filter(|line| line.starts_with(' '))
        .find_map(|line| Some(line.split_once("say(")?.1))
        .unwrap_or_else(|| panic!("{code}"));
    let mut depth = 1;
    let end = call
        .find(|character| {
            depth += match character {
                '(' => 1,
                ')' => -1,
                _ => 0,
            };
            depth == 0
        })
        .expect("the end of the call");
    call[..end]
        .replace("(uint32_t)", "")
        .replace("(int32_t)", "")
        .replace(" & 0xffffffff", "")
        .replace(['(', ')'], "")
        .split(", ")
        .skip(1)
        .map(str::to_owned)
        .collect()
}

/// Whether the call of `say` passes a string literal first, converted or not.
fn passes_a_literal(code: &str) -> bool {
    code.lines()
        .filter(|line| line.starts_with(' '))
        .filter_map(|line| Some(line.split_once("say(")?.1))
        .any(|mut first| {
            while let Some(rest) = ["(", "uintptr_t)", "void *)"]
                .iter()
                .find_map(|cast| first.strip_prefix(cast))
            {
                first = rest;
            }
            first.starts_with('"')
        })
}

/// A call to a variadic function of the program passes what its format asks
/// for: none without conversions, those past the argument registers on the
/// stack, and no word for the gap before a 64-bit value. Where the format is
/// not known, every argument register may hold one, those for floats too.
#[test]
fn calls_pass_what_the_format_of_a_local_function_asks_for() {
    let program = common::Program::default();
    let scratch = common::scratch("formats");
    let source = scratch.join("formats.c");
    std::fs::write(
        &source,
        "#include <stdarg.h>\nlong long wide;\n\
         __attribute__((noinline)) int sink(const char *f, va_list ap) { return f[0] + va_arg(ap, int); }\n\
         __attribute__((noinline)) int say(const char *fmt, ...) { va_list ap; va_start(ap, fmt); int r = sink(fmt, ap); va_end(ap); return r; }\n\
         int plain(int x) { return say(\"plain\") + 1; }\n\
         int two(int x, int y) { return say(\"%d and %d\", y, x) + 1; }\n\
         int pair(void) { return say(\"%lld\", wide) + 1; }\n\
         int many(int x) { return say(\"%d %d %d %d %d\", x, x + 1, x + 2, x + 3, x + 4) + 1; }\n\
         int passed(const char *f, int x) { return say(f, x) + 1; }\n\
         int lng(unsigned long v) { return say(\"%lu\", v) + 1; }\n",
    )
    .expect("the source is written");
    let mut outcomes = Vec::new();
    for target in TARGETS {
        let flags = [&["-O1"][..], target.fixed].concat();
        let Some(mut binary) = build(target, "formats", &source, &flags, false) else {
            continue;
        };
        let wide: &[&str] = match target.name {
            name if name.contains("64") => &["wide"],
            "arm32" | "thumb" | "riscv32" | "mips32" | "mips32r6" => {
                &["wide[0] | uint64_twide[1] << 32"]
            }
            "powerpc" | "mips32be" => &["wide[1] | uint64_twide[0] << 32"],
            _ => &["wide[0]", "wide[1]"],
        };
        let registers = &["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"][..match target.name {
            // Both on the stack, where nothing shows a further one.
            "i386" => 2,
            "arm32" | "thumb" | "mips32" | "mips32be" | "mips32r6" => 4,
            "x86_64" => 6,
            _ => 8,
        }];
        let floats: &[&str] = match target.name {
            "aarch64" | "powerpc" => &["a8", "a9", "a10", "a11", "a12", "a13", "a14", "a15"],
            _ => &[],
        };
        let mut literal = Ok(());
        for (function, expected) in [
            ("plain", &[][..]),
            ("two", &["a1", "a0"]),
            ("pair", wide),
            ("many", &["a0", "a0 + 1", "a0 + 2", "a0 + 3", "a0 + 4"]),
            ("lng", &["a0"]),
            // The format itself is the first.
            ("passed", &[&registers[1..], floats].concat()),
        ] {
            let code = printed(&program, &mut binary, function);
            let mut right = arguments(&code) == expected;
            if ["plain", "pair"].contains(&function) {
                right &= code.contains(&format!("{function}(void)"));
            }
            outcomes.push((target.name, function, ensure(right, &code)));
            if function != "passed" {
                literal = literal.and(ensure(passes_a_literal(&code), &code));
            }
        }
        outcomes.push((target.name, "literal", literal));
    }
    assert_only_known_fail("formats", outcomes);
}

/// A string passed to a function of an object file prints as a literal however
/// the code holds its address, in a function printed alone and with the others.
#[test]
fn strings_of_an_object_print_as_literals() {
    let program = common::Program::default();
    let scratch = common::scratch("strings");
    let source = scratch.join("strings.c");
    std::fs::write(
        &source,
        "__attribute__((noinline)) int first(const char *s) { return s[0]; }\n\
         int plain(void) { return first(\"plain\") + 1; }\n\
         int other(void) { return first(\"other text\") + 1; }\n",
    )
    .expect("the source is written");
    let pool = |name, mode| Target {
        name,
        flags: mode,
        emulation: "armelf_linux_eabi",
        fixed: FIXED,
    };
    let pools = [
        pool("armv5", &["--target=armv5te-linux-gnueabi", "-marm"]),
        pool("thumbv5", &["--target=armv5te-linux-gnueabi", "-mthumb"]),
    ];
    let mut outcomes = Vec::new();
    let mut builds: Vec<_> = TARGETS
        .iter()
        .chain(&pools)
        .map(|target| (target, target.fixed))
        .collect();
    builds.extend(
        TARGETS
            .iter()
            .chain(&pools)
            .filter(|target| ["i386", "arm32", "thumb", "armv5", "thumbv5"].contains(&target.name))
            .map(|target| (target, &["-fPIC"][..])),
    );
    for (target, model) in builds {
        let flags = [&["-O1"][..], model].concat();
        let Some(mut binary) = build(target, "strings", &source, &flags, false) else {
            continue;
        };
        let addresses = ["plain", "other", "first"].map(|name| binary.find(name).expect(name).addr);
        for (position, (function, passed)) in
            [("plain", "\"plain\")"), ("other", "\"other text\")")]
                .into_iter()
                .enumerate()
        {
            let together = binary
                .decompile_many(&addresses, None)
                .expect("the functions are printed")
                .remove(position)
                .expect(function)
                .code();
            for code in [printed(&program, &mut binary, function), together] {
                outcomes.push((
                    target.name,
                    function,
                    ensure(code.contains(passed), &format!("{model:?}: {code}")),
                ));
            }
        }
    }
    assert_only_known_fail("strings", outcomes);
}

const TWO_WORDS: &str = "\
struct pair { long a, b; };
__attribute__((noinline)) struct pair make(long a, long b) { struct pair r = {a + b, a - b}; return r; }
long use_make(long a, long b) { struct pair r = make(a, b + 1); return r.a * 3 + r.b; }
";

/// A structure of two doublewords comes back in two registers, and the
/// caller reads both.
#[test]
fn both_words_of_a_result_reach_the_caller() {
    let scratch = common::scratch("two-words");
    let source = scratch.join("two_words.c");
    std::fs::write(&source, TWO_WORDS).expect("the source is written");
    let targets: Vec<&Target> = TARGETS
        .iter()
        .filter(|target| target.name.contains("64"))
        .collect();
    let outcomes = common::in_parallel(&targets, |target| {
        let program = common::Program::default();
        let flags = [&["-O2"][..], target.fixed].concat();
        let Some(mut binary) = build(target, "two words", &source, &flags, true) else {
            return Vec::new();
        };
        let code = ["make", "use_make"].map(|name| printed(&program, &mut binary, name));
        let run = check(
            &scratch.join(format!("{}.c", target.name)),
            "",
            &program,
            &code,
            "\
int main(void) {
    static const int32_t values[] = {0, 5, -3, 1000};
    for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) {
        int32_t a = values[i], b = values[j];
        if ((int32_t)use_make(a, b) != (a + b + 1) * 3 + a - b - 1) { printf(\"use_make(%d, %d)\\n\", a, b); return 1; }
    }
    return 0;
}
",
        );
        vec![(target.name, "run", run)]
    });
    assert_only_known_fail("two words", outcomes.concat());
}

/// Every i386 convention returns a 64-bit integer in two registers, and a
/// call through a pointer passes what the convention of its type says.
#[test]
fn i386_conventions_pass_and_return_whole_values() {
    let program = common::Program::default();
    const CONVENTIONS: [&str; 4] = ["cdecl", "stdcall", "fastcall", "thiscall"];
    let target = TARGETS
        .iter()
        .find(|target| target.name == "i386")
        .expect("the i386 target");
    let scratch = common::scratch("i386-conventions");
    let mut outcomes = Vec::new();
    for name in CONVENTIONS {
        let source = scratch.join(format!("{name}.c"));
        std::fs::write(
            &source,
            format!(
                "#define CONVENTION __attribute__(({name}))\n\
                 __attribute__((noinline)) CONVENTION long long sum(long long a, int b) {{ return a * 3 + b; }}\n\
                 long long use_sum(long long v, int n) {{ return sum(v + 1, n - 2) + v; }}\n\
                 int through(CONVENTION int (*p)(int, int), int a, int b) {{ return p(a + 1, b ^ 3) + 1; }}\n"
            ),
        )
        .expect("the source is written");
        let flags = [&["-O2", "-g"][..], target.fixed].concat();
        let Some(mut binary) = build(target, "i386 conventions", &source, &flags, true) else {
            return;
        };
        let code = ["sum", "use_sum"].map(|name| printed(&program, &mut binary, name));
        let run = check(
            &scratch.join(format!("{name}.printed.c")),
            "",
            &program,
            &code,
            "\
int main(void) {
    static const int64_t values[] = {0, 1, -1, INT64_C(0x123456789), INT64_C(-0x500000000)};
    for (int i = 0; i < 5; i++) for (int n = -5; n < 9; n += 7) {
        int64_t v = values[i];
        if ((int64_t)use_sum(v, n) != (v + 1) * 3 + n - 2 + v) { printf(\"use_sum(%lld, %d)\\n\", (long long)v, n); return 1; }
    }
    return 0;
}
",
        );
        let through = printed(&program, &mut binary, "through");
        let passed = ensure(
            !through.contains("unknown call arguments") && through.contains("^ 0x3"),
            &through,
        );
        let [wide, pointer] = match name {
            "cdecl" => ["cdecl result", "cdecl pointer"],
            "stdcall" => ["stdcall result", "stdcall pointer"],
            "fastcall" => ["fastcall result", "fastcall pointer"],
            _ => ["thiscall result", "thiscall pointer"],
        };
        outcomes.extend([(target.name, wide, run), (target.name, pointer, passed)]);
    }
    assert_only_known_fail("i386 conventions", outcomes);
}

/// Unoptimized code may keep a constant it passes on in the frame as well,
/// for a later call: the register still holds the argument.
#[test]
fn an_argument_also_spilled_to_the_frame_is_passed() {
    let scratch = common::scratch("spilled");
    let source = scratch.join("spilled.c");
    std::fs::write(
        &source,
        "int fill(int *p, int n);\n\
         int two(int *p, int *q) { fill(p, 1); fill(q, 1); return *p; }\n",
    )
    .expect("the source is written");
    let outcomes = common::in_parallel(TARGETS, |target| {
        let program = common::Program::default();
        let flags = [&["-O0"][..], target.fixed].concat();
        let Some(mut binary) = build(target, "spilled", &source, &flags, false) else {
            return Vec::new();
        };
        let code = printed(&program, &mut binary, "two");
        let calls = code.matches(", 1);").count();
        vec![(target.name, "calls", ensure(calls == 2, &code))]
    });
    assert_only_known_fail("spilled", outcomes.concat());
}

/// Each floating-point conversion of a library function's format has an
/// argument, in whichever registers the convention passes it.
#[test]
fn a_format_passes_its_floating_point_arguments() {
    let scratch = common::scratch("float-formats");
    let source = scratch.join("float_formats.c");
    std::fs::write(
        &source,
        "int printf(const char *, ...);\n\
         int mixed(double d, int n) { return printf(\"%d %f\\n\", n, d) + 1; }\n\
         int floats(double a, double b) { return printf(\"%g %g\\n\", b, a) + 1; }\n",
    )
    .expect("the source is written");
    let outcomes = common::in_parallel(TARGETS, |target| {
        let program = common::Program::default();
        let flags = [&["-O2"][..], target.fixed].concat();
        let Some(mut binary) = build(target, "float formats", &source, &flags, false) else {
            return Vec::new();
        };
        ["mixed", "floats"]
            .map(|name| {
                let code = printed(&program, &mut binary, name);
                // The format and one argument for each conversion.
                let passed = code
                    .lines()
                    .find_map(|line| line.split_once("printf("))
                    .is_some_and(|(_, call)| call.matches(", ").count() == 2);
                let passed = ensure(passed, &code);
                (target.name, name, passed)
            })
            .to_vec()
    });
    assert_only_known_fail("float formats", outcomes.concat());
}

/// Arguments on the stack come after every argument register, those the
/// function leaves unread as well.
#[test]
fn stack_arguments_follow_unread_registers() {
    let scratch = common::scratch("unread-registers");
    let source = scratch.join("unread.c");
    std::fs::write(
        &source,
        "__attribute__((noinline)) int last(int a, int b, int c, int d, int e, int f,\n\
         int g, int h, int i, int j) { return a + i * 3 + j; }\n\
         int call(int x) { return last(x, 2, 3, 4, 5, 6, 7, 8, 9, 10) + 1; }\n",
    )
    .expect("the source is written");
    let outcomes = common::in_parallel(TARGETS, |target| {
        let program = common::Program::default();
        let flags = [&["-O2"][..], target.fixed].concat();
        let Some(mut binary) = build(target, "unread registers", &source, &flags, false) else {
            return Vec::new();
        };
        let code = ["last", "call"].map(|name| printed(&program, &mut binary, name));
        let run = check(
            &scratch.join(format!("{}.c", target.name)),
            "",
            &program,
            &code,
            "int main(void) { return (int32_t)call(5) == 43 ? 0 : 1; }\n",
        );
        let mut outcomes = vec![(target.name, "run", run)];
        let passed = code[1]
            .lines()
            .filter(|line| !line.contains("last();"))
            .find_map(|line| line.split_once("last("))
            .is_some_and(|(_, call)| call.matches(", ").count() == 9);
        outcomes.push((target.name, "call", ensure(passed, &code[1])));
        outcomes
    });
    assert_only_known_fail("unread registers", outcomes.concat());
}

/// A structure passed by value, and one that comes after every argument register.
#[test]
fn a_call_passes_a_structure_as_the_definition_takes_it() {
    let scratch = common::scratch("structures");
    let source = scratch.join("structures.c");
    std::fs::write(
        &source,
        "struct four { long x, y, z, w; };\n\
         struct two { long x, y; };\n\
         __attribute__((noinline)) int four(int a, struct four s) {\n\
         return a + (int)s.z * 3 + (int)s.w; }\n\
         __attribute__((noinline)) int two(int a, int b, int c, int d, int e, int f,\n\
         int g, int h, struct two s) { return a + h + (int)s.x * 3 + (int)s.y; }\n\
         int call_four(int x) { struct four s = {x + 2, x + 3, x + 4, x + 5}; return four(x, s) + 1; }\n\
         int call_two(int x) { struct two s = {x + 4, x + 5};\n\
         return two(x, 2, 3, 4, 5, 6, 7, 8, s) + 1; }\n",
    )
    .expect("the source is written");
    let outcomes = common::in_parallel(TARGETS, |target| {
        let program = common::Program::default();
        let flags = [&["-O2"][..], target.fixed].concat();
        let Some(mut binary) = build(target, "structures", &source, &flags, false) else {
            return Vec::new();
        };
        [("four", "call_four", 43), ("two", "call_two", 51)]
            .map(|(callee, caller, result)| {
                let code = [callee, caller].map(|name| printed(&program, &mut binary, name));
                let run = check(
                    &scratch.join(format!("{callee}.{}.c", target.name)),
                    "",
                    &program,
                    &code,
                    &format!(
                        "int main(void) {{ return (int32_t){caller}(5) == {result} ? 0 : 1; }}\n"
                    ),
                );
                (target.name, callee, run)
            })
            .to_vec()
    });
    assert_only_known_fail("structures", outcomes.concat());
}

/// A call passes every argument its callee declares, also those the body
/// never reads: what the caller sets, or its own parameter.
/// Another definition may replace a weak one, so the compiler sets them all.
#[test]
fn a_call_passes_declared_arguments_the_callee_never_reads() {
    const SOURCE: &str = "\
__attribute__((weak)) int trailing(int *p, int size) { return *p + 1; }
__attribute__((weak)) int middle(int *p, int unused, int k) { return *p + k; }
__attribute__((weak)) int all(int *p, long q) { return 7; }
__attribute__((weak)) int many(int a, int b, int c, int d, int e, int f, int g, int h, int i, int j) { return a + i; }
int sets(int *p) { return trailing(p, 8) + middle(p, 5, 3); }
int hands_on(int *p, int n) { return trailing(p, n) * 3; }
int fills(int x) { return many(x, 2, 3, 4, 5, 6, 7, 8, 9, 10) + 1; }
int none(int *p, long q) { return all(p, q) + 1; }
";
    let scratch = common::scratch("declared");
    let source = scratch.join("declared.c");
    std::fs::write(&source, SOURCE).expect("the source is written");
    let outcomes = common::in_parallel(TARGETS, |target| {
        let program = common::Program::default();
        let flags = [&["-O2", "-g"][..], target.fixed].concat();
        let Some(mut binary) = build(target, "declared", &source, &flags, true) else {
            return Vec::new();
        };
        [
            (
                "sets",
                &[("trailing", 2, ", 8)"), ("middle", 3, ", 5, 3)")][..],
            ),
            ("hands_on", &[("trailing", 2, ")")]),
            ("fills", &[("many", 10, ")")]),
            ("none", &[("all", 2, ")")]),
        ]
        .map(|(name, calls)| {
            let code = printed(&program, &mut binary, name);
            let passed = calls.iter().all(|(callee, count, last)| {
                code.lines()
                    .filter(|line| line.starts_with(' '))
                    .find_map(|line| line.split_once(&format!("{callee}(")))
                    .is_some_and(|(_, passed)| {
                        passed.split(", ").count() >= *count && passed.contains(last)
                    })
            });
            (target.name, name, ensure(passed, &code))
        })
        .to_vec()
    });
    assert_only_known_fail("declared", outcomes.concat());
}

/// A caller clears the upper half of an argument its callee reads whole; no
/// declaration converts it where the callee is defined later.
#[test]
fn an_unsigned_argument_read_whole_keeps_its_cleared_upper_half() {
    const SOURCE: &str = "\
#include <stdint.h>
__attribute__((weak)) uint64_t top(const char *n, uint64_t v) { return (v >> 24) ^ (uint64_t)n[0]; }
uint64_t check(const uint64_t *p, uint64_t given) {
    uint32_t length = (uint32_t)given;
    if (length >= 132 && p[1] >= length) return 1;
    return top((const char *)p, length);
}
__attribute__((weak)) uint32_t low(uint32_t v) { return v * 3 + 1; }
uint32_t passes(uint32_t a) { return low(a + 2); }
";
    let scratch = common::scratch("whole-argument");
    let source = scratch.join("whole.c");
    std::fs::write(&source, SOURCE).expect("the source is written");
    let targets: Vec<_> = TARGETS
        .iter()
        .filter(|target| {
            ["x86_64", "aarch64", "mips64", "powerpc64", "riscv64"].contains(&target.name)
        })
        .collect();
    assert_eq!(targets.len(), 5);
    let outcomes = common::in_parallel(&targets, |target| {
        let program = common::Program::default();
        let flags = [&["-O2"][..], target.fixed].concat();
        let Some(mut binary) = build(target, "whole argument", &source, &flags, true) else {
            return Vec::new();
        };
        let code = ["check", "top"].map(|name| printed(&program, &mut binary, name));
        let run = check(
            &scratch.join(format!("{}.c", target.name)),
            "",
            &program,
            &code,
            "\
int main(void) {
    uint64_t p[2] = {5, 0};
    return check(p, UINT64_C(0x1200000000000090)) != 5;
}
",
        );
        let passes = printed(&program, &mut binary, "passes");
        let plain = ensure(!passes.contains("(uint64_t)"), &passes);
        vec![(target.name, "run", run), (target.name, "narrow", plain)]
    });
    assert_only_known_fail("whole argument", outcomes.concat());
}

/// An address chosen between two locals is that of the local, for a call, a
/// read and a write through it.
#[test]
fn an_address_chosen_between_locals_names_them() {
    const SOURCE: &str = "\
__attribute__((weak)) void start(int *p, int n) { p[0] = n; p[1] = n + 1; p[2] = n + 2; p[3] = n + 3; }
__attribute__((weak)) int ends(const int *p) { return p[0] + p[3] * 10; }
int passes(int c) { int a[4], b[4]; start(a, 1); start(b, 50); return ends(c ? a : b); }
int reads(int c) { int a[4], b[4]; start(a, 1); start(b, 50); return (c ? a : b)[2] + a[0]; }
int stores(int c, int v) {
    int a[4], b[4];
    start(a, 1); start(b, 50);
    (c ? a : b)[1] = v;
    return ends(a) + ends(b) + a[1] * 3 + b[1];
}
";
    const NAMES: [&str; 5] = ["start", "ends", "passes", "reads", "stores"];
    let scratch = common::scratch("chosen-address");
    let source = scratch.join("chosen.c");
    std::fs::write(&source, SOURCE).expect("the source is written");
    let outcomes = common::in_parallel(TARGETS, |target| {
        let program = common::Program::default();
        let flags = [&["-O2"][..], target.fixed].concat();
        let Some(mut binary) = build(target, "chosen address", &source, &flags, true) else {
            return Vec::new();
        };
        let code = NAMES.map(|name| printed(&program, &mut binary, name));
        let all = code.concat();
        let mut outcomes = vec![(
            target.name,
            "named",
            ensure(!all.contains("vlk_entry_stack_pointer"), &all),
        )];
        if ["x86_64", "aarch64", "mips64", "powerpc64", "riscv64"].contains(&target.name) {
            let run = check(
                &scratch.join(format!("{}.c", target.name)),
                // Each function is printed with structures of its own.
                "\
#pragma clang diagnostic ignored \"-Wincompatible-pointer-types\"
#pragma clang diagnostic ignored \"-Wint-conversion\"
",
                &program,
                &code,
                "\
int main(void) {
    return passes(1) != 41 || passes(0) != 580 || reads(1) != 4 || reads(0) != 53
        || stores(1, 7) != 693 || stores(0, 7) != 634;
}
",
            );
            outcomes.push((target.name, "run", run));
        }
        outcomes
    });
    assert_only_known_fail("chosen address", outcomes.concat());
}

/// A function called through a pointer returns two words in two registers.
#[test]
fn a_call_through_a_pointer_returns_both_words() {
    const SOURCE: &str = "\
struct two { long long first, second; };
long long chosen(struct two (*f)(long long), long long x) {
    struct two t = f(x);
    return t.first == 1 ? t.second - x : 0;
}
__attribute__((noinline)) struct two passed(struct two (**f)(long long), long long x) {
    struct two t = f[1](x);
    t.second += x;
    return t;
}
long long both(struct two (**f)(long long), long long x) {
    struct two t = passed(f, x);
    return t.first * 100 + t.second;
}
struct two uncalled(struct two (**f)(long long), long long x) {
    struct two t = f[2](x);
    t.second -= x;
    return t;
}
";
    const CALLEE: &str = "\
struct two { int64_t first, second; };
static struct two callee(int64_t x) { return (struct two){ x & 1, x * 5 }; }
";
    let scratch = common::scratch("two-words-through-a-pointer");
    let source = scratch.join("two.c");
    std::fs::write(&source, SOURCE).expect("the source is written");
    let targets: Vec<&Target> = TARGETS
        .iter()
        .filter(|target| {
            ["x86_64", "aarch64", "mips64", "powerpc64", "riscv64"].contains(&target.name)
        })
        .collect();
    let outcomes = common::in_parallel(&targets, |target| {
        let program = common::Program::default();
        let Some(mut binary) = build(
            target,
            "two words through a pointer",
            &source,
            &["-O2"],
            true,
        ) else {
            return Vec::new();
        };
        let mut run = |case: &'static str, names: &[&str], main: &str| {
            let code: Vec<String> = names
                .iter()
                .map(|name| printed(&program, &mut binary, name))
                .collect();
            let path = scratch.join(format!("{}.{case}.c", target.name));
            let outcome = check(&path, "", &program, &code, &format!("{CALLEE}{main}"));
            (target.name, case, outcome)
        };
        let called = run(
            "called",
            &["chosen", "passed", "both"],
            "\
int main(void) {
    uint64_t table[2] = {0, (uint64_t)(uintptr_t)callee};
    int64_t (*f)() = (int64_t (*)())(void *)chosen;
    int64_t (*g)() = (int64_t (*)())(void *)both;
    return f(callee, (int64_t)7) != 28 || f(callee, (int64_t)8) != 0
        || g(table, (int64_t)7) != 142 || g(table, (int64_t)8) != 48;
}
",
        );
        let uncalled = run(
            "uncalled",
            &["uncalled"],
            "\
int main(void) {
    uint64_t table[3] = {0, 0, (uint64_t)(uintptr_t)callee};
    struct two (*f)() = (struct two (*)())(void *)uncalled;
    struct two t = f(table, (int64_t)7);
    return t.first != 1 || t.second != 28;
}
",
        );
        vec![called, uncalled]
    });
    assert_only_known_fail("two words through a pointer", outcomes.concat());
}

const CASES: &str = "\
int guarded(int x, int a, int b) {
    int state = b;
    if (a != 5) {
        switch (x & 7) {
        case 0: a = 5; break;
        case 6: x = a; break;
        case 3: b = 1; break;
        case 4: a *= 9; break;
        default: b ^= 4;
        }
        state += 3;
    }
    return (x + state) ^ (a * 5 + b);
}
int falling(int x, int a, int b) {
    if ((a & 2 ? 41143 : b) != -2147483647) {
        switch ((signed char)x & 7) {
        case 0: b = 5;
        case 6: x = b * 3;
        case 3: a = 7; break;
        case 4: a *= 9; break;
        default: b ^= 4;
        }
        a++;
    }
    return x ^ (a * 5 + b);
}
int alone(int x, int a, int b) {
    switch (x & 7) {
    case 0: a = 5; break;
    case 6: x = a; break;
    case 3: b = 1; break;
    case 4: a *= 9; break;
    default: b ^= 4;
    }
    return x ^ (a * 5 + b);
}
int below(int x, int a, int b) {
    switch (x) {
    case -6: a ^= 3; break;
    case -5: a *= 99; break;
    case -4: b = a - 7; break;
    case -3: a += b; break;
    case -2: b--; break;
    case -1: a /= 12; break;
    case 1: b = a & 77; break;
    }
    return a * 5 + b;
}
int computed(int x, int a, int b) {
    switch (x * 3 + a) {
    case -6: a ^= 3; break;
    case -5: a *= 99; break;
    case -4: b = a - 7; break;
    case -3: a += b; break;
    case -2: b--; break;
    case -1: a /= 12; break;
    case 1: b = a & 77; break;
    }
    return a * 5 + b;
}
";

/// A check narrower than a register names its cases at its own width,
/// whichever value the table is then indexed by.
#[test]
fn cases_are_compared_at_the_width_of_the_check() {
    const NAMES: [&str; 5] = ["guarded", "falling", "alone", "below", "computed"];
    const OPTIMIZED: [&str; 5] = [
        "guarded -O1",
        "falling -O1",
        "alone -O1",
        "below -O1",
        "computed -O1",
    ];
    const MACOS: Target = Target {
        name: "x86_64-macos",
        flags: &["--target=x86_64-apple-macos"],
        emulation: "",
        fixed: &[],
    };
    const I386_PIC: Target = Target {
        name: "i386-pic",
        flags: &["--target=i386-linux-gnu", "-fPIC"],
        emulation: "elf_i386",
        fixed: &[],
    };
    let levels: Vec<(&Target, &'static str)> = TARGETS
        .iter()
        .chain([&MACOS, &I386_PIC])
        .flat_map(|target| ["-O0", "-O1"].map(|level| (target, level)))
        .collect();
    let scratch = common::scratch("cases");
    let outcomes = common::in_parallel(&levels, |(target, level)| {
        let program = common::Program::default();
        let source = scratch.join(format!("{}{level}.c", target.name));
        std::fs::write(&source, CASES).expect("the source is written");
        let linked = !target.emulation.is_empty();
        // This processor's code jumps by a move to the program counter.
        let processor: &[&str] = match target.name {
            "arm32" => &["-mcpu=cortex-a15"],
            _ => &[],
        };
        let flags = [target.fixed, processor, &[*level]].concat();
        let Some(mut binary) = build(target, "cases", &source, &flags, linked) else {
            return Vec::new();
        };
        let rename: String = NAMES
            .iter()
            .map(|name| format!("#define {name} source_{name}\n"))
            .collect();
        let restore: String = NAMES
            .iter()
            .map(|name| format!("#undef {name}\n"))
            .collect();
        NAMES
            .iter()
            .zip(OPTIMIZED)
            .map(|(name, optimized)| {
                let case = if *level == "-O0" { name } else { optimized };
                let run = check(
                    &scratch.join(format!("{}{level}.{name}.printed.c", target.name)),
                    &format!("{rename}{CASES}{restore}"),
                    &program,
                    &[printed(&program, &mut binary, name)],
                    &format!(
                        "\
int main(void) {{
    for (int x = -20; x < 20; x++) for (int y = -9; y < 9; y++) {{
        if ((int){name}(x, y * 7, y + 1) != source_{name}(x, y * 7, y + 1)) {{ printf(\"%d %d\\n\", x, y); return 1; }}
    }}
    return 0;
}}
"
                    ),
                );
                (target.name, case, run)
            })
            .collect()
    });
    assert_only_known_fail("cases", outcomes.concat());
}

/// A parameter changed by a value computed from it goes through two slots of
/// unoptimized code that are stored from each other.
#[test]
fn a_parameter_changed_through_a_second_slot_is_decompiled() {
    const SOURCE: &str = "\
long long changed(long long x) { x = x + x % ((x & 7) + 1); return x; }
long long twice(long long x, long long y) { x = x + x / (y | 1); x = x - x % 7; return x; }
";
    const NAMES: [&str; 2] = ["changed", "twice"];
    let scratch = common::scratch("changed");
    let source = scratch.join("changed.c");
    std::fs::write(&source, SOURCE).expect("the source is written");
    let targets: Vec<&Target> = TARGETS
        .iter()
        .filter(|target| ["x86_64", "aarch64", "riscv64"].contains(&target.name))
        .collect();
    let outcomes = common::in_parallel(&targets, |target| {
        let program = common::Program::default();
        let Some(mut binary) = build(target, "changed", &source, &["-O0"], true) else {
            return Vec::new();
        };
        let run = check(
            &scratch.join(format!("{}.printed.c", target.name)),
            "",
            &program,
            &NAMES.map(|name| printed(&program, &mut binary, name)),
            "\
int main(void) {
    for (long long x = -50; x < 50; x++) {
        long long y = x * 3, z = x + x / (y | 1);
        if ((int64_t)changed(x) != x + x % ((x & 7) + 1)) return 1;
        if ((int64_t)twice(x, y) != z - z % 7) return 2;
    }
    return 0;
}
",
        );
        vec![(target.name, "run", run)]
    });
    assert_only_known_fail("changed", outcomes.concat());
}

const FURTHER: &str = "\
#include <stdarg.h>
#define NOINLINE __attribute__((noinline))
NOINLINE int total(int n, ...) { va_list ap; va_start(ap, n); unsigned t = n; for (int i = 0; i < n; i++) t = t * 3 + va_arg(ap, int); va_end(ap); return t; }
NOINLINE double dsum(int n, ...) { va_list ap; va_start(ap, n); double t = n; for (int i = 0; i < n; i++) t = t * 2 + va_arg(ap, double); va_end(ap); return t; }
NOINLINE double mix(int n, ...) { va_list ap; va_start(ap, n); double t = n; for (int i = 0; i < n; i++) { t = t * 2 + va_arg(ap, int); t = t * 2 + va_arg(ap, double); } va_end(ap); return t; }
";

const FURTHER_CALLS: &str = "\
int none(int x) { return total(0) + x; }
int few(int x) { return total(2, x, 7) + 1; }
int many(int x) { return total(9, x, 2, 3, 4, 5, 6, 7, 8, x + 9) + 1; }
double dnone(double x) { return dsum(0) + x; }
double dfew(double x) { return dsum(2, x, 2.5) + 1; }
double dmany(double x) { return dsum(10, x, 1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5, x + 1) + 1; }
double mfew(int a, double x) { return mix(1, a, x) + 1; }
double mmany(int a, double x) { return mix(5, a, x, 2, 2.5, 3, 3.5, 4, 4.5, a + 1, x + 1) + 1; }
";

/// Where a convention's variadic functions find their arguments.
#[derive(Clone, Copy, PartialEq)]
enum Finds {
    /// Integers and doubles in registers of their own.
    Apart,
    /// Every argument in the next place of 64 bits.
    Places,
    /// Doubles in two words, which may print as one argument or as two.
    Words,
}

/// Whether `line` of printed code declares `callee`.
fn declares(line: &str, callee: &str) -> bool {
    !line.starts_with(' ') && line.ends_with(';') && line.contains(&format!(" {callee}("))
}

/// The arguments of the first call of `callee` in `code`.
fn call_of<'a>(code: &'a str, callee: &str) -> &'a str {
    let call = code
        .lines()
        .filter(|line| !declares(line, callee))
        .find_map(|line| line.split_once(&format!("{callee}(")));
    let Some((_, rest)) = call else {
        return "";
    };
    let mut depth = 1;
    let end = rest.find(|character| {
        depth += match character {
            '(' => 1,
            ')' => -1,
            _ => 0,
        };
        depth == 0
    });
    &rest[..end.unwrap_or(rest.len())]
}

/// `call` with each argument that is a variable of `code` as what it is set
/// to.
fn spelled_out(code: &str, call: &str) -> String {
    let value = |name: &str| {
        code.lines().find_map(|line| {
            let (variable, value) = line.trim().strip_suffix(';')?.split_once(" = ")?;
            (variable == name).then_some(value)
        })
    };
    let arguments = call.split(", ").map(|mut argument| {
        // One variable may be set to another.
        for _ in 0..3 {
            argument = value(argument).unwrap_or(argument);
        }
        argument
    });
    arguments.collect::<Vec<_>>().join(", ")
}

/// How many commas of `call` stand between its arguments.
fn commas(call: &str) -> usize {
    let mut depth = 0;
    call.bytes()
        .filter(|byte| {
            depth += match byte {
                b'(' | b'{' => 1,
                b')' | b'}' => -1,
                _ => 0,
            };
            depth == 0 && *byte == b','
        })
        .count()
}

/// Calls of a variadic function of the program pass no, few and many further
/// arguments, integers, doubles and both, in registers and on the stack.
#[test]
fn calls_pass_every_further_argument() {
    const MORE: [Target; 2] = [
        Target {
            name: "windows64",
            flags: &["--target=x86_64-pc-windows-msvc"],
            emulation: "",
            fixed: &[],
        },
        Target {
            name: "apple64",
            flags: &["--target=arm64-apple-macos"],
            emulation: "",
            fixed: &[],
        },
    ];
    const CALLS: [([&str; 2], &str, &str); 8] = [
        (["none", "none -O2"], "total", "x"),
        (["few", "few -O2"], "total", "x"),
        (["many", "many -O2"], "total", "x"),
        (["dnone", "dnone -O2"], "dsum", "y"),
        (["dfew", "dfew -O2"], "dsum", "y"),
        (["dmany", "dmany -O2"], "dsum", "y"),
        (["mfew", "mfew -O2"], "mix", "x, y"),
        (["mmany", "mmany -O2"], "mix", "x, y"),
    ];
    let builds: Vec<(&Target, &str)> = TARGETS
        .iter()
        .chain(&MORE)
        .flat_map(|target| ["-O0", "-O2"].map(|level| (target, level)))
        .collect();
    let scratch = common::scratch("further");
    let outcomes = common::in_parallel(&builds, |(target, level)| {
        let program = common::Program::default();
        let source = scratch.join(format!("{}{level}.c", target.name));
        std::fs::write(&source, format!("{FURTHER}{FURTHER_CALLS}"))
            .expect("the source is written");
        let Some(mut binary) = build(target, "further", &source, &[level], false) else {
            return Vec::new();
        };
        let finds = match target.name {
            "x86_64" | "aarch64" | "powerpc" => Finds::Apart,
            "i386" | "arm32" | "thumb" | "mips32" | "mips32be" | "mips32r6" | "riscv32" => {
                Finds::Words
            }
            _ => Finds::Places,
        };
        let apple = cfg!(all(target_vendor = "apple", target_arch = "aarch64"));
        CALLS
            .map(|([name, optimized], callee, arguments)| {
                let case = if *level == "-O0" { name } else { optimized };
                let code = printed(&program, &mut binary, name);
                let count = match (name, finds) {
                    ("few", _) | ("mfew", Finds::Places) => Some(3),
                    ("many", Finds::Apart | Finds::Places) => Some(10),
                    ("dmany" | "mmany", Finds::Places) => Some(11),
                    _ => None,
                };
                // The last argument, and the high words of the constants
                // before it.
                let shown: &[&str] = match (name, finds) {
                    ("many", _) => &["+ 9"],
                    ("dmany", Finds::Words) if target.name != "i386" => &[
                        "0x3ff8", "0x4004", "0x400c", "0x4012", "0x4016", "0x401a", "0x401e",
                        "0x4021", "+ 1.0",
                    ],
                    ("dmany" | "mmany", Finds::Words) => &["+ 1.0"],
                    _ => &[],
                };
                let call = call_of(&code, callee);
                let spelled = spelled_out(&code, call);
                let mut rest = Some(spelled.as_str());
                for shown in shown {
                    rest = rest
                        .and_then(|rest| rest.split_once(shown))
                        .map(|(_, rest)| rest);
                }
                let counted = ensure(
                    rest.is_some() && count.is_none_or(|count| commas(call) + 1 == count),
                    &code,
                );
                // The printed order of integers and doubles is lost where
                // they are found apart, and matters where they are not; the
                // bits of a double stand for it only where every argument
                // takes a place of 64 bits.
                let runs = match (callee, finds) {
                    ("total", _) => true,
                    ("dsum", Finds::Apart) => true,
                    (_, Finds::Apart) => !apple,
                    (_, Finds::Places) => apple,
                    (_, Finds::Words) => false,
                };
                let result = if callee == "total" { "int" } else { "double" };
                let ran = if runs {
                    // The callee's own definition stands for its declaration.
                    let calls: String = code
                        .lines()
                        .filter(|line| !declares(line, callee))
                        .map(|line| format!("{line}\n"))
                        .collect();
                    check(
                        &scratch.join(format!("{}{level}.{name}.printed.c", target.name)),
                        &format!(
                            "{FURTHER}#define {name} source_{name}\n{FURTHER_CALLS}#undef {name}\n"
                        ),
                        &program,
                        &[calls],
                        &format!(
                            "\
int main(void) {{
    static const int integers[] = {{0, 1, -3, 1000}};
    static const double floats[] = {{0.0, 1.5, -2.25, 1024.125}};
    // A caller that sets no further argument may hand on its own. The
    // compiler must not see that those are more than it gets here.
    {result} (*volatile printed)() = ({result} (*)()){name};
    for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) {{
        int x = integers[i];
        double y = floats[j];
        (void)x, (void)y;
        if (printed({arguments}) != source_{name}({arguments})) {{ printf(\"%d %g\\n\", x, y); return 1; }}
    }}
    return 0;
}}
"
                        ),
                    )
                } else {
                    Ok(())
                };
                (target.name, case, counted.and(ran))
            })
            .to_vec()
    });
    assert_only_known_fail("further", outcomes.concat());
}
