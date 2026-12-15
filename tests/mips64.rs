mod common;

use rustc_hash::FxHashSet;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::process::Command;

use vlk::eval;
use vlk::ir::Stmt;
use vlk::service::Binary;
use vlk::target::Isa;

const HEADER: &str = "#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n#include <stdio.h>\n#include <math.h>\n#include <string.h>\n#include <stdlib.h>\n";

/// v0, v1, a0 to a7, t0 to t3, t8, t9, at, ra, HI and LO.
const CLOBBERED: [u16; 20] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24, 30, 31, 32,
];
const ARGUMENTS: [u16; 8] = [2, 3, 4, 5, 6, 7, 8, 9];
const SP: u16 = 28;
const RA: u16 = 30;

/// Both byte orders: the directories of the little- and big-endian fixtures.
const DIRECTORIES: [&str; 2] = ["mips64", "mips64be"];

fn fixtures() -> Vec<std::path::PathBuf> {
    common::fixtures()
        .into_iter()
        .filter(|path| path.starts_with("mips64") || path.starts_with("mips64be"))
        .collect()
}

#[test]
fn every_mips64_fixture_function_has_valid_c_syntax() {
    let fixtures = fixtures();
    assert_eq!(fixtures.len(), 168);
    let scratch = common::root().join("target/mips64-syntax");
    std::fs::create_dir_all(&scratch).unwrap();
    let mut results = String::new();
    let mut failures = Vec::new();
    for fixture in fixtures {
        let mut binary = Binary::open(&common::fixtures_dir().join(&fixture)).unwrap();
        assert_eq!(binary.image().isa, Isa::Mips64);
        let functions: Vec<_> = binary.image().functions.values().cloned().collect();
        assert!(!functions.is_empty(), "{}", fixture.display());
        let mut complete = 0;
        let mut lifted = 0;
        let mut compiled = 0;
        for function in &functions {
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
            // A register a callee saves and restores holds its value
            // after the call: nothing read is left without one.
            assert!(
                !rendered.contains("/* undefined */"),
                "{}\n{rendered}",
                fixture.display()
            );
            let symbols = vlk::render::callee_names(binary.program());
            let imported =
                |address: &u64| {
                    binary.image().functions.get(address).is_some_and(|callee| {
                        callee.sources.contains(&vlk::loader::NameSource::Plt)
                    })
                };
            let mut callees: BTreeSet<_> = symbols
                .functions
                .iter()
                .filter(|(address, _)| **address != function.addr && !imported(address))
                .map(|(_, name)| name.clone())
                .collect();
            for stmt in blocks.iter().flat_map(|block| &block.stmts) {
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
    let difference =
        common::check_expected(&common::root().join("tests/golden/mips64.txt"), &results);
    assert!(
        failures.is_empty(),
        "{} syntax failures; see target/mips64-syntax/failures.txt",
        failures.len()
    );
    assert!(difference.is_none(), "{}", difference.unwrap_or_default());
}

/// Compiles `source` at two optimization levels and runs each; the program
/// returns zero when every check in it holds.
fn compile_and_run(source: &std::path::Path, context: &str) {
    for level in ["-O0", "-O2"] {
        let executable = source.with_extension(level.trim_start_matches('-'));
        let output = Command::new("clang")
            .args([
                "-fwrapv",
                "-fno-strict-aliasing",
                "-Werror=implicit-function-declaration",
                level,
            ])
            .arg(source)
            .arg("-o")
            .arg(&executable)
            .output()
            .expect("running the C compiler");
        assert!(
            output.status.success(),
            "{context}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            Command::new(&executable)
                .status()
                .expect("running the compiled checks")
                .success(),
            "{context} {level}"
        );
    }
}

/// A 32-bit argument is passed sign-extended to 64 bits.
fn word(value: u32) -> u64 {
    value as i32 as i64 as u64
}

#[test]
fn mips64_arithmetic_matches_independent_oracles_and_printed_c() {
    let scratch = common::root().join("target/mips64-semantics");
    std::fs::create_dir_all(&scratch).unwrap();
    for directory in DIRECTORIES {
        for case in ["l0_arith", "l1_branch"] {
            for variant in ["O0", "O2", "O2.nodebug"] {
                let path = common::fixtures_dir().join(format!("{directory}/{case}.{variant}.elf"));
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
                                (2, word(a)),
                                (3, word(b)),
                                (4, 5),
                                (SP, eval::stack_top(Isa::Mips64)),
                                (RA, 0x200000),
                            ];
                            let setup = eval::Setup {
                                seed: 0,
                                convention: eval::Convention {
                                    arguments: &ARGUMENTS,
                                    clobbered: &CLOBBERED,
                                },
                                registers: &registers,
                                memory: &[],
                                step_limit: 1000,
                            };
                            let outcome = eval::run(&ir, &setup);
                            // The result is a word, sign-extended like every word result.
                            assert!(
                                matches!(outcome, eval::Outcome::Return { value, .. } if value == word(expected)),
                                "{directory} {variant} {name}({a}, {b}): {outcome:?}\n{}",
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
                let source = scratch.join(format!("{directory}.{case}.{variant}.c"));
                std::fs::write(&source, format!("{HEADER}{}", vlk::render::combine(&code)))
                    .unwrap();
                compile_and_run(&source, &format!("{directory} {case} {variant}"));
            }
        }
    }
}

/// The ninth argument of `sum9` is the first on the stack: eight go in
/// registers, and each one past them takes a doubleword from the stack
/// pointer up.
#[test]
fn mips64_stack_arguments_match_the_interpreter_and_printed_c() {
    let scratch = common::root().join("target/mips64-stack");
    std::fs::create_dir_all(&scratch).unwrap();
    for directory in DIRECTORIES {
        for variant in ["O0", "O2", "O2.nodebug"] {
            let mut binary = Binary::open(
                &common::fixtures_dir().join(format!("{directory}/calls.{variant}.elf")),
            )
            .unwrap();
            let function = binary.find("sum9").unwrap().clone();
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
            for a in [0u64, 7, 0x7fff_ffff_ffff_ffff, u64::MAX] {
                let values = [a, 2, 3, 5, 7, 11, 13, 17, 0x1_0000_0019];
                let expected = values
                    .iter()
                    .fold(0u64, |sum, value| sum.wrapping_add(*value));
                let top = eval::stack_top(Isa::Mips64);
                let mut registers: Vec<(u16, u64)> =
                    ARGUMENTS.iter().copied().zip(values).collect();
                registers.extend([(SP, top), (RA, 0x200000)]);
                let memory = [(top, values[8])];
                let setup = eval::Setup {
                    seed: 0,
                    convention: eval::Convention {
                        arguments: &ARGUMENTS,
                        clobbered: &CLOBBERED,
                    },
                    registers: &registers,
                    memory: &memory,
                    step_limit: 400,
                };
                assert!(
                    matches!(eval::run(&ir, &setup), eval::Outcome::Return { value, .. } if value == expected),
                    "{directory} {variant}\n{}",
                    ir.render()
                );
                writeln!(
                    assertions,
                    "if ((uint64_t)sum9({a}u, 2, 3, 5, 7, 11, 13, 17, 0x100000019) != {expected}u) return 1;"
                )
                .unwrap();
            }
            let source = scratch.join(format!("{directory}.{variant}.c"));
            std::fs::write(
                &source,
                format!("{HEADER}{code}\nint main(void) {{ {assertions} return 0; }}"),
            )
            .unwrap();
            compile_and_run(&source, &format!("{directory} {variant}"));
        }
    }
}

const NAMES: [&str; 32] = [
    "zero", "at", "v0", "v1", "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7", "t0", "t1", "t2",
    "t3", "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "t8", "t9", "k0", "k1", "gp", "sp", "fp",
    "ra",
];

/// The reference names most registers by number; this gives them the
/// names the listing uses.
fn named(text: &str) -> String {
    let mut named = String::new();
    let mut rest = text;
    while let Some(at) = rest.find('$') {
        named.push_str(&rest[..=at]);
        rest = &rest[at + 1..];
        let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
        if let Ok(number) = digits.parse::<usize>() {
            named.push_str(NAMES[number & 31]);
            rest = &rest[digits.len()..];
        }
    }
    named.push_str(rest);
    named
}

/// The listing of every fixture, instruction by instruction, against the
/// one the toolchain's disassembler prints. Skipped without that tool.
#[test]
fn mips64_listings_match_the_toolchain_disassembler() {
    let available = Command::new("llvm-objdump")
        .arg("--version")
        .output()
        .is_ok_and(|output| output.status.success());
    if !available {
        vlk_base::skip_test("the listing comparison: no disassembler on PATH");
        return;
    }
    let mut compared = 0;
    for fixture in fixtures() {
        // The disassembler shows an object's code before relocation.
        if fixture
            .extension()
            .is_some_and(|extension| extension == "o")
        {
            continue;
        }
        let path = common::fixtures_dir().join(&fixture);
        let output = Command::new("llvm-objdump")
            .args(["-d", "-z", "--no-show-raw-insn"])
            .arg(&path)
            .output()
            .unwrap();
        assert!(output.status.success());
        let mut expected = std::collections::BTreeMap::new();
        for line in String::from_utf8_lossy(&output.stdout).lines() {
            let fields: Vec<&str> = line.split('\t').collect();
            let Some((address, _)) = fields[0].split_once(':') else {
                continue;
            };
            let Ok(address) = u64::from_str_radix(address.trim(), 16) else {
                continue;
            };
            if fields.len() < 2 {
                continue;
            }
            let text = fields[1..].join(" ");
            let text = text.split(" <").next().unwrap().trim().to_owned();
            expected.insert(address, named(&text));
        }
        let binary = Binary::open(&path).unwrap();
        let functions: Vec<_> = binary.image().functions.values().cloned().collect();
        for function in functions {
            let lines = vlk::disasm::listing(
                binary.image(),
                function.addr,
                function.size.unwrap(),
                usize::MAX,
                &[],
            )
            .unwrap();
            assert!(!lines.is_empty());
            for line in lines {
                assert_eq!(
                    Some(&line.instruction),
                    expected.get(&line.addr),
                    "{} at {:#x}",
                    fixture.display(),
                    line.addr
                );
                compared += 1;
            }
        }
    }
    assert!(compared > 10000, "{compared}");
}

#[test]
fn mips64_imports_are_named_and_unnamed_code_is_found() {
    for directory in DIRECTORIES {
        let path = common::fixtures_dir().join(format!("{directory}/imports.O2.stripped.so"));
        let mut binary = Binary::open(&path).unwrap();
        let names: BTreeSet<String> = binary
            .functions()
            .into_iter()
            .filter_map(|function| function.name)
            .collect();
        for name in ["report", "forward", "chain", "copy"] {
            assert!(names.contains(name), "{directory} {name}: {names:?}");
        }
        // The two static functions carry no name; calls and the scan find them.
        let unnamed = binary
            .functions()
            .iter()
            .filter(|function| function.name.is_none())
            .count();
        assert_eq!(unnamed, 2, "{directory}");
        // No symbol gives gp here; the register information section does.
        let table = binary
            .image()
            .sections
            .iter()
            .find(|section| section.name == ".got")
            .unwrap()
            .vaddr;
        assert_eq!(binary.image().global_pointer, Some(table + 0x7ff0));
        // An import is called through its entry of the global offset table,
        // read by way of a saved copy of gp.
        let report = binary.find("report").unwrap().addr;
        let code = binary.decompile(report, None, None).unwrap();
        assert!(code.contains("puts("), "{code}");
        assert!(code.contains("strlen("), "{code}");
        let forward = binary.find("forward").unwrap().addr;
        let code = binary.decompile(forward, None, None).unwrap();
        // The caller sign-extends the int it returns, as the ABI asks.
        assert!(code.contains("puts(__s)"), "{code}");
        let chain = binary.find("chain").unwrap().addr;
        let code = binary.decompile(chain, None, None).unwrap();
        assert!(code.contains("sub_"), "{code}");
        let all: String = binary
            .functions()
            .iter()
            .map(|function| binary.decompile(function.addr, None, None).unwrap())
            .collect();
        assert!(all.contains("sink"), "{all}");
    }
}

/// An object file's code reaches what it names through a table no linker
/// has built yet: the loader builds it.
#[test]
fn mips64_object_files_are_relocated() {
    for directory in DIRECTORIES {
        let mut binary =
            Binary::open(&common::fixtures_dir().join(format!("{directory}/calls.O2.o"))).unwrap();
        for (caller, callee) in [
            ("is_odd", "is_even("),
            ("is_even", "is_odd("),
            ("call_sum9", "sum9("),
            ("apply_table", "twice("),
        ] {
            let address = binary.find(caller).unwrap().addr;
            let code = binary.decompile(address, None, None).unwrap();
            assert!(code.contains(callee), "{directory}: {code}");
        }
        // What the object does not define is named by its symbol.
        let mut binary =
            Binary::open(&common::fixtures_dir().join(format!("{directory}/memory.O2.o"))).unwrap();
        let address = binary.find("string_length").unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(code.contains("strlen(s)"), "{directory}: {code}");
        let address = binary.find("fill_bytes").unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(code.contains("memset("), "{directory}: {code}");
        let linked = Binary::open(
            &common::fixtures_dir().join(format!("{directory}/memory.O2.nodebug.elf")),
        )
        .unwrap();
        assert_eq!(binary.functions().len(), linked.functions().len());
        for function in binary.functions() {
            let code = binary.decompile(function.addr, None, None).unwrap();
            assert!(
                !code.contains("unsupported") && !code.contains("vlk_jump_target"),
                "{code}"
            );
        }
    }
}

#[test]
fn mips64_constant_search_reads_immediates() {
    for directory in DIRECTORIES {
        let path = common::fixtures_dir().join(format!("{directory}/control.O2.elf"));
        let binary = Binary::open(&path).unwrap();
        let found = vlk::xrefs::constants::search(binary.image(), 10000, None).unwrap();
        assert!(!found.is_empty(), "{directory}");
    }
}

#[test]
fn mips64_raw_code_is_read_in_the_order_asked_for() {
    use vlk::loader::{ByteOrder, RawArchitecture, RawOptions};
    use vlk::service::OpenOptions;
    for (directory, order, other) in [
        ("mips64", ByteOrder::Little, ByteOrder::Big),
        ("mips64be", ByteOrder::Big, ByteOrder::Little),
    ] {
        let fixture = common::fixtures_dir().join(format!("{directory}/l0_arith.O2.nodebug.elf"));
        let mut linked = Binary::open(&fixture).unwrap();
        let function = linked.find("add3").unwrap().clone();
        let bytes = linked
            .image()
            .read_vaddr(function.addr, function.size.unwrap())
            .unwrap()
            .to_vec();
        let expected = linked.decompile(function.addr, None, None).unwrap();
        let scratch = common::root().join("target/mips64-raw").join(directory);
        std::fs::create_dir_all(&scratch).unwrap();
        let path = scratch.join("add3.bin");
        std::fs::write(&path, bytes).unwrap();
        let open = |byte_order| {
            Binary::open_input(
                &path,
                None,
                &OpenOptions {
                    cache: None,
                    arch: None,
                    member: None,
                    unpack: None,
                    raw: Some(RawOptions {
                        arch: RawArchitecture::Mips64,
                        base: function.addr,
                        entries: Vec::new(),
                        byte_order,
                    }),
                },
            )
            .unwrap()
        };
        let body = |code: &str| code[code.find('{').unwrap()..].to_owned();
        let mut raw = open(order);
        let code = raw.decompile(function.addr, None, None).unwrap();
        assert_eq!(body(&code), body(&expected), "{code}");
        // Read the other way round the same bytes are other instructions.
        let mut turned = open(other);
        let turned = turned.decompile(function.addr, None, None);
        assert!(turned.map_or(true, |turned| body(&turned) != body(&expected)));
    }
}

/// Compiles C for the little-endian target into `object`; false when no
/// compiler for it is on PATH.
fn compile(source: &std::path::Path, object: &std::path::Path, flags: &[&str]) -> bool {
    Command::new("clang")
        .args([
            "--target=mips64el-linux-gnuabi64",
            "-march=mips64r2",
            "-mabi=64",
            "-mhard-float",
        ])
        .args(flags)
        .arg("-c")
        .arg(source)
        .arg("-o")
        .arg(object)
        .output()
        .is_ok_and(|output| output.status.success())
}

/// Calls between functions of the image that pass and return floats, in
/// code compiled here. Skipped without the compiler or the linker.
#[test]
fn mips64_calls_pass_and_return_floats() {
    let scratch = common::root().join("target/mips64-float-calls");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("calls.c");
    std::fs::write(
        &source,
        "__attribute__((noinline)) double scale(double x, int k) { return x * k; }\n\
         __attribute__((noinline)) float lerp(float a, float b, float t) { return a + (b - a) * t; }\n\
         __attribute__((noinline)) double mixed(int a, double b, int c, float d) { return a * b + c * d; }\n\
         double use_scale(double v, int n) { return scale(v, n + 1) + 1.0; }\n\
         float use_lerp(float p, float q) { return lerp(q, p, 0.25f) + 1.0f; }\n\
         double use_mixed(double v, int n) { return mixed(n, v, n + 2, 0.5f) + 1.0; }\n",
    )
    .unwrap();
    let object = scratch.join("calls.o");
    if !compile(&source, &object, &["-O2", "-g"]) {
        vlk_base::skip_test("the float call check: no compiler for the target on PATH");
        return;
    }
    let linked = Command::new("ld.lld")
        .args(["-m", "elf64ltsmip"])
        .args(["--entry=0", "-o"])
        .arg(scratch.join("calls.elf"))
        .arg(&object)
        .output();
    if !linked.is_ok_and(|output| output.status.success()) {
        vlk_base::skip_test("the float call check: no linker on PATH");
        return;
    }
    let mut binary = Binary::open(&scratch.join("calls.elf")).unwrap();
    let code = |binary: &mut Binary, name: &str| {
        let address = binary.find(name).unwrap().addr;
        binary.decompile(address, None, None).unwrap()
    };
    let scaled = code(&mut binary, "use_scale");
    assert!(scaled.contains("= scale(v, "), "{scaled}");
    assert!(!scaled.contains("also returned by the call"), "{scaled}");
    let lerped = code(&mut binary, "use_lerp");
    assert!(lerped.contains("= lerp(q, p, "), "{lerped}");
    assert!(!lerped.contains("also returned by the call"), "{lerped}");
    // Each argument has its place: an integer in a general register, a
    // float in the float register of the same position.
    let mixed = code(&mut binary, "mixed");
    assert!(
        mixed.contains("double mixed(int a, double b, int c, float d)"),
        "{mixed}"
    );
    let used = code(&mut binary, "use_mixed");
    assert!(
        used.contains("= mixed(n, v, (int32_t)((uint32_t)n + 2), 5e-1f)"),
        "{used}"
    );
}

/// A switch whose table holds the addresses of its cases, as code at a
/// fixed address has it. Skipped without the compiler.
#[test]
fn mips64_tables_of_case_addresses_are_recovered() {
    let scratch = common::root().join("target/mips64-case-tables");
    std::fs::create_dir_all(&scratch).unwrap();
    let cases = "c0: jr $ra\n li $2, 10\nc1: jr $ra\n li $2, 21\nc2: jr $ra\n li $2, 32\nc3: jr $ra\n li $2, 43\nlast:\n jr $ra\n li $2, -1\n";
    let table = ".section .rodata\n.balign 8\ntable: .dword c0, c1, c2, c3\n";
    let dispatch = " sltiu $3, $4, 4\n beqz $3, last\n nop\n dsll $2, $4, 3\n lui $4, %highest(table)\n daddiu $4, $4, %higher(table)\n dsll $4, $4, 16\n daddiu $4, $4, %hi(table)\n dsll $4, $4, 16\n daddiu $4, $4, %lo(table)\n daddu $4, $4, $2\n ld $2, 0($4)\n jr $2\n nop\n";
    let source = scratch.join("pick.s");
    std::fs::write(
        &source,
        format!(
            ".set noreorder\n.set noat\n.text\n.globl pick\n.ent pick\n.type pick,%function\npick:\n{dispatch}{cases}.end pick\n.size pick,.-pick\n{table}"
        ),
    )
    .unwrap();
    let executable = scratch.join("pick.elf");
    let built = Command::new("clang")
        .args([
            "--target=mips64el-linux-gnuabi64",
            "-march=mips64r2",
            "-fno-pic",
            "-mno-abicalls",
            "-nostdlib",
            "-static",
            "-fuse-ld=lld",
            "-Wl,-e,pick",
        ])
        .arg(&source)
        .arg("-o")
        .arg(&executable)
        .output();
    if !built.is_ok_and(|output| output.status.success()) {
        vlk_base::skip_test("the case table check: no compiler for the target on PATH");
        return;
    }
    let mut binary = Binary::open(&executable).unwrap();
    let address = binary.find("pick").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    for case in ["case 0:", "case 3:", "return 10;", "return 43;"] {
        assert!(code.contains(case), "{code}");
    }
    assert!(!code.contains("vlk_jump_target"), "{code}");
}

/// Unoptimized code keeps its locals in the frame. One given a constant
/// once is still not that constant when its address is passed on: the
/// callee may write it. Skipped without the compiler.
#[test]
fn mips64_a_local_whose_address_is_passed_on_is_read_from_the_frame() {
    let scratch = common::root().join("target/mips64-taken-local");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("taken.c");
    std::fs::write(
        &source,
        "int scan(const char *, int *);\nint g;\n\
         int changed(void) { int x = 5; scan(\"%d\", &x); return x + g; }\n\
         int kept(void) { int x = 5; g += 1; return x + g; }\n",
    )
    .unwrap();
    let object = scratch.join("taken.o");
    if !compile(&source, &object, &["-O0"]) {
        vlk_base::skip_test("the taken local check: no compiler for the target on PATH");
        return;
    }
    let mut binary = Binary::open(&object).unwrap();
    let address = binary.find("changed").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(!code.contains("return 5 + g"), "{code}");
    assert!(code.contains("scan("), "{code}");
    let address = binary.find("kept").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("g"), "{code}");
    assert!(!code.contains("vlk_jump_target"), "{code}");
}

/// A call to a variadic function of the program passes what its format
/// asks for: none without conversions, and one register each for the
/// rest. Skipped without the compiler.
#[test]
fn mips64_calls_pass_what_the_format_of_a_local_function_asks_for() {
    let scratch = common::root().join("target/mips64-further-arguments");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("further.c");
    std::fs::write(
        &source,
        "#include <stdarg.h>\nlong long wide;\n\
         __attribute__((noinline)) int sink(const char *f, va_list ap) { return f[0] + va_arg(ap, int); }\n\
         __attribute__((noinline)) int say(const char *fmt, ...) { va_list ap; va_start(ap, fmt); int r = sink(fmt, ap); va_end(ap); return r; }\n\
         int plain(int x) { return say(\"plain\") + 1; }\n\
         int two(int x, int y) { return say(\"%d and %d\", y, x) + 1; }\n\
         int pair(void) { return say(\"%lld\", wide) + 1; }\n\
         int many(int x) { return say(\"%d %d %d %d %d\", x, x + 1, x + 2, x + 3, x + 4) + 1; }\n",
    )
    .unwrap();
    let object = scratch.join("further.o");
    if !compile(
        &source,
        &object,
        &["-O1", "-fno-pic", "-mno-abicalls", "-G0"],
    ) {
        vlk_base::skip_test("the further arguments check: no compiler for the target on PATH");
        return;
    }
    let mut binary = Binary::open(&object).unwrap();
    let mut code = |name: &str| {
        let address = binary.find(name).unwrap().addr;
        binary.decompile(address, None, None).unwrap()
    };
    let plain = code("plain");
    assert!(plain.contains("plain(void)"), "{plain}");
    assert!(plain.contains(r#"say("plain")"#), "{plain}");
    let two = code("two");
    assert!(two.contains(r#"say("%d and %d", a1, a0)"#), "{two}");
    let pair = code("pair");
    assert!(pair.contains("pair(void)"), "{pair}");
    assert!(pair.contains(r#"say("%lld", "#), "{pair}");
    let many = code("many");
    assert!(
        many.contains(r#"say("%d %d %d %d %d", a0, (int32_t)((uint32_t)a0 + 1), "#),
        "{many}"
    );
}

/// Code that is not position-independent calls a function another module
/// defines by a direct jump whose target the linker fills in. In an
/// object file the call is still named. Skipped without the compiler.
#[test]
fn mips64_object_calls_to_outside_functions_are_named() {
    let scratch = common::root().join("target/mips64-outside-calls");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("outside.c");
    std::fs::write(
        &source,
        "int sink(int);\nint other(int);\n\
         int twice(int x) { return sink(x + 1) + other(x + 2); }\n",
    )
    .unwrap();
    let object = scratch.join("outside.o");
    if !compile(&source, &object, &["-O1", "-fno-pic", "-mno-abicalls"]) {
        vlk_base::skip_test("the outside calls check: no compiler for the target on PATH");
        return;
    }
    let mut binary = Binary::open(&object).unwrap();
    let address = binary.find("twice").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("sink("), "{code}");
    assert!(code.contains("other("), "{code}");
    assert!(!code.contains("sub_"), "{code}");
}
