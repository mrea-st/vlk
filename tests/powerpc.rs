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

/// r3 to r12, r0, lr, ctr and the carry bit.
const CLOBBERED: [u16; 14] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 32, 33, 34];
const ARGUMENTS: [u16; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
const SP: u16 = 29;

fn fixtures() -> Vec<std::path::PathBuf> {
    common::fixtures()
        .into_iter()
        .filter(|path| path.starts_with("powerpc"))
        .collect()
}

#[test]
fn every_powerpc_fixture_function_has_valid_c_syntax() {
    let fixtures = fixtures();
    assert_eq!(fixtures.len(), 84);
    let scratch = common::root().join("target/powerpc-syntax");
    std::fs::create_dir_all(&scratch).unwrap();
    let mut results = String::new();
    let mut failures = Vec::new();
    for fixture in fixtures {
        let mut binary = Binary::open(&common::fixtures_dir().join(&fixture)).unwrap();
        assert_eq!(binary.image().isa, Isa::PowerPc);
        // An object stands for a function it calls and does not define by
        // a place past its sections, which holds no code.
        let functions: Vec<_> = binary
            .image()
            .functions
            .values()
            .filter(|function| binary.image().read_vaddr(function.addr, 4).is_some())
            .cloned()
            .collect();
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
        common::check_expected(&common::root().join("tests/golden/powerpc.txt"), &results);
    assert!(
        failures.is_empty(),
        "{} syntax failures; see target/powerpc-syntax/failures.txt",
        failures.len()
    );
    assert!(difference.is_none(), "{}", difference.unwrap_or_default());
}

/// The listing of every fixture, instruction by instruction, against the
/// one the toolchain's disassembler prints. Skipped without that tool.
#[test]
fn powerpc_listings_match_the_toolchain_disassembler() {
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
            expected.insert(address, text);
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
    assert!(compared > 5000, "{compared}");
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

fn setup<'a>(registers: &'a [(u16, u64)], memory: &'a [(u64, u64)]) -> eval::Setup<'a> {
    eval::Setup {
        seed: 0,
        convention: eval::Convention {
            arguments: &ARGUMENTS,
            clobbered: &CLOBBERED,
        },
        registers,
        memory,
        step_limit: 1000,
    }
}

#[test]
fn powerpc_arithmetic_matches_independent_oracles_and_printed_c() {
    let scratch = common::root().join("target/powerpc-semantics");
    std::fs::create_dir_all(&scratch).unwrap();
    for case in ["l0_arith", "l1_branch"] {
        for variant in ["O0", "O2", "O2.nodebug"] {
            let path = common::fixtures_dir().join(format!("powerpc/{case}.{variant}.elf"));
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
                            (0, u64::from(a)),
                            (1, u64::from(b)),
                            (2, 5),
                            (SP, eval::stack_top(Isa::PowerPc)),
                        ];
                        let outcome = eval::run(&ir, &setup(&registers, &[]));
                        assert!(
                            matches!(outcome, eval::Outcome::Return { value, .. } if value as u32 == expected),
                            "{variant} {name}({a}, {b}): {outcome:?}\n{}",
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
            let source = scratch.join(format!("{case}.{variant}.c"));
            std::fs::write(&source, format!("{HEADER}{}", vlk::render::combine(&code))).unwrap();
            compile_and_run(&source, &format!("{case} {variant}"));
        }
    }
}

/// The ninth argument of `sum9` is the first on the stack, eight bytes
/// above the stack pointer: the word below it holds the back chain and
/// the one above the link register's save.
#[test]
fn powerpc_stack_arguments_match_the_interpreter_and_printed_c() {
    let scratch = common::root().join("target/powerpc-stack");
    std::fs::create_dir_all(&scratch).unwrap();
    for variant in ["O0", "O2", "O2.nodebug"] {
        let mut binary =
            Binary::open(&common::fixtures_dir().join(format!("powerpc/calls.{variant}.elf")))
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
        for a in [0u32, 7, 0x7fff_ffff, u32::MAX] {
            let values = [a, 2, 3, 5, 11, 13, 17, 19, 23];
            let expected = values
                .iter()
                .fold(0u32, |sum, value| sum.wrapping_add(*value));
            let top = eval::stack_top(Isa::PowerPc);
            let mut registers: Vec<(u16, u64)> = ARGUMENTS
                .iter()
                .copied()
                .zip(values.map(u64::from))
                .collect();
            registers.push((SP, top));
            // Memory is given as doublewords, stored most significant byte first.
            let memory = [(top + 8, 23 << 32)];
            assert!(
                matches!(eval::run(&ir, &setup(&registers, &memory)), eval::Outcome::Return { value, .. } if value as u32 == expected),
                "{variant}\n{}",
                ir.render()
            );
            writeln!(
                assertions,
                "if ((uint32_t)sum9((int32_t){a}u, 2, 3, 5, 11, 13, 17, 19, 23) != {expected}u) return 1;"
            )
            .unwrap();
        }
        let source = scratch.join(format!("{variant}.c"));
        std::fs::write(
            &source,
            format!("{HEADER}{code}\nint main(void) {{ {assertions} return 0; }}"),
        )
        .unwrap();
        compile_and_run(&source, variant);
    }
}

/// The call stubs the linker puts after the code of a shared object load
/// the entry of an import relative to the global offset table, whose
/// address the code computes from its own.
#[test]
fn powerpc_imports_are_named_and_unnamed_code_is_found() {
    let path = common::fixtures_dir().join("powerpc/imports.O2.stripped.so");
    let mut binary = Binary::open(&path).unwrap();
    let names: BTreeSet<String> = binary
        .functions()
        .into_iter()
        .filter_map(|function| function.name)
        .collect();
    for name in [
        "report", "forward", "chain", "copy", "puts", "strlen", "memcpy",
    ] {
        assert!(names.contains(name), "{name}: {names:?}");
    }
    let report = binary.find("report").unwrap().addr;
    let code = binary.decompile(report, None, None).unwrap();
    assert!(code.contains("puts("), "{code}");
    assert!(code.contains("strlen("), "{code}");
    let forward = binary.find("forward").unwrap().addr;
    let code = binary.decompile(forward, None, None).unwrap();
    assert!(code.contains("return puts(__s);"), "{code}");
    let chain = binary.find("chain").unwrap().addr;
    let code = binary.decompile(chain, None, None).unwrap();
    assert!(code.contains("sub_"), "{code}");
    let all: String = binary
        .functions()
        .iter()
        .map(|function| binary.decompile(function.addr, None, None).unwrap())
        .collect();
    assert!(all.contains("sink = "), "{all}");
    assert!(!all.contains("vlk_jump_target"), "{all}");
}

/// An object file's code is laid out and relocated before it is read.
#[test]
fn powerpc_object_files_are_relocated() {
    let mut binary = Binary::open(&common::fixtures_dir().join("powerpc/memory.O2.o")).unwrap();
    for (caller, callee) in [
        ("is_odd", "is_even("),
        ("is_even", "is_odd("),
        ("call_sum9", "sum9("),
        ("apply_table", "twice("),
        ("pick_op", "twice"),
    ] {
        let address = binary.find(caller).unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(code.contains(callee), "{code}");
    }
    // What the object does not define is named by its symbol.
    let mut binary = Binary::open(&common::fixtures_dir().join("powerpc/memory.O2.o")).unwrap();
    let address = binary.find("string_length").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("strlen(s)"), "{code}");
    let address = binary.find("fill_bytes").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("memset("), "{code}");
    let address = binary.find("grid_get").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("grid"), "{code}");
}

#[test]
fn powerpc_constant_search_reads_immediates() {
    let path = common::fixtures_dir().join("powerpc/control.O2.elf");
    let binary = Binary::open(&path).unwrap();
    let found = vlk::xrefs::constants::search(binary.image(), 10000, None).unwrap();
    assert!(!found.is_empty());
}

/// Raw PowerPC code is read big-endian whichever byte order is asked for.
#[test]
fn powerpc_raw_code_is_read_big_endian() {
    use vlk::loader::{ByteOrder, RawArchitecture, RawOptions};
    use vlk::service::OpenOptions;
    let fixture = common::fixtures_dir().join("powerpc/l0_arith.O2.nodebug.elf");
    let mut linked = Binary::open(&fixture).unwrap();
    let function = linked.find("add3").unwrap().clone();
    let bytes = linked
        .image()
        .read_vaddr(function.addr, function.size.unwrap())
        .unwrap()
        .to_vec();
    let expected = linked.decompile(function.addr, None, None).unwrap();
    let scratch = common::root().join("target/powerpc-raw");
    std::fs::create_dir_all(&scratch).unwrap();
    let path = scratch.join("add3.bin");
    std::fs::write(&path, bytes).unwrap();
    let body = |code: &str| code[code.find('{').unwrap()..].to_owned();
    for byte_order in [ByteOrder::Big, ByteOrder::Little] {
        let mut raw = Binary::open_input(
            &path,
            None,
            &OpenOptions {
                cache: None,
                arch: None,
                member: None,
                unpack: None,
                raw: Some(RawOptions {
                    arch: RawArchitecture::PowerPc,
                    base: function.addr,
                    entries: Vec::new(),
                    byte_order,
                }),
            },
        )
        .unwrap();
        let code = raw.decompile(function.addr, None, None).unwrap();
        assert_eq!(body(&code), body(&expected), "{code}");
    }
}

/// Compiles C for the target into `object`; false when no compiler for it
/// is on PATH.
fn compile(source: &std::path::Path, object: &std::path::Path, flags: &[&str]) -> bool {
    Command::new("clang")
        .args(["--target=powerpc-linux-gnu", "-mhard-float"])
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
fn powerpc_calls_pass_and_return_floats() {
    let scratch = common::root().join("target/powerpc-float-calls");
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
    if !compile(&source, &object, &["-O2", "-g", "-fno-pic"]) {
        vlk_base::skip_test("the float call check: no compiler for the target on PATH");
        return;
    }
    let linked = Command::new("ld.lld")
        .args(["-m", "elf32ppc", "--entry=0", "-o"])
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
    assert!(scaled.contains("scale(v, "), "{scaled}");
    assert!(!scaled.contains("also returned by the call"), "{scaled}");
    let lerped = code(&mut binary, "use_lerp");
    assert!(lerped.contains("lerp(q, p, "), "{lerped}");
    assert!(!lerped.contains("also returned by the call"), "{lerped}");
    // Integers and floats take registers of their own kinds in turn; a
    // float register holds a float argument as a double.
    let mixed = code(&mut binary, "mixed");
    assert!(
        mixed.contains("double mixed(int a, double b, int c, double d)"),
        "{mixed}"
    );
    let used = code(&mut binary, "use_mixed");
    assert!(
        used.contains("= mixed((uint32_t)n, v, (uint32_t)n + 2, 5e-1);"),
        "{used}"
    );
}

/// A switch whose table holds the addresses of its cases, as code at a
/// fixed address has it. Skipped without the compiler.
#[test]
fn powerpc_tables_of_case_addresses_are_recovered() {
    let scratch = common::root().join("target/powerpc-case-tables");
    std::fs::create_dir_all(&scratch).unwrap();
    let cases = "c0: li 3, 10\n blr\nc1: li 3, 21\n blr\nc2: li 3, 32\n blr\nc3: li 3, 43\n blr\nlast: li 3, -1\n blr\n";
    let table = ".section .rodata\n.balign 4\ntable: .long c0, c1, c2, c3\n";
    let dispatch = " cmplwi 3, 3\n bgt 0, last\n lis 4, table@ha\n addi 4, 4, table@l\n slwi 3, 3, 2\n lwzx 3, 4, 3\n mtctr 3\n bctr\n";
    let source = scratch.join("pick.s");
    std::fs::write(
        &source,
        format!(".text\n.globl pick\n.type pick,@function\npick:\n{dispatch}{cases}.size pick,.-pick\n{table}"),
    )
    .unwrap();
    let executable = scratch.join("pick.elf");
    let built = Command::new("clang")
        .args([
            "--target=powerpc-linux-gnu",
            "-fno-pic",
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
fn powerpc_a_local_whose_address_is_passed_on_is_read_from_the_frame() {
    let scratch = common::root().join("target/powerpc-taken-local");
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

/// A call to a function another module defines is relocated in an object
/// file and named by its symbol. Skipped without the compiler.
#[test]
fn powerpc_object_calls_to_outside_functions_are_named() {
    let scratch = common::root().join("target/powerpc-outside-calls");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("outside.c");
    std::fs::write(
        &source,
        "int sink(int);\nint other(int);\n\
         int twice(int x) { return sink(x + 1) + other(x + 2); }\n",
    )
    .unwrap();
    for flags in [["-O1", "-fno-pic"], ["-O1", "-fPIC"]] {
        let object = scratch.join("outside.o");
        if !compile(&source, &object, &flags) {
            vlk_base::skip_test("the outside calls check: no compiler for the target on PATH");
            return;
        }
        let mut binary = Binary::open(&object).unwrap();
        let address = binary.find("twice").unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(code.contains("sink("), "{flags:?}: {code}");
        assert!(code.contains("other("), "{flags:?}: {code}");
        assert!(!code.contains("sub_"), "{flags:?}: {code}");
    }
}

/// Every whole decompile leaves out the functions an object stands for
/// by a call stub with no code: the script's and the comparison's too.
#[test]
fn whole_decompiles_leave_out_call_stubs_without_code() {
    let path = common::fixtures_dir().join("powerpc/memory.O2.o");
    let binary = Binary::open(&path).unwrap();
    let image = binary.image();
    let stubs: Vec<u64> = image
        .functions
        .keys()
        .copied()
        .filter(|address| !image.has_code(*address))
        .collect();
    let defined = image.functions.len() - stubs.len();
    assert!(!stubs.is_empty() && defined > 0);
    let script = format!(
        "const b = vlk.open({:?}); console.log(JSON.stringify(b.decompile().map(r => r.error)));",
        path.display().to_string()
    );
    let outcome = vlk::script::Engine::new().unwrap().run(&script, None);
    assert_eq!(outcome.error, None);
    let errors: Vec<Option<String>> = serde_json::from_str(outcome.output.trim()).unwrap();
    assert_eq!(errors, vec![None; defined]);
    let copy = common::root()
        .join("target")
        .join(format!("powerpc-stubs-{}.o", std::process::id()));
    std::fs::copy(&path, &copy).unwrap();
    let mut first = Binary::open(&path).unwrap();
    let mut second = Binary::open(&copy).unwrap();
    let report = vlk::compare::compare(&mut first, &mut second, false, None).unwrap();
    std::fs::remove_file(&copy).unwrap();
    assert!(report.failures.is_empty(), "{:?}", report.failures);
}
