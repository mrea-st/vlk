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

/// v0, v1, a0 to a7 (a0 to a3 and t0 to t3 on MIPS32), t0 to t3 (t4 to t7),
/// t8, t9, at, ra, HI and LO.
const CLOBBERED: [u16; 20] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24, 30, 31, 32,
];
const SP: u16 = 28;
const RA: u16 = 30;

/// Release 6 code: MIPS32 and MIPS64, each in both byte orders.
const DIRECTORIES: [(&str, Isa); 4] = [
    ("mips32r6", Isa::Mips32),
    ("mips32r6be", Isa::Mips32),
    ("mips64r6", Isa::Mips64),
    ("mips64r6be", Isa::Mips64),
];

fn fixtures() -> Vec<std::path::PathBuf> {
    common::fixtures()
        .into_iter()
        .filter(|path| {
            DIRECTORIES
                .iter()
                .any(|(directory, _)| path.starts_with(directory))
        })
        .collect()
}

#[test]
fn every_mips_r6_fixture_function_has_valid_c_syntax() {
    let fixtures = fixtures();
    assert_eq!(fixtures.len(), 324);
    let scratch = common::root().join("target/mips-r6-syntax");
    std::fs::create_dir_all(&scratch).unwrap();
    let mut results = String::new();
    let mut failures = Vec::new();
    for fixture in fixtures {
        let mut binary = Binary::open(&common::fixtures_dir().join(&fixture)).unwrap();
        assert!(binary.image().mips_r6, "{}", fixture.display());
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
        common::check_expected(&common::root().join("tests/golden/mips_r6.txt"), &results);
    assert!(
        failures.is_empty(),
        "{} syntax failures; see target/mips-r6-syntax/failures.txt",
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

/// The argument registers, a0 to a3 on MIPS32 and a0 to a7 on MIPS64; a
/// MIPS64 register holds a word sign-extended.
fn convention(isa: Isa) -> (&'static [u16], fn(u32) -> u64) {
    if isa == Isa::Mips64 {
        (&[2, 3, 4, 5, 6, 7, 8, 9], |value| {
            value as i32 as i64 as u64
        })
    } else {
        (&[2, 3, 4, 5], u64::from)
    }
}

#[test]
fn mips_r6_arithmetic_matches_independent_oracles_and_printed_c() {
    let scratch = common::root().join("target/mips-r6-semantics");
    std::fs::create_dir_all(&scratch).unwrap();
    for (directory, isa) in DIRECTORIES {
        let (arguments, word) = convention(isa);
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
                                (SP, eval::stack_top(isa)),
                                (RA, 0x200000),
                            ];
                            let setup = eval::Setup {
                                seed: 0,
                                convention: eval::Convention {
                                    arguments,
                                    clobbered: &CLOBBERED,
                                },
                                registers: &registers,
                                memory: &[],
                                step_limit: 1000,
                            };
                            let outcome = eval::run(&ir, &setup);
                            let ones = if isa == Isa::Mips64 {
                                u64::MAX
                            } else {
                                0xffff_ffff
                            };
                            assert!(
                                matches!(outcome, eval::Outcome::Return { value, .. } if value & ones == word(expected)),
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

/// `six_args` takes its fifth and sixth arguments from the stack on MIPS32,
/// past the sixteen bytes kept for the four in registers; `sum9` its ninth
/// on MIPS64, where eight go in registers.
#[test]
fn mips_r6_stack_arguments_match_the_interpreter_and_printed_c() {
    let scratch = common::root().join("target/mips-r6-stack");
    std::fs::create_dir_all(&scratch).unwrap();
    for (directory, isa) in DIRECTORIES {
        let (arguments, _) = convention(isa);
        let wide = isa == Isa::Mips64;
        for variant in ["O0", "O2", "O2.nodebug"] {
            let file = if wide { "calls" } else { "l6_abi" };
            let mut binary = Binary::open(
                &common::fixtures_dir().join(format!("{directory}/{file}.{variant}.elf")),
            )
            .unwrap();
            let name = if wide { "sum9" } else { "six_args" };
            let function = binary.find(name).unwrap().clone();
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
            for a in [0u64, 7, 0x7fff_ffff, 0xffff_ffff] {
                let top = eval::stack_top(isa);
                let (values, memory, call) = if wide {
                    let values = vec![a, 2, 3, 5, 7, 11, 13, 17, 0x1_0000_0019];
                    let memory = vec![(top, values[8])];
                    (
                        values,
                        memory,
                        format!("(uint64_t)sum9({a}u, 2, 3, 5, 7, 11, 13, 17, 0x100000019)"),
                    )
                } else {
                    let values = vec![a, 2, 3, 5, 11, 13];
                    let memory = vec![(top + 16, 11 | (13 << 32))];
                    (
                        values,
                        memory,
                        format!("(uint32_t)six_args((int32_t){a}u, 2, 3, 5, 11, 13)"),
                    )
                };
                let expected = values
                    .iter()
                    .fold(0u64, |sum, value| sum.wrapping_add(*value));
                let expected = if wide {
                    expected
                } else {
                    expected & 0xffff_ffff
                };
                let mut registers: Vec<(u16, u64)> =
                    arguments.iter().copied().zip(values).collect();
                registers.extend([(SP, top), (RA, 0x200000)]);
                let setup = eval::Setup {
                    seed: 0,
                    convention: eval::Convention {
                        arguments,
                        clobbered: &CLOBBERED,
                    },
                    registers: &registers,
                    memory: &memory,
                    step_limit: 400,
                };
                let ones = if wide { u64::MAX } else { 0xffff_ffff };
                assert!(
                    matches!(eval::run(&ir, &setup), eval::Outcome::Return { value, .. } if value & ones == expected),
                    "{directory} {variant}\n{}",
                    ir.render()
                );
                writeln!(assertions, "if ({call} != {expected}u) return 1;").unwrap();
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

const NAMES32: [&str; 32] = [
    "zero", "at", "v0", "v1", "a0", "a1", "a2", "a3", "t0", "t1", "t2", "t3", "t4", "t5", "t6",
    "t7", "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "t8", "t9", "k0", "k1", "gp", "sp", "fp",
    "ra",
];
const NAMES64: [&str; 32] = [
    "zero", "at", "v0", "v1", "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7", "t0", "t1", "t2",
    "t3", "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "t8", "t9", "k0", "k1", "gp", "sp", "fp",
    "ra",
];

/// The reference names most registers by number; this gives them the
/// names the listing uses.
fn named(text: &str, names: &[&str; 32]) -> String {
    let mut named = String::new();
    let mut rest = text;
    while let Some(at) = rest.find('$') {
        named.push_str(&rest[..=at]);
        rest = &rest[at + 1..];
        let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
        if let Ok(number) = digits.parse::<usize>() {
            named.push_str(names[number & 31]);
            rest = &rest[digits.len()..];
        }
    }
    named.push_str(rest);
    named
}

/// The reference prints `lui` as `aui` from zero, and a division whose
/// destination is its dividend with two operands.
fn unaliased(text: &str) -> String {
    if let Some(rest) = text.strip_prefix("aui ")
        && let Some((register, immediate)) = rest.split_once(", $zero, ")
    {
        return format!("lui {register}, {immediate}");
    }
    if let Some(rest) = text.strip_prefix("div ")
        && let Some((dividend, divisor)) = rest.split_once(", ")
        && !divisor.contains(',')
    {
        return format!("div {dividend}, {dividend}, {divisor}");
    }
    text.to_owned()
}

/// The listing of every fixture, instruction by instruction, against the
/// one the toolchain's disassembler prints. Skipped without that tool.
#[test]
fn mips_r6_listings_match_the_toolchain_disassembler() {
    let available = Command::new("llvm-objdump")
        .arg("--version")
        .output()
        .is_ok_and(|output| output.status.success());
    if !available {
        vlk_base::skip_test("the listing comparison: no disassembler on PATH");
        return;
    }
    let mut compared = 0;
    let mut mismatches = Vec::new();
    for fixture in fixtures() {
        // The disassembler shows an object's code before relocation.
        if fixture
            .extension()
            .is_some_and(|extension| extension == "o")
        {
            continue;
        }
        let path = common::fixtures_dir().join(&fixture);
        let binary = Binary::open(&path).unwrap();
        let names = if binary.image().isa == Isa::Mips64 {
            &NAMES64
        } else {
            &NAMES32
        };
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
            expected.insert(address, unaliased(&named(&text, names)));
        }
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
                if Some(&line.instruction) != expected.get(&line.addr) {
                    mismatches.push(format!(
                        "{} at {:#x}: {} against {:?}",
                        fixture.display(),
                        line.addr,
                        line.instruction,
                        expected.get(&line.addr)
                    ));
                }
                compared += 1;
            }
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
    assert!(compared > 20000, "{compared}");
}

#[test]
fn mips_r6_imports_are_named_and_unnamed_code_is_found() {
    for (directory, _) in DIRECTORIES {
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
        let report = binary.find("report").unwrap().addr;
        let code = binary.decompile(report, None, None).unwrap();
        assert!(code.contains("puts("), "{directory}: {code}");
        assert!(code.contains("strlen("), "{directory}: {code}");
        let chain = binary.find("chain").unwrap().addr;
        let code = binary.decompile(chain, None, None).unwrap();
        assert!(code.contains("sub_"), "{directory}: {code}");
    }
}

/// An object file's code reaches what it names through a table no linker
/// has built yet: the loader builds it.
#[test]
fn mips_r6_object_files_are_relocated() {
    for (directory, _) in DIRECTORIES {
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
        assert!(code.contains("strlen("), "{directory}: {code}");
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

/// The PC-relative relocations of release 6 place a load's data, a compact
/// call within the object, and a compact call or jump to a symbol another
/// module defines.
#[test]
fn mips_r6_pc_relative_relocations_are_applied() {
    let scratch = common::root().join("target/mips-r6-relocations");
    std::fs::create_dir_all(&scratch).expect("a scratch directory");
    let source = "\t.text\n\t.globl f\n\t.type f, @function\nf:\n\tlwpc $2, value\n\
                  \tbeqzc $4, 1f\n\tbalc g\n\tbalc local\n1:\n\tjrc $31\n\
                  \t.type local, @function\nlocal:\n\tjrc $31\n\
                  \t.globl h\n\t.type h, @function\nh:\n\tbc g\n\
                  \t.globl k\n\t.type k, @function\nk:\n\
                  \tauipc $3, %pcrel_hi(value)\n\taddiu $3, $3, %pcrel_lo(value+4)\n\
                  \tlw $2, 0($3)\n\tjrc $31\n\
                  \t.data\nvalue:\n\t.word 42\n";
    let mut compiled = 0;
    for target in [
        "mipsisa32r6el-linux-gnu",
        "mipsisa32r6-linux-gnu",
        "mipsisa64r6el-linux-gnuabi64",
        "mipsisa64r6-linux-gnuabi64",
    ] {
        let object = scratch.join(format!("{target}.o"));
        let output = common::compiler::run(
            std::process::Command::new("clang")
                .arg(format!("--target={target}"))
                .args(["-c", "-x", "assembler", "-o"])
                .arg(&object)
                .arg("-"),
            Some(source),
        );
        if !output.status.success() {
            vlk_base::skip_test(format!("no assembler for {target} on PATH"));
            continue;
        }
        let mut binary = Binary::open(&object).expect("open object");
        let names: Vec<_> = binary
            .functions()
            .iter()
            .filter_map(|function| function.name.clone())
            .collect();
        assert_eq!(names.len(), 4, "{target}: {names:?}");
        let address = binary.find("f").expect("f").addr;
        let f = binary.decompile(address, None, None).expect("decompile f");
        assert!(
            f.contains("g()") && f.contains("local()") && !f.contains("vlk_jump_target"),
            "{target}: {f}"
        );
        let reference = f
            .split("/* ref: ")
            .nth(1)
            .and_then(|rest| rest.split_whitespace().next())
            .unwrap_or_else(|| panic!("{target}: {f}"));
        let address = binary.find("k").expect("k").addr;
        let k = binary.decompile(address, None, None).expect("decompile k");
        assert!(k.contains(reference), "{target}: {reference} in {k}");
        let address = binary.find("h").expect("h").addr;
        let h = binary.decompile(address, None, None).expect("decompile h");
        assert!(h.contains("return g();"), "{target}: {h}");
        compiled += 1;
    }
    if compiled == 0 {
        vlk_base::skip_test("no assembler for release 6 on PATH");
    }
}
