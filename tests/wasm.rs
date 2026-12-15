mod common;

use rustc_hash::FxHashSet;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::process::Command;

use vlk::ir::Stmt;
use vlk::service::Binary;
use vlk::target::Isa;

const HEADER: &str = "#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n#include <stdio.h>\n#include <math.h>\n#include <string.h>\n#include <stdlib.h>\n";

/// Where the code section lies: an address in it is its offset in the file
/// past this.
const CODE: u64 = 1 << 32;

fn fixtures() -> Vec<std::path::PathBuf> {
    common::fixtures()
        .into_iter()
        .filter(|path| path.starts_with("wasm"))
        .collect()
}

/// The functions with code here, leaving out those the module imports.
fn defined(binary: &Binary) -> Vec<vlk::loader::Function> {
    binary
        .image()
        .functions
        .values()
        .filter(|function| binary.image().section_at(function.addr).is_some())
        .cloned()
        .collect()
}

#[test]
fn every_wasm_fixture_function_has_valid_c_syntax() {
    let fixtures = fixtures();
    assert_eq!(fixtures.len(), 78);
    let scratch = common::root().join("target/wasm-syntax");
    std::fs::create_dir_all(&scratch).unwrap();
    let mut results = String::new();
    let mut failures = Vec::new();
    for fixture in fixtures {
        let mut binary = Binary::open(&common::fixtures_dir().join(&fixture)).unwrap();
        assert_eq!(binary.image().isa, Isa::Wasm32);
        let functions = defined(&binary);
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
                    .any(|stmt| matches!(stmt, Stmt::Unsupported { .. })),
            );
            let rendered = binary.decompile(function.addr, None, None).unwrap();
            assert!(
                !rendered.contains("/* undefined */"),
                "{}\n{rendered}",
                fixture.display()
            );
            let symbols = vlk::render::callee_names(binary.program());
            let imported = |address: &u64| binary.image().section_at(*address).is_none();
            let callees: BTreeSet<_> = symbols
                .functions
                .iter()
                .filter(|(address, _)| **address != function.addr && !imported(address))
                .map(|(_, name)| name.clone())
                .collect();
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
        common::check_expected(&common::root().join("tests/golden/wasm.txt"), &results);
    assert!(
        failures.is_empty(),
        "{} syntax failures; see target/wasm-syntax/failures.txt",
        failures.len()
    );
    assert!(difference.is_none(), "{}", difference.unwrap_or_default());
}

/// The listing of every fixture, instruction by instruction, against the
/// one the toolchain's disassembler prints, which gives each instruction's
/// offset in the file. Skipped without that tool.
#[test]
fn wasm_listings_match_the_toolchain_disassembler() {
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
        // The disassembler cannot read a module without a name section.
        if fixture.to_string_lossy().contains("stripped") {
            continue;
        }
        let path = common::fixtures_dir().join(&fixture);
        let output = Command::new("llvm-objdump")
            .args(["-d", "--no-show-raw-insn"])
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
            let text = fields[1..]
                .iter()
                .map(|field| field.trim())
                .filter(|field| !field.is_empty())
                .collect::<Vec<_>>()
                .join(" ");
            // Leave out the disassembler's comments, which number the labels.
            let text = text.split(" #").next().unwrap_or_default().trim_end();
            // It names the select that takes its type from its operands
            // `f32.select` whatever that type is, and leaves out the type of
            // an indirect call.
            let text = match text {
                "f32.select" => "select".to_owned(),
                text => text.to_owned(),
            };
            expected.insert(CODE + address, text);
        }
        let binary = Binary::open(&path).unwrap();
        for function in defined(&binary) {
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
                if line.instruction.starts_with(".local") {
                    continue;
                }
                let text = line.instruction.split(" (type").next().unwrap_or_default();
                assert_eq!(
                    Some(text),
                    expected.get(&line.addr).map(String::as_str),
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

/// A preview ends at the first instruction after which the code does not
/// go on: a trap, an unconditional branch, a return or a tail call.
#[test]
fn wasm_previews_end_at_the_first_exit() {
    let mut ended_by = std::collections::BTreeMap::<String, usize>::new();
    for fixture in fixtures() {
        let binary = Binary::open(&common::fixtures_dir().join(&fixture)).unwrap();
        for function in defined(&binary) {
            let size = function.size.unwrap();
            let lines =
                vlk::disasm::listing(binary.image(), function.addr, size, usize::MAX, &[]).unwrap();
            let exit = lines.iter().position(|line| {
                matches!(
                    line.instruction.split_whitespace().next(),
                    Some(
                        "unreachable"
                            | "br"
                            | "br_table"
                            | "return"
                            | "return_call"
                            | "return_call_indirect"
                    )
                )
            });
            let Some(exit) = exit else {
                continue;
            };
            let preview = vlk::disasm::preview(binary.image(), function.addr, size, usize::MAX);
            assert_eq!(
                preview.len(),
                exit + 1,
                "{} at {:#x}: {preview:#?}",
                fixture.display(),
                function.addr
            );
            let word = lines[exit].instruction.split_whitespace().next().unwrap();
            *ended_by.entry(word.to_owned()).or_default() += 1;
        }
    }
    assert!(ended_by.contains_key("br_table"), "{ended_by:?}");
}

/// A function takes and returns what its type says, and a call to an
/// import is named after it.
#[test]
fn wasm_signatures_follow_the_function_types() {
    let mut binary = Binary::open(&common::fixtures_dir().join("wasm/memory.O2.wasm")).unwrap();
    let address = binary.find("__wasm_call_ctors").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("void __wasm_call_ctors(void)"), "{code}");
    let address = binary.find("string_length").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("strlen(s)"), "{code}");
    let mut binary =
        Binary::open(&common::fixtures_dir().join("wasm/float.O2.stripped.wasm")).unwrap();
    let all: String = defined(&binary)
        .iter()
        .map(|function| binary.decompile(function.addr, None, None).unwrap())
        .collect();
    assert!(all.contains("double "), "{all}");
    assert!(all.contains("float "), "{all}");
}

/// The exports name the functions and globals of a module without a name
/// section.
#[test]
fn wasm_exports_name_functions_and_data() {
    let path = common::fixtures_dir().join("wasm/l4_memory.O2.stripped.wasm");
    let mut binary = Binary::open(&path).unwrap();
    assert!(binary.image().stripped);
    let names: BTreeSet<String> = defined(&binary)
        .into_iter()
        .filter_map(|function| function.name)
        .collect();
    assert!(names.contains("array_sum"), "{names:?}");
    let all: String = defined(&binary)
        .iter()
        .map(|function| binary.decompile(function.addr, None, None).unwrap())
        .collect();
    assert!(all.contains("banner"), "{all}");
    assert!(all.contains("g_counter"), "{all}");
}
