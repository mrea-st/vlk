use crate::common;

use std::collections::BTreeMap;
use std::process::Command;

use serde_json::{Value, json};

use vlk::service::Binary;

const SOURCE: &str = include_str!("cases/c/instruction_addresses.c");
const FUNCTIONS: &[&str] = &[
    "address_add",
    "address_store",
    "address_branch",
    "address_call",
];

fn comment(line: &str) -> Option<(&str, u64)> {
    let Some((code, suffix)) = line.rsplit_once(" /* 0x") else {
        return None;
    };
    let Some(digits) = suffix.strip_suffix(" */") else {
        return None;
    };
    match u64::from_str_radix(digits, 16) {
        Ok(address) => Some((code.trim_end(), address)),
        Err(_) => None,
    }
}

#[test]
fn addresses_are_printed_only_where_they_are_asked_for() {
    let object = common::fixtures_dir().join("l2_loop_x64.o");
    common::script(&format!(
        r#"
const b = vlk.open({object:?}, {{cache:false}});
const f = b.getFunction('sum_while');
if (!f.decompile({{addresses:true}}).includes('/* 0x')) throw new Error('missing addresses');
if (f.decompile().includes('/* 0x')) throw new Error('option leaked');
if (!b.decompile([f], {{addresses:true}})[0].code.includes('/* 0x')) throw new Error('missing batch addresses');
if (b.decompile([f])[0].code.includes('/* 0x')) throw new Error('batch option leaked');
"#
    ));
    let output = common::command_line()
        .args(["-D", "--json"])
        .arg(&object)
        .args(["sum_while", "find_first"])
        .output()
        .expect("CLI starts");
    assert!(output.status.success(), "{output:?}");
    let response: Value = serde_json::from_slice(&output.stdout).expect("response is JSON");
    let code = response["code"].as_str().expect("response contains text");
    assert_eq!(
        response["addresses"],
        json!(vlk::render::instruction_addresses(code))
    );
    assert!(
        !response["addresses"]
            .as_object()
            .expect("address map is an object")
            .is_empty()
    );
    for (line, addresses) in response["addresses"]
        .as_object()
        .expect("address map is an object")
    {
        let line: usize = line.parse().expect("line number is an integer");
        let text = code.lines().nth(line - 1).expect("mapped line exists");
        for address in addresses.as_array().expect("line addresses are a list") {
            assert!(
                text.contains(address.as_str().expect("response contains text")),
                "{text}"
            );
        }
    }
}

#[test]
fn comments_name_the_instructions_of_the_effects() {
    let program = common::Program::default();
    for (isa, target) in [
        ("x86_64", "x86_64-unknown-linux-gnu"),
        ("i386", "i386-unknown-linux-gnu"),
        ("aarch64", "aarch64-unknown-linux-gnu"),
        ("arm32", "armv7-unknown-linux-gnueabihf"),
    ] {
        for optimization in ["O0", "O2"] {
            let directory = common::scratch(&format!("instruction-addresses-{isa}-{optimization}"));
            let source = directory.join("effects.c");
            let object = directory.join("effects.o");
            let mut compiler = Command::new("clang");
            compiler
                .arg(format!("--target={target}"))
                .args(["-ffreestanding", "-g", "-c"])
                .arg(format!("-{optimization}"))
                .arg(&source)
                .arg("-o")
                .arg(&object);
            common::compiler::compile_file(&mut compiler, &source, SOURCE);

            let mut binary = Binary::open(&object).unwrap();
            let mut printed = String::new();
            let mut pointer_arguments = BTreeMap::new();
            let mut returns = 0;
            let mut stores = 0;
            let mut calls = 0;
            let mut branches = 0;
            for &name in FUNCTIONS {
                let addr = binary.find(name).unwrap().addr;
                let baseline = program.decompile(&mut binary, addr, None).unwrap();
                binary.set_instruction_addresses(true);
                let code = program.decompile(&mut binary, addr, None).unwrap();
                binary.set_instruction_addresses(false);
                assert_eq!(
                    program.decompile(&mut binary, addr, None).unwrap(),
                    baseline
                );
                let mut instructions = BTreeMap::new();
                for line in binary.disasm(addr, usize::MAX).unwrap() {
                    instructions.insert(line.addr, line.instruction);
                }
                let stripped: String = code
                    .lines()
                    .map(|line| {
                        let text = comment(line).map_or(line, |(text, _)| text);
                        format!("{text}\n")
                    })
                    .collect();
                assert_eq!(stripped, baseline, "{isa} {optimization} {name}");
                for line in code.lines() {
                    let Some((text, address)) = comment(line) else {
                        continue;
                    };
                    let instruction = instructions
                        .get(&address)
                        .unwrap_or_else(|| panic!("{line}"));
                    let mnemonic = instruction.split_whitespace().next().unwrap();
                    let predicated = isa == "arm32"
                        && [
                            "eq", "ne", "cs", "cc", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt",
                            "gt", "le",
                        ]
                        .iter()
                        .any(|suffix| mnemonic.ends_with(suffix));
                    let mnemonic = if predicated {
                        &mnemonic[..mnemonic.len() - 2]
                    } else {
                        mnemonic
                    };
                    if text.trim_start().starts_with("return ") {
                        assert!(
                            mnemonic == "ret"
                                || isa == "arm32"
                                    && (mnemonic == "bx" && instruction.contains("lr")
                                        || mnemonic == "pop" && instruction.contains("pc")),
                            "{isa} {optimization}: {line}: {instruction}"
                        );
                        returns += 1;
                    } else if text.contains("address_effect(") {
                        assert!(matches!(mnemonic, "call" | "bl"), "{line}: {instruction}");
                        calls += 1;
                    } else if text.trim_start().starts_with("if (") {
                        assert!(
                            mnemonic.starts_with('j')
                                || predicated
                                || mnemonic.starts_with("b.")
                                || isa == "arm32"
                                    && mnemonic.starts_with('b')
                                    && !matches!(mnemonic, "bl" | "bx")
                                || matches!(mnemonic, "cbz" | "cbnz" | "tbz" | "tbnz"),
                            "{line}: {instruction}"
                        );
                        branches += 1;
                    } else if text.trim_start().starts_with('*') {
                        assert!(
                            matches!(mnemonic, "mov" | "str" | "stur"),
                            "{line}: {instruction}"
                        );
                        if matches!(isa, "x86_64" | "i386") {
                            let destination = instruction.split(',').next().unwrap();
                            assert!(
                                destination.contains('[')
                                    && !destination.contains("rbp")
                                    && !destination.contains("rsp")
                                    && !destination.contains("ebp")
                                    && !destination.contains("esp"),
                                "{instruction}"
                            );
                        } else {
                            assert!(!instruction.contains("[sp"), "{instruction}");
                        }
                        if optimization == "O0" {
                            let operation = if text.contains('^') { "xor" } else { "add" };
                            let preceding: Vec<_> =
                                instructions.range(..address).rev().take(4).collect();
                            assert!(
                                preceding.iter().any(|(_, text)| {
                                    text.starts_with(operation)
                                        || operation == "xor" && text.starts_with("eor")
                                }),
                                "{line}: {preceding:?}"
                            );
                        }
                        stores += 1;
                    } else if text.contains(" = ") {
                        if text.contains('?') {
                            assert!(
                                mnemonic.starts_with("cmov")
                                    || mnemonic == "csel"
                                    || predicated
                                    || isa == "arm32" && mnemonic == "mov",
                                "{line}: {instruction}"
                            );
                        } else {
                            let arithmetic = if text.contains('^') {
                                matches!(mnemonic, "xor" | "eor" | "eors")
                            } else if text.contains("+ 3") {
                                matches!(mnemonic, "add" | "adds" | "lea")
                            } else {
                                false
                            };
                            assert!(
                                arithmetic
                                    || matches!(mnemonic, "mov" | "str" | "stur" | "ldr" | "ldur"),
                                "{line}: {instruction}"
                            );
                        }
                    } else {
                        panic!("uncovered commented statement: {isa} {optimization}: {line}");
                    }
                    assert!(!matches!(text.trim(), "{" | "}" | "} else {"), "{line}");
                }
                if matches!(name, "address_store" | "address_branch") {
                    let signature = code
                        .lines()
                        .find(|line| line.ends_with('{') && line.contains(&format!("{name}(")))
                        .unwrap();
                    let parameter = signature
                        .split_once('(')
                        .unwrap()
                        .1
                        .split(',')
                        .next()
                        .unwrap();
                    pointer_arguments.insert(
                        name,
                        if parameter.contains('*') {
                            "slot"
                        } else {
                            "(uint32_t)(uintptr_t)slot"
                        },
                    );
                }
                printed.push_str(&code);
            }
            assert!(returns >= 4, "{isa} {optimization}: {printed}");
            assert!(stores >= 2, "{isa} {optimization}: {printed}");
            assert_eq!(calls, 1, "{isa} {optimization}: {printed}");
            if optimization == "O0" {
                assert!(branches >= 1, "{isa}: {printed}");
            }

            let source = directory.join("commented.c");
            let mut compiler = Command::new("clang");
            compiler
                .arg(format!("--target={target}"))
                .args([
                    "-ffreestanding",
                    "-std=c11",
                    "-Werror=implicit-function-declaration",
                    "-c",
                ])
                .arg(&source)
                .arg("-o")
                .arg(directory.join("commented.o"));
            common::compiler::compile_file(&mut compiler, &source, &program.joined(&printed));
        }
    }
}
