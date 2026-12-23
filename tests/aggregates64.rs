use crate::common;

use std::fmt::Write as _;

const TARGETS: [(&str, &[&str]); 5] = [
    ("x86_64-linux-gnu", &[]),
    ("aarch64-linux-gnu", &[]),
    ("riscv64-linux-gnu", &["-march=rv64gc", "-mabi=lp64d"]),
    ("powerpc64le-linux-gnu", &[]),
    ("mips64el-linux-gnu", &["-mabi=n64", "-mcpu=mips64r2"]),
];

/// The name and the result type of every function the case defines, in order.
fn functions(source: &str) -> Vec<(&str, &str)> {
    source
        .lines()
        .filter(|line| line.contains(") {"))
        .filter_map(|line| line.split_once('(')?.0.rsplit_once(' '))
        .map(|(result, name)| (name, result))
        .collect()
}

/// Prints what each function named `use_` returns for a few arguments.
fn driver(functions: &[(&str, &str)]) -> String {
    let mut code = String::from("#include <stdio.h>\nint main(void) {\n");
    for (name, result) in functions {
        if name.starts_with("use_") {
            let format = if *result == "double" { "%.9g" } else { "%lld" };
            for argument in [2, 11, 5] {
                writeln!(code, "printf(\"{name} {format}\\n\", {name}({argument}));")
                    .expect("write to a string");
            }
        }
    }
    code.push_str("return 0; }\n");
    code
}

fn run(code: &str) -> String {
    common::compiler::run_c_with("aggregates64", &["-ffp-contract=off"], code)
}

/// Structures returned in registers, of integers, floats and both, reach the
/// caller whole on every 64-bit target: the printed functions compute what
/// the source does. Skipped for a target the compiler does not have.
#[test]
fn structures_returned_in_registers_reach_the_caller_whole() {
    let program = common::Program::default();
    let source = include_str!("cases/aggregates64.c");
    let functions = functions(source);
    let driver = driver(&functions);
    let mut expected = None;
    for (target, flags) in TARGETS {
        for level in ["-O1", "-O2"] {
            let tag = format!("{target}{level}");
            let target = format!("--target={target}");
            let mut all = vec![
                target.as_str(),
                "-g",
                "-ffreestanding",
                "-fno-inline",
                "-ffp-contract=off",
                level,
            ];
            all.extend(flags);
            let Some(mut binary) = common::compiler::object("aggregates64", &all, source) else {
                continue;
            };
            let mut code = String::new();
            for (name, _) in &functions {
                let address = binary.find(name).unwrap().addr;
                code.push_str(&program.decompile(&mut binary, address, None).unwrap());
            }
            for loss in ["also returned by", "also returns", "unsupported"] {
                assert!(!code.contains(loss), "{tag}: {code}");
            }
            let expected = expected.get_or_insert_with(|| run(&format!("{source}{driver}")));
            let printed = run(&format!("{}{driver}", program.joined(&code)));
            assert_eq!(&printed, expected, "{tag}: {code}");
        }
    }
}

/// Without a declaration, a function that fills both integer result
/// registers returns both, the first of which may still hold its argument.
/// Skipped for a target the compiler does not have.
#[test]
fn both_words_of_an_undeclared_result_are_returned() {
    let source = "struct words { long long a, b; };\n\
         __attribute__((noinline)) struct words both(long long a) { struct words r = { a, a + 1 }; return r; }\n\
         long long use(long long x) { struct words r = both(x); return r.a * 3 + r.b; }\n";
    for (target, flags) in TARGETS {
        let target = format!("--target={target}");
        let mut all = vec![target.as_str(), "-O1", "-ffreestanding"];
        all.extend(flags);
        let Some(mut binary) = common::compiler::object("undeclared-pair", &all, source) else {
            continue;
        };
        for (name, expected) in [("both", "a0, a0 + 1 }"), ("use", "both(a0)")] {
            let address = binary.find(name).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(code.contains(expected), "{target}: {code}");
            assert!(!code.contains("also returned"), "{target}: {code}");
        }
    }
}

/// Every function of the aggregate fixtures is declared as its source declares it.
#[test]
fn debug_information_declares_aggregates_as_the_source_does() {
    const KNOWN: &[(&str, &str)] = &[(
        "x86_64 abi_exhaust_seven",
        "where the pair lies on the stack depends on an alignment the file does not state",
    )];
    let words = |text: &str| text.split_whitespace().collect::<Vec<_>>().join(" ");
    let source = std::fs::read_to_string(common::root().join("tests/cases/c/aggregate_abi.c"))
        .expect("the source is there");
    let declared: Vec<String> = source
        .split("\n\n")
        .filter(|part| part.contains("_adjust(") || part.contains("return"))
        .filter_map(|part| Some(format!("{})", words(part.split_once(") {")?.0))))
        .collect();
    assert_eq!(declared.len(), 11, "{declared:?}");
    let mut outcomes = Vec::new();
    for (target, path) in [
        ("x86_64", "metrics/aggregate_abi.x86_64.{}.debug.elf"),
        ("aarch64", "metrics/aggregate_abi.aarch64.{}.debug.elf"),
        ("win64", "metrics/aggregate_abi.win64.{}.debug.dll"),
        ("arm32", "arm32/aggregate_abi.arm.{}.elf"),
        ("arm32be", "arm32be/aggregate_abi.arm.{}.elf"),
        ("riscv32", "riscv32/aggregate_abi.{}.elf"),
        ("riscv64", "riscv64/aggregate_abi.{}.elf"),
        ("mips32", "mips32/aggregate_abi.{}.elf"),
        ("mips32be", "mips32be/aggregate_abi.{}.elf"),
        ("mips32r6", "mips32r6/aggregate_abi.{}.elf"),
        ("mips32r6be", "mips32r6be/aggregate_abi.{}.elf"),
        ("mips64", "mips64/aggregate_abi.{}.elf"),
        ("mips64be", "mips64be/aggregate_abi.{}.elf"),
        ("powerpc", "powerpc/aggregate_abi.{}.elf"),
        ("powerpc64", "powerpc64/aggregate_abi.{}.elf"),
    ] {
        for level in ["O0", "O2"] {
            let mut binary = common::fixture(path.replace("{}", level));
            for declaration in &declared {
                let name = declaration
                    .split(['(', ' '])
                    .find(|word| {
                        word.starts_with("abi_") && declaration.contains(&format!("{word}("))
                    })
                    .expect("a function has a name");
                let code = common::printed(&mut binary, name);
                let outcome = if words(&code).contains(&format!("{declaration} {{")) {
                    Ok(())
                } else {
                    Err(format!("{level}: not `{declaration}`:\n{code}"))
                };
                outcomes.push((format!("{target} {name}"), outcome));
            }
        }
    }
    common::only_known_gaps(KNOWN, &outcomes);
}
