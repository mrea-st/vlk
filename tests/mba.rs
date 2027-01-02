use crate::common;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use vlk::service::Binary;

fn fixtures() -> &'static Path {
    static DIRECTORY: OnceLock<PathBuf> = OnceLock::new();
    DIRECTORY.get_or_init(|| common::built("make_mba_fixtures.sh", &[]))
}

const CASES: &[(&str, &str)] = &[
    ("mba_add", "x + y"),
    ("mba_xor", "x ^ y"),
    ("mba_or", "x | y"),
    ("mba_identity", "x"),
    ("mba_constant", "42ull"),
    ("mba_scaled", "7 * y"),
    ("mba_square", "2 * x * y"),
    ("different_coefficient", "(x ^ y) + 3 * (x & y)"),
    ("unchanged_shift", "(x ^ y) + ((x & y) >> 1)"),
    ("mba_add32", "(uint32_t)((uint32_t)x + (uint32_t)y)"),
    ("mba_add16", "(uint16_t)((uint16_t)x + (uint16_t)y)"),
    ("mba_add8", "(uint8_t)((uint8_t)x + (uint8_t)y)"),
    ("mba_product", "x * y"),
    ("mba_four", "x + w"),
    ("mba_nested", "x + z"),
    ("mba_scaled_xor", "0xdead * (x ^ y) + 0xc0de"),
    ("mba_steps", "x + y"),
    ("mba_steps32", "(uint32_t)((uint32_t)x + (uint32_t)y)"),
];

#[test]
fn printed_functions_match_native_source_and_formulas() {
    for isa in ["x86_64", "aarch64"] {
        for optimization in ["O0", "O2"] {
            let path = fixtures().join(format!("{isa}_{optimization}.o"));
            let mut binary = Binary::open(&path).unwrap();
            let mut source = String::from("#include <stdint.h>\n");
            for &(name, _) in CASES {
                source.push_str(&format!("#define {name} reference_{name}\n"));
            }
            source.push_str(include_str!("cases/mba/expressions.c"));
            for &(name, _) in CASES {
                source.push_str(&format!("\n#undef {name}\n"));
            }
            let mut checks = String::new();
            for &(name, expected) in CASES {
                let address = binary.find(name).unwrap().addr;
                let printed = binary.decompile(address, None).unwrap();
                let count = binary
                    .analysis(address, None)
                    .unwrap()
                    .simplification
                    .mba_expressions_simplified;
                eprintln!(
                    "{isa} {optimization} {name}: {} rewrites={count} lines={} bytes={}",
                    if count == 0 {
                        "unchanged"
                    } else {
                        "simplified"
                    },
                    printed.lines().count(),
                    printed.len()
                );
                if name.starts_with("unchanged_") {
                    assert_eq!(count, 0, "{printed}");
                }
                if optimization == "O0"
                    && [
                        "mba_add",
                        "mba_xor",
                        "mba_or",
                        "mba_identity",
                        "mba_constant",
                        "mba_scaled",
                        "mba_product",
                        "mba_four",
                        "mba_nested",
                        "mba_scaled_xor",
                        "mba_steps",
                    ]
                    .contains(&name)
                {
                    assert!(count > 0, "{isa} {name}: {printed}");
                    assert!(!printed.contains(" & "), "{printed}");
                    assert_eq!(
                        printed.matches(" ^ ").count(),
                        usize::from(name.ends_with("xor")),
                        "{printed}"
                    );
                }
                source.push_str(&printed);
                // Constant/identity simplification can remove an unused parameter.
                let params = binary
                    .analysis(address, None)
                    .unwrap()
                    .ir
                    .declaration
                    .params
                    .len();
                let all = match name {
                    "mba_four" => "x, y, z, w",
                    "mba_nested" => "x, y, z",
                    _ => "x, y",
                };
                let args = match params {
                    count if count == all.split(',').count() => all,
                    0 => "",
                    1 if name == "mba_scaled" => "y",
                    1 => "x",
                    _ => panic!("unexpected parameter count: {printed}"),
                };
                let result_type = match name {
                    "mba_add32" | "mba_steps32" => "uint32_t",
                    "mba_add16" => "uint16_t",
                    "mba_add8" => "uint8_t",
                    _ => "uint64_t",
                };
                checks.push_str(&format!("if ((uint64_t)({result_type}){name}({args}) != (uint64_t)({expected}) || reference_{name}({all}) != (uint64_t)({expected})) return {index};\n", index = checks.lines().count() + 1));
            }
            source.push_str(&format!(r#"
int main(void) {{
    const uint64_t edges[] = {{0,1,2,0x7f,0x80,0xff,0xffff,0x7fffffff,0x80000000,0xffffffff,0x7fffffffffffffff,0x8000000000000000,UINT64_MAX}};
    uint64_t seed = 0x8f4a7c159e3779b9ull;
    for (unsigned i = 0; i < 65536; ++i) {{
        seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
        uint64_t x = i < 169 ? edges[i / 13] : seed;
        seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
        uint64_t y = i < 169 ? edges[i % 13] : seed;
        uint64_t z = y * 3 + 1, w = ~x ^ y >> 7;
        {checks}
    }}
    return 0;
}}
"#));
            let file = fixtures().join(format!("{isa}_{optimization}.c"));
            for level in ["-O0", "-O2"] {
                let executable = file.with_extension(format!("{level}.exe"));
                let mut compiler = Command::new("clang");
                compiler
                    .args([
                        "-std=c11",
                        "-Werror=implicit-function-declaration",
                        "-fsanitize=undefined",
                        "-fno-sanitize-recover=undefined",
                        level,
                    ])
                    .arg(&file)
                    .arg("-o")
                    .arg(&executable);
                common::compiler::compile_file(&mut compiler, &file, &source);
                let output = Command::new(&executable).output().unwrap();
                assert!(
                    output.status.success(),
                    "{isa} {optimization} {level}: {output:?}"
                );
            }
        }
    }
}

#[test]
fn a_card_counts_the_simplified_expressions() {
    let mut binary = Binary::open(&fixtures().join("x86_64_O0.o")).unwrap();
    let address = binary.find("mba_add").unwrap().addr;
    let card = binary
        .card(address, vlk::card::DEFAULT_BUDGET, None)
        .unwrap();
    assert!(card.simplification.simplified);
    assert!(card.simplification.mba_expressions_simplified > 0);
}

#[test]
fn complemented_structure_indexes_keep_named_fields() {
    let mut binary = Binary::open(&common::fixtures_dir().join("rust_probe")).unwrap();
    let address = binary
        .image()
        .functions
        .values()
        .find(|function| {
            function.name.as_deref().is_some_and(|name| {
                name.starts_with("core::slice::sort::stable::drift::sort::<")
                    && name.contains("gimli::common::DebugInfoOffset")
            })
        })
        .expect("the fixture includes stable sorting")
        .addr;
    let printed = binary.decompile(address, None).unwrap();
    assert!(
        printed
            .lines()
            .any(|line| line.contains("[~") && line.contains("].f_8")),
        "{printed}"
    );
}
