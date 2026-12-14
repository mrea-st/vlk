//! Big-endian ARM objects hold their instructions big-endian too (`BE32`), which a
//! linker turns little-endian for `BE8`; vlk reads them as that linker would, and
//! recovers the prototypes it recovers from the little-endian build.

mod common;

use std::process::Command;

use vlk::service::Binary;

#[test]
fn be32_objects_decompile_as_their_little_endian_builds() {
    let scratch = common::root().join("target/arm32-be32");
    std::fs::create_dir_all(&scratch).unwrap();
    let mut compared = 0;
    for case in ["hard_float", "aggregates32"] {
        let source = common::root().join(format!("tests/cases/{case}.c"));
        for mode in ["-marm", "-mthumb"] {
            for level in ["-O0", "-O2"] {
                let mut printed = Vec::new();
                for target in [
                    "armv7-unknown-linux-gnueabihf",
                    "armebv7-unknown-linux-gnueabihf",
                ] {
                    let object = scratch.join(format!("{case}{mode}{level}.{target}.o"));
                    let mut compiler = Command::new("clang");
                    compiler
                        .arg(format!("--target={target}"))
                        .args([
                            "-c",
                            "-fno-pic",
                            "-fno-inline",
                            "-mfloat-abi=hard",
                            mode,
                            level,
                        ])
                        .arg(&source)
                        .arg("-o")
                        .arg(&object);
                    if !common::compiler::run(&mut compiler, None).status.success() {
                        vlk_base::skip_test(format!("no compiler for {target} on PATH"));
                        return;
                    }
                    let mut binary = Binary::open(&object).expect("open object");
                    let functions: Vec<(String, u64)> = binary
                        .functions()
                        .iter()
                        .filter_map(|function| Some((function.name.clone()?, function.addr)))
                        .collect();
                    let mut code = Vec::new();
                    for (name, addr) in functions {
                        let c = binary
                            .decompile(addr, None, None)
                            .unwrap_or_else(|error| error.to_string());
                        assert!(!c.contains("unsupported"), "{target}{mode}{level}: {c}");
                        let prototype = c
                            .lines()
                            .skip_while(|line| !line.starts_with("/* vlk pseudo-C"))
                            .nth(1)
                            .unwrap_or(&c)
                            .to_owned();
                        code.push((name, prototype));
                    }
                    printed.push(code);
                }
                assert!(
                    printed[1]
                        .iter()
                        .any(|(_, c)| c.contains("float") || c.contains("double"))
                );
                assert_eq!(printed[0].len(), printed[1].len(), "{case}{mode}{level}");
                // Without debug information the word pairs of aggregates are inferred
                // from how the words are used, which still depends on the byte order.
                if case == "hard_float" {
                    for (little, big) in printed[0].iter().zip(&printed[1]) {
                        assert_eq!(little, big, "{case}{mode}{level}");
                    }
                }
                compared += 1;
            }
        }
    }
    assert_eq!(compared, 8);
}
