//! Export hash comparisons checked against source execution.

use crate::common;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use serde_json::json;
use vlk::service::Binary;

fn fixtures() -> &'static Path {
    static DIRECTORY: OnceLock<PathBuf> = OnceLock::new();
    DIRECTORY.get_or_init(|| common::built("make_api_hash_fixtures.sh", &[]))
}

fn assert_decompiled_code_compiles(binary: &mut Binary, address: u64, label: &str) {
    let code = binary
        .decompile(address, None)
        .unwrap_or_else(|error| panic!("{label}: {error}"));
    common::compiler::compiles("assert-decompiled-code", &code);
}

#[test]
fn hash_comparisons_reach_indirect_calls() {
    let mut outcomes = Vec::new();
    for architecture in ["x86_64", "i386", "aarch64"] {
        for optimization in ["O0", "O2"] {
            let mut binary =
                Binary::open(&fixtures().join(format!("{architecture}.{optimization}.elf")))
                    .unwrap();
            for routine in [
                "ror13", "djb2", "fnv1a", "seeded", "wide", "crc32", "custom", "pe", "elf",
            ] {
                let name = format!("case_{routine}");
                let case = format!("{architecture} {optimization} {routine}");
                let address = binary.find(&name).unwrap().addr;
                let summary = common::json(&binary.summary(address, None).unwrap());
                let hashes = summary["apiHashes"].as_array().unwrap();
                if hashes.is_empty() {
                    outcomes.push((case, Err("unresolved".to_owned())));
                    continue;
                }
                assert_eq!(hashes.len(), 1, "{summary}");
                assert_eq!(hashes[0]["candidates"], json!(["puts"]), "{summary}");
                assert_eq!(hashes[0]["complete"], true, "{summary}");
                let call = summary["calls"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|call| {
                        call["block"] == hashes[0]["block"]
                            && call["statement"] == hashes[0]["statement"]
                    })
                    .unwrap();
                assert_eq!(call["indirect"], hashes[0]["use"] == "called");
                let code = binary.decompile(address, None).unwrap();
                assert!(code.contains("candidates puts"), "{code}");
                outcomes.push((case, Ok(())));
            }
        }
    }
    common::only_known_gaps(&[], &outcomes);
}

#[test]
fn addresses_that_are_stored_or_returned_keep_their_names() {
    for architecture in ["x86_64", "i386", "aarch64", "arm32", "riscv64"] {
        for optimization in ["O0", "O2"] {
            let path = fixtures().join(format!("{architecture}.{optimization}.elf"));
            let mut binary = Binary::open(&path).unwrap();
            for (name, usage) in [("store_ror13", "stored"), ("return_ror13", "returned")] {
                let label = format!("{architecture} {optimization} {name}");
                let address = binary.find(name).unwrap().addr;
                let summary = common::json(&binary.summary(address, None).unwrap());
                let hashes = summary["apiHashes"].as_array().unwrap();
                assert_eq!(hashes.len(), 1, "{label}: {summary}");
                assert_eq!(hashes[0]["use"], usage, "{label}: {summary}");
                assert_eq!(
                    hashes[0]["candidates"],
                    json!(["puts"]),
                    "{label}: {summary}"
                );
            }
            let address = binary.find("return_entry").unwrap().addr;
            let summary = common::json(&binary.summary(address, None).unwrap());
            assert_eq!(
                summary["apiHashes"],
                json!([]),
                "a key is no hash: {summary}"
            );
        }
    }
}

#[test]
fn collisions_and_unknown_names_remain_explicit() {
    for architecture in ["x86_64", "i386", "aarch64"] {
        for optimization in ["O0", "O2"] {
            let mut binary =
                Binary::open(&fixtures().join(format!("{architecture}.{optimization}.elf")))
                    .unwrap();
            let address = binary.find("case_unknown").unwrap().addr;
            let summary = common::json(&binary.summary(address, None).unwrap());
            assert_eq!(
                summary["apiHashes"].as_array().unwrap().len(),
                1,
                "{summary}"
            );
            assert_eq!(
                summary["apiHashes"][0]["candidates"],
                json!([]),
                "{summary}"
            );
            assert_eq!(summary["apiHashes"][0]["complete"], true);
            let address = binary.find("case_collision").unwrap().addr;
            let summary = common::json(&binary.summary(address, None).unwrap());
            let hashes = summary["apiHashes"].as_array().unwrap();
            if optimization == "O2" {
                assert!(
                    hashes.is_empty(),
                    "{architecture} {optimization}: {summary}"
                );
                continue;
            }
            assert_eq!(hashes.len(), 1, "{architecture} {optimization}: {summary}");
            let candidates = hashes[0]["candidates"].as_array().unwrap();
            assert!(candidates.contains(&json!("puts")), "{summary}");
            assert!(candidates.contains(&json!("malloc")), "{summary}");
            assert_eq!(hashes[0]["complete"], true, "{summary}");
        }
    }
}

#[test]
fn inlined_and_dynamic_symbol_resolvers_are_emulated() {
    let reference = Command::new(fixtures().join("resolvers-reference"))
        .status()
        .expect("running the native resolver reference");
    assert!(
        reference.success(),
        "native resolver reference failed: {reference}"
    );
    for architecture in ["x86_64", "i386", "aarch64"] {
        for optimization in ["O0", "O2"] {
            let path = fixtures().join(format!("resolvers.{architecture}.{optimization}.elf"));
            let mut binary = Binary::open(&path).unwrap();
            for (name, candidate, complete) in [
                ("case_inline", json!(["puts"]), false),
                ("case_dynamic", json!(["puts"]), false),
                ("case_dynamic_unknown", json!([]), true),
            ] {
                let address = binary.find(name).unwrap().addr;
                let summary = common::json(&binary.summary(address, None).unwrap());
                let hashes = summary["apiHashes"].as_array().unwrap();
                assert_eq!(
                    hashes.len(),
                    1,
                    "{architecture} {optimization} {name}: {summary}"
                );
                assert_eq!(hashes[0]["candidates"], candidate);
                assert_eq!(hashes[0]["complete"], complete);
                let code = binary.decompile(address, None).unwrap();
                if name != "case_dynamic_unknown" {
                    assert!(code.contains("candidates puts"), "{code}");
                }
            }
        }
    }
}

#[test]
fn peb_resolver_uses_synthetic_windows_exports() {
    for architecture in ["win64", "win32"] {
        let path = fixtures().join(format!("windows.{architecture}.dll"));
        let mut binary = Binary::open(&path).unwrap();
        // The second resolver is given a library, here one only known when the program runs.
        for (case, found) in [
            ("case_pe", "GetCurrentProcessId"),
            ("case_library", "NtCreateThreadEx"),
        ] {
            let address = binary.find(case).unwrap().addr;
            let summary = common::json(&binary.summary(address, None).unwrap());
            let hashes = summary["apiHashes"].as_array().unwrap();
            assert_eq!(hashes.len(), 1, "{architecture}: {summary}");
            assert_eq!(hashes[0]["candidates"], json!([found]));
            assert_eq!(hashes[0]["complete"], false);
            let code = binary.decompile(address, None).unwrap();
            assert!(code.contains(&format!("candidates {found}")), "{code}");
        }
    }
}

#[test]
fn long_hash_stops_consistently() {
    for architecture in ["x86_64", "i386", "aarch64"] {
        let path = fixtures().join(format!("{architecture}.O0.elf"));
        let mut previous = None;
        for _ in 0..2 {
            let mut binary = Binary::open(&path).unwrap();
            let address = binary.find("case_long_hash").unwrap().addr;
            let summary = common::json(&binary.summary(address, None).unwrap());
            let hashes = &summary["apiHashes"];
            assert_eq!(hashes.as_array().unwrap().len(), 1, "{summary}");
            assert_eq!(hashes[0]["complete"], false, "{summary}");
            let code = binary.decompile(address, None).unwrap();
            let result = (hashes.clone(), code);
            if let Some(previous) = &previous {
                assert_eq!(&result, previous);
            }
            previous = Some(result);
        }
    }
}

#[test]
fn printed_calls_execute_with_matching_and_missing_exports() {
    for architecture in ["x86_64", "i386", "aarch64"] {
        for optimization in ["O0", "O2"] {
            let mut binary =
                Binary::open(&fixtures().join(format!("{architecture}.{optimization}.elf")))
                    .unwrap();
            for (routine, hash) in [
                ("ror13", "0xe3a01db3"),
                ("djb2", "0x7c9c7b11"),
                ("fnv1a", "0x9c67d227"),
                ("seeded", "0x89112f9d"),
                ("wide", "0x9c67d227"),
                ("crc32", "0x9a1e494f"),
                ("custom", "0x7661fdcd"),
            ] {
                let name = format!("case_{routine}");
                let address = binary.find(&name).unwrap().addr;
                let mut code = binary.decompile(address, None).unwrap();
                let declared = format!(" resolve_{routine}(");
                let resolver = code
                    .lines()
                    .find(|line| !line.starts_with(' ') && line.contains(&declared))
                    .and_then(|line| line.strip_suffix(';'))
                    .unwrap_or_else(|| panic!("no declaration of resolve_{routine}: {code}"));
                let hashed = resolver.trim_end_matches(')').rsplit(' ').next().unwrap();
                code.push_str(&format!(
                    r#"
static int missing;
static uint64_t callback(uint32_t value) {{ return (value * 33u) ^ 0xa5a5a5a5u; }}
{resolver} {{
    if ((uint32_t){hashed} != {hash} || missing) return 0;
    return {};
}}
int main(void) {{
    uint32_t values[] = {{0, 1, 255, 65535, 0x7fffffff, 0x80000000, 0xffffffff}};
    for (missing = 0; missing <= 1; ++missing) {{
        for (unsigned i = 0; i < sizeof(values) / sizeof(values[0]); ++i) {{
            uint32_t actual = (uint32_t){};
            uint32_t expected = {};
            if (actual != expected) return 1;
        }}
    }}
    return 0;
}}
"#,
                    if architecture == "i386" {
                        "0x12345678"
                    } else {
                        "(uintptr_t)callback"
                    },
                    if architecture == "i386" {
                        format!("{name}()")
                    } else {
                        format!("{name}((int32_t)values[i])")
                    },
                    if architecture == "i386" {
                        "missing ? 0 : 0x12345678"
                    } else {
                        "missing ? 0xffffffff : (uint32_t)callback(values[i])"
                    },
                ));

                common::compiler::run_c("printed-calls-execute", &code);
            }
        }
    }
}

#[test]
fn every_fixture_function_compiles_as_c() {
    for architecture in ["x86_64", "i386", "aarch64"] {
        for optimization in ["O0", "O2"] {
            let mut binary =
                Binary::open(&fixtures().join(format!("{architecture}.{optimization}.elf")))
                    .unwrap();
            for function in binary.functions() {
                let code = binary
                    .decompile(function.addr, None)
                    .unwrap_or_else(|error| {
                        panic!("{architecture} {optimization} {:?}: {error}", function.name)
                    });
                common::compiler::compiles("every-fixture-function", &code);
            }
        }
    }
    for architecture in ["x86_64", "i386", "aarch64"] {
        for optimization in ["O0", "O2"] {
            let path = fixtures().join(format!("resolvers.{architecture}.{optimization}.elf"));
            let mut binary = Binary::open(&path).unwrap();
            for name in ["case_inline", "case_dynamic", "case_dynamic_unknown"] {
                let address = binary.find(name).unwrap().addr;
                assert_decompiled_code_compiles(
                    &mut binary,
                    address,
                    &format!("{architecture} {optimization} {name}"),
                );
            }
        }
    }
    for architecture in ["win64", "win32"] {
        let path = fixtures().join(format!("windows.{architecture}.dll"));
        let mut binary = Binary::open(&path).unwrap();
        let address = binary.find("case_pe").unwrap().addr;
        assert_decompiled_code_compiles(&mut binary, address, architecture);
    }
}

#[test]
fn emulated_hash_routines_match_native_execution() {
    let mut names: Vec<String> = ["", "a", "puts", "VirtualAlloc", "GetProcAddress", "\u{ff}"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    for length in [2, 3, 4, 7, 8, 15, 16, 31, 32, 63, 127] {
        let mut name = String::new();
        for index in 0..length {
            name.push((33 + (index * 29 % 93)) as u8 as char);
        }
        names.push(name);
    }
    let routines = ["ror13", "djb2", "fnv1a", "crc32", "custom"];
    let expected: Vec<Vec<u64>> = (0..routines.len())
        .map(|index| {
            let native = Command::new(fixtures().join("reference"))
                .arg(index.to_string())
                .args(&names)
                .output()
                .unwrap();
            assert!(native.status.success());
            let text = String::from_utf8(native.stdout).unwrap();
            text.lines().map(|line| line.parse().unwrap()).collect()
        })
        .collect();
    for architecture in ["x86_64", "i386", "aarch64"] {
        for optimization in ["O0", "O2"] {
            let binary =
                Binary::open(&fixtures().join(format!("{architecture}.{optimization}.elf")))
                    .unwrap();
            for (routine, expected) in routines.iter().zip(&expected) {
                assert_eq!(expected.len(), names.len());
                for (name, expected) in names.iter().zip(expected) {
                    let mut bytes = name.as_bytes().to_vec();
                    bytes.push(0);
                    let options = serde_json::from_value(json!({
                        "arguments": ["0x10000000"],
                        "memory": [{"address":"0x10000000", "bytes":bytes}],
                    }))
                    .unwrap();
                    let report = vlk::emulation::run(&binary, routine, &options, None).unwrap();
                    assert_eq!(
                        report.reason, "return",
                        "{architecture} {optimization} {routine}: {report:?}"
                    );
                    assert_eq!(
                        vlk::addr::parse(&report.return_value).unwrap() & 0xffff_ffff,
                        *expected
                    );
                }
            }
        }
    }
}
