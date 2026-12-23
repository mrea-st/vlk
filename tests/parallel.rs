use crate::common;

use std::process::{Command, Output};
use vlk::service::Binary;

fn cli(fixture: &str, threads: impl ToString, operation: &str, selectors: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_vlk"))
        .env("VLK_THREADS", threads.to_string())
        .arg(operation)
        .arg(common::fixtures_dir().join(fixture))
        .args(selectors)
        .output()
        .expect("the CLI can run on a fixture")
}

#[test]
fn a_thread_limit_that_is_no_positive_number_is_an_error() {
    for limit in ["0", "-1", "many", ""] {
        let output = cli("arm64.o", limit, "--functions", &[]);
        assert!(!output.status.success(), "{limit:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("VLK_THREADS"),
            "{output:?}"
        );
    }
}

#[test]
fn whole_binary_c_and_navigation_are_identical_across_thread_limits() {
    for fixture in [
        "arm64.o",
        "calls_a64.elf",
        "cpp_virtual_x64.elf",
        "arm64_loops_stripped.o",
        "metrics/l0_arith.i386.O2.debug.elf",
        "arm32/control.arm.O2.elf",
        "arm32/control.thumb.O2.elf",
        "metrics/struct_calls.x86_64.O2.stripped.elf",
        "go_probe_arm64",
    ] {
        let one = cli(fixture, 1, "--decompile", &[]);
        let many = cli(fixture, 4, "--decompile", &["*"]);
        assert_eq!(one.status.code(), many.status.code(), "{fixture}");
        assert_eq!(one.stderr, many.stderr, "{fixture}");
        assert_eq!(one.stdout, many.stdout, "{fixture}");
        assert!(!one.stdout.is_empty(), "{fixture}");

        let mut binary = Binary::open(&common::fixtures_dir().join(fixture)).unwrap();
        let addresses: Vec<_> = binary.image().functions.keys().copied().collect();
        let units: Vec<_> = binary
            .decompile_many(&addresses, None)
            .unwrap()
            .into_iter()
            .flatten()
            .collect();
        assert_eq!(
            String::from_utf8(one.stdout).unwrap(),
            vlk::render::join(&units),
            "{fixture}"
        );

        let one = cli(fixture, 1, "--xrefs", &["0x0"]);
        let many = cli(fixture, 4, "--xrefs", &["0x0"]);
        assert!(one.status.success(), "{fixture}: {:?}", one.stderr);
        assert_eq!(one.status.code(), many.status.code(), "{fixture}");
        assert_eq!(one.stderr, many.stderr, "{fixture}");
        assert_eq!(one.stdout, many.stdout, "{fixture}");
    }
}

/// A call passes what the definition of its callee declares whether that is printed too,
/// or not.
#[test]
fn a_whole_program_holds_each_function_as_it_is_printed_alone() {
    for fixture in [
        "calls_a64.elf",
        "metrics/struct_calls.x86_64.O2.stripped.elf",
        "metrics/struct_calls.aarch64.O2.stripped.elf",
        "metrics/l0_arith.i386.O2.debug.elf",
    ] {
        let mut binary = Binary::open(&common::fixtures_dir().join(fixture)).unwrap();
        let alone: Vec<_> = binary
            .code_functions()
            .into_iter()
            .filter_map(|address| binary.decompile_unit(address, None).ok())
            .collect();
        assert_eq!(
            String::from_utf8(cli(fixture, 4, "--decompile", &["*"]).stdout).unwrap(),
            vlk::render::join(&alone),
            "{fixture}"
        );
    }
}

/// The structure definitions of a prelude, each without its tag and with every
/// member that holds a pointer or a 64-bit word written alike.
fn definition_shapes(code: &str) -> Vec<String> {
    let prelude = code
        .split("/* end vlk prelude */")
        .next()
        .unwrap_or_default();
    let mut shapes = Vec::new();
    let mut rest = prelude;
    while let Some(start) = rest.find("\nstruct ") {
        rest = &rest[start + 1..];
        let Some(open) = rest.find('{').filter(|open| !rest[..*open].contains(';')) else {
            rest = &rest[1..];
            continue;
        };
        let Some(close) = rest.find("};") else {
            break;
        };
        let members = rest[open + 1..close]
            .split(';')
            .map(str::trim)
            .filter(|member| !member.is_empty())
            .map(|member| match member.rsplit_once(' ') {
                Some((ty, name))
                    if name.starts_with("f_")
                        && (ty.ends_with('*') || ty == "uint64_t" || ty == "int64_t") =>
                {
                    format!("word {name}")
                }
                _ => member.to_owned(),
            })
            .collect::<Vec<_>>()
            .join("; ");
        shapes.push(members);
        rest = &rest[close..];
    }
    shapes
}

#[test]
fn a_program_defines_each_structure_it_shares_once() {
    for fixture in [
        "metrics/struct_calls.x86_64.O2.stripped.elf",
        "metrics/struct_calls.aarch64.O2.stripped.elf",
        "metrics/struct_calls.win64.O0.stripped.dll",
    ] {
        let output = cli(fixture, 4, "--decompile", &["*"]);
        assert!(output.status.success(), "{fixture}");
        let shapes = definition_shapes(&String::from_utf8(output.stdout).unwrap());
        assert!(!shapes.is_empty(), "{fixture}");
        let mut distinct = shapes.clone();
        distinct.sort();
        distinct.dedup();
        assert_eq!(distinct.len(), shapes.len(), "{fixture}: {shapes:#?}");
    }
}

#[test]
fn a_program_prints_each_function_alike_whatever_the_order_it_is_asked_in() {
    for fixture in [
        "metrics/struct_calls.x86_64.O2.stripped.elf",
        "calls_a64.elf",
    ] {
        let path = common::fixtures_dir().join(fixture);
        let mut forward = Binary::open(&path).unwrap();
        let addresses: Vec<_> = forward.image().functions.keys().copied().collect();
        let mut reversed = addresses.clone();
        reversed.reverse();
        let first = forward.decompile_many(&addresses, None).unwrap();
        let mut backward = Binary::open(&path).unwrap();
        let mut second = backward.decompile_many(&reversed, None).unwrap();
        second.reverse();
        for ((address, one), other) in addresses.iter().zip(first).zip(second) {
            assert_eq!(
                one.map(|unit| unit.code())
                    .map_err(|error| error.to_string()),
                other
                    .map(|unit| unit.code())
                    .map_err(|error| error.to_string()),
                "{fixture} 0x{address:x}"
            );
        }
    }
}

#[test]
fn batch_keeps_duplicates_failures_order_and_cached_output() {
    let mut binary = Binary::open(&common::fixtures_dir().join("calls_a64.elf")).unwrap();
    assert!(binary.decompile_many(&[], None).unwrap().is_empty());
    let addresses: Vec<_> = binary.image().functions.keys().copied().take(3).collect();
    assert_eq!(addresses.len(), 3);
    let selected = [addresses[2], u64::MAX, addresses[0], addresses[2]];
    let mut expected = Vec::new();
    for &address in &selected {
        expected.push(
            binary
                .decompile(address, None)
                .map_err(|error| error.to_string()),
        );
    }
    let results = binary.decompile_many(&selected, None).unwrap();
    let actual: Vec<_> = results
        .into_iter()
        .map(|result| {
            result
                .map(|unit| unit.code())
                .map_err(|error| error.to_string())
        })
        .collect();
    assert_eq!(actual, expected);
    let mut fresh = Binary::open(&common::fixtures_dir().join("calls_a64.elf")).unwrap();
    let results = fresh.decompile_many(&selected, None).unwrap();
    let actual: Vec<_> = results
        .into_iter()
        .map(|result| {
            result
                .map(|unit| unit.code())
                .map_err(|error| error.to_string())
        })
        .collect();
    assert_eq!(actual, expected);
    for &address in &addresses {
        assert_eq!(
            fresh.decompile(address, None).unwrap(),
            binary.decompile(address, None).unwrap()
        );
    }
}

#[test]
fn script_batch_matches_a_loop_over_functions() {
    let path = common::fixtures_dir().join("arm64.o");
    let script = format!(
        r#"
const b = vlk.open({path:?});
const functions = b.functions();
const batch = b.decompile(functions);
if (batch.length !== functions.length) throw Error("result count");
for (let i = 0; i < functions.length; i++) {{
  if (batch[i].addr !== functions[i].addr || batch[i].error !== null || batch[i].code !== functions[i].decompile()) throw Error("function output");
}}
"#
    );
    let outcome = vlk::script::Engine::new().unwrap().run(&script, None);
    assert!(outcome.error.is_none(), "{:?}", outcome.error);
}

/// The documented example: the functions a script logs come out as one file,
/// with one prelude.
#[test]
fn logged_batch_results_are_combined_into_one_file() {
    let path = common::fixtures_dir().join("arm64.o");
    let script = format!(
        r#"
const b = vlk.open({path:?});
for (const result of b.decompile(b.functions().slice(0, 5))) {{
  if (result.error !== null) throw new Error(result.error);
  console.log(result.code);
}}
"#
    );
    let outcome = vlk::script::Engine::new().unwrap().run(&script, None);
    assert!(outcome.error.is_none(), "{:?}", outcome.error);
    let mut binary = Binary::open(&path).unwrap();
    let addresses: Vec<_> = binary.image().functions.keys().copied().take(5).collect();
    let units: Vec<_> = addresses
        .iter()
        .map(|&address| binary.decompile_unit(address, None).unwrap())
        .collect();
    let program = vlk::render::joined(&units);
    assert_eq!(
        outcome.output,
        [program.declarations, program.functions.join("\n")].concat()
    );
}

#[test]
fn single_function_batch_reuses_only_the_single_request_summaries() {
    for (fixture, name) in [
        ("go_probe", "main.main"),
        ("rust_probe", "rust_probe::main"),
        ("calls_a64.elf", "factorial"),
    ] {
        let path = common::fixtures_dir().join(fixture);
        let mut single = Binary::open(&path).unwrap();
        let addr = single.find(name).unwrap().addr;
        let expected = single.decompile(addr, None).unwrap();
        let mut batch = Binary::open(&path).unwrap();
        let mut results = batch.decompile_many(&[addr], None).unwrap();
        assert_eq!(results.len(), 1, "{fixture}");
        assert_eq!(results.remove(0).unwrap().code(), expected, "{fixture}");
        // The batch reuses the structures the single request shared, so it
        // summarizes no more than that request did, and alike.
        let single = &single.program().facts().summaries;
        for (addr, summary) in batch.program().facts().summaries.entries() {
            assert_eq!(single.get(addr), Some(summary), "{fixture} {addr:#x}");
        }
    }
}

#[test]
fn timed_out_batch_can_be_retried_and_signatures_match_single_requests() {
    let path = common::fixtures_dir().join("arm64.o");
    let mut binary = Binary::open(&path).unwrap();
    let addresses: Vec<_> = binary.image().functions.keys().copied().collect();
    let deadline = std::time::Instant::now() - std::time::Duration::from_secs(1);
    assert!(matches!(
        binary.decompile_many(&addresses, Some(deadline)),
        Err(vlk::error::Error::TimedOut)
    ));

    let signatures = binary.build_signatures(None).unwrap();
    binary.identify(&signatures, None).unwrap();
    let batch = binary.decompile_many(&addresses, None).unwrap();
    let mut single = Binary::open(&path).unwrap();
    single.identify(&signatures, None).unwrap();
    for (address, result) in std::iter::zip(addresses, batch) {
        assert_eq!(
            result.unwrap().code(),
            single.decompile(address, None).unwrap()
        );
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn repeated_requests_with_signatures_and_annotations_render_the_same() {
    let directory = common::scratch("batch-annotations");
    let source = directory.join("input.c");
    let original = directory.join("original.so");
    let stripped = directory.join("stripped.so");
    std::fs::write(
        &source,
        r#"
__attribute__((visibility("hidden"), noinline)) void *malloc(unsigned long n) {
    volatile unsigned long values[8] = {n, n, n, n, n, n, n, n};
    return (void *)values[n & 7];
}
__attribute__((visibility("hidden"), noinline)) void *invoke(unsigned long n) { return malloc(n); }
void *top(unsigned long n) { return invoke(n); }
"#,
    )
    .unwrap();
    let compiled = Command::new("clang")
        .args([
            "-O1",
            "-fno-builtin",
            "-fPIC",
            "-shared",
            "-nostdlib",
            "-Wl,-Bsymbolic",
        ])
        .arg(&source)
        .arg("-o")
        .arg(&original)
        .output()
        .unwrap();
    assert!(compiled.status.success(), "{:?}", compiled.stderr);
    std::fs::copy(&original, &stripped).unwrap();
    let status = Command::new("strip")
        .arg("--strip-all")
        .arg(&stripped)
        .status()
        .unwrap();
    assert!(status.success());
    let mut named = Binary::open(&original).unwrap();
    let invoke = named.find("invoke").unwrap().addr;
    let top = named.find("top").unwrap().addr;
    let mut database = named.build_signatures(None).unwrap();
    assert!(database.entries.iter().any(|entry| entry.name == "malloc"));
    // The recognized name shows in the annotated caller.
    for entry in &mut database.entries {
        if entry.name == "malloc" {
            entry.name = "abort".to_owned();
        }
    }
    let annotation: vlk::project::Annotation = serde_json::from_value(serde_json::json!({
        "target": {"kind": "parameter", "function": format!("0x{invoke:x}"), "storage": {"kind": "register", "register": 7}},
        "c_type": "uint64_t"
    })).unwrap();
    vlk::project::update(&stripped, |project| {
        project.set(annotation);
        Ok(())
    })
    .unwrap();
    let unrecognized = Binary::open(&stripped)
        .unwrap()
        .decompile(invoke, None)
        .map_err(|error| error.to_string());
    let mut sequential = Binary::open(&stripped).unwrap();
    sequential.identify(&database, None).unwrap();
    let first = sequential
        .decompile(top, None)
        .map_err(|error| error.to_string());
    let second = sequential
        .decompile(top, None)
        .map_err(|error| error.to_string());
    let recognized = sequential
        .decompile(invoke, None)
        .map_err(|error| error.to_string());
    let third = sequential
        .decompile(top, None)
        .map_err(|error| error.to_string());
    assert_ne!(recognized, unrecognized);
    assert_eq!(first, second);
    assert_eq!(first, third);
    let mut batch = Binary::open(&stripped).unwrap();
    batch.identify(&database, None).unwrap();
    let results = batch.decompile_many(&[top, top], None).unwrap();
    let actual: Vec<_> = results
        .into_iter()
        .map(|result| {
            result
                .map(|unit| unit.code())
                .map_err(|error| error.to_string())
        })
        .collect();
    assert_eq!(actual, [first.clone(), first]);
}

#[test]
fn a_printed_program_tests_a_narrow_result_of_its_own_function_in_place() {
    let mut binary = Binary::open(&common::fixtures_dir().join("rust_probe")).unwrap();
    let addresses: Vec<_> = binary.image().functions.keys().copied().collect();
    let units: Vec<_> = binary
        .decompile_many(&addresses, None)
        .unwrap()
        .into_iter()
        .flatten()
        .collect();
    let program = vlk::render::join(&units);
    let narrow = ["int8_t", "uint8_t", "int16_t", "uint16_t"];
    // The functions the program defines, with the type each returns.
    let returns: std::collections::HashMap<&str, &str> = program
        .lines()
        .filter(|line| line.ends_with(") {"))
        .filter_map(|line| {
            let (ty, rest) = line.split_once(' ')?;
            Some((rest.split_once('(')?.0, ty))
        })
        .collect();
    assert!(returns.values().any(|ty| narrow.contains(ty)));
    // A short call kept in a variable of the type its definition returns,
    // only to be tested against zero on the next line.
    let lines: Vec<&str> = program.lines().collect();
    let kept: Vec<&str> = lines
        .windows(2)
        .filter_map(|pair| {
            let (ty, rest) = pair[0].trim_start().split_once(' ')?;
            let (variable, call) = rest.strip_suffix(';')?.split_once(" = ")?;
            let callee = call.split_once('(')?.0;
            (narrow.contains(&ty)
                && returns.get(callee) == Some(&ty)
                && call.len() <= 60
                && [" == 0) {", " != 0) {"]
                    .iter()
                    .any(|test| pair[1].trim_start() == format!("if ({variable}{test}")))
            .then_some(pair[0])
        })
        .collect();
    assert!(kept.is_empty(), "{kept:#?}");
}
