//! A function decompiled alone, from a binary nothing else was asked of,
//! prints as it does when every function of the binary is decompiled.
//!
//! The Go and Rust binaries hold thousands of runtime functions, each opened
//! again to decompile alone; here they check a fixed sample, and the Validate
//! workflow checks every function (`--ignored`).

use crate::common;

use vlk::service::Binary;

/// Checks every function, or with `sample` every `sample`th one in address
/// order and those of the program itself rather than of its runtime.
fn alone_matches_whole_binary(fixture: &str, sample: Option<usize>) {
    let path = common::fixtures_dir().join(fixture);
    let mut whole = Binary::open(&path).expect("fixture opens");
    let addresses: Vec<u64> = whole.image().functions.keys().copied().collect();
    let text = |result: vlk::error::Result<String>| result.map_err(|error| error.to_string());
    let expected: Vec<_> = whole
        .decompile_many(&addresses, None)
        .expect("whole binary decompiles")
        .into_iter()
        .map(|result| text(result.map(|unit| unit.code())))
        .collect();
    let checked: Vec<usize> = (0..addresses.len())
        .filter(|&index| {
            sample.is_none_or(|step| {
                let name = whole.image().functions[&addresses[index]]
                    .name
                    .as_deref()
                    .unwrap_or("");
                index % step == 0 || name.starts_with("main.") || name.contains("rust_probe::")
            })
        })
        .collect();
    let alone = common::in_parallel(&checked, |&index| {
        text(
            Binary::open(&path)
                .expect("fixture opens")
                .decompile(addresses[index], None),
        )
    });
    let differing: Vec<String> = std::iter::zip(&checked, &alone)
        .filter(|(index, alone)| **alone != expected[**index])
        .map(|(index, _)| format!("{:#x}", addresses[*index]))
        .collect();
    assert!(
        differing.is_empty(),
        "{fixture}: {} of {} functions print differently alone: {differing:?}",
        differing.len(),
        checked.len()
    );
}

#[test]
fn go() {
    alone_matches_whole_binary("go_probe", Some(16));
}

#[test]
fn rust() {
    alone_matches_whole_binary("rust_probe", Some(16));
}

#[test]
fn rust_stripped_arm64() {
    alone_matches_whole_binary("rust_probe_arm64_stripped", Some(16));
}

#[test]
#[ignore = "every function of a Go runtime; run by the Validate workflow"]
fn go_every_function() {
    alone_matches_whole_binary("go_probe", None);
}

#[test]
#[ignore = "every function of a Rust runtime; run by the Validate workflow"]
fn rust_every_function() {
    alone_matches_whole_binary("rust_probe", None);
}

#[test]
#[ignore = "every function of a Rust runtime; run by the Validate workflow"]
fn rust_stripped_arm64_every_function() {
    alone_matches_whole_binary("rust_probe_arm64_stripped", None);
}

#[test]
fn cpp() {
    alone_matches_whole_binary("cpp_virtual_x64.elf", None);
}

#[test]
fn cpp_stripped_arm64() {
    alone_matches_whole_binary("cpp_virtual_a64_stripped.elf", None);
}

#[test]
fn c_debug() {
    alone_matches_whole_binary("arm64_debug.elf", None);
}
