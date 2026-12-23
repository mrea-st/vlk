//! A function decompiled alone, from a binary nothing else was asked of,
//! prints as it does when every function of the binary is decompiled.
//!
//! The Go and Rust binaries hold thousands of runtime functions, each opened
//! again to decompile alone; here they check a fixed sample, and the Validate
//! workflow checks every function (`--ignored`). The first request of such a
//! binary finds nothing saved, and the others the analysis it saved, as
//! requests from the command line do; the small binaries save nothing.

use crate::common;

use vlk::service::{Binary, CacheLocation, OpenOptions};

/// Checks every function, or with `sample` every `sample`th one in address
/// order and those of the program itself rather than of its runtime. With `saved`
/// the requests share a cache file.
fn alone_matches_whole_binary(fixture: &str, sample: Option<usize>, saved: bool) {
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
    let directory = common::scratch("single-request");
    let options = OpenOptions {
        cache: saved.then(|| CacheLocation::Path(directory.join("cache"))),
        ..OpenOptions::default()
    };
    let request = |&index: &usize| {
        text(
            Binary::open_with(&path, &options)
                .expect("fixture opens")
                .decompile(addresses[index], None),
        )
    };
    let (first, others) = checked.split_first().expect("the fixture has functions");
    let mut alone = vec![request(first)];
    alone.extend(common::in_parallel(others, request));
    let differing: Vec<String> = std::iter::zip(&checked, &alone)
        .filter(|(index, alone)| **alone != expected[**index])
        .map(|(index, _)| {
            let address = addresses[*index];
            let name = whole.image().functions[&address].name.as_deref();
            format!("{address:#x} {}", name.unwrap_or("without a name"))
        })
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
    alone_matches_whole_binary("go_probe", Some(16), true);
}

#[test]
fn rust() {
    alone_matches_whole_binary("rust_probe", Some(16), true);
}

#[test]
fn rust_stripped_arm64() {
    alone_matches_whole_binary("rust_probe_arm64_stripped", Some(16), true);
}

#[test]
#[ignore = "every function of a Go runtime; run by the Validate workflow"]
fn go_every_function() {
    alone_matches_whole_binary("go_probe", None, true);
}

#[test]
#[ignore = "every function of a Rust runtime; run by the Validate workflow"]
fn rust_every_function() {
    alone_matches_whole_binary("rust_probe", None, true);
}

#[test]
#[ignore = "every function of a Rust runtime; run by the Validate workflow"]
fn rust_stripped_arm64_every_function() {
    alone_matches_whole_binary("rust_probe_arm64_stripped", None, true);
}

#[test]
fn cpp() {
    alone_matches_whole_binary("cpp_virtual_x64.elf", None, false);
}

#[test]
fn cpp_stripped_arm64() {
    alone_matches_whole_binary("cpp_virtual_a64_stripped.elf", None, false);
}

#[test]
fn c_debug() {
    alone_matches_whole_binary("arm64_debug.elf", None, false);
}
