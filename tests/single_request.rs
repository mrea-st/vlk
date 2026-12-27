//! A function decompiled alone, from a binary nothing else was asked of,
//! prints as it does when every function of the binary is decompiled, and as
//! it stands in the program those make up.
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
    let units = whole
        .decompile_many(&addresses, None)
        .expect("whole binary decompiles");
    let mut program = vlk::render::joined(units.iter().flatten())
        .functions
        .into_iter();
    let expected: Vec<_> = units
        .iter()
        .map(|unit| match unit {
            Ok(unit) => {
                let code = unit.code();
                assert_eq!(program.next().as_deref(), Some(common::body(&code)));
                Ok(code)
            }
            Err(error) => Err(error.to_string()),
        })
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

/// Programs of every architecture and format, whose functions share data and call others
/// that differ in what they show of them.
#[test]
fn every_target() {
    for fixture in [
        "arm32/calls.thumb.O2.elf",
        "arm32/structs.arm.O0.elf",
        "calls_a64.elf",
        "crt_windows.i686.exe",
        "crt_windows.x86_64.exe",
        "metrics/calls.win64.O0.stripped.dll",
        "metrics/struct_calls.win64.O2.stripped.dll",
        "metrics/struct_calls.x86_64.O2.stripped.elf",
        "mips32/structs.O2.elf",
        "mips64/structs.O2.elf",
        "objc_arm64_O2",
        "powerpc/structs.O2.elf",
        "powerpc64/structs.O2.elf",
        "riscv32/structs.O2.elf",
        "riscv64/structs.O2.elf",
    ] {
        alone_matches_whole_binary(fixture, None, false);
    }
}

/// Whether a record of the file is one array is known from all that name it: the ones that
/// call through a member, and what the function takes that is given its address.
#[test]
fn a_record_several_functions_name() {
    let source = r#"
        typedef struct {
            long version;
            int (*use)(const char *, void *);
            int (*release)(const char *, void *);
        } interface;
        static interface object;
        int fill(interface *);
        __attribute__((noinline)) int get(interface *into) {
            into->version = 1;
            return fill(into);
        }
        int start(void) { return get(&object); }
        int first(void *to) { return object.use("first", to); }
        int second(void *to) { return object.release("second", to); }
    "#;
    for target in [
        "--target=x86_64-linux-gnu",
        "--target=aarch64-linux-gnu",
        "--target=riscv64-linux-gnu",
    ] {
        let Some(object) = common::compiler::object_file("record", &[target, "-O2"], source) else {
            return;
        };
        alone_matches_whole_binary(object.to_str().unwrap(), None, false);
    }
}

/// The definition of a function declares it where its name has a known prototype too.
#[test]
fn a_known_name_the_program_defines() {
    let source = r#"
        static char pool[4096];
        static __SIZE_TYPE__ used;
        __attribute__((noinline)) unsigned char *
        __rust_alloc(__SIZE_TYPE__ size, __SIZE_TYPE__ alignment) {
            used = (used + alignment - 1) & -alignment;
            used += size;
            return used < sizeof(pool) ? (unsigned char *)pool + used - size : 0;
        }
        unsigned char *twice(__SIZE_TYPE__ size) { return __rust_alloc(size * 2, 8); }
    "#;
    let flags = ["--target=x86_64-linux-gnu", "-O2"];
    if let Some(object) = common::compiler::object_file("known-name", &flags, source) {
        alone_matches_whole_binary(object.to_str().unwrap(), None, false);
    }
}

#[test]
fn c_debug() {
    alone_matches_whole_binary("arm64_debug.elf", None, false);
}
