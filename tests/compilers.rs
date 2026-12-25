//! The same programs built by compilers from about four years back to the
//! latest release, from `tests/scripts/make_compiler_fixtures.sh`.

use crate::common;

use vlk::service::Binary;

/// The functions each build must name, by the start of its file name; every
/// function of the others is printed.
const NAMED: [(&str, &[&str]); 2] = [
    (
        "go_probe.",
        &[
            "main.add",
            "main.divmod",
            "main.sumSlice",
            "main.kindName",
            "main.main",
        ],
    ),
    ("rust_probe.", &["rust_probe::main"]),
];

#[test]
fn programs_of_every_compiler_release_decompile() {
    let fixtures: Vec<_> = common::fixtures()
        .into_iter()
        .filter(|path| path.starts_with("compilers"))
        .collect();
    let count = |prefix: &str| {
        fixtures
            .iter()
            .filter(|path| {
                path.file_name()
                    .is_some_and(|name| name.to_string_lossy().starts_with(prefix))
            })
            .count()
    };
    for prefix in ["go_probe.", "rust_probe.", ""] {
        assert!(count(prefix) > 1, "no builds of compilers/{prefix}*");
    }
    common::in_parallel(&fixtures, |fixture| {
        let name = fixture
            .file_name()
            .expect("a file name")
            .to_string_lossy()
            .into_owned();
        let mut binary = Binary::open(&common::fixtures_dir().join(fixture))
            .unwrap_or_else(|error| panic!("{name}: {error}"));
        let functions: Vec<u64> = match NAMED.iter().find(|(prefix, _)| name.starts_with(prefix)) {
            Some((_, names)) => names
                .iter()
                .map(|function| {
                    binary
                        .find(function)
                        .unwrap_or_else(|error| panic!("{name}: {function}: {error}"))
                        .addr
                })
                .collect(),
            None => binary.image().functions.keys().copied().collect(),
        };
        assert!(!functions.is_empty(), "{name}");
        for address in functions {
            let code = binary
                .decompile(address, None)
                .unwrap_or_else(|error| panic!("{name} {address:#x}: {error}"));
            assert!(
                !code.contains("/* unsupported"),
                "{name} {address:#x}\n{code}"
            );
        }
    });
}

#[test]
fn a_runtime_function_has_the_parameters_its_release_reads() {
    for (release, function, parameters) in [
        ("rust1.75", "__rust_dealloc", 3),
        ("rust1.75", "__rdl_dealloc", 3),
        ("rust1.66", "core::panicking::panic_fmt", 2),
        ("rust1.100", "core::panicking::panic_fmt", 3),
    ] {
        let path = common::fixtures_dir().join(format!("compilers/rust_probe.{release}"));
        let mut binary = Binary::open(&path).unwrap();
        let address = binary.find(function).unwrap().addr;
        let ir = &binary.analysis(address, None).unwrap().ir;
        assert_eq!(
            ir.declaration.params.len(),
            parameters,
            "{release} {function}"
        );
    }
}

#[test]
fn a_call_passes_a_runtime_function_what_it_ignores() {
    let path = common::fixtures_dir().join("compilers/rust_probe.rust1.75");
    let mut binary = Binary::open(&path).unwrap();
    // It frees two strings, whose alignment is 1.
    let code = binary.decompile(0x6ee0, None).unwrap();
    let calls: Vec<&str> = code
        .lines()
        .map(str::trim)
        .filter(|line| line.starts_with("__rust_dealloc("))
        .collect();
    assert_eq!(calls.len(), 2, "{code}");
    for call in calls {
        assert_eq!(call.matches(',').count(), 2, "{code}");
        assert!(call.ends_with(", 1);"), "{code}");
    }
}

#[test]
fn a_function_hands_on_an_argument_its_callers_set_and_its_callee_ignores() {
    let path = common::fixtures_dir().join("compilers/rust_probe.rust1.66");
    let mut binary = Binary::open(&path).unwrap();
    let code = binary.decompile(0xbea0, None).unwrap();
    assert!(code.contains("__rust_dealloc(a0, a1, a2);"), "{code}");
}

#[test]
fn a_go_runtime_function_keeps_its_known_declaration() {
    for (function, head) in [
        (
            "runtime.newobject",
            "void *runtime_newobject(uint64_t *a0) {",
        ),
        (
            "runtime.printstring",
            "void runtime_printstring(const void *a0, int64_t a1) {",
        ),
    ] {
        let mut binary = Binary::open(&common::fixtures_dir().join("go_probe")).unwrap();
        let address = binary.find(function).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains(head), "{code}");
    }
}
