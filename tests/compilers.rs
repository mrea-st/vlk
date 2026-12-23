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
