// Each test binary uses a different subset of these helpers.
#![allow(
    dead_code,
    reason = "Integration test targets use different subsets of these shared helpers."
)]

pub mod compiler;

use std::path::{Path, PathBuf};
use std::process::{Child, Output};

use serde_json::Value;

/// The workspace root: the directory above the manifest that has the lock file.
pub fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|directory| directory.join("Cargo.lock").is_file())
        .expect("workspace root")
        .to_path_buf()
}

pub fn fixtures_dir() -> PathBuf {
    root().join("tests/fixtures")
}

pub fn fixtures() -> Vec<PathBuf> {
    let mut found = Vec::new();
    collect(&fixtures_dir(), Path::new(""), &mut found);
    found.sort();
    assert!(
        !found.is_empty(),
        "no fixtures in {}",
        fixtures_dir().display()
    );
    found
}

fn collect(dir: &Path, relative: &Path, found: &mut Vec<PathBuf>) {
    let entries =
        std::fs::read_dir(dir).unwrap_or_else(|error| panic!("{}: {error}", dir.display()));
    for entry in entries {
        let entry = entry.unwrap_or_else(|error| panic!("{}: {error}", dir.display()));
        let name = entry.file_name();
        let path = entry.path();
        if path.is_dir() {
            collect(&path, &relative.join(&name), found);
        } else if path.extension().is_none_or(|extension| {
            !matches!(
                extension.to_str(),
                Some("txt" | "pdb" | "vlk-cache" | "tmp")
            )
        }) {
            found.push(relative.join(name));
        }
    }
}

/// `work` applied on three threads, with results in the items' order: tests
/// run side by side, and more threads each would overload the machine.
pub fn in_parallel<T: Sync, R: Send>(items: &[T], work: impl Fn(&T) -> R + Sync) -> Vec<R> {
    in_parallel_on(3, items, work)
}

pub fn in_parallel_on<T: Sync, R: Send>(
    workers: usize,
    items: &[T],
    work: impl Fn(&T) -> R + Sync,
) -> Vec<R> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let workers = std::thread::available_parallelism().map_or(1, |count| count.get().min(workers));
    let mut results: Vec<(usize, R)> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| {
                    let mut done = Vec::new();
                    loop {
                        let index = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(item) = items.get(index) else {
                            return done;
                        };
                        done.push((index, work(item)));
                    }
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
            .collect()
    });
    results.sort_by_key(|(index, _)| *index);
    results.into_iter().map(|(_, result)| result).collect()
}

pub fn blessing() -> bool {
    std::env::var_os("VLK_BLESS").is_some_and(|value| value == "1")
}

/// Compares `actual` with the file at `path`, or rewrites the file when blessing.
/// Returns a description of the first difference, and leaves `actual` under
/// target/expected, from where CI takes it.
pub fn check_expected(path: &Path, actual: &str) -> Option<String> {
    let difference = compare_expected(path, actual)?;
    let left = root()
        .join("target/expected")
        .join(path.strip_prefix(root()).expect("a file of the repository"));
    std::fs::create_dir_all(left.parent().expect("a directory of expected files"))
        .and_then(|()| std::fs::write(&left, actual))
        .unwrap_or_else(|error| panic!("{}: {error}", left.display()));
    Some(difference)
}

fn compare_expected(path: &Path, actual: &str) -> Option<String> {
    if blessing() {
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent)
                .unwrap_or_else(|error| panic!("{}: {error}", parent.display()));
        }
        std::fs::write(path, actual).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        return None;
    }
    let expected = match std::fs::read_to_string(path) {
        Ok(text) => text,
        Err(error) => {
            return Some(format!(
                "{}: {error} (run with VLK_BLESS=1 to create it)",
                path.display()
            ));
        }
    };
    if expected == actual {
        return None;
    }
    let mut expected_lines = expected.lines();
    let mut actual_lines = actual.lines();
    let mut line = 1;
    loop {
        match (expected_lines.next(), actual_lines.next()) {
            (Some(e), Some(a)) if e == a => line += 1,
            (e, a) => {
                return Some(format!(
                    "{}:{line}\n  expected: {}\n  actual:   {}",
                    path.display(),
                    e.unwrap_or("<end of file>"),
                    a.unwrap_or("<end of file>")
                ));
            }
        }
    }
}

/// The fixture builders and the directories they read their sources from.
const BUILDER_SOURCES: [&str; 7] = [
    "tests/scripts",
    "tests/data",
    "tests/cases",
    "tests/emulation",
    "tests/string_decoding",
    "tests/api_hashes",
    "tests/iocs",
];

/// The fixtures that tests/scripts/`script` builds with `args`, built once for
/// their inputs: the build is named by a hash of the script's name, the
/// arguments, the builders and their sources, and a test process that finds another building it
/// waits for that build instead of starting its own. Each process gets its own
/// copy, as tests write their scratch files beside the fixtures.
pub fn built(script: &str, args: &[&str]) -> PathBuf {
    use std::hash::{Hash as _, Hasher as _};

    let root = root();
    let script = root.join("tests/scripts").join(script);
    let mut hasher = std::hash::DefaultHasher::new();
    script.hash(&mut hasher);
    args.hash(&mut hasher);
    for directory in BUILDER_SOURCES {
        hash_tree(&root.join(directory), &mut hasher);
    }
    let name = script
        .file_stem()
        .and_then(|stem| stem.to_str())
        .and_then(|stem| stem.strip_prefix("make_"))
        .expect("a builder named make_<name>.sh");
    let built = root.join("target/fixtures");
    std::fs::create_dir_all(&built).unwrap_or_else(|error| panic!("{}: {error}", built.display()));
    let directory = built.join(format!("{name}-{:016x}", hasher.finish()));
    let lock = std::fs::File::create(directory.with_extension("lock"))
        .unwrap_or_else(|error| panic!("{}: {error}", directory.display()));
    lock.lock()
        .unwrap_or_else(|error| panic!("{}: {error}", directory.display()));
    if !directory.is_dir() {
        let partial = directory.with_extension("partial");
        std::fs::remove_dir_all(&partial).ok();
        let output = std::process::Command::new("bash")
            .arg(&script)
            .arg(&partial)
            .args(args)
            .output()
            .unwrap_or_else(|error| panic!("{}: {error}", script.display()));
        assert!(
            output.status.success(),
            "{}: {}",
            script.display(),
            String::from_utf8_lossy(&output.stderr)
        );
        std::fs::rename(&partial, &directory)
            .unwrap_or_else(|error| panic!("{}: {error}", directory.display()));
    }
    drop(lock);
    let copy = directory.with_extension(std::process::id().to_string());
    std::fs::remove_dir_all(&copy).ok();
    copy_tree(&directory, &copy);
    copy
}

fn copy_tree(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap_or_else(|error| panic!("{}: {error}", to.display()));
    for entry in
        std::fs::read_dir(from).unwrap_or_else(|error| panic!("{}: {error}", from.display()))
    {
        let path = entry.expect("a directory entry").path();
        let target = to.join(path.file_name().expect("an entry name"));
        if path.is_dir() {
            copy_tree(&path, &target);
        } else {
            std::fs::copy(&path, &target)
                .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        }
    }
}

fn read(path: &Path) -> Vec<u8> {
    std::fs::read(path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

fn hash_tree(path: &Path, hasher: &mut impl std::hash::Hasher) {
    use std::hash::Hash as _;

    if path.is_dir() {
        let mut entries: Vec<PathBuf> = std::fs::read_dir(path)
            .unwrap_or_else(|error| panic!("{}: {error}", path.display()))
            .map(|entry| entry.expect("a directory entry").path())
            .collect();
        entries.sort();
        for entry in entries {
            entry.file_name().hash(hasher);
            hash_tree(&entry, hasher);
        }
    } else {
        read(path).hash(hasher);
    }
}

/// Writes a measurement that no test checks to target/reports/`name`.txt.
/// Its first paragraph is the summary CI shows for the run.
pub fn report(name: &str, text: &str) {
    let path = root().join("target/reports").join(format!("{name}.txt"));
    std::fs::create_dir_all(path.parent().expect("a report directory"))
        .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    std::fs::write(&path, text).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
}

/// Fixture language groups, with C/C++ separated by available debug names.
pub fn fixture_group(fixture: &Path, image: &vlk::loader::Image) -> &'static str {
    use vlk::loader::NameSource;

    let name = fixture.to_string_lossy();
    if name.contains("rust_") {
        "Rust"
    } else if name.contains("go_") {
        "Go"
    } else if image.functions.values().any(|function| {
        function
            .sources
            .iter()
            .any(|source| matches!(source, NameSource::Dwarf | NameSource::CodeView))
    }) {
        "C/C++ debug"
    } else {
        "C/C++ stripped"
    }
}

pub fn mcp_request(mut child: Child, request: &Value) -> Output {
    use std::io::Write as _;

    writeln!(child.stdin.take().expect("piped MCP input"), "{request}")
        .expect("writing MCP request");
    child.wait_with_output().expect("MCP server shutdown")
}

/// Whether an SMT solver can be run for `what`. A test without one prints a
/// skip line and passes, unless `VLK_REQUIRE_TOOLS` is set.
pub fn solver_available(what: &str) -> bool {
    let available = ["z3", "bitwuzla"].iter().any(|program| {
        std::process::Command::new(program)
            .arg("--version")
            .output()
            .is_ok_and(|output| output.status.success())
    });
    if !available {
        vlk_base::skip_test(format!("{what}: no SMT solver on PATH"));
    }
    available
}
