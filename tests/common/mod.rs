// Each test binary uses a different subset of these helpers.
#![allow(
    dead_code,
    unused_imports,
    reason = "Integration test targets use different subsets of these shared helpers."
)]

pub mod compiler;
mod program;

pub use program::{Program, body, called_directly};

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde_json::{Value, json};
use vlk::service::Binary;

/// The workspace root: the directory above the manifest that has the lock file.
pub fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|directory| directory.join("Cargo.lock").is_file())
        .expect("workspace root")
        .to_path_buf()
}

/// The instructions of the binary's functions that use `value`.
pub fn uses_of_constant(binary: &mut vlk::service::Binary, value: u64) -> Vec<u64> {
    let index = binary.navigation(None).expect("the navigation index");
    let constants = index.constants.iter();
    constants
        .filter(|constant| constant.value == value)
        .map(|constant| constant.instruction)
        .collect()
}

/// The type of what a call that nothing declares leaves in the result register.
pub fn result_register(isa: vlk::target::Isa) -> &'static str {
    match vlk::arch::register_bits(isa, vlk::arch::RETURN) {
        32 => "uint32_t",
        _ => "uint64_t",
    }
}

/// What `value` gives as JSON.
pub fn json(value: &impl serde::Serialize) -> Value {
    serde_json::to_value(value).expect("the value serializes")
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

/// The tools that decide what the builders of [`built`] make.
const BUILDER_TOOLS: [&str; 10] = [
    "clang",
    "clang++",
    "g++",
    "ld.lld",
    "ld64.lld",
    "lld-link",
    "x86_64-linux-gnu-gcc",
    "aarch64-linux-gnu-gcc",
    "aarch64-linux-gnu-g++",
    // The C++ builder makes the AArch64 programs only where they run.
    "qemu-aarch64",
];

/// The version each of [`BUILDER_TOOLS`] prints, none of one that is not there.
fn builder_versions() -> &'static [Option<Vec<u8>>] {
    static VERSIONS: std::sync::OnceLock<Vec<Option<Vec<u8>>>> = std::sync::OnceLock::new();
    VERSIONS.get_or_init(|| {
        BUILDER_TOOLS
            .iter()
            .map(|tool| {
                let output = Command::new(tool).arg("--version").output().ok()?;
                Some(output.stdout)
            })
            .collect()
    })
}

/// The fixtures that tests/scripts/`script` builds with `args`, built once for
/// their inputs: the build is named by a hash of the script's name, the
/// arguments, the compilers, the builders and their sources, and a test process that finds
/// another building it waits for that build instead of starting its own. Each process gets its own
/// copy, as tests write their scratch files beside the fixtures.
pub fn built(script: &str, args: &[&str]) -> PathBuf {
    static BUILT: std::sync::Mutex<BTreeMap<String, PathBuf>> =
        std::sync::Mutex::new(BTreeMap::new());

    let mut built = BUILT
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    built
        .entry(format!("{script} {}", args.join(" ")))
        .or_insert_with(|| build(script, args))
        .clone()
}

fn build(script: &str, args: &[&str]) -> PathBuf {
    use std::hash::{Hash as _, Hasher as _};

    let root = root();
    let script = root.join("tests/scripts").join(script);
    let mut hasher = std::hash::DefaultHasher::new();
    script.hash(&mut hasher);
    args.hash(&mut hasher);
    builder_versions().hash(&mut hasher);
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
    // A cache of `target` can keep the directories and drop the files in them.
    let complete = directory.with_extension("complete");
    if !complete.is_file() {
        std::fs::remove_dir_all(&directory).ok();
        let partial = directory.with_extension("partial");
        std::fs::remove_dir_all(&partial).ok();
        let output = std::process::Command::new("bash")
            .arg(&script)
            .arg(&partial)
            .args(args)
            .output()
            .unwrap_or_else(|error| panic!("{}: {error}", script.display()));
        let text = std::fs::read_to_string(&script).unwrap_or_default();
        let mut tools = BUILDER_TOOLS.iter().zip(builder_versions());
        if !output.status.success()
            && let Some((tool, _)) =
                tools.find(|(tool, version)| version.is_none() && text.contains(*tool))
        {
            vlk_base::end_test(format!("no {tool} on PATH"));
        }
        assert!(
            output.status.success(),
            "{}: {}",
            script.display(),
            String::from_utf8_lossy(&output.stderr)
        );
        std::fs::rename(&partial, &directory)
            .and_then(|()| std::fs::write(&complete, ""))
            .unwrap_or_else(|error| panic!("{}: {error}", directory.display()));
    }
    let copies = directory.with_extension("copies");
    remove_unused(&copies);
    let copy = copies.join(std::process::id().to_string());
    std::fs::create_dir_all(&copy).unwrap_or_else(|error| panic!("{}: {error}", copy.display()));
    let used = std::fs::File::create(copies.join(format!("{}.used", std::process::id())))
        .and_then(|used| used.lock().map(|()| used))
        .unwrap_or_else(|error| panic!("{}: {error}", copy.display()));
    // Held until the process ends.
    std::mem::forget(used);
    drop(lock);
    copy_tree(&directory, &copy);
    copy
}

/// Removes the copies of processes that ended.
fn remove_unused(copies: &Path) {
    for entry in std::fs::read_dir(copies).into_iter().flatten().flatten() {
        let used = entry.path();
        if used
            .extension()
            .is_some_and(|extension| extension == "used")
            && std::fs::File::open(&used).is_ok_and(|file| file.try_lock().is_ok())
        {
            std::fs::remove_dir_all(used.with_extension("")).ok();
            std::fs::remove_file(&used).ok();
        }
    }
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

pub fn hash_tree(path: &Path, hasher: &mut impl std::hash::Hasher) {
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

/// The binary of tests/fixtures named `name`.
pub fn fixture(name: impl AsRef<Path>) -> Binary {
    let path = fixtures_dir().join(name);
    Binary::open(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

/// The C printed for the function `name`.
pub fn printed(binary: &mut Binary, name: &str) -> String {
    let address = binary
        .find(name)
        .unwrap_or_else(|error| panic!("{name}: {error}"))
        .addr;
    binary
        .decompile(address, None)
        .unwrap_or_else(|error| panic!("{name}: {error}"))
}

/// What a script gives, which must not fail.
pub fn script(code: &str) -> String {
    let outcome = vlk::script::Engine::new()
        .unwrap_or_else(|error| panic!("{error}"))
        .run(code, None);
    assert!(
        outcome.error.is_none(),
        "{code}\n{}: {}",
        outcome.error.unwrap_or_default(),
        outcome.output
    );
    outcome.output
}

/// A directory for the files of one test, of its own among those that run
/// side by side. It goes with the value unless the test failed.
pub struct Scratch(PathBuf);

impl std::ops::Deref for Scratch {
    type Target = Path;

    fn deref(&self) -> &Path {
        &self.0
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            std::fs::remove_dir_all(&self.0).ok();
        }
    }
}

pub fn scratch(name: &str) -> Scratch {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

    let directory = root().join("target/tests").join(format!(
        "{name}-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&directory)
        .unwrap_or_else(|error| panic!("{}: {error}", directory.display()));
    Scratch(directory)
}

pub fn command_line() -> Command {
    Command::new(env!("CARGO_BIN_EXE_vlk"))
}

/// The answers of one MCP server to `requests`, in their order.
pub fn mcp(requests: &[Value]) -> Vec<Value> {
    let lines: Vec<String> = requests.iter().map(Value::to_string).collect();
    let answers = mcp_lines(&lines);
    let ids = |messages: &[Value]| -> Vec<Value> {
        messages
            .iter()
            .map(|message| message["id"].clone())
            .collect()
    };
    assert_eq!(ids(&answers), ids(requests));
    answers
}

/// The answers of one MCP server to `lines` of its input.
pub fn mcp_lines(lines: &[impl AsRef<[u8]>]) -> Vec<Value> {
    use std::io::Write as _;

    let mut server = command_line()
        .arg("--mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("the MCP server starts");
    let mut input = server.stdin.take().expect("piped input");
    for line in lines {
        input
            .write_all(&[line.as_ref(), b"\n"].concat())
            .expect("the request is written");
    }
    drop(input);
    let output = server.wait_with_output().expect("the MCP server exits");
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stdout)
        .expect("UTF-8 answers")
        .lines()
        .map(|line| serde_json::from_str(line).expect("a JSON-RPC answer"))
        .collect()
}

/// A request that calls the MCP tool `name`.
pub fn tool_call(id: usize, name: &str, arguments: &Value) -> Value {
    json!({"jsonrpc": "2.0", "id": id, "method": "tools/call",
        "params": {"name": name, "arguments": arguments}})
}

/// The text of a tool's answer.
pub fn tool_text(answer: &Value) -> &str {
    answer["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or_else(|| panic!("a text result: {answer}"))
}

/// Whether `program` can be started.
pub fn tool_on_path(program: &str) -> bool {
    Command::new(program).arg("--version").output().is_ok()
}

/// Compares what went wrong in each case with the `known` gaps, a case and
/// its reason each: any other that fails is wrong, and so is a listed one
/// that holds, or that no case names.
pub fn only_known_gaps(known: &[(&str, &str)], outcomes: &[(String, Result<(), String>)]) {
    let mut wrong = Vec::new();
    for (case, outcome) in outcomes {
        let listed = known.iter().find(|(name, _)| name == case);
        match (outcome, listed) {
            (Err(error), None) => wrong.push(format!("{case}: {error}")),
            (Ok(()), Some((_, reason))) => {
                wrong.push(format!("{case} holds, though listed as \"{reason}\""));
            }
            _ => {}
        }
    }
    for (name, _) in known {
        if !outcomes.iter().any(|(case, _)| case == name) {
            wrong.push(format!("{name} is listed, but no case"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Whether `program` can be started for `what`. A test without it prints a
/// skip line and passes, unless `VLK_REQUIRE_TOOLS` is set.
pub fn tool_available(program: impl AsRef<std::ffi::OsStr>, what: &str) -> bool {
    let program = program.as_ref();
    let available = std::process::Command::new(program)
        .arg("--version")
        .output()
        .is_ok();
    if !available {
        vlk_base::skip_test(format!("{what}: no {} on PATH", program.display()));
    }
    available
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

fn is_temporary(word: &str) -> bool {
    word.strip_prefix('v').is_some_and(|number| {
        !number.is_empty() && number.bytes().all(|byte| byte.is_ascii_digit())
    })
}

fn words(code: &str) -> impl Iterator<Item = &str> {
    code.split_inclusive(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .flat_map(|piece| {
            let word = piece.trim_end_matches(|c: char| !c.is_ascii_alphanumeric() && c != '_');
            [word, &piece[word.len()..]]
        })
}

/// How many variables of printed C have only a number for a name.
pub fn temporaries(code: &str) -> usize {
    words(code)
        .filter(|word| is_temporary(word))
        .collect::<std::collections::BTreeSet<_>>()
        .len()
}

/// Printed C with every numbered variable named `v`, for what holds whichever number it has.
pub fn unnumbered(code: &str) -> String {
    words(code)
        .map(|word| if is_temporary(word) { "v" } else { word })
        .collect()
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// What the passes make of a function written by hand, in a program of its
/// architecture that has nothing to do with it. The passes read the functions of
/// that program by address, so one taken from a file goes with its own program.
pub fn optimized(ir: vlk::ir::FunctionIr) -> vlk::ir::FunctionIr {
    use vlk::target::Isa;

    assert_eq!(ir.addr, 0, "a function of another program");
    let fixture = match ir.isa {
        Isa::X86_64 => "l0_arith_x64.o",
        Isa::I386 => "i386/l0_arith.O2.elf",
        Isa::AArch64 => "l0_arith_a64.o",
        Isa::Arm32 => "arm32/l0_arith.arm.O2.elf",
        isa => panic!("no program for {isa:?}"),
    };
    let binary = vlk::service::Binary::open(&fixtures_dir().join(fixture)).expect("a fixture");
    vlk::analysis::optimized_ir(binary.program(), ir)
        .expect("the passes finish")
        .ir
}

/// Asserts that `parts` stand in `code` in this order, one after another.
pub fn in_order(code: &str, parts: &[&str]) {
    let mut rest = code;
    for part in parts {
        let at = rest
            .find(part)
            .unwrap_or_else(|| panic!("no {part:?} in its place:\n{code}"));
        rest = &rest[at + part.len()..];
    }
}
