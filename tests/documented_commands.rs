//! The examples of the documentation run. An example that names a file of its
//! reader's runs on a file of the repository with the same functions; one
//! that cannot run is listed with the reason.

use crate::common;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Text of examples that are not run, and why.
const NOT_RUN: &[(&str, &str)] = &[
    (" BIN", "a synopsis, whose operations interfaces.rs runs"),
    ("0x1000", "the address is not one of a function here"),
    ("0x2000", "the address is not one of a value here"),
    ("0x401100", "the addresses are not those of a function here"),
    ("app.apk", "archives.rs opens members of such files"),
    ("libz.a", "archives.rs opens members of such files"),
    ("dyld_shared_cache", "no such file is checked in"),
    ("kernelcache", "no such file is checked in"),
    ("packed.", "unpack.rs and packed_input.rs run these options"),
    ("\"log_message\"", "no file here has the function"),
    ("slice(40, 80)", "no file here has a main that long"),
    ("stripped.bin", "library_signatures.rs runs these options"),
    ("signatures", "library_signatures.rs runs these options"),
];

/// Where the example `text` of `document` finds the file it calls `name`.
fn file(document: &str, name: &str, text: &str) -> Option<PathBuf> {
    let fixtures = common::fixtures_dir();
    let emulation = |file: &str| common::built("make_emulation_fixtures.sh", &[]).join(file);
    Some(match (document, name) {
        (_, "tests") => common::root().join("tests"),
        (_, "path/to/binary") | ("ANALYSIS_CACHE.md", "app.elf") => {
            fixtures.join("i386_switch.elf")
        }
        (_, "target/api-hash-fixtures") => common::built("make_api_hash_fixtures.sh", &[]),
        (_, "target/windows-emulation-fixtures") => {
            common::built("make_windows_emulation_fixtures.sh", &[])
        }
        ("COMPARISON.md", "first.elf") => fixtures.join("arm64.o"),
        ("COMPARISON.md", "second.elf") => fixtures.join("alt.o"),
        ("EMULATION.md", "app.elf") => emulation(if text.contains("read_file") {
            "x86_64.O0.streams.elf"
        } else if text.contains("\"decode\"") || text.contains(" decode ") {
            "x86_64.O0.elf"
        } else {
            "x86_64.O0.io.elf"
        }),
        ("LIBRARY_SIGNATURES.md", "app") => {
            crate::library_signatures::fixture("xxhash.x86_64.O2.elf", "documented-commands")
        }
        ("MEMORY.md", "app") => common::root().join("tests/data/byte_search/x86_64.elf"),
        ("STRING_DECODING.md", "app.elf") => {
            common::built("make_string_decoding_fixtures.sh", &[]).join("x86_64.O0.elf")
        }
        ("SYMBOLIC.md", "app.elf") if text.contains("solve_file") => {
            emulation("x86_64.O0.streams.elf")
        }
        ("SYMBOLIC.md", "app.elf") => {
            common::built("make_symbolic_fixtures.sh", &[]).join("x86_64-O0.elf")
        }
        _ => return None,
    })
}

const NAMES: [&str; 9] = [
    "tests",
    "path/to/binary",
    "target/api-hash-fixtures",
    "target/windows-emulation-fixtures",
    "app.elf",
    "app",
    "first.elf",
    "second.elf",
    "code.bin",
];

/// The names of `NAMES` that `text` gives as a whole path or its start. A quoted word
/// is a path in a script, and in a shell line part of an option.
fn names(text: &str, script: bool) -> BTreeSet<&'static str> {
    text.split(|end: char| end.is_whitespace() || script && end == '"')
        .filter_map(|word| {
            NAMES.into_iter().find(|name| {
                word.strip_prefix(name)
                    .is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
            })
        })
        .collect()
}

/// The fenced examples of a document: a script, or a line of a shell that
/// starts the program.
fn examples(text: &str) -> Vec<(bool, String)> {
    let mut examples = Vec::new();
    let mut opened = String::new();
    for block in text.split("```").skip(1).step_by(2) {
        let Some((language, body)) = block.split_once('\n') else {
            continue;
        };
        match language {
            "js" => {
                // A later script goes on with the binary of an earlier one.
                if let Some(open) = body.lines().find(|line| line.contains("vlk.open(")) {
                    open.clone_into(&mut opened);
                    examples.push((true, body.to_owned()));
                } else {
                    examples.push((true, format!("{opened}\n{body}")));
                }
            }
            "sh" | "bash" => examples.extend(
                body.lines()
                    .filter(|line| {
                        line.starts_with("vlk ")
                            || line.starts_with("VLK_CACHE=")
                            || line.contains("| vlk ")
                    })
                    .map(|line| (false, line.to_owned())),
            ),
            _ => {}
        }
    }
    examples
}

fn run(document: &str, script: bool, text: &str) {
    // The scripts name a file `/path/to/binary` and a function `check` for the
    // reader to replace.
    let text = &text
        .replace("\"/path/", "\"path/")
        .replace("\"check\"", "\"password\"");
    let directory = common::scratch("documented");
    for name in names(text, script) {
        let target = directory.join(name);
        if name == "code.bin" {
            // lea eax, [rdi+rsi]; ret
            std::fs::write(target, [0x8d, 0x04, 0x37, 0xc3]).expect("the code is written");
            continue;
        }
        let source = file(document, name, text)
            .unwrap_or_else(|| panic!("{document}: no file stands for {name}"));
        std::fs::create_dir_all(target.parent().expect("a parent")).expect("a directory");
        if source.is_dir() {
            std::os::unix::fs::symlink(&source, &target).expect("a link to the files");
        } else {
            std::fs::copy(&source, &target)
                .unwrap_or_else(|error| panic!("{}: {error}", source.display()));
        }
    }
    let program = Path::new(env!("CARGO_BIN_EXE_vlk"));
    let mut command = if script {
        let path = directory.join("example.js");
        std::fs::write(&path, text).expect("the script is written");
        let mut command = Command::new(program);
        command.arg("--run").arg(path);
        command
    } else {
        let mut command = Command::new("sh");
        command.arg("-c").arg(text).env(
            "PATH",
            std::env::join_paths(
                std::iter::once(program.parent().expect("a directory").to_owned()).chain(
                    std::env::split_paths(&std::env::var_os("PATH").expect("a search path")),
                ),
            )
            .expect("a search path"),
        );
        command
    };
    let output = command
        .current_dir(&*directory)
        .env("VLK_CACHE", "off")
        .output()
        .expect("the example runs");
    assert!(
        output.status.success() && !output.stdout.is_empty(),
        "{document}: {text}\n{output:?}"
    );
}

#[test]
fn documented_examples_run() {
    let root = common::root();
    let mut documents: Vec<PathBuf> = std::fs::read_dir(root.join("docs"))
        .expect("the documents")
        .map(|entry| entry.expect("a document").path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "md"))
        .collect();
    documents.push(root.join("README.md"));
    documents.push(root.join("src/script/api/index.md"));
    let mut unused: BTreeSet<&str> = NOT_RUN.iter().map(|(text, _)| *text).collect();
    let mut all: Vec<(String, Vec<(bool, String)>)> = Vec::new();
    for path in documents {
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .expect("a document's name")
            .to_owned();
        let text = std::fs::read_to_string(&path).expect("a document");
        let mut run = Vec::new();
        for (script, example) in examples(&text) {
            let mut left_out = NOT_RUN
                .iter()
                .map(|(text, _)| *text)
                .filter(|text| example.contains(text))
                .peekable();
            if left_out.peek().is_some() {
                left_out.for_each(|text| {
                    unused.remove(text);
                });
            } else if !["--solve", "--explore", ".symbolic("]
                .iter()
                .any(|search| example.contains(search))
                || common::solver_available("a documented search")
            {
                run.push((script, example));
            }
        }
        all.push((name, run));
    }
    assert!(unused.is_empty(), "no example has {unused:?} any more");
    common::in_parallel(&all, |(document, examples)| {
        for (script, example) in examples {
            run(document, *script, example);
        }
    });
}
