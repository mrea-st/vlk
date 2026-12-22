use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

pub fn run(command: &mut Command, source: Option<&str>) -> Output {
    use std::io::Write as _;

    let Some(source) = source else {
        return command.output().expect("C compiler");
    };
    let mut compiler = command
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("C compiler");
    compiler
        .stdin
        .take()
        .expect("standard input")
        .write_all(source.as_bytes())
        .expect("writing to C compiler");
    compiler.wait_with_output().expect("C compiler")
}

pub fn compile_file(command: &mut Command, path: &Path, source: &str) {
    fs::write(path, source).expect("writing compiler source");
    let compiled = run(command, None);
    assert!(compiled.status.success(), "{compiled:?}");
}

pub fn compile_x86_64_assembly(compiler: &Path, assembly: &Path, object: &Path, source: &str) {
    compile_file(
        Command::new(compiler)
            .args(["--target=x86_64-unknown-linux-gnu", "-c"])
            .arg(assembly)
            .arg("-o")
            .arg(object),
        assembly,
        source,
    );
}

/// The compiler that builds objects for other targets, and whether it is
/// one that has them all: the system's own may not.
pub fn cross() -> (PathBuf, bool) {
    if let Some(chosen) = std::env::var_os("VLK_TEST_CC") {
        return (chosen.into(), true);
    }
    let installed = PathBuf::from("/opt/homebrew/opt/llvm/bin/clang");
    if installed.exists() {
        return (installed, true);
    }
    ("clang".into(), false)
}

/// Compiles a program of printed C and its checks for this host at two
/// optimization levels and runs each: it prints each check that fails and
/// then exits with another status than zero.
pub fn compile_and_run(source: &Path) -> Result<(), String> {
    for level in ["-O0", "-O2"] {
        let executable = source.with_extension(level.trim_start_matches('-'));
        let output = Command::new(std::env::var("VLK_TEST_CC").unwrap_or("clang".into()))
            .args([
                "-fwrapv",
                "-fno-strict-aliasing",
                "-Werror=implicit-function-declaration",
                level,
            ])
            .arg(source)
            .arg("-lm")
            .arg("-o")
            .arg(&executable)
            .output()
            .expect("running the C compiler");
        if !output.status.success() {
            return Err(String::from_utf8_lossy(&output.stderr).into_owned());
        }
        let ran = Command::new(&executable)
            .output()
            .expect("running the compiled checks");
        if !ran.status.success() {
            return Err(format!(
                "{level}: {}{}",
                ran.status,
                String::from_utf8_lossy(&ran.stdout)
            ));
        }
    }
    Ok(())
}
