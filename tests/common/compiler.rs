use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

use vlk::service::Binary;

pub fn run(command: &mut Command, source: Option<&str>) -> Output {
    use std::io::Write as _;

    let Some(source) = source else {
        return vlk_base::tool_output(command);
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

/// Compiles `source` for the target `flags` name into an object and opens it.
/// None when only the system's own compiler is there and has no such target.
pub fn object(name: &str, flags: &[&str], source: &str) -> Option<Binary> {
    let object = object_file(name, flags, source)?;
    Some(Binary::open(&object).unwrap_or_else(|error| panic!("{name} {flags:?}: {error}")))
}

/// A file a test builds, which goes with its directory.
pub struct Built {
    path: PathBuf,
    _directory: super::Scratch,
}

impl std::ops::Deref for Built {
    type Target = Path;

    fn deref(&self) -> &Path {
        &self.path
    }
}

impl AsRef<Path> for Built {
    fn as_ref(&self) -> &Path {
        &self.path
    }
}

/// `object` for a test that needs the file.
pub fn object_file(name: &str, flags: &[&str], source: &str) -> Option<Built> {
    let directory = super::scratch(name);
    let input = directory.join("source.c");
    let object = directory.join("source.o");
    fs::write(&input, source).expect("writing the source");
    let (compiler, has_every_target) = cross();
    let compiled = Command::new(compiler)
        .args(flags)
        .arg("-c")
        .arg(&input)
        .arg("-o")
        .arg(&object)
        .output()
        .expect("the compiler runs");
    if !compiled.status.success() {
        let reason = format!("{flags:?}: {}", String::from_utf8_lossy(&compiled.stderr));
        assert!(!has_every_target, "{reason}\n{source}");
        vlk_base::skip_test(reason);
        return None;
    }
    Some(Built {
        path: object,
        _directory: directory,
    })
}

/// Assembles `assembly` for `target` and opens the object.
pub fn assembled(name: &str, target: &str, assembly: &str) -> Binary {
    Binary::open(&assembled_file(name, target, assembly))
        .unwrap_or_else(|error| panic!("{name}: {error}"))
}

/// `assembled` for a test that needs the file.
pub fn assembled_file(name: &str, target: &str, assembly: &str) -> Built {
    let directory = super::scratch(name);
    let input = directory.join("source.s");
    let object = directory.join("source.o");
    fs::write(&input, assembly).expect("writing the assembly");
    let (compiler, has_every_target) = cross();
    let assembled = Command::new(compiler)
        .arg(format!("--target={target}"))
        .arg("-c")
        .arg(&input)
        .arg("-o")
        .arg(&object)
        .output()
        .expect("the compiler runs");
    if !assembled.status.success() {
        let reason = format!("{target}: {}", String::from_utf8_lossy(&assembled.stderr));
        assert!(!has_every_target, "{reason}\n{assembly}");
        vlk_base::end_test(reason);
    }
    Built {
        path: object,
        _directory: directory,
    }
}

/// Links `objects`, in their order, into an ELF file.
pub fn link(name: &str, flags: &[&str], objects: &[&Path]) -> Built {
    let directory = super::scratch(name);
    let image = directory.join("image");
    let linked = run(
        Command::new("ld.lld")
            .args(flags)
            .args(objects)
            .arg("-o")
            .arg(&image),
        None,
    );
    assert!(
        linked.status.success(),
        "{name} {flags:?}: {}",
        String::from_utf8_lossy(&linked.stderr)
    );
    Built {
        path: image,
        _directory: directory,
    }
}

/// The compiler of this host's own code.
pub fn native() -> Command {
    Command::new(std::env::var_os("VLK_TEST_CC").unwrap_or("clang".into()))
}

/// Flags for printed C that takes a `va_list` for an address or a `wchar_t` for a signed
/// integer, as the target of the binary has them: Linux on arm64 has neither, and runs such C
/// as a program of x86-64.
pub fn pointer_list_flags() -> &'static [&'static str] {
    if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        vlk_base::x86_64_flags()
    } else {
        &[]
    }
}

/// What printed C is compiled with: its arithmetic wraps and its pointers
/// alias, and a call it does not declare or a result it forgets is wrong.
pub const FLAGS: [&str; 4] = [
    "-fwrapv",
    "-fno-strict-aliasing",
    "-Werror=implicit-function-declaration",
    "-Werror=return-type",
];

/// Compiles a program of printed C and its checks for this host at two
/// optimization levels and runs each: it prints each check that fails and
/// then exits with another status than zero.
pub fn compile_and_run(source: &Path) -> Result<(), String> {
    compile_and_run_with(source, &[]).map(drop)
}

/// `compile_and_run` with further compiler flags. Gives what the program prints.
pub fn compile_and_run_with(source: &Path, flags: &[&str]) -> Result<String, String> {
    let mut printed = None;
    for level in ["-O0", "-O2"] {
        let executable = source.with_extension(level.trim_start_matches('-'));
        let output = native()
            .args(FLAGS)
            .arg(level)
            .arg(source)
            .args(flags)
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
        let text = String::from_utf8_lossy(&ran.stdout).into_owned();
        if !ran.status.success() {
            return Err(format!(
                "{level}: {}\n{text}{}",
                ran.status,
                String::from_utf8_lossy(&ran.stderr)
            ));
        }
        if printed
            .replace(text.clone())
            .is_some_and(|other| other != text)
        {
            return Err(format!("the levels print different text:\n{text}"));
        }
    }
    Ok(printed.expect("two levels"))
}

/// Compiles and runs a program of printed C and its checks, as
/// `compile_and_run` does, and fails with what went wrong and the program.
/// Gives what it prints.
pub fn run_c(name: &str, program: &str) -> String {
    run_c_with(name, &[], program)
}

/// `run_c` with further compiler flags.
pub fn run_c_with(name: &str, flags: &[&str], program: &str) -> String {
    let directory = super::scratch(name);
    let source = directory.join("program.c");
    fs::write(&source, program).expect("writing the program");
    compile_and_run_with(&source, flags)
        .unwrap_or_else(|error| panic!("{name}: {error}\n{program}"))
}

/// Fails when printed C does not compile for this host.
pub fn compiles(name: &str, code: &str) {
    let directory = super::scratch(name);
    let source = directory.join("program.c");
    compile_file(
        native()
            .args(pointer_list_flags())
            .args(FLAGS)
            .arg("-fsyntax-only")
            .arg(&source),
        &source,
        code,
    );
}

/// The arguments `expressions` of the printed function `name`, each cast to the type its
/// parameter has.
pub fn arguments(code: &str, name: &str, expressions: &[&str]) -> String {
    let marker = format!("{name}(");
    let signature = code
        .lines()
        .find(|line| line.contains(&marker) && line.ends_with(" {"))
        .unwrap_or_else(|| panic!("missing function {name}: {code}"));
    let (_, parameters) = signature.split_once('(').expect("function parameters open");
    let (parameters, _) = parameters
        .split_once(')')
        .expect("function parameters close");
    let types: Vec<_> = parameters
        .split(',')
        .map(|parameter| {
            let parameter = parameter.trim();
            let end = parameter
                .rfind(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .expect("parameter has a type and name");
            &parameter[..=end]
        })
        .collect();
    assert_eq!(types.len(), expressions.len(), "{signature}");
    types
        .iter()
        .zip(expressions)
        .map(|(ty, value)| format!("({ty})(uintptr_t)({value})"))
        .collect::<Vec<_>>()
        .join(", ")
}
