pub mod addr;
pub mod deadline;
pub mod error;
pub mod nesting;
pub mod parallel;
pub mod random;
pub mod target;
pub mod text;
pub mod timing;

/// Reports a test that cannot run here for want of a tool, and lets it pass;
/// with `VLK_REQUIRE_TOOLS` set, as in CI, the test fails instead.
pub fn skip_test(reason: impl std::fmt::Display) {
    assert!(
        std::env::var_os("VLK_REQUIRE_TOOLS").is_none(),
        "VLK_REQUIRE_TOOLS is set and a test would skip: {reason}"
    );
    eprintln!("SKIP {reason}");
}

/// What `command`, a compiler or linker a test needs, gives. Where the program, or the linker
/// clang is told to use, is not installed, the test ends there with [`end_test`].
pub fn tool_output(command: &mut std::process::Command) -> std::process::Output {
    let installed = |tool: &std::ffi::OsStr| {
        let version = std::process::Command::new(tool).arg("--version").output();
        !version.is_err_and(|error| error.kind() == std::io::ErrorKind::NotFound)
    };
    let output = command.output();
    let missing = match &output {
        Err(_) => Some(command.get_program().to_owned()),
        Ok(output) if !output.status.success() => command
            .get_args()
            .any(|argument| argument == "-fuse-ld=lld")
            .then(|| "ld.lld".into()),
        Ok(_) => None,
    };
    if let Some(tool) = missing.filter(|tool| !installed(tool)) {
        end_test(format!("no {} on PATH", tool.display()));
    }
    output.unwrap_or_else(|error| panic!("{}: {error}", command.get_program().display()))
}

/// Ends a test that cannot go on, as [`skip_test`] does one that returns. Only a test in a
/// process of its own can end so; in one shared with others it fails.
pub fn end_test(reason: impl std::fmt::Display) -> ! {
    skip_test(&reason);
    assert!(
        std::env::var_os("NEXTEST_EXECUTION_MODE").is_some_and(|mode| mode == "process-per-test"),
        "{reason}"
    );
    std::process::exit(0)
}

/// What clang takes to build a program of x86-64 that a test runs on this host: a Mac
/// translates it, and Linux with an emulator and the C library of x86-64 runs it too. Ends
/// the test elsewhere.
pub fn x86_64_flags() -> &'static [&'static str] {
    static RUNS: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    const CROSS: &[&str] = &[
        "--target=x86_64-linux-gnu",
        "-Wno-unused-command-line-argument",
        "-Wl,--dynamic-linker=/usr/x86_64-linux-gnu/lib/ld-linux-x86-64.so.2",
        "-Wl,-rpath,/usr/x86_64-linux-gnu/lib",
    ];
    if cfg!(target_os = "macos") {
        return &["-arch", "x86_64"];
    }
    if cfg!(target_arch = "x86_64") {
        return &[];
    }
    let runs = *RUNS.get_or_init(|| {
        let name = format!("vlk-x86-64-{}", std::process::id());
        let program = std::env::temp_dir().join(name);
        let source = program.with_extension("c");
        let built = std::fs::write(&source, "int main(void) { return 0; }").is_ok()
            && std::process::Command::new("clang")
                .args(CROSS)
                .arg(&source)
                .arg("-o")
                .arg(&program)
                .output()
                .is_ok_and(|output| output.status.success());
        let ran = built
            && std::process::Command::new(&program)
                .status()
                .is_ok_and(|status| status.success());
        std::fs::remove_file(source).ok();
        std::fs::remove_file(program).ok();
        ran
    });
    if !runs {
        end_test("this host builds or runs no x86-64 programs");
    }
    CROSS
}
