#![cfg_attr(not(test), deny(clippy::missing_assert_message))]

mod cli;
mod cli_output;
mod terminal;

use std::path::Path;
use std::process::ExitCode;

use serde_json::json;

use terminal::{Language, Terminal};

#[cfg(test)]
use cli::Command;
use vlk::error::{Error, Result};
use vlk::service::{Binary, CacheLocation};

#[cfg(not(any(target_env = "msvc", target_family = "wasm")))]
mod allocator {
    #[global_allocator]
    static ALLOCATOR: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

    /// Threads share two arenas and keep no freed blocks above 4 KiB, and free pages go back to
    /// the system at once: keeping more takes more memory and saves no time.
    // SAFETY: jemalloc reads its options from a pointer to a C string of this name.
    #[unsafe(export_name = "_rjem_malloc_conf")]
    static OPTIONS: Option<&std::ffi::c_char> = unsafe {
        c"narenas:2,lg_tcache_max:12,dirty_decay_ms:0,muzzy_decay_ms:0"
            .as_ptr()
            .as_ref()
    };
}

/// Lets a closed pipe end the process quietly, as for other command-line
/// tools, instead of failing the next write.
fn exit_on_closed_pipe() {
    #[cfg(unix)]
    // SAFETY: the default action is set; no handler of this process is involved.
    unsafe {
        libc::signal(libc::SIGPIPE, libc::SIG_DFL);
    }
}

/// Blocks the signal of a closed pipe in this thread. macOS sends it to the process, and
/// where a waiting thread takes it, the write that failed can report its error first.
#[cfg(unix)]
fn leave_closed_pipes_to_the_writer() {
    let mut signals = std::mem::MaybeUninit::uninit();
    // SAFETY: `sigemptyset` initializes the set before it is read, and only the mask of
    // this thread changes.
    unsafe {
        libc::sigemptyset(signals.as_mut_ptr());
        libc::sigaddset(signals.as_mut_ptr(), libc::SIGPIPE);
        libc::pthread_sigmask(libc::SIG_BLOCK, signals.as_ptr(), std::ptr::null_mut());
    }
}

/// Runs what may write to a solver, or answers more than one request: there a
/// closed pipe is an error of the write alone.
fn outliving_pipes<T>(work: impl FnOnce() -> T) -> T {
    #[cfg(unix)]
    // SAFETY: the signal is ignored; no handler of this process is involved.
    unsafe {
        libc::signal(libc::SIGPIPE, libc::SIG_IGN);
    }
    let result = work();
    exit_on_closed_pipe();
    result
}

fn parse_address(text: &str) -> std::result::Result<u64, String> {
    vlk::addr::parse(text).ok_or_else(|| format!("invalid address: {text}"))
}

/// A binary the process keeps until it exits: dropping one saves its cache
/// and leaves its memory to the operating system, which frees it at once.
struct Opened(std::mem::ManuallyDrop<Binary>);

impl std::ops::Deref for Opened {
    type Target = Binary;
    fn deref(&self) -> &Binary {
        &self.0
    }
}

impl std::ops::DerefMut for Opened {
    fn deref_mut(&mut self) -> &mut Binary {
        &mut self.0
    }
}

impl Drop for Opened {
    fn drop(&mut self) {
        if !std::thread::panicking()
            && let Some(warning) = self.0.save_cache()
        {
            eprintln!("analysis cache: {warning}");
        }
    }
}

fn open_binary(path: &Path, options: &vlk::service::OpenOptions) -> Result<Opened> {
    let mut binary = Opened(std::mem::ManuallyDrop::new(Binary::open_with(
        path, options,
    )?));
    if let Some(note) = binary.take_note() {
        eprintln!("{note}");
    }
    if let Some(report) = &binary.image().packing {
        eprintln!(
            "unpacked {}{} using {}",
            report.packer,
            report
                .version
                .as_ref()
                .map_or(String::new(), |version| format!(" {version}")),
            report.method
        );
    }
    if let Some(report) = binary.unpacking() {
        eprintln!(
            "unpacking {} after {} steps at {}; stop reason: {}",
            report.status,
            report.steps,
            report.new_entry.as_deref().unwrap_or(&report.entry),
            report.stop_reason
        );
        for region in &report.written_regions {
            eprintln!("  wrote {} bytes at {}", region.size, region.address);
        }
        for region in &report.executed_regions {
            eprintln!("  executed {} bytes at {}", region.size, region.address);
        }
        if let Some(error) = &report.error {
            eprintln!("  {error}");
        }
    }
    Ok(binary)
}

/// The options the command line gives for opening the input.
fn open_options(cli: &cli::Cli) -> vlk::service::OpenOptions {
    vlk::service::OpenOptions {
        cache: Some(match &cli.cache {
            None => CacheLocation::of_tools(),
            Some(value) if value == "off" => CacheLocation::Enabled(false),
            Some(path) => CacheLocation::Path(path.into()),
        }),
        arch: cli.arch,
        member: cli.member.clone(),
        raw: cli.raw_arch.map(|arch| vlk::loader::RawOptions {
            arch,
            base: cli.load_address.expect("clap requires a load address"),
            entries: cli.entry.clone(),
            byte_order: cli.raw_byte_order,
        }),
        unpack: cli.unpack.then(|| vlk::unpack::Options {
            stop_address: cli.unpack_at.map(vlk::addr::format),
            ..vlk::unpack::Options::default()
        }),
        upx: cli.upx,
        project: cli.project.clone(),
        signatures: vlk::service::SignatureOptions {
            defaults: !cli.no_default_signatures,
            files: cli.signatures.clone(),
        },
    }
}

/// Work for one function stays on the thread that asks, which needs the stack the threads
/// of a batch have.
fn main() -> ExitCode {
    let deep = std::thread::Builder::new()
        .name("main".to_owned())
        .stack_size(vlk_base::parallel::STACK_BYTES)
        .spawn(run);
    match deep {
        Ok(thread) => {
            #[cfg(unix)]
            leave_closed_pipes_to_the_writer();
            thread.join().unwrap_or(ExitCode::from(101))
        }
        Err(_) => run(),
    }
}

fn run() -> ExitCode {
    exit_on_closed_pipe();
    let cli = match cli::parse() {
        Ok(cli) => cli,
        Err(code) => return code,
    };
    if let Err(error) = vlk_base::parallel::limit() {
        eprintln!("{} {error}", Terminal::stderr().error("error:"));
        return ExitCode::FAILURE;
    }
    let options = open_options(&cli);
    let mut opened = None;
    if let Some(destination) = &cli.save_unpacked {
        let saved = match cli.input.as_deref() {
            Some(path) => open_binary(path, &options).and_then(|binary| {
                binary.image().save_unpacked(destination)?;
                opened = Some(binary);
                Ok(())
            }),
            None => Err(Error::Packed(
                "saving requires an input executable".to_owned(),
            )),
        };
        if let Err(error) = saved {
            eprintln!("error: {error}");
            return ExitCode::FAILURE;
        }
    }
    let (annotates, decode_strings) = (cli.annotates(), !cli.no_string_decoding);
    let result = cli
        .into_command()
        .and_then(|command| cli::run(command, &options, decode_strings, opened));
    match result {
        Ok(code) => return code,
        Err(Error::Project(detail)) => eprintln!("{}", json!(detail)),
        Err(error) if annotates => eprintln!(
            "{}",
            json!({"code": "analysis_error", "message": error.to_string()})
        ),
        Err(error) => eprintln!("{} {error}", Terminal::stderr().error("error:")),
    }
    ExitCode::FAILURE
}

fn decompile_functions(
    binary: &mut Binary,
    addresses: &[u64],
    title: &str,
    json: bool,
) -> ExitCode {
    let mut status = ExitCode::SUCCESS;
    let failed = |addr: u64, error: &Error| match error {
        // It names the function itself.
        Error::Lift { .. } => eprintln!("error: {error}"),
        _ => eprintln!("error: function at 0x{addr:x}: {error}"),
    };
    let results = match binary.decompile_many(addresses, None) {
        Ok(results) => results,
        Err(error) => {
            for &addr in addresses {
                failed(addr, &error);
            }
            return ExitCode::FAILURE;
        }
    };
    let units: Vec<_> = results
        .into_iter()
        .enumerate()
        .filter_map(|(position, result)| {
            result
                .inspect_err(|error| {
                    failed(addresses[position], error);
                    status = ExitCode::FAILURE;
                })
                .ok()
        })
        .collect();
    // With every function failed there is no code to frame; the errors above say why.
    if units.is_empty() && !json {
        return status;
    }
    let pieces = vlk::render::pieces(units);
    if !json && !Terminal::stdout().interactive() {
        pieces.for_each(|piece| print!("{piece}"));
        return status;
    }
    let code: String = pieces.collect();
    let addr = addresses.first().copied().unwrap_or(0);
    if json {
        println!(
            "{}",
            serde_json::json!({
                "addresses": vlk::render::instruction_addresses(&code),
                "code": code,
            })
        );
    } else {
        cli_output::print_code(binary, addr, title, &code, Language::C);
    }
    status
}

fn write_json(path: &Path, value: &serde_json::Value) -> Result<()> {
    std::fs::write(path, format!("{value:#}\n")).map_err(|source| Error::Io {
        path: path.to_owned(),
        source,
    })
}

#[cfg(test)]
mod tests {
    use super::Command;
    use super::cli::parse_arguments;
    use clap::error::ErrorKind;
    use std::path::PathBuf;
    use vlk::card;
    use vlk::operations::Operation;

    #[cfg(all(unix, miri))]
    #[test]
    fn closed_pipe_signal() {
        super::exit_on_closed_pipe();
    }

    const OPERATIONS: [(&str, &str); 10] = [
        ("-f", "--functions"),
        ("-s", "--sections"),
        ("-c", "--card"),
        ("-D", "--decompile"),
        ("-d", "--disasm"),
        ("-i", "--ir"),
        ("-b", "--build-signatures"),
        ("-I", "--identify"),
        ("-r", "--run"),
        ("-m", "--mcp"),
    ];

    fn parse(args: &[&str]) -> Command {
        parse_arguments(std::iter::once("vlk").chain(args.iter().copied()))
            .unwrap()
            .into_command()
            .unwrap()
    }

    fn operation(operation: Operation) -> Command {
        Command::Operation {
            path: PathBuf::from("binary"),
            operation: Box::new(operation),
        }
    }

    fn error(args: &[&str]) -> clap::Error {
        match parse_arguments(std::iter::once("vlk").chain(args.iter().copied())) {
            Ok(_) => panic!("expected invalid arguments: {args:?}"),
            Err(error) => error,
        }
    }

    #[test]
    fn project_flags_share_the_operation_parser() {
        for flag in [
            "--annotate",
            "--annotation",
            "--unannotate",
            "--import-project",
            "--origins",
        ] {
            assert!(
                parse_arguments([
                    "vlk",
                    flag,
                    "binary",
                    "value",
                    "--project",
                    "annotations.json"
                ])
                .is_ok()
            );
            assert!(parse_arguments(["vlk", flag, "binary"]).is_err());
        }
        for flag in [
            "--annotate",
            "--annotation",
            "--annotations",
            "--unannotate",
            "--export-project",
            "--import-project",
            "--origins",
        ] {
            assert!(parse_arguments(["vlk", flag, "binary", "--functions"]).is_err());
            assert!(parse_arguments(["vlk", flag, "binary", "--json"]).is_err());
            assert!(parse_arguments(["vlk", flag, "binary", "--limit", "2"]).is_err());
        }
        assert!(parse_arguments(["vlk", "--iocs", "binary", "--limit", "2"]).is_err());
        assert!(parse_arguments(["vlk", "--annotations", "binary"]).is_ok());
        assert!(parse_arguments(["vlk", "--export-project", "binary"]).is_ok());
        assert!(parse_arguments(["vlk", "project", "binary", "list"]).is_err());
    }

    #[test]
    fn an_objective_c_method_is_a_function_and_a_mistyped_option_is_not() {
        let parsed =
            |args: &[&str]| parse(args) == parse(&[&args[..1], &["--"], &args[1..]].concat());
        assert!(parsed(&[
            "-D",
            "binary",
            "-[Thing name]",
            "+[Thing new]",
            "-[Thing setName:]"
        ]));
        assert!(parsed(&["-d", "binary", "-[Thing name]"]));
        assert!(parsed(&["--constants", "binary", "-1"]));
        assert_eq!(
            parse(&["-D", "binary", "-[Thing name]", "--addresses"]),
            parse(&["-D", "--addresses", "binary", "--", "-[Thing name]"])
        );
        for typo in ["--adresses", "-Z"] {
            assert_eq!(
                error(&["-D", "binary", typo]).kind(),
                ErrorKind::ValueValidation
            );
            assert_eq!(
                error(&["-D", "binary", "main", typo]).kind(),
                ErrorKind::ValueValidation
            );
        }
    }

    #[test]
    fn navigation_operations_validate_arguments() {
        assert_eq!(
            parse(&["--path", "binary", "a", "b"]),
            operation(Operation::CallPath {
                from: "a".into(),
                to: "b".into(),
                depth: 32
            })
        );
        assert_eq!(
            parse(&["binary", "--xrefs", "a", "--from"]),
            operation(Operation::Xrefs {
                target: "a".into(),
                from: true
            })
        );
        for flag in [
            "--xrefs",
            "--callers",
            "--callees",
            "--path",
            "--constants",
            "--summary",
        ] {
            error(&[flag, "binary"]);
            error(&[flag, "binary", "a", "--functions"]);
            error(&[flag, "binary", "a", "--json"]);
            error(&[flag, "binary", "a", "--limit", "2"]);
            error(&[flag.trim_start_matches('-'), "binary", "a"]);
        }
        for args in [
            vec!["--path", "binary", "a", "b", "c"],
            vec!["--summary", "binary", "a", "b"],
            vec!["--strings", "binary", "a"],
            vec!["--strings", "binary", "--from"],
            vec!["--summary", "binary", "a", "--depth", "2"],
            vec!["--xrefs", "binary", "a", "--contains", "hi"],
        ] {
            error(&args);
        }
        for args in [
            vec!["--callers", "binary", "a", "--depth", "0"],
            vec!["--callees", "binary", "a"],
            vec!["--strings", "binary", "--contains", "hi"],
            vec!["--constants", "binary", "0x12"],
            vec!["--summary", "binary", "a"],
        ] {
            parse(&args);
        }
    }

    #[test]
    fn short_and_long_operations_select_the_same_command() {
        let cases = [
            (
                vec!["binary", "--limit", "12", "--json"],
                Command::Functions {
                    path: PathBuf::from("binary"),
                    limit: 12,
                    json: true,
                },
            ),
            (
                vec!["binary"],
                Command::Sections {
                    path: PathBuf::from("binary"),
                },
            ),
            (
                vec![
                    "binary",
                    "sum3",
                    "--budget",
                    "360",
                    "--signatures",
                    "db.json",
                ],
                operation(Operation::Card {
                    target: "sum3".into(),
                    budget: Some(360),
                }),
            ),
            (
                vec!["binary", "0x1e0", "--signatures", "db.json"],
                Command::Decompile {
                    path: PathBuf::from("binary"),
                    functions: vec!["0x1e0".into()],
                    addresses: false,
                    json: false,
                },
            ),
            (
                vec!["binary", "sum3", "--limit", "12"],
                Command::Disasm {
                    path: PathBuf::from("binary"),
                    function: "sum3".into(),
                    limit: Some(12),
                    json: false,
                },
            ),
            (
                vec!["binary", "sum3"],
                Command::Ir {
                    path: PathBuf::from("binary"),
                    function: "sum3".into(),
                },
            ),
            (
                vec!["binary", "--output", "db.json"],
                Command::BuildSignatures {
                    path: PathBuf::from("binary"),
                    output: PathBuf::from("db.json"),
                },
            ),
            (
                vec!["binary", "--signatures", "db.json", "--limit", "12"],
                Command::Identify {
                    path: PathBuf::from("binary"),
                    limit: 12,
                },
            ),
            (
                vec!["script.js"],
                Command::Run {
                    script: PathBuf::from("script.js"),
                },
            ),
            (vec![], Command::Mcp { worker: false }),
        ];
        for ((short, long), (operands, expected)) in OPERATIONS.into_iter().zip(cases) {
            for flag in [short, long] {
                let args: Vec<_> = std::iter::once(flag)
                    .chain(operands.iter().copied())
                    .collect();
                assert_eq!(parse(&args), expected, "{flag}");
            }
        }
    }

    #[test]
    fn operation_defaults_are_preserved() {
        assert_eq!(
            parse(&["-f", "binary"]),
            Command::Functions {
                path: PathBuf::from("binary"),
                limit: 40,
                json: false,
            }
        );
        assert_eq!(
            parse(&["-c", "binary", "sum3"]),
            operation(Operation::Card {
                target: "sum3".into(),
                budget: None,
            })
        );
        assert_eq!(
            parse(&["-d", "binary", "sum3"]),
            Command::Disasm {
                path: PathBuf::from("binary"),
                function: "sum3".into(),
                limit: None,
                json: false,
            }
        );
        assert_eq!(
            parse(&["-I", "binary", "--signatures", "db.json"]),
            Command::Identify {
                path: PathBuf::from("binary"),
                limit: 100,
            }
        );
    }

    #[test]
    fn every_pair_of_operations_conflicts() {
        for (index, (short, _)) in OPERATIONS.iter().enumerate() {
            for (_, long) in OPERATIONS.iter().skip(index + 1) {
                assert_eq!(error(&[short, long]).kind(), ErrorKind::ArgumentConflict);
            }
        }
    }

    #[test]
    fn operations_require_their_own_operands() {
        for (_, flag) in OPERATIONS.into_iter().take(9) {
            assert_eq!(error(&[flag]).kind(), ErrorKind::MissingRequiredArgument);
        }
        for flag in ["--card", "--disasm", "--ir"] {
            assert_eq!(
                error(&[flag, "binary"]).kind(),
                ErrorKind::MissingRequiredArgument
            );
        }
        assert_eq!(
            error(&["--build-signatures", "binary"]).kind(),
            ErrorKind::MissingRequiredArgument
        );
    }

    #[test]
    fn local_options_and_extra_operands_are_rejected() {
        for args in [
            vec!["-s", "binary", "--limit", "1"],
            vec!["-d", "binary", "sum3", "--budget", "20"],
            vec!["-f", "binary", "--output", "db.json"],
            vec!["-f", "binary", "sum3"],
            vec!["-s", "binary", "sum3"],
            vec!["-b", "binary", "sum3", "--output", "db.json"],
            vec!["-I", "binary", "sum3", "--signatures", "db.json"],
            vec!["-r", "script.js", "sum3"],
            vec!["-m", "binary"],
            vec!["-m", "--limit", "1"],
        ] {
            error(&args);
        }
    }

    #[test]
    fn single_operation_options_conflict_with_every_other_operation() {
        for (allowed, option) in [
            (&["--card"][..], vec!["--budget", "20"]),
            (
                &["--functions", "--disasm", "--decompile", "--emulate"][..],
                vec!["--json"],
            ),
            (&["--build-signatures"][..], vec!["--output", "db.json"]),
        ] {
            for (_, operation) in OPERATIONS {
                if allowed.contains(&operation) {
                    continue;
                }
                let mut args = vec![operation];
                if operation != "--mcp" {
                    args.push("binary");
                }
                if matches!(operation, "--card" | "--decompile" | "--disasm" | "--ir") {
                    args.push("sum3");
                }
                if operation == "--build-signatures" {
                    args.extend(["--output", "db.json"]);
                }
                if operation == "--identify" {
                    args.extend(["--signatures", "db.json"]);
                }
                args.extend(option.iter().copied());
                assert_eq!(error(&args).kind(), ErrorKind::ArgumentConflict, "{args:?}");
            }
        }
    }

    #[test]
    fn emulation_preserves_operation_and_option_conflicts() {
        assert_eq!(
            parse(&["--emulate", "binary", "decode", "--emulation-options", "{}"]),
            Command::Emulate {
                path: PathBuf::from("binary"),
                start: "decode".to_owned(),
                options: Box::default(),
                json: false,
            }
        );
        for operation in [
            "--compare",
            "--classes",
            "--search",
            "--read-memory",
            "--detect-constants",
        ] {
            assert_eq!(
                error(&["--emulate", operation, "binary", "decode"]).kind(),
                ErrorKind::ArgumentConflict
            );
        }
        for options in [
            vec!["--limit", "1"],
            vec!["--budget", "1"],
            vec!["--output", "db.json"],
        ] {
            let mut args = vec!["--emulate", "binary", "decode"];
            args.extend(options);
            assert_eq!(error(&args).kind(), ErrorKind::ArgumentConflict);
        }
        assert_eq!(
            error(&["--emulate", "binary"]).kind(),
            ErrorKind::MissingRequiredArgument
        );
        assert!(
            parse_arguments(["vlk", "--functions", "binary", "--emulation-options", "{}"]).is_err()
        );
    }

    #[test]
    fn signature_options_apply_to_binary_operations() {
        for operation in [
            "--functions",
            "--identify",
            "--decompile",
            "--emulate",
            "--summary",
        ] {
            let mut args = vec!["vlk", operation, "binary"];
            if matches!(operation, "--decompile" | "--emulate" | "--summary") {
                args.push("main");
            }
            args.extend([
                "--no-default-signatures",
                "--signatures",
                "first.json",
                "--signatures",
                "second.json.gz",
            ]);
            let cli = parse_arguments(args).unwrap();
            assert!(cli.no_default_signatures);
            assert_eq!(
                cli.signatures,
                [PathBuf::from("first.json"), PathBuf::from("second.json.gz")]
            );
        }
        assert!(matches!(
            parse(&["--identify", "binary"]),
            Command::Identify { .. }
        ));
    }

    #[test]
    fn comparison_requires_two_binaries_and_compatible_options() {
        assert!(
            parse_arguments(["vlk", "--compare", "first", "second", "--carry-annotations"]).is_ok()
        );
        for args in [
            vec!["vlk", "--compare", "first"],
            vec!["vlk", "--compare", "first", "second", "--json"],
            vec!["vlk", "--compare", "first", "second", "--limit", "1"],
            vec!["vlk", "--compare", "first", "second", "--budget", "1"],
            vec!["vlk", "--functions", "first", "--carry-annotations"],
            vec!["vlk", "--compare", "--functions", "first", "second"],
        ] {
            assert!(parse_arguments(args.clone()).is_err(), "{args:?}");
        }
    }

    #[test]
    fn an_operation_flag_is_required() {
        assert_eq!(error(&[]).kind(), ErrorKind::MissingRequiredArgument);
        assert_eq!(
            error(&["binary", "sum3"]).kind(),
            ErrorKind::MissingRequiredArgument
        );
        error(&["binary", "--json"]);
        error(&["binary", "--budget", "20"]);
        for (_, flag) in OPERATIONS {
            assert!(parse_arguments(["vlk", flag.trim_start_matches('-')]).is_err());
        }
        assert!(parse_arguments(["vlk", "help"]).is_err());
    }

    #[test]
    fn help_is_available_for_every_operation() {
        for args in std::iter::once(vec!["--help"])
            .chain(OPERATIONS.into_iter().map(|(_, flag)| vec![flag, "--help"]))
        {
            let help = error(&args);
            assert_eq!(help.kind(), ErrorKind::DisplayHelp);
            let text = help.to_string();
            assert!(text.contains("Operations (choose one)"));
            assert!(text.contains("INPUT"));
            assert!(text.contains("FUNCTION"));
            assert!(text.contains("Examples:"));
            assert!(text.contains(&format!("default: {}", card::DEFAULT_BUDGET)));
        }
        for flag in ["-V", "--version"] {
            assert_eq!(error(&[flag]).kind(), ErrorKind::DisplayVersion);
            assert_eq!(error(&["-m", flag]).kind(), ErrorKind::DisplayVersion);
        }
    }
}
