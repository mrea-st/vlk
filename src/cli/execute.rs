use std::path::Path;
use std::process::ExitCode;

use serde_json::json;
use vlk::error::{Error, Result};
use vlk::operations::{self, BinaryRef};
use vlk::relay::relay;
use vlk::service::OpenOptions;
use vlk::sigs::Database;
use vlk::{mcp, script, serve};

use super::Command;
use crate::terminal::{Language, Terminal};
use crate::{Opened, cli_output, decompile_functions, outliving_pipes, write_json};

pub(crate) fn run(
    command: Command,
    options: &OpenOptions,
    decode_strings: bool,
    opened: Option<Opened>,
) -> Result<ExitCode> {
    // The input, which every command opens once, may be open already.
    let opened = std::cell::Cell::new(opened);
    let open = |path: &Path| -> Result<Opened> {
        let mut binary = match opened.take() {
            Some(binary) => binary,
            None => crate::open_binary(path, options)?,
        };
        binary.set_string_decoding(decode_strings);
        Ok(binary)
    };
    match command {
        Command::Operation { path, operation } => {
            use std::io::Write;
            let mut binary = open(&path)?;
            let answer = outliving_pipes(|| operation.run(&mut binary, None))?;
            // A listing has millions of lines, and standard output
            // writes each line on its own.
            let mut out = std::io::BufWriter::new(std::io::stdout().lock());
            writeln!(out, "{:#}", answer.value)
                .and_then(|()| out.flush())
                .expect("failed printing to stdout");
        }
        Command::Api { topic } => {
            if topic.is_empty() {
                for (name, _) in mcp::TOPICS {
                    println!("{name}");
                }
            } else if let Some((_, text)) = mcp::TOPICS.iter().find(|(name, _)| *name == topic) {
                print!("{text}");
            } else {
                eprintln!("error: unknown API topic {topic:?}; use vlk --api-docs to list topics");
                return Ok(ExitCode::FAILURE);
            }
        }
        Command::Similar {
            path,
            target,
            other,
            limit,
            json: as_json,
        } => {
            let mut binary = open(&path)?;
            let addr = binary.find(&target)?.addr;
            let report = if let Some(other) = other {
                let mut destination =
                    crate::open_binary(&other, &options_of_second(options, None))?;
                vlk::similar::search(&mut binary, addr, &mut destination, limit, None)?
            } else {
                binary.similar(addr, limit, None)?
            };
            if as_json {
                println!("{}", json!(report));
            } else {
                print_similar(&report);
            }
        }
        Command::Compare {
            path,
            other,
            other_project,
            carry_annotations,
        } => {
            let compare = || {
                let mut first = open(&path)?;
                let mut second =
                    crate::open_binary(&other, &options_of_second(options, other_project))?;
                second.set_string_decoding(decode_strings);
                vlk::compare::compare(&mut first, &mut second, carry_annotations, None)
            };
            match compare() {
                Ok(report) => println!("{}", json!(report)),
                Err(error) => {
                    eprintln!(
                        "{}",
                        json!({"code": "comparison_error", "message": error.to_string()})
                    );
                    return Ok(ExitCode::FAILURE);
                }
            }
        }
        Command::Explore {
            path,
            start,
            options,
            json,
        } => {
            let binary = open(&path)?;
            let report = outliving_pipes(|| {
                if options.returns.is_some() {
                    vlk::symbolic::solve(&*binary, &start, &options, None)
                } else {
                    vlk::symbolic::explore(&*binary, &start, &options, None)
                }
            })?;
            if json {
                println!("{:#}", json!(report));
            } else {
                print_exploration(&report)?;
            }
            if !report.found {
                return Ok(ExitCode::FAILURE);
            }
        }
        Command::Emulate {
            path,
            start,
            options,
            json,
        } => {
            let binary = open(&path)?;
            let report = vlk::emulation::run(&*binary, &start, &options, None)?;
            if json {
                println!("{:#}", json!(report));
            } else {
                print_emulation(&report);
            }
            if !operations::completed(&report) {
                return Ok(ExitCode::FAILURE);
            }
        }
        Command::Iocs { path } => print_indicators(open(&path)?.iocs(decode_strings, None)?),
        Command::Functions { path, limit, json } => {
            let binary = open(&path)?;
            if json {
                cli_output::print_functions_json(&binary, limit);
            } else {
                cli_output::print_functions(&binary, limit);
            }
        }
        Command::Sections { path } => cli_output::print_sections(&*open(&path)?),
        Command::Decompile {
            path,
            functions,
            addresses,
            json,
        } => {
            let mut binary = open(&path)?;
            binary.set_instruction_addresses(addresses || json);
            let addresses = decompile_addresses(&binary, &functions, json)?;
            return Ok(decompile_functions(
                &mut binary,
                &addresses,
                &functions.join(", "),
                json,
            ));
        }
        Command::Disasm {
            path,
            function,
            limit,
            json: as_json,
        } => {
            let binary = open(&path)?;
            let addr = binary.find(&function)?.addr;
            let listing = binary.disasm(addr, limit.unwrap_or(usize::MAX))?;
            if as_json {
                println!("{}", json!(listing));
                return Ok(ExitCode::SUCCESS);
            }
            let lines = vlk::disasm::format_lines(&listing);
            if Terminal::stdout().interactive() {
                let code: String = lines.iter().map(|line| format!("{line}\n")).collect();
                cli_output::print_code(&binary, addr, &function, &code, Language::Disassembly);
            } else {
                for line in lines {
                    println!("{line}");
                }
            }
        }
        Command::Ir { path, function } => {
            let mut binary = open(&path)?;
            let addr = binary.find(&function)?.addr;
            let code = binary.analysis(addr, None)?.ir.render();
            cli_output::print_code(&binary, addr, &function, &code, Language::Ir);
        }
        Command::BuildSignatures { path, output } => {
            let bin = BinaryRef {
                path,
                options: options.clone(),
            };
            let mut session = vlk::service::Session::default();
            let database = operations::build_signatures(&mut session, &bin, None)?;
            write_json(&output, &json!(database))?;
            eprintln!(
                "{}",
                Terminal::stderr().success(&format!(
                    "{} entries -> {}",
                    database.entries.len(),
                    output.display(),
                )),
            );
        }
        Command::Identify { path, limit } => {
            let mut binary = open(&path)?;
            let identification = binary.identify(&Database::new(Vec::new()), None)?;
            cli_output::print_identification(&binary, &identification, limit);
        }
        Command::Run { script } => return run_script(script),
        Command::Mcp { worker } => outliving_pipes(|| {
            if worker {
                mcp::serve()
            } else {
                relay(&mcp::PROTOCOL)
            }
        })?,
        Command::McpInstall { config } => println!("{}", mcp::install(&config)?),
        Command::Serve { worker } => outliving_pipes(|| {
            if worker {
                serve::serve()
            } else {
                relay(&serve::PROTOCOL)
            }
        })?,
    }
    Ok(ExitCode::SUCCESS)
}

/// The project named on the command line belongs to the first binary.
fn options_of_second(options: &OpenOptions, project: Option<std::path::PathBuf>) -> OpenOptions {
    OpenOptions {
        project,
        ..options.clone()
    }
}

fn print_similar(report: &vlk::similar::Report) {
    for candidate in &report.matches {
        println!(
            "{:.6}  0x{:x}  {}",
            candidate.score,
            candidate.function.addr,
            vlk_base::text::visible(candidate.function.name.as_deref().unwrap_or("<unnamed>"))
        );
        for evidence in &candidate.evidence {
            println!(
                "  {}: {:.6} x {:.2}  {}",
                evidence.feature,
                evidence.similarity,
                evidence.weight,
                evidence.shared.join(", ")
            );
        }
    }
    for failure in &report.failures {
        eprintln!("0x{:x}: {}", failure.function, failure.error);
    }
}

fn print_exploration(report: &vlk::symbolic::Report) -> Result<()> {
    println!("{} ({} states)", report.reason, report.paths);
    if let Some(inputs) = &report.inputs {
        print_symbolic_bytes("stdin", &inputs.stdin);
        print_symbolic_bytes("stdout", &inputs.stdout);
        for (path, bytes) in &inputs.files {
            print_symbolic_bytes(&format!("file[{path:?}]"), bytes);
        }
        for (path, bytes) in &inputs.file_outputs {
            print_symbolic_bytes(&format!("file output[{path:?}]"), bytes);
        }
        for (index, bytes) in inputs.argv.iter().enumerate() {
            print_symbolic_bytes(&format!("argv[{index}]"), bytes);
        }
        let mut range_start = None;
        let mut previous = None;
        let mut bytes = Vec::new();
        let mut memory: Vec<_> = inputs.memory.iter().collect();
        memory.sort_by_key(|(address, _)| vlk::addr::parse(address));
        for (address, byte) in memory {
            let Some(address) = vlk::addr::parse(address) else {
                return Err(Error::Symbolic(format!(
                    "invalid input memory address: {address}"
                )));
            };
            if previous.and_then(|value: u64| value.checked_add(1)) != Some(address)
                && let Some(start) = range_start.take()
            {
                print_symbolic_bytes(&format!("memory[0x{start:x}]"), &bytes);
                bytes.clear();
            }
            range_start.get_or_insert(address);
            previous = Some(address);
            bytes.push(*byte);
        }
        if let Some(start) = range_start {
            print_symbolic_bytes(&format!("memory[0x{start:x}]"), &bytes);
        }
        println!("Arguments: {}", json!(inputs.arguments));
        println!("Registers: {}", json!(inputs.registers));
    }
    match (report.path.first(), report.path.last()) {
        (Some(first), Some(last)) => {
            println!("Path: {} addresses ({first} -> {last})", report.path.len())
        }
        _ => println!("Path: 0 addresses"),
    }
    for diagnostic in &report.diagnostics {
        println!("{diagnostic}");
    }
    Ok(())
}

fn print_emulation(report: &vlk::emulation::Report) {
    println!(
        "Stop: {} at {}\nReturn: {}",
        report.reason, report.address, report.return_value
    );
    if let Some(error) = &report.error {
        println!("Error: {error}");
    }
    println!("stdout:\n{}\nstderr:\n{}", report.stdout, report.stderr);
    for (path, bytes) in &report.files {
        print_symbolic_bytes(&format!("file[{path:?}]"), bytes);
    }
    for read in &report.reads {
        println!("{}: {}", read.address, read.value);
    }
}

fn print_indicators(indicators: Vec<vlk::iocs::Indicator>) {
    let mut current = String::new();
    for indicator in indicators {
        if current != indicator.kind {
            current.clone_from(&indicator.kind);
            println!("{}", current);
        }
        println!("  {} [{}]", indicator.value, indicator.sources.join(", "));
        for reference in indicator.references {
            println!(
                "    function {} at {}",
                vlk::addr::format(reference.function),
                vlk::addr::format(reference.address)
            );
        }
    }
}

/// Finds the addresses of the functions to decompile: every function when none
/// is named or one is `*`, otherwise those named, and for a linkage stub of
/// one of them that one. A `main` that was not identified gives the entry
/// function, with a note.
fn decompile_addresses(
    binary: &vlk::service::Binary,
    functions: &[String],
    json: bool,
) -> Result<Vec<u64>> {
    if functions.is_empty() || functions.iter().any(|function| function == "*") {
        return Ok(binary.code_functions());
    }
    let mut addresses = Vec::new();
    for target in functions {
        match binary.find(target) {
            Ok(found) => addresses.push(binary.image().reached(found.addr)),
            Err(Error::StrippedFunctionName {
                entry: Some(entry), ..
            }) if target == "main" => {
                if json {
                    eprintln!(
                        "main was not identified; showing the entry function at 0x{entry:x}."
                    );
                } else {
                    println!(
                        "/* main was not identified; showing the entry function at 0x{entry:x}. */"
                    );
                }
                addresses.push(entry);
            }
            Err(error) => return Err(error),
        }
    }
    Ok(addresses)
}

fn print_symbolic_bytes(label: &str, bytes: &[u8]) {
    let escaped: String = bytes
        .iter()
        .flat_map(|byte| std::ascii::escape_default(*byte))
        .map(char::from)
        .collect();
    let hex: Vec<String> = bytes.iter().map(|byte| format!("{byte:02x}")).collect();
    println!("{label}: \"{escaped}\" (hex: {})", hex.join(" "));
}

fn run_script(script: std::path::PathBuf) -> Result<ExitCode> {
    let code = std::fs::read_to_string(&script).map_err(|source| Error::Io {
        path: script,
        source,
    })?;
    let outcome = outliving_pipes(|| Ok::<_, Error>(script::Engine::new()?.run(&code, None)))?;
    if !outcome.output.is_empty() {
        println!("{}", outcome.output);
    }
    if let Some(error) = outcome.error {
        eprintln!("error: {error}");
        return Ok(ExitCode::FAILURE);
    }
    Ok(ExitCode::SUCCESS)
}
