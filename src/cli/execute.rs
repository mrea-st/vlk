use std::path::Path;
use std::process::ExitCode;

use serde_json::json;
use vlk::error::{Error, Result};
use vlk::sigs::Database;
use vlk::{mcp, script};

use super::Command;
use crate::terminal::{Language, Terminal};
use crate::{cli_output, decompile_functions, write_json};

fn compare_binaries(
    path: &Path,
    other: &Path,
    project: Option<&Path>,
    other_project: Option<&Path>,
    input_options: &vlk::service::OpenOptions,
    carry_annotations: bool,
    signature_options: &vlk::service::SignatureOptions,
) -> Result<vlk::compare::Report> {
    let mut first = crate::open_binary(path, project, input_options, signature_options)?;
    let mut second = crate::open_binary(other, other_project, input_options, signature_options)?;
    vlk::compare::compare(&mut first, &mut second, carry_annotations, None)
}

pub(crate) fn run(
    command: Command,
    project: Option<&Path>,
    input_options: &vlk::service::OpenOptions,
    decode_strings: bool,
    signature_options: &vlk::service::SignatureOptions,
) -> Result<ExitCode> {
    match command {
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
            let mut binary = crate::open_binary(&path, project, input_options, signature_options)?;
            let addr = binary.find(&target)?.addr;
            let report = if let Some(other) = other {
                let mut destination =
                    crate::open_binary(&other, None, input_options, signature_options)?;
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
            let result = compare_binaries(
                &path,
                &other,
                project,
                other_project.as_deref(),
                input_options,
                carry_annotations,
                signature_options,
            );
            return Ok(match result {
                Ok(report) => {
                    println!("{}", json!(report));
                    ExitCode::SUCCESS
                }
                Err(error) => {
                    eprintln!(
                        "{}",
                        json!({"code": "comparison_error", "message": error.to_string()})
                    );
                    ExitCode::FAILURE
                }
            });
        }
        Command::Explore {
            path,
            start,
            options,
            json,
            opaque,
            options_json,
        } => {
            let mut options = *options;
            let binary = crate::open_binary(&path, project, input_options, signature_options)?;
            if let Some(text) = options_json {
                options = overlay_options(&text, options)?;
            }
            if opaque {
                let report = vlk::symbolic::branch_feasibility(&*binary, &start, &options)?;
                println!("{:#}", json!(report));
                return Ok(ExitCode::SUCCESS);
            }
            let result = if options.returns.is_some() {
                vlk::symbolic::solve(&*binary, &start, &options)
            } else {
                vlk::symbolic::explore(&*binary, &start, &options)
            };
            let report = result?;
            if json {
                println!("{:#}", json!(report));
            } else {
                print_exploration(&report)?;
            }
            return Ok(if report.found {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            });
        }
        Command::Emulate {
            path,
            start,
            options,
            json,
        } => {
            let binary = crate::open_binary(&path, project, input_options, signature_options)?;
            let options: vlk::emulation::Options = match options {
                Some(text) => serde_json::from_str(&text)
                    .map_err(|error| Error::Emulation(format!("invalid options: {error}")))?,
                None => vlk::emulation::Options::default(),
            };
            let report = vlk::emulation::run(&*binary, &start, &options, None)?;
            if json {
                println!("{:#}", json!(report));
            } else {
                print_emulation(&report);
            }
            return Ok(
                if matches!(report.reason.as_str(), "return" | "end address" | "exit") {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::FAILURE
                },
            );
        }
        Command::Navigation { path, query } => {
            let mut binary = crate::open_binary(&path, project, input_options, signature_options)?;
            use std::io::Write;
            let value = vlk::xrefs::query::run(&mut binary, query, None)?;
            // A listing has millions of lines, and standard output
            // writes each line on its own.
            let mut out = std::io::BufWriter::new(std::io::stdout().lock());
            writeln!(out, "{value:#}")
                .and_then(|()| out.flush())
                .expect("failed printing to stdout");
        }
        Command::Iocs {
            path,
            json: as_json,
        } => {
            let mut binary = crate::open_binary(&path, project, input_options, signature_options)?;
            let indicators = binary.iocs(None)?;
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&indicators).expect("indicators serialize")
                );
            } else {
                print_indicators(indicators);
            }
        }

        Command::Functions { path, limit, json } => {
            let binary = crate::open_binary(&path, project, input_options, signature_options)?;
            if json {
                cli_output::print_functions_json(&binary, limit);
            } else {
                cli_output::print_functions(&binary, limit);
            }
        }
        Command::Classes { path } => {
            let binary = crate::open_binary(&path, project, input_options, signature_options)?;
            println!("{:#}", json!(binary.image().classes()));
        }
        Command::Sections { path } => {
            let binary = crate::open_binary(&path, project, input_options, signature_options)?;
            cli_output::print_sections(&binary);
        }
        Command::Card {
            path,
            function,
            budget,
        } => {
            let mut binary = crate::open_binary(&path, project, input_options, signature_options)?;
            let addr = binary.find(&function)?.addr;
            let card = binary.card(addr, budget, None, None)?;
            println!("{:#}", json!(card));
        }
        Command::Decompile {
            path,
            functions,
            addresses,
            json,
        } => {
            let mut binary = crate::open_binary(&path, project, input_options, signature_options)?;
            binary.set_string_decoding(decode_strings);
            binary.set_instruction_addresses(addresses || json);
            let addresses = decompile_addresses(&binary, &functions, json)?;
            return Ok(decompile_functions(
                &mut binary,
                &addresses,
                &functions.join(", "),
                None,
                json,
            ));
        }
        Command::Disasm {
            path,
            function,
            limit,
            json: as_json,
        } => {
            let binary = crate::open_binary(&path, project, input_options, signature_options)?;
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
            let mut binary = crate::open_binary(&path, project, input_options, signature_options)?;
            let addr = binary.find(&function)?.addr;
            let code = binary.analysis(addr, None)?.ir.render();
            cli_output::print_code(&binary, addr, &function, &code, Language::Ir);
        }
        Command::BuildSignatures { path, output } => {
            let database = if input_options.arch.is_some() || input_options.raw.is_some() {
                let mut binary =
                    crate::open_binary(&path, project, input_options, signature_options)?;
                binary.build_signatures(None)?.database
            } else {
                vlk::sigs::build(&path, None)?
            };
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
            let mut binary = crate::open_binary(&path, project, input_options, signature_options)?;
            let identification = binary.identify(&Database::new(Vec::new()), None)?;
            cli_output::print_identification(&binary, &identification, limit);
        }
        Command::Run { script } => return run_script(script),
        Command::Mcp => {
            mcp::serve()?;
        }
        Command::McpInstall { config } => println!("{}", mcp::install(&config)?),
        Command::Serve => {
            vlk::serve::serve()?;
        }
    }
    Ok(ExitCode::SUCCESS)
}

fn print_similar(report: &vlk::similar::Report) {
    for candidate in &report.matches {
        println!(
            "{:.6}  0x{:x}  {}",
            candidate.score,
            candidate.function.addr,
            candidate.function.name.as_deref().unwrap_or("<unnamed>")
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

/// Reads symbolic options from `text` and lets the options given on the command
/// line replace the ones that they set.
fn overlay_options(text: &str, options: vlk::symbolic::Options) -> Result<vlk::symbolic::Options> {
    let mut parsed: vlk::symbolic::Options = serde_json::from_str(text).map_err(|error| {
        vlk::error::Error::Symbolic(format!("invalid symbolic options: {error}"))
    })?;
    if options.returns.is_some() {
        parsed.returns = options.returns;
    }
    if options.stdin != 0 {
        parsed.stdin = options.stdin;
    }
    if !options.find.is_empty() {
        parsed.find = options.find;
    }
    if !options.avoid.is_empty() {
        parsed.avoid = options.avoid;
    }
    Ok(parsed)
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
/// is named or one is `*`, otherwise those named. A `main` that was not
/// identified gives the entry function, with a note.
fn decompile_addresses(
    binary: &vlk::service::Binary,
    functions: &[String],
    json: bool,
) -> Result<Vec<u64>> {
    if functions.is_empty() || functions.iter().any(|function| function == "*") {
        let image = binary.image();
        return Ok(image
            .functions
            .keys()
            .copied()
            .filter(|addr| image.has_code(*addr))
            .collect());
    }
    let mut addresses = Vec::new();
    for target in functions {
        match binary.find(target) {
            Ok(found) => addresses.push(found.addr),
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
    let engine = script::Engine::new()?;
    let outcome = engine.run(&code, None);
    if !outcome.output.is_empty() {
        println!("{}", outcome.output);
    }
    if let Some(error) = outcome.error {
        eprintln!("error: {error}");
        return Ok(ExitCode::FAILURE);
    }
    Ok(ExitCode::SUCCESS)
}
