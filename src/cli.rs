//! Argument definitions, parsing and operation selection.

mod execute;

use std::path::PathBuf;
use std::process::ExitCode;

use clap::builder::Styles;
use clap::builder::styling::{AnsiColor, Style};
use clap::{ArgGroup, Parser};
use vlk::card;
use vlk::error::{Error, Result};
use vlk::operations::Operation;

pub(super) use execute::run;

const HELP_STYLES: Styles = Styles::styled()
    .header(Style::new().bold())
    .usage(Style::new().bold())
    .literal(AnsiColor::Cyan.on_default())
    .placeholder(AnsiColor::Cyan.on_default());

#[derive(Parser)]
#[command(
    name = "vlk",
    version,
    about = "Binary analysis for terminals and agents",
    styles = HELP_STYLES,
    override_usage = "vlk <OPERATION> [OPTIONS] [INPUT] [FUNCTION]",
    group(ArgGroup::new("operation").required(true).multiple(false).args([
        "similar", "compare", "annotate", "annotation", "annotations", "unannotate", "export_project", "import_project", "origins",
        "api_docs", "functions", "classes", "sections", "card", "decompile", "disasm", "ir",
        "build_signatures", "identify", "run", "mcp", "mcp_install", "serve", "emulate", "explore", "solve", "opaque", "xrefs", "callers", "callees", "path", "strings", "iocs", "constants", "summary", "search", "read_memory", "detect_constants"
    ])),
    group(ArgGroup::new("multi_target").args(["decompile", "path"])),
    group(ArgGroup::new("graph").args(["callers", "callees", "path"])),
    after_help = "Examples:\n  vlk -f app.elf\n  vlk -D app.elf main\n  vlk --disasm app.elf 0x401000 --limit 20\n  vlk --build-signatures app.elf --output signatures.json\n  vlk -r analysis.js\n  vlk --annotations app.elf\n  vlk --xrefs app.elf main\n  vlk --path app.elf main helper --depth 4\n  vlk --strings app.elf --contains hello\n\nChoose one operation. Use --help to list its arguments and options.\nProject and annotation operations return JSON results and JSON errors after argument parsing."
)]
#[command(group(clap::ArgGroup::new("symbolic_operation").args(["explore", "solve", "opaque"]).multiple(false)))]
pub(super) struct Cli {
    /// List API topics, or print the documentation for one topic.
    #[arg(long, exclusive = true, num_args = 0..=1, default_missing_value = "", value_name = "TOPIC", help_heading = "Operations (choose one)")]
    api_docs: Option<String>,
    /// Rank functions similar to FUNCTION in INPUT.
    #[arg(
        long,
        value_name = "FUNCTION",
        conflicts_with_all = ["function", "budget", "output"],
        help_heading = "Operations (choose one)"
    )]
    similar: Option<String>,
    /// Binary to search with --similar; omission searches INPUT.
    #[arg(long = "in", requires = "similar", value_name = "OTHER")]
    similar_in: Option<PathBuf>,
    /// Compare INPUT with a second binary supplied as FUNCTION; return JSON.
    #[arg(long, help_heading = "Operations (choose one)")]
    compare: bool,
    /// Copy annotations to matching targets without replacing existing entries.
    #[arg(long, requires = "compare", conflicts_with_all = ["emulate", "explore", "solve", "opaque", "annotate", "annotation", "annotations", "unannotate", "export_project", "import_project", "origins", "functions", "sections", "card", "decompile", "disasm", "ir", "build_signatures", "identify", "run", "mcp", "serve", "xrefs", "callers", "callees", "path", "strings", "constants", "summary"])]
    carry_annotations: bool,
    /// Project file for the second binary; defaults to its sidecar.
    #[arg(long, requires = "compare", value_name = "PATH", conflicts_with_all = ["emulate", "explore", "solve", "opaque", "annotate", "annotation", "annotations", "unannotate", "export_project", "import_project", "origins", "functions", "sections", "card", "decompile", "disasm", "ir", "build_signatures", "identify", "run", "mcp", "serve", "xrefs", "callers", "callees", "path", "strings", "constants", "summary"])]
    other_project: Option<PathBuf>,
    /// Execute a function or address through the IR interpreter; print a text report (or JSON with --json).
    #[arg(long, help_heading = "Operations (choose one)")]
    emulate: bool,
    /// Search for a path to --find from this function or address.
    #[arg(
        long,
        requires = "find",
        value_name = "FUNCTION",
        help_heading = "Operations (choose one)"
    )]
    explore: Option<String>,
    /// Solve a condition on this function's return value.
    #[arg(
        long,
        requires = "returns",
        value_name = "FUNCTION",
        help_heading = "Operations (choose one)"
    )]
    solve: Option<String>,
    /// Report infeasible conditional branch sides.
    #[arg(
        long,
        value_name = "FUNCTION",
        help_heading = "Operations (choose one)"
    )]
    opaque: Option<String>,
    /// Return comparison: eq:VALUE, ne:VALUE, lt:VALUE, or gt:VALUE (64-bit signed ordering).
    #[arg(long, requires = "solve", value_parser = parse_return_condition)]
    returns: Option<vlk::symbolic::ReturnCondition>,
    /// Symbolic initial state and bounds as JSON.
    #[arg(long, requires = "symbolic_operation", value_name = "JSON")]
    symbolic_options: Option<String>,
    /// Target virtual address (repeatable).
    #[arg(long, requires = "explore", value_parser = crate::parse_address)]
    find: Vec<u64>,
    /// Address whose paths are discarded (repeatable).
    #[arg(long, requires = "symbolic_operation", value_parser = crate::parse_address)]
    avoid: Vec<u64>,
    /// Number of symbolic stdin bytes.
    #[arg(long, requires = "symbolic_operation")]
    stdin: Option<usize>,
    /// Initial state and limits as JSON; see vlk --api-docs emulation.
    #[arg(long, requires = "emulate", value_name = "JSON", conflicts_with_all = ["compare", "annotate", "annotation", "annotations", "unannotate", "export_project", "import_project", "origins", "functions", "classes", "sections", "card", "decompile", "disasm", "ir", "build_signatures", "identify", "run", "mcp", "serve", "xrefs", "callers", "callees", "path", "strings", "constants", "summary", "search", "read_memory", "detect_constants"])]
    emulation_options: Option<String>,
    /// Instruction set for a headerless input file.
    #[arg(long, value_enum, requires = "load_address", conflicts_with_all = ["arch", "compare", "run", "mcp", "serve"])]
    pub(super) raw_arch: Option<vlk::loader::RawArchitecture>,
    /// Virtual address of the first raw input byte (hex or decimal).
    #[arg(long, requires = "raw_arch", value_parser = crate::parse_address)]
    pub(super) load_address: Option<u64>,
    /// Raw entry point (repeatable); defaults to the load address.
    #[arg(long, requires = "raw_arch", value_parser = crate::parse_address)]
    pub(super) entry: Vec<u64>,
    /// Raw byte order (default: little); big is accepted for mips32, mips64, powerpc and powerpc64, and powerpc code is always big-endian.
    #[arg(long, requires = "raw_arch", value_enum, default_value = "little")]
    pub(super) raw_byte_order: vlk::loader::ByteOrder,
    /// Save a successfully unpacked executable to a new file before analysis.
    #[arg(long, conflicts_with_all = ["run", "mcp", "serve", "compare"])]
    pub(super) save_unpacked: Option<PathBuf>,
    /// Run bounded unpacking of a Linux ELF or a Windows PE before the selected analysis operation.
    #[arg(long, conflicts_with_all = ["run", "mcp", "serve", "compare"])]
    pub(super) unpack: bool,
    /// Stop unpacking before this virtual address; requires --unpack.
    #[arg(long, requires = "unpack", value_parser = crate::parse_address)]
    pub(super) unpack_at: Option<u64>,
    /// Select a Mach-O architecture (default: host architecture).
    #[arg(long, value_enum, conflicts_with_all = ["run", "mcp", "serve"])]
    pub(super) arch: Option<vlk::loader::Architecture>,
    /// Analyze this member of a static library or ZIP file, this image of a dyld shared cache, or this entry of a kernel collection.
    #[arg(long, conflicts_with_all = ["run", "mcp", "serve", "raw_arch"])]
    pub(super) member: Option<String>,
    /// Set one annotation from a JSON object.
    #[arg(long, help_heading = "Operations (choose one)")]
    pub(super) annotate: bool,
    /// Get one annotation by its JSON target.
    #[arg(long, help_heading = "Operations (choose one)")]
    pub(super) annotation: bool,
    /// List persistent annotations as JSON.
    #[arg(long, help_heading = "Operations (choose one)")]
    pub(super) annotations: bool,
    /// Remove one annotation by its JSON target.
    #[arg(long, help_heading = "Operations (choose one)")]
    pub(super) unannotate: bool,
    /// Export persistent annotations as JSON.
    #[arg(long, help_heading = "Operations (choose one)")]
    pub(super) export_project: bool,
    /// Import a project from a JSON file.
    #[arg(long, help_heading = "Operations (choose one)")]
    pub(super) import_project: bool,
    /// List stable parameter and local storage targets for a function.
    #[arg(long, help_heading = "Operations (choose one)")]
    pub(super) origins: bool,
    /// Analysis cache file; use off to disable (default: `VLK_CACHE` or `<binary>.vlk-cache`).
    #[arg(long, value_name = "PATH|off", conflicts_with_all = ["run", "mcp", "serve"])]
    pub(super) cache: Option<String>,
    /// Annotation file location (default: `<binary>.vlk.json`, or one for each member of an archive or slice of a universal file).
    #[arg(long, value_name = "PATH", conflicts_with_all = ["run", "mcp", "serve"])]
    pub(super) project: Option<PathBuf>,
    /// List the discovered functions.
    #[arg(short = 'f', long, help_heading = "Operations (choose one)")]
    functions: bool,
    /// List C++ classes, virtual tables and bases as JSON.
    #[arg(long, help_heading = "Operations (choose one)")]
    classes: bool,
    /// List the sections.
    #[arg(short = 's', long, help_heading = "Operations (choose one)")]
    sections: bool,
    /// Print a function card as JSON.
    #[arg(short = 'c', long, help_heading = "Operations (choose one)")]
    card: bool,
    /// Print pseudo-C for selected functions, or all functions when none are specified.
    #[arg(short = 'D', long, help_heading = "Operations (choose one)")]
    decompile: bool,
    /// Append known instruction addresses to pseudo-C statements.
    #[arg(long, requires = "decompile")]
    addresses: bool,
    /// Print the disassembly of one function.
    #[arg(short = 'd', long, help_heading = "Operations (choose one)")]
    disasm: bool,
    /// Print the optimized IR of one function.
    #[arg(short = 'i', long, help_heading = "Operations (choose one)")]
    ir: bool,
    /// Build a signature database from the named functions.
    #[arg(short = 'b', long, help_heading = "Operations (choose one)")]
    build_signatures: bool,
    /// Match functions against a signature database.
    #[arg(short = 'I', long, help_heading = "Operations (choose one)")]
    identify: bool,
    /// Run a JavaScript file against the script API.
    #[arg(short = 'r', long, help_heading = "Operations (choose one)")]
    run: bool,
    /// Serve the script API over MCP on standard input and output.
    #[arg(short = 'm', long, help_heading = "Operations (choose one)")]
    mcp: bool,
    /// Add vlk to the `mcpServers` object of an MCP client's JSON configuration, creating the file if needed; an existing vlk entry is kept.
    #[arg(
        long,
        exclusive = true,
        value_name = "CONFIG",
        help_heading = "Operations (choose one)"
    )]
    mcp_install: Option<PathBuf>,
    /// Serve the script API as newline-delimited JSON.
    #[arg(long, help_heading = "Operations (choose one)")]
    serve: bool,
    /// Code and data references, as JSON.
    #[arg(long, help_heading = "Operations (choose one)")]
    xrefs: bool,
    /// Callers (default depth: 1), as JSON.
    #[arg(long, help_heading = "Operations (choose one)")]
    callers: bool,
    /// Callees (default depth: 1), as JSON.
    #[arg(long, help_heading = "Operations (choose one)")]
    callees: bool,
    /// Shortest call path (default depth: 32), as JSON.
    #[arg(long, help_heading = "Operations (choose one)")]
    path: bool,
    /// Detected strings with references, as JSON.
    #[arg(long, help_heading = "Operations (choose one)")]
    strings: bool,
    /// Extract indicators from static and recovered strings.
    #[arg(long, help_heading = "Operations (choose one)")]
    iocs: bool,
    /// Disable automatic string recovery in strings output and printed C.
    #[arg(long)]
    pub(super) no_string_decoding: bool,
    /// Matching decoded instruction immediates, as JSON.
    #[arg(long, help_heading = "Operations (choose one)")]
    constants: bool,
    /// Search loaded sections for bytes, text or an integer, as JSON.
    #[arg(long, help_heading = "Operations (choose one)")]
    search: bool,
    /// Read typed values from a loaded address, as JSON.
    #[arg(long, help_heading = "Operations (choose one)")]
    read_memory: bool,
    /// Detect exact standard constant tables and immediate groups, as JSON.
    #[arg(long, help_heading = "Operations (choose one)")]
    detect_constants: bool,
    /// Search encoding (default: hex).
    #[arg(long, requires = "search", value_parser = ["hex", "ascii", "utf16", "integer"])]
    encoding: Option<String>,
    /// Integer search width in bytes; required for integer searches.
    #[arg(long, requires = "search", value_parser = ["1", "2", "4", "8"])]
    width: Option<String>,
    /// Search byte order (default: native).
    #[arg(long, requires = "search", value_parser = ["native", "little", "big"])]
    byte_order: Option<String>,
    /// Inclusive search start address.
    #[arg(long, requires = "search")]
    start: Option<String>,
    /// Exclusive search end address; complete matches must fit before it.
    #[arg(long, requires = "search")]
    end: Option<String>,
    /// Loaded section name to search.
    #[arg(long, requires = "search")]
    section: Option<String>,
    /// Memory type: u8, u16, u32, u64, i8, i16, i32, i64, f32, f64, pointer, cstring, utf16, TYPE[N], or struct NAME.
    #[arg(
        long = "type",
        requires = "read_memory",
        required_if_eq("read_memory", "true")
    )]
    type_name: Option<String>,
    /// Number of memory values to read (default: 1).
    #[arg(long, requires = "read_memory")]
    count: Option<u64>,
    /// Compact function summary, as JSON.
    #[arg(long, help_heading = "Operations (choose one)")]
    summary: bool,
    /// References originating in the target function; only with --xrefs.
    #[arg(long, requires = "xrefs", conflicts_with_all = ["emulate", "explore", "solve", "opaque", "classes", "search", "read_memory", "detect_constants", "functions", "sections", "card", "decompile", "disasm", "ir", "build_signatures", "identify", "run", "mcp", "serve", "callers", "callees", "path", "strings", "constants", "summary"])]
    from: bool,
    /// Maximum call depth; only with --callers, --callees or --path.
    #[arg(long, requires = "graph", conflicts_with_all = ["emulate", "explore", "solve", "opaque", "classes", "search", "read_memory", "detect_constants", "functions", "sections", "card", "decompile", "disasm", "ir", "build_signatures", "identify", "run", "mcp", "serve", "xrefs", "strings", "constants", "summary"])]
    depth: Option<usize>,
    /// Case-sensitive substring; only with --strings.
    #[arg(long, requires = "strings", conflicts_with_all = ["emulate", "explore", "solve", "opaque", "classes", "search", "read_memory", "detect_constants", "functions", "sections", "card", "decompile", "disasm", "ir", "build_signatures", "identify", "run", "mcp", "serve", "xrefs", "callers", "callees", "path", "constants", "summary"])]
    contains: Option<String>,
    /// Binary file, or JavaScript file with --run; omitted with --mcp, --serve or --api-docs.
    #[arg(
        value_name = "INPUT",
        required_unless_present_any = ["mcp", "serve", "api_docs"],
        conflicts_with_all = ["mcp", "serve", "api_docs"]
    )]
    pub(super) input: Option<PathBuf>,
    /// Function, address, constant, second binary, annotation/target JSON, or project import file.
    #[arg(
        value_name = "FUNCTION",
        required_if_eq_any([
            ("compare", "true"),
            ("annotate", "true"), ("annotation", "true"), ("unannotate", "true"), ("import_project", "true"), ("origins", "true"),
            ("emulate", "true"),
            ("card", "true"),
            ("disasm", "true"), ("ir", "true"), ("xrefs", "true"), ("callers", "true"), ("callees", "true"), ("path", "true"), ("constants", "true"), ("summary", "true"), ("search", "true"), ("read_memory", "true")
        ]),
        conflicts_with_all = ["explore", "classes", "functions", "sections", "build_signatures", "identify", "run", "mcp", "serve", "strings", "annotations", "export_project", "detect_constants"]
    )]
    pub(super) function: Option<String>,
    /// Destination for --path, or a second function to decompile.
    #[arg(
        value_name = "FUNCTION",
        requires = "multi_target",
        required_if_eq("path", "true"),
        conflicts_with_all = ["emulate", "explore", "solve", "opaque", "classes", "search", "read_memory", "detect_constants", "functions", "sections", "card", "disasm", "ir", "build_signatures", "identify", "run", "mcp", "serve", "xrefs", "callers", "callees", "strings", "constants", "summary"])]
    destination: Option<String>,
    /// Additional functions to decompile; use '*' for all functions.
    #[arg(value_name = "FUNCTION", requires = "decompile", conflicts_with_all = ["emulate", "explore", "solve", "opaque", "classes", "search", "read_memory", "detect_constants", "functions", "sections", "card", "disasm", "ir", "build_signatures", "identify", "run", "mcp", "serve", "xrefs", "callers", "callees", "path", "strings", "constants", "summary"])]
    additional_functions: Vec<String>,
    /// Maximum results (similarity: 10, functions: 40, signatures: 100) or instructions (default: all).
    #[arg(
        long,
        value_name = "N",
        conflicts_with_all = ["emulate", "explore", "solve", "opaque", "classes", "compare", "search", "read_memory", "detect_constants", "annotate", "annotation", "annotations", "unannotate", "export_project", "import_project", "origins", "xrefs", "callers", "callees", "path", "strings", "constants", "summary", "sections", "card", "decompile", "ir", "build_signatures", "run", "mcp", "serve", "iocs"]
    )]
    limit: Option<usize>,
    #[arg(
        long,
        value_name = "TOKENS",
        conflicts_with_all = ["emulate", "explore", "solve", "opaque", "classes", "compare", "search", "read_memory", "detect_constants", "annotate", "annotation", "annotations", "unannotate", "export_project", "import_project", "origins", "xrefs", "callers", "callees", "path", "strings", "constants", "summary", "functions", "sections", "decompile", "disasm", "ir", "build_signatures", "identify", "run", "mcp", "serve"],
        help = format!("Approximate card size in tokens (default: {}); only with --card", card::DEFAULT_BUDGET)
    )]
    budget: Option<usize>,
    /// Print function lists, disassembly, pseudo-C with its address map, or emulation results as JSON.
    #[arg(
        long,
        conflicts_with_all = ["classes", "compare", "search", "read_memory", "detect_constants", "annotate", "annotation", "annotations", "unannotate", "export_project", "import_project", "origins", "xrefs", "callers", "callees", "path", "strings", "constants", "summary", "sections", "card", "ir", "build_signatures", "identify", "run", "mcp", "serve"]
    )]
    json: bool,
    /// Disable the embedded library signature sets.
    #[arg(long)]
    pub(super) no_default_signatures: bool,
    /// Add a user signature database to the enabled library sets.
    #[arg(
        long,
        value_name = "FILE",
        conflicts_with_all = ["build_signatures", "run", "mcp", "serve", "annotate", "annotation", "annotations", "unannotate", "export_project", "import_project", "origins"]
    )]
    pub(super) signatures: Vec<PathBuf>,
    /// Signature database to write; required with --build-signatures.
    #[arg(
        long,
        value_name = "FILE",
        required_if_eq("build_signatures", "true"),
        conflicts_with_all = ["emulate", "explore", "solve", "opaque", "classes", "compare", "search", "read_memory", "detect_constants", "annotate", "annotation", "annotations", "unannotate", "export_project", "import_project", "origins", "xrefs", "callers", "callees", "path", "strings", "constants", "summary", "functions", "sections", "card", "decompile", "disasm", "ir", "identify", "run", "mcp", "serve"]
    )]
    output: Option<PathBuf>,
}

#[cfg_attr(test, derive(Debug, PartialEq))]
pub(super) enum Command {
    Api {
        topic: String,
    },
    Similar {
        path: PathBuf,
        target: String,
        other: Option<PathBuf>,
        limit: usize,
        json: bool,
    },
    Compare {
        path: PathBuf,
        other: PathBuf,
        other_project: Option<PathBuf>,
        carry_annotations: bool,
    },
    /// Prints what the operation gives as JSON.
    Operation {
        path: PathBuf,
        operation: Box<Operation>,
    },
    Explore {
        path: PathBuf,
        start: String,
        options: Box<vlk::symbolic::Options>,
        json: bool,
    },
    Emulate {
        path: PathBuf,
        start: String,
        options: Box<vlk::emulation::Options>,
        json: bool,
    },
    Iocs {
        path: PathBuf,
    },
    Functions {
        path: PathBuf,
        limit: usize,
        json: bool,
    },
    Sections {
        path: PathBuf,
    },
    Decompile {
        path: PathBuf,
        functions: Vec<String>,
        addresses: bool,
        json: bool,
    },
    Disasm {
        path: PathBuf,
        function: String,
        limit: Option<usize>,
        json: bool,
    },
    Ir {
        path: PathBuf,
        function: String,
    },
    BuildSignatures {
        path: PathBuf,
        output: PathBuf,
    },
    Identify {
        path: PathBuf,
        limit: usize,
    },
    Run {
        script: PathBuf,
    },
    Mcp,
    McpInstall {
        config: PathBuf,
    },
    Serve,
}

impl Cli {
    pub(super) fn into_command(self) -> Result<Command> {
        if let Some(operation) = self.operation()? {
            return Ok(Command::Operation {
                path: self.input.expect("clap requires input"),
                operation: Box::new(operation),
            });
        }
        if self.explore.is_some() || self.solve.is_some() {
            let options = Box::new(self.exploration_options()?);
            return Ok(Command::Explore {
                path: self.input.expect("clap requires input"),
                start: self.explore.or(self.solve).expect("one of them is given"),
                options,
                json: self.json,
            });
        }
        if let Some(topic) = self.api_docs {
            return Ok(Command::Api { topic });
        }
        if let Some(config) = self.mcp_install {
            return Ok(Command::McpInstall { config });
        }
        if let Some(target) = self.similar {
            return Ok(Command::Similar {
                path: self.input.expect("clap requires input"),
                target,
                other: self.similar_in,
                limit: self.limit.unwrap_or(10),
                json: self.json,
            });
        }
        if self.compare {
            return Ok(Command::Compare {
                path: self.input.expect("clap requires input"),
                other: PathBuf::from(self.function.expect("clap requires the second binary")),
                other_project: self.other_project,
                carry_annotations: self.carry_annotations,
            });
        }
        if self.emulate {
            let options = match &self.emulation_options {
                Some(text) => serde_json::from_str(text)
                    .map_err(|error| Error::Emulation(format!("invalid options: {error}")))?,
                None => Default::default(),
            };
            return Ok(Command::Emulate {
                path: self.input.expect("clap requires input"),
                start: self.function.expect("clap requires a function or address"),
                options: Box::new(options),
                json: self.json,
            });
        }
        if self.iocs {
            return Ok(Command::Iocs {
                path: self.input.expect("clap requires input"),
            });
        }
        Ok(match self {
            Self {
                functions: true,
                input: Some(path),
                limit,
                json,
                ..
            } => Command::Functions {
                path,
                limit: limit.unwrap_or(40),
                json,
            },
            Self {
                sections: true,
                input: Some(path),
                ..
            } => Command::Sections { path },
            Self {
                decompile: true,
                input: Some(path),
                function,
                destination,
                additional_functions,
                addresses,
                json,
                ..
            } => Command::Decompile {
                path,
                addresses,
                json,
                functions: function
                    .into_iter()
                    .chain(destination)
                    .chain(additional_functions)
                    .collect(),
            },
            Self {
                disasm: true,
                input: Some(path),
                function: Some(function),
                limit,
                json,
                ..
            } => Command::Disasm {
                path,
                function,
                limit,
                json,
            },
            Self {
                ir: true,
                input: Some(path),
                function: Some(function),
                ..
            } => Command::Ir { path, function },
            Self {
                build_signatures: true,
                input: Some(path),
                output: Some(output),
                ..
            } => Command::BuildSignatures { path, output },
            Self {
                identify: true,
                input: Some(path),
                limit,
                ..
            } => Command::Identify {
                path,
                limit: limit.unwrap_or(100),
            },
            Self {
                run: true,
                input: Some(script),
                ..
            } => Command::Run { script },
            Self { mcp: true, .. } => Command::Mcp,
            Self { serve: true, .. } => Command::Serve,
            _ => unreachable!("clap validates the operation and its arguments"),
        })
    }

    /// Whether the operation reads or changes annotations, whose failures are JSON.
    pub(super) fn annotates(&self) -> bool {
        self.annotate
            || self.annotation
            || self.annotations
            || self.unannotate
            || self.export_project
            || self.import_project
            || self.origins
    }

    /// The operation whose result is printed as it is, if one was asked for.
    fn operation(&self) -> Result<Option<Operation>> {
        let target = self.function.clone().unwrap_or_default();
        let decode = !self.no_string_decoding;
        Ok(Some(if self.search {
            Operation::Search {
                pattern: target,
                options: vlk::memory::Search {
                    encoding: self.encoding.clone().unwrap_or_else(|| "hex".to_owned()),
                    width: self
                        .width
                        .as_ref()
                        .map(|width| width.parse().expect("clap restricts integer widths")),
                    byte_order: self
                        .byte_order
                        .clone()
                        .unwrap_or_else(|| "native".to_owned()),
                    start: self.start.clone(),
                    end: self.end.clone(),
                    section: self.section.clone(),
                },
            }
        } else if self.read_memory {
            Operation::ReadMemory {
                target,
                r#type: self.type_name.clone().expect("clap requires a type"),
                count: self.count.unwrap_or(1),
            }
        } else if self.detect_constants {
            Operation::DetectConstants
        } else if self.xrefs {
            Operation::Xrefs {
                target,
                from: self.from,
            }
        } else if self.callers {
            Operation::Callers {
                target,
                depth: self.depth.unwrap_or(1),
            }
        } else if self.callees {
            Operation::Callees {
                target,
                depth: self.depth.unwrap_or(1),
            }
        } else if self.path {
            Operation::CallPath {
                from: target,
                to: self
                    .destination
                    .clone()
                    .expect("clap requires a destination"),
                depth: self.depth.unwrap_or(32),
            }
        } else if self.strings {
            Operation::Strings {
                contains: self.contains.clone(),
                decode,
            }
        } else if self.constants {
            Operation::Constants { value: target }
        } else if self.summary {
            Operation::Summary { target }
        } else if self.classes {
            Operation::Classes
        } else if self.card {
            Operation::Card {
                target,
                budget: self.budget,
            }
        } else if self.iocs && self.json {
            Operation::Iocs { decode }
        } else if let Some(start) = &self.opaque {
            Operation::BranchFeasibility {
                start: start.clone(),
                options: self.exploration_options()?,
            }
        } else if self.annotate {
            Operation::Annotate {
                annotation: project_json(target.as_bytes())?,
            }
        } else if self.annotation {
            Operation::Annotation {
                target: project_json(target.as_bytes())?,
            }
        } else if self.annotations {
            Operation::Annotations
        } else if self.unannotate {
            Operation::Unannotate {
                target: project_json(target.as_bytes())?,
            }
        } else if self.export_project {
            Operation::ExportProject
        } else if self.import_project {
            let path = PathBuf::from(target);
            let text = std::fs::read(&path).map_err(|source| Error::Io { path, source })?;
            Operation::ImportProject {
                project: project_json(&text)?,
            }
        } else if self.origins {
            Operation::Origins { target }
        } else {
            return Ok(None);
        }))
    }

    /// The options given as JSON, with those the other flags set in their place.
    fn exploration_options(&self) -> Result<vlk::symbolic::Options> {
        let word = |value: &u64| vlk::addr::Word::Text(format!("0x{value:x}"));
        let mut options: vlk::symbolic::Options = match &self.symbolic_options {
            Some(text) => serde_json::from_str(text)
                .map_err(|error| Error::Symbolic(format!("invalid symbolic options: {error}")))?,
            None => Default::default(),
        };
        if self.returns.is_some() {
            options.returns.clone_from(&self.returns);
        }
        if let Some(stdin) = self.stdin {
            options.stdin = stdin;
        }
        if !self.find.is_empty() {
            options.find = self.find.iter().map(word).collect();
        }
        if !self.avoid.is_empty() {
            options.avoid = self.avoid.iter().map(word).collect();
        }
        Ok(options)
    }
}

fn project_json<T: serde::de::DeserializeOwned>(text: &[u8]) -> Result<T> {
    serde_json::from_slice(text).map_err(|error| {
        Error::Project(vlk::error::ProjectError {
            code: "project_json".to_owned(),
            message: error.to_string(),
        })
    })
}

pub(super) fn parse() -> std::result::Result<Cli, ExitCode> {
    use clap::CommandFactory;

    if std::env::args_os().len() == 1 {
        let _ = Cli::command().print_long_help();
        return Err(ExitCode::from(2));
    }
    let cli = match Cli::try_parse() {
        Ok(cli) => cli,
        Err(error)
            if matches!(
                error.kind(),
                clap::error::ErrorKind::DisplayHelp | clap::error::ErrorKind::DisplayVersion
            ) =>
        {
            let _ = error.print();
            return Err(ExitCode::SUCCESS);
        }
        Err(mut error) => {
            error.insert(
                clap::error::ContextKind::Usage,
                clap::error::ContextValue::StyledStr(Cli::command().render_usage()),
            );
            let _ = error.print();
            return Err(ExitCode::from(2));
        }
    };
    Ok(cli)
}

fn parse_return_condition(
    text: &str,
) -> std::result::Result<vlk::symbolic::ReturnCondition, String> {
    let Some((operator, value)) = text.split_once(':') else {
        return Err("expected eq:VALUE, ne:VALUE, lt:VALUE, or gt:VALUE".into());
    };
    let word = vlk::addr::Word::Text(value.into());
    if value.starts_with('-') {
        value
            .parse::<i64>()
            .map_err(|error| format!("invalid signed return constant: {error}"))?;
    } else {
        crate::parse_address(value)?;
    }
    use vlk::symbolic::ReturnCondition;
    match operator {
        "eq" => Ok(ReturnCondition::Eq(word)),
        "ne" => Ok(ReturnCondition::Ne(word)),
        "lt" => Ok(ReturnCondition::Lt(word)),
        "gt" => Ok(ReturnCondition::Gt(word)),
        _ => Err("unknown return comparison".into()),
    }
}
