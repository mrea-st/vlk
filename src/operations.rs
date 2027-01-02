//! The operations that the command line, scripts and the protocol server share.
#![deny(missing_docs)]

use std::path::PathBuf;
use std::time::Instant;

use serde::{Deserialize, Deserializer};
use serde_json::{Map, Value, json};

use crate::addr;
use crate::card::DEFAULT_BUDGET;
use crate::deadline::passed;
use crate::error::{Error, Result};
use crate::project::{Annotation, Project, Target};
use crate::service::{Binary, OpenOptions, Printing, Session};
use crate::sigs::Database;

/// A binary and how it is opened.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BinaryRef {
    /// Path of the binary.
    pub path: PathBuf,
    /// How it is opened.
    #[serde(default)]
    pub options: OpenOptions,
}

impl BinaryRef {
    pub(crate) fn open<'session>(
        &self,
        session: &'session mut Session,
        deadline: Option<Instant>,
    ) -> Result<&'session mut Binary> {
        let binary = session.open_within(&self.path, &self.options, deadline)?;
        if let Some(note) = binary.take_note() {
            eprintln!("{note}");
        }
        Ok(binary)
    }
}

/// An operation and the binary it is about.
#[derive(Debug)]
pub struct Request {
    /// The binary.
    pub bin: BinaryRef,
    /// What to do with it.
    pub operation: Operation,
}

impl<'de> Deserialize<'de> for Request {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
        use serde::de::Error;
        let mut fields = Map::deserialize(deserializer)?;
        let bin = fields
            .remove("bin")
            .ok_or_else(|| D::Error::missing_field("bin"))?;
        Ok(Self {
            bin: serde_json::from_value(bin).map_err(D::Error::custom)?,
            operation: serde_json::from_value(Value::Object(fields)).map_err(D::Error::custom)?,
        })
    }
}

/// What an operation gives.
#[derive(Debug)]
pub struct Answer {
    /// The result.
    pub value: Value,
    /// Whether an execution or a search reached what was asked for.
    pub reached: bool,
    /// The printed functions whose code the result holds.
    pub printed: Vec<crate::render::Unit>,
}

/// An operation on one open binary, and on a second where it compares two. A
/// `target` is a function name, a symbol or an address.
#[derive(Debug, PartialEq, Deserialize)]
#[serde(
    tag = "op",
    rename_all = "camelCase",
    rename_all_fields = "camelCase",
    deny_unknown_fields
)]
pub enum Operation {
    /// Describes the opened binary.
    Open,
    /// Saves a completely recovered executable to a new file.
    SaveUnpacked {
        /// Destination, which must not exist.
        path: PathBuf,
    },
    /// Lists the sections.
    Sections,
    /// Lists recovered C++ classes.
    Classes,
    /// Lists the structures that the code and the data show, each with a place and the
    /// functions that use it.
    Structures,
    /// Reads a target header's structure layout and function pointer signatures.
    LibraryType {
        /// The C structure tag, including `struct`.
        name: String,
    },
    /// Lists discovered functions.
    Functions,
    /// Resolves a function name or address.
    Find {
        /// The function.
        target: String,
    },
    /// Builds a bounded function description.
    Card {
        /// The function.
        target: String,
        /// Its largest size; absence uses the default budget.
        budget: Option<usize>,
    },
    /// Renders a function as C.
    Decompile {
        /// The function.
        target: String,
        /// Include automatically recovered strings as comments.
        #[serde(default = "enabled")]
        decode_strings: bool,
        /// Include the instruction address of each effect when known.
        #[serde(default)]
        addresses: bool,
    },
    /// Renders selected functions concurrently, in the order given.
    DecompileMany {
        /// The functions; absence selects every one that has code.
        targets: Option<Vec<String>>,
        /// Include known instruction addresses in each function's C.
        #[serde(default)]
        addresses: bool,
    },
    /// Lists decoded instructions.
    Disasm {
        /// The function.
        target: String,
        /// Maximum instruction count; absence leaves it unlimited.
        limit: Option<usize>,
    },
    /// Renders a function in the intermediate representation.
    Ir {
        /// The function.
        target: String,
    },
    /// Gives a function's signature.
    Signature {
        /// The function.
        target: String,
    },
    /// Lists the strings and pointers a function refers to.
    References {
        /// The function.
        target: String,
    },
    /// Lists the strings a function refers to.
    FunctionStrings {
        /// The function.
        target: String,
        /// Include strings recovered from known execution inputs.
        #[serde(default = "enabled")]
        decode: bool,
    },
    /// Computes a function structure hash.
    ShapeHash {
        /// The function.
        target: String,
    },
    /// Describes a function's calls, references and what stayed unresolved.
    Summary {
        /// The function.
        target: String,
    },
    /// Lists the calls of a function with their arguments.
    CallSites {
        /// The function.
        target: String,
        /// Include each caller's C.
        #[serde(default)]
        decompile: bool,
    },
    /// Lists references to an address, or those a function makes.
    Xrefs {
        /// The address or the function.
        target: String,
        /// Those the function makes.
        #[serde(default)]
        from: bool,
    },
    /// Lists the functions that reach one by calls.
    Callers {
        /// The function.
        target: String,
        /// How many calls away.
        #[serde(default = "one")]
        depth: usize,
    },
    /// Lists the functions that one reaches by calls.
    Callees {
        /// The function.
        target: String,
        /// How many calls away.
        #[serde(default = "one")]
        depth: usize,
    },
    /// Finds a shortest chain of calls.
    CallPath {
        /// The function it starts in.
        from: String,
        /// The function it ends in.
        to: String,
        /// The most calls it may have.
        #[serde(default = "path_depth")]
        depth: usize,
    },
    /// Lists strings with the references to them.
    Strings {
        /// Only those that contain this text.
        contains: Option<String>,
        /// Include strings recovered from known execution inputs.
        #[serde(default = "enabled")]
        decode: bool,
    },
    /// Lists indicators of compromise.
    Iocs {
        /// Search strings recovered from known execution inputs as well.
        #[serde(default = "enabled")]
        decode: bool,
    },
    /// Finds the instructions that use a number.
    Constants {
        /// The number, decimal or hexadecimal.
        value: String,
    },
    /// Finds standard constants of known algorithms.
    DetectConstants,
    /// Searches loaded sections for a byte, text or integer pattern.
    Search {
        /// Text interpreted according to the selected encoding.
        pattern: String,
        /// The encoding and where to search.
        #[serde(default)]
        options: crate::memory::Search,
    },
    /// Decodes complete typed values within one loaded section.
    ReadMemory {
        /// Virtual address or a symbol.
        target: String,
        /// Scalar, string, array or debug structure type.
        r#type: String,
        /// Number of consecutive values.
        #[serde(default = "one_value")]
        count: u64,
    },
    /// Executes loaded code with explicit state and limits.
    Emulate {
        /// Function name or virtual address.
        start: String,
        /// Initial state and execution bounds.
        #[serde(default)]
        options: crate::emulation::Options,
    },
    /// Searches lifted code for a satisfiable path to an address.
    Explore {
        /// Function name or virtual address.
        start: String,
        /// Symbolic inputs and deterministic limits.
        #[serde(default)]
        options: crate::symbolic::Options,
    },
    /// Searches lifted code for a satisfying return value.
    Solve {
        /// Function name or virtual address.
        start: String,
        /// Symbolic inputs and deterministic limits.
        #[serde(default)]
        options: crate::symbolic::Options,
    },
    /// Searches lifted code for infeasible branch sides.
    BranchFeasibility {
        /// Function name or virtual address.
        start: String,
        /// Symbolic inputs and deterministic limits.
        #[serde(default)]
        options: crate::symbolic::Options,
    },
    /// Ranks functions by cached analysis features.
    Similar {
        /// The function to compare with.
        target: String,
        /// The binary to search; omission searches the same one and leaves the
        /// function itself out.
        other: Option<BinaryRef>,
        /// Maximum candidates; omission returns ten.
        limit: Option<usize>,
    },
    /// Compares the binary with a later version of it.
    Compare {
        /// The later version.
        second: BinaryRef,
        /// Copy annotations to targets of it that have none.
        #[serde(default)]
        carry_annotations: bool,
    },
    /// Builds a signature database from the functions of the binary.
    BuildSignatures,
    /// Names functions that match a signature database.
    Identify {
        /// The database, or the path to its JSON file.
        signatures: Value,
    },
    /// Lists the parameters and local storage that annotations can name.
    Origins {
        /// The function.
        target: String,
    },
    /// Sets one annotation.
    Annotate {
        /// The annotation, which replaces the one of the same target.
        annotation: Annotation,
    },
    /// Gives one annotation.
    Annotation {
        /// What it annotates.
        target: Target,
    },
    /// Lists the annotations.
    Annotations,
    /// Removes one annotation.
    Unannotate {
        /// What it annotates.
        target: Target,
    },
    /// Gives the complete annotation document.
    ExportProject,
    /// Replaces the annotations.
    ImportProject {
        /// The complete annotation document.
        project: Project,
    },
}

fn enabled() -> bool {
    true
}

fn one() -> usize {
    1
}

fn one_value() -> u64 {
    1
}

fn path_depth() -> usize {
    32
}

/// Whether an execution ended where the caller meant it to.
#[must_use]
pub fn completed(report: &crate::emulation::Report) -> bool {
    matches!(report.reason.as_str(), "return" | "end address" | "exit")
}

/// Executes one request against the session's cached binaries.
pub fn handle(
    session: &mut Session,
    request: Request,
    deadline: Option<Instant>,
) -> Result<Answer> {
    session.guarded(|session| answer(session, request, deadline))
}

fn answer(session: &mut Session, request: Request, deadline: Option<Instant>) -> Result<Answer> {
    let Request { bin, operation } = request;
    let value = match operation {
        Operation::Similar {
            target,
            other: Some(other),
            limit,
        } => {
            let binary = bin.open(session, deadline)?;
            let addr = binary.find(&target)?.addr;
            let features = crate::similar::features(binary, addr, deadline)?;
            let index = other.open(session, deadline)?.similarity_index(deadline)?;
            json!(index.search(&features, None, limit.unwrap_or(10), deadline)?)
        }
        Operation::Compare {
            second,
            carry_annotations,
        } => {
            let mut snapshot = |bin: &BinaryRef| {
                let binary = bin.open(session, deadline)?;
                crate::compare::Snapshot::read(binary, carry_annotations, deadline)
            };
            let (left, right) = (snapshot(&bin)?, snapshot(&second)?);
            let second = second.open(session, deadline)?;
            json!(crate::compare::finish(
                &left,
                &right,
                second,
                carry_annotations,
                deadline
            )?)
        }
        Operation::BuildSignatures => {
            json!({ "database": build_signatures(session, &bin, deadline)? })
        }
        operation => return operation.run(bin.open(session, deadline)?, deadline),
    };
    Ok(Answer {
        value,
        reached: true,
        printed: Vec::new(),
    })
}

/// Builds a signature database from a binary, from every object file of a static
/// library where the options select no image.
pub fn build_signatures(
    session: &mut Session,
    bin: &BinaryRef,
    deadline: Option<Instant>,
) -> Result<Database> {
    if !bin.options.select_image() {
        return crate::sigs::build(&bin.path.clone().into(), deadline);
    }
    bin.open(session, deadline)?.build_signatures(deadline)
}

impl Operation {
    /// Executes an operation that needs no second binary.
    pub fn run(self, binary: &mut Binary, deadline: Option<Instant>) -> Result<Answer> {
        let mut reached = true;
        let mut printed = Vec::new();
        let value = match self {
            Self::Open => opened(binary),
            Self::SaveUnpacked { path } => {
                binary.image().save_unpacked(&path)?;
                json!({ "saved": path })
            }
            Self::Sections => json!(binary.sections().collect::<Vec<_>>()),
            Self::Classes => {
                let image = binary.image();
                let classes = image.classes().iter();
                let listed = classes.filter(|class| image.in_scope(class.type_info));
                json!(listed.collect::<Vec<_>>())
            }
            Self::Structures => {
                let structures = binary.structures(deadline)?.into_iter();
                let listed = structures.map(|structure| {
                    let functions = structure.functions.iter();
                    json!({
                        "name": structure.name,
                        "place": structure.place,
                        "functions": functions.map(|user| addr::format(*user)).collect::<Vec<_>>(),
                    })
                });
                json!(listed.collect::<Vec<_>>())
            }
            Self::LibraryType { name } => {
                json!(crate::prototypes::record(&name, binary.image()))
            }
            Self::Functions => json!(binary.functions()),
            Self::Find { target } => {
                let mut function = binary.find(&target)?.clone();
                function.name = binary.function_name(function.addr).map(str::to_owned);
                json!(function)
            }
            Self::Card { target, budget } => {
                let addr = binary.find_code(&target)?;
                json!(binary.card(addr, budget.unwrap_or(DEFAULT_BUDGET), deadline)?)
            }
            Self::Decompile {
                target,
                decode_strings,
                addresses,
            } => {
                let addr = binary.image().reached(binary.find_code(&target)?);
                let printing = Printing {
                    string_decoding: decode_strings,
                    instruction_addresses: addresses,
                };
                let unit =
                    binary.print_with(printing, |binary| binary.decompile_unit(addr, deadline))?;
                let code = json!(unit);
                printed.push(unit);
                code
            }
            Self::DecompileMany { targets, addresses } => {
                let addrs = match targets {
                    Some(targets) => targets
                        .iter()
                        .map(|target| Ok(binary.image().reached(binary.find_code(target)?)))
                        .collect::<Result<_>>()?,
                    None => binary.code_functions(),
                };
                let printing = Printing {
                    string_decoding: true,
                    instruction_addresses: addresses,
                };
                let results = binary
                    .print_with(printing, |binary| binary.decompile_many(&addrs, deadline))?;
                let codes = crate::parallel::map(&results, |result| {
                    result.as_ref().ok().map(crate::render::Unit::code)
                });
                let mut values = Vec::with_capacity(addrs.len());
                for ((addr, result), code) in std::iter::zip(addrs, results).zip(codes) {
                    let error = result.map(|unit| printed.push(unit)).err();
                    values.push(json!({
                        "addr": addr::format(addr),
                        "code": code,
                        "error": error.map(|error| error.to_string()),
                    }));
                }
                values.into()
            }
            Self::Disasm { target, limit } => {
                let addr = binary.find_code(&target)?;
                binary.decoded_strings_at(addr, deadline)?;
                json!(binary.disasm(addr, limit.unwrap_or(usize::MAX))?)
            }
            Self::Ir { target } => {
                let addr = binary.find_code(&target)?;
                let analysis = binary.analysis(addr, deadline)?;
                passed(deadline)?;
                json!(analysis.ir.render())
            }
            Self::Signature { target } => {
                let addr = binary.find_code(&target)?;
                json!(binary.signature(addr, deadline)?)
            }
            Self::References { target } => {
                let addr = binary.find_code(&target)?;
                let references = &binary.analysis(addr, deadline)?.references;
                let references = references.iter().map(|reference| {
                    json!({
                        "addr": addr::format(reference.addr),
                        "section": reference.section,
                        "text": reference.text,
                        "pointer": reference.pointer.map(addr::format),
                        "guid": reference.guid,
                    })
                });
                references.collect()
            }
            Self::FunctionStrings { target, decode } => {
                let addr = binary.find_code(&target)?;
                let mut strings = binary.analysis(addr, deadline)?.strings();
                if decode {
                    for string in binary.decoded_strings_at(addr, deadline)? {
                        if !strings.contains(&string.text) {
                            strings.push(string.text.clone());
                        }
                    }
                }
                json!(strings)
            }
            Self::ShapeHash { target } => {
                let addr = binary.find_code(&target)?;
                json!(binary.shape_hash(addr, deadline)?)
            }
            Self::Summary { target } => {
                let addr = binary.find_code(&target)?;
                json!(binary.summary(addr, deadline)?)
            }
            Self::CallSites { target, decompile } => {
                let addr = binary.image().reached(binary.find_address(&target)?);
                let sites = binary.call_sites(addr, decompile, deadline)?;
                let value = json!(sites);
                printed.extend(
                    sites
                        .code
                        .into_iter()
                        .flatten()
                        .filter_map(|(_, unit)| unit),
                );
                value
            }
            Self::Xrefs { target, from } => {
                let addr = if from {
                    binary.find_code(&target)?
                } else {
                    binary.image().reached(binary.find_address(&target)?)
                };
                let (index, names) = binary.navigation_with_names(deadline)?;
                let xrefs = if from {
                    index.from(addr)
                } else {
                    index.to(addr)
                };
                let xrefs = crate::xrefs::named(xrefs, &names);
                json!({ "xrefs": xrefs, "failures": index.failures })
            }
            Self::Callers { target, depth } => {
                let addr = binary.image().reached(binary.find_code(&target)?);
                graph(binary, addr, true, depth, deadline)?
            }
            Self::Callees { target, depth } => {
                let addr = binary.find_code(&target)?;
                graph(binary, addr, false, depth, deadline)?
            }
            Self::CallPath { from, to, depth } => {
                let from = binary.find_code(&from)?;
                let to = binary.image().reached(binary.find_code(&to)?);
                let index = binary.navigation(deadline)?;
                let path: Vec<_> = index
                    .path(from, to, depth)
                    .into_iter()
                    .map(addr::format)
                    .collect();
                json!({ "path": path, "failures": index.failures })
            }
            Self::Strings { contains, decode } => {
                strings(binary, contains.as_deref(), decode, deadline)?
            }
            Self::Iocs { decode } => json!({ "indicators": binary.iocs(decode, deadline)? }),
            Self::Constants { value } => {
                let number = addr::parse(&value).ok_or(Error::BadAddress(value))?;
                binary.navigation(deadline)?;
                let (index, _) = binary.built_navigation();
                let matches: Vec<_> = index
                    .constants
                    .iter()
                    .filter(|constant| constant.value == number)
                    .filter(|constant| binary.image().in_scope(constant.function))
                    .collect();
                json!({ "matches": matches, "failures": index.failures })
            }
            Self::DetectConstants => json!(crate::xrefs::tables::detect(binary, deadline)?),
            Self::Search { pattern, options } => {
                crate::memory::search(binary.image(), &pattern, &options, deadline)?
            }
            Self::ReadMemory {
                target,
                r#type,
                count,
            } => {
                let addr = binary.find_address(&target)?;
                crate::memory::read(binary.image(), addr, &r#type, count, deadline)?
            }
            Self::Emulate { start, options } => {
                let report = crate::emulation::run(binary, &start, &options, deadline)?;
                reached = completed(&report);
                json!(report)
            }
            Self::Explore { start, options } => {
                let report = crate::symbolic::explore(binary, &start, &options, deadline)?;
                reached = report.found;
                json!(report)
            }
            Self::Solve { start, options } => {
                let report = crate::symbolic::solve(binary, &start, &options, deadline)?;
                reached = report.found;
                json!(report)
            }
            Self::BranchFeasibility { start, options } => {
                json!(crate::symbolic::branch_feasibility(
                    binary, &start, &options, deadline
                )?)
            }
            Self::Similar {
                target,
                other: None,
                limit,
            } => {
                let addr = binary.find(&target)?.addr;
                json!(binary.similar(addr, limit.unwrap_or(10), deadline)?)
            }
            Self::Similar { other: Some(_), .. } | Self::Compare { .. } | Self::BuildSignatures => {
                unreachable!("`handle` opens what these read")
            }
            Self::Identify { signatures } => {
                let database = match signatures {
                    Value::String(path) => Database::load(path.as_ref())?,
                    value => Database::from_json(value)?,
                };
                let identification = binary.identify(&database, deadline)?;
                let matches: Vec<_> = identification
                    .matches
                    .iter()
                    .map(|matched| {
                        json!({
                            "addr": addr::format(matched.addr),
                            "size": matched.size,
                            "current": matched.current,
                            "matched": matched.matched,
                            "evidence": matched.evidence,
                        })
                    })
                    .collect();
                let candidates: Vec<_> = identification
                    .candidates
                    .iter()
                    .map(|(addr, evidence)| {
                        json!({ "addr": addr::format(*addr), "evidence": evidence })
                    })
                    .collect();
                json!({ "matches": matches, "candidates": candidates })
            }
            Self::Origins { target } => {
                let addr = binary.find(&target)?.addr;
                json!(crate::project::origins(
                    &binary.analysis(addr, deadline)?.ir
                ))
            }
            Self::Annotate { annotation } => {
                binary.annotate(annotation)?;
                json!({ "ok": true })
            }
            Self::Annotation { target } => {
                json!(binary.project().and_then(|project| project.get(&target)))
            }
            Self::Annotations => {
                json!(
                    binary
                        .project()
                        .map_or(&[][..], |project| &project.annotations)
                )
            }
            Self::Unannotate { target } => json!({ "removed": binary.unannotate(&target)? }),
            Self::ExportProject => json!(binary.export_project()?),
            Self::ImportProject { project } => {
                binary.import_project(project)?;
                json!({ "ok": true })
            }
        };
        Ok(Answer {
            value,
            reached,
            printed,
        })
    }
}

fn opened(binary: &Binary) -> Value {
    let image = binary.image();
    json!({
        "path": binary.path(),
        "format": image.format,
        "packing": image.packing,
        "unpacking": binary.unpacking(),
        "arch": image.isa,
        "slices": image.slices,
        "sliceOffset": image.slice_offset,
        "container": image.container,
        "entry": image.entry.map(addr::format),
    })
}

fn graph(
    binary: &mut Binary,
    addr: u64,
    callers: bool,
    depth: usize,
    deadline: Option<Instant>,
) -> Result<Value> {
    let index = binary.navigation(deadline)?;
    let failures = index.failures.clone();
    let functions: Vec<_> = index
        .graph(addr, callers, depth)
        .into_iter()
        .map(|addr| {
            let name = binary
                .function_name(addr)
                .or_else(|| binary.image().imports.get(&addr).map(String::as_str));
            json!({ "addr": addr::format(addr), "name": name })
        })
        .collect();
    Ok(json!({ "functions": functions, "failures": failures }))
}

fn strings(
    binary: &mut Binary,
    contains: Option<&str>,
    decode: bool,
    deadline: Option<Instant>,
) -> Result<Value> {
    let decoded = if decode {
        binary.decoded_strings(deadline)?
    } else {
        Vec::new()
    };
    let configurations = crate::string_decoding::configurations(&decoded);
    binary.navigation(deadline)?;
    let (index, names) = binary.built_navigation();
    let wanted = |text: &str| contains.is_none_or(|part| text.contains(part));
    let literals = index.strings().iter();
    let literals: Vec<_> = literals
        .filter(|string| wanted(&string.text) && binary.image().in_scope(string.addr))
        .map(|string| index.referenced(string, &names))
        .collect();
    let decoded = decoded.iter().filter(|string| wanted(&string.text));
    let configurations = configurations.iter().filter(|found| wanted(&found.text));
    Ok(json!({
        "strings": literals,
        "decodedStrings": decoded.collect::<Vec<_>>(),
        "decodedConfigurations": configurations.collect::<Vec<_>>(),
        "failures": index.failures,
    }))
}
