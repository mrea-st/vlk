//! Deserializes and executes the operations exposed to analysis scripts.

mod compare;
mod project;
mod similar;

use std::path::PathBuf;

use serde::Deserialize;
use serde_json::{Value, json};

use crate::addr;
use crate::card::DEFAULT_BUDGET;
use crate::deadline::passed;
use crate::error::{Error, Result};
use crate::service::{Binary, Failure, Session, SignatureOptions};
use crate::sigs::Database;

/// A binary path with an optional architecture selection.
#[derive(Deserialize)]
#[serde(untagged)]
pub enum BinaryRef {
    /// A path using the default architecture.
    Path(PathBuf),
    /// A path with an explicit architecture.
    Selected {
        /// Path of the binary.
        path: PathBuf,
        /// Requested architecture.
        arch: Option<crate::loader::Architecture>,
        /// Member of a static library or ZIP file.
        #[serde(default)]
        member: Option<String>,
        /// Signature selection used by this binary handle.
        #[serde(default, rename = "signatureOptions")]
        signature_options: SignatureOptions,
        /// Explicit headerless mapping.
        raw: Option<crate::loader::RawOptions>,
        /// Persistent cache path or false to disable it.
        cache: Option<crate::service::CacheLocation>,
        /// Optional bounded unpacking request, for a Linux ELF or a Windows PE.
        unpack: Option<crate::unpack::Options>,
    },
}

impl BinaryRef {
    pub(crate) fn open<'session>(
        &self,
        session: &'session mut Session,
    ) -> Result<&'session mut Binary> {
        session.open_input_with_signatures(self, None, &self.options(), &self.signature_options())
    }

    fn signature_options(&self) -> SignatureOptions {
        match self {
            Self::Path(_) => SignatureOptions::default(),
            Self::Selected {
                signature_options, ..
            } => signature_options.clone(),
        }
    }

    fn options(&self) -> crate::service::OpenOptions {
        match self {
            Self::Path(_) => crate::service::OpenOptions::default(),
            Self::Selected {
                arch,
                member,
                raw,
                cache,
                unpack,
                ..
            } => crate::service::OpenOptions {
                cache: cache.clone(),
                arch: *arch,
                member: member.clone(),
                raw: raw.clone(),
                unpack: unpack.clone(),
            },
        }
    }

    fn arch(&self) -> Option<crate::loader::Architecture> {
        match self {
            Self::Path(_) => None,
            Self::Selected { arch, .. } => *arch,
        }
    }

    fn member(&self) -> Option<String> {
        match self {
            Self::Path(_) => None,
            Self::Selected { member, .. } => member.clone(),
        }
    }
}

impl std::ops::Deref for BinaryRef {
    type Target = std::path::Path;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Path(path) | Self::Selected { path, .. } => path,
        }
    }
}

/// An analysis operation and its arguments.
#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "camelCase", deny_unknown_fields)]
pub enum Request {
    /// Reads a target header's structure layout and function pointer signatures.
    LibraryType {
        /// Path identifying the binary and its target.
        bin: BinaryRef,
        /// The C structure tag, including `struct`.
        name: String,
    },
    /// Ranks functions by cached analysis features.
    Similar {
        /// Source binary.
        bin: BinaryRef,
        /// Source function name or address.
        target: String,
        /// Optional destination binary; omission searches the source and excludes itself.
        other: Option<BinaryRef>,
        /// Maximum candidates; omission returns ten.
        limit: Option<usize>,
    },
    /// Compares two program versions and optionally carries annotations.
    Compare {
        /// Original binary.
        first: BinaryRef,
        /// Updated binary.
        second: BinaryRef,
        /// Whether to copy annotations into unannotated destination targets.
        #[serde(default, rename = "carryAnnotations")]
        carry_annotations: bool,
    },
    /// Searches lifted code for a satisfiable path to a target.
    Explore {
        /// Open binary.
        bin: BinaryRef,
        /// Function name or virtual address.
        start: String,
        /// Symbolic inputs and deterministic limits.
        #[serde(default)]
        options: crate::symbolic::Options,
    },
    /// Searches lifted code for a satisfying return value.
    Solve {
        /// Open binary.
        bin: BinaryRef,
        /// Function name or virtual address.
        start: String,
        /// Symbolic inputs and deterministic limits.
        #[serde(default)]
        options: crate::symbolic::Options,
    },
    /// Searches lifted code for infeasible branch sides.
    BranchFeasibility {
        /// Open binary.
        bin: BinaryRef,
        /// Function name or virtual address.
        start: String,
        /// Symbolic inputs and deterministic limits.
        #[serde(default)]
        options: crate::symbolic::Options,
    },
    /// Executes loaded code with explicit state and limits.
    Emulate {
        /// Path identifying the binary.
        bin: BinaryRef,
        /// Function name or virtual address.
        start: String,
        /// Initial state and execution bounds.
        #[serde(default)]
        options: crate::emulation::Options,
    },
    /// Resolves a navigation query.
    Navigate {
        /// Path identifying the binary to analyze.
        bin: BinaryRef,
        /// Navigation target and result options.
        query: crate::xrefs::query::Query,
    },
    /// Reads or updates persistent analysis annotations.
    Project {
        /// Path of the annotated binary.
        bin: BinaryRef,
        /// Annotation operation to perform.
        action: String,
        /// Target or annotation supplied to the operation.
        #[serde(default)]
        value: Value,
    },
    /// Opens a binary and returns its metadata.
    Open {
        /// Path of the binary to open.
        path: PathBuf,
        /// Optional annotation file location.
        project: Option<PathBuf>,
        /// Requested Mach-O architecture.
        arch: Option<crate::loader::Architecture>,
        /// Member of a static library or ZIP file.
        #[serde(default)]
        member: Option<String>,
        /// Embedded and additional signature sets to use.
        #[serde(default, rename = "signatureOptions")]
        signature_options: SignatureOptions,
        /// Explicit headerless mapping.
        raw: Option<crate::loader::RawOptions>,
        /// Persistent cache path or false to disable it.
        cache: Option<crate::service::CacheLocation>,
        /// Optional bounded unpacking request, for a Linux ELF or a Windows PE.
        #[serde(default)]
        unpack: Option<crate::unpack::Options>,
    },
    /// Saves a completely recovered executable to a new file.
    SaveUnpacked {
        /// Open binary to save.
        bin: BinaryRef,
        /// Destination, which must not exist.
        path: PathBuf,
    },
    /// Lists recovered C++ classes.
    Classes {
        /// Path identifying the binary to analyze.
        bin: BinaryRef,
    },
    /// Lists the binary sections.
    Sections {
        /// Path identifying the binary to analyze.
        bin: BinaryRef,
    },
    /// Lists discovered functions.
    Functions {
        /// Path identifying the binary to analyze.
        bin: BinaryRef,
    },
    /// Resolves a function name or address.
    Find {
        /// Path identifying the binary to analyze.
        bin: BinaryRef,
        /// Function name or address to resolve.
        target: String,
    },
    /// Builds a bounded function summary.
    Card {
        /// Path identifying the binary to analyze.
        bin: BinaryRef,
        /// Function address in hexadecimal or decimal.
        addr: String,
        /// Maximum summary size; absence uses the default budget.
        budget: Option<usize>,
    },
    /// Renders a function as C.
    Decompile {
        /// Path identifying the binary to analyze.
        bin: BinaryRef,
        /// Function address in hexadecimal or decimal.
        addr: String,
        /// Include automatically recovered strings as comments.
        #[serde(default = "decode_strings_default", rename = "decodeStrings")]
        decode_strings: bool,
        /// Include the instruction address of each effect when known.
        #[serde(default)]
        addresses: bool,
    },
    /// Renders selected functions concurrently, in address-list order.
    DecompileMany {
        /// Path identifying the binary to analyze.
        bin: BinaryRef,
        /// Function addresses; absence selects every function.
        addresses: Option<Vec<String>>,
        /// Include known instruction addresses in each function's C.
        #[serde(default, rename = "showAddresses")]
        show_addresses: bool,
    },
    /// Lists decoded instructions.
    Disasm {
        /// Path identifying the binary to analyze.
        bin: BinaryRef,
        /// Function address in hexadecimal or decimal.
        addr: String,
        /// Maximum instruction count; absence leaves it unlimited.
        limit: Option<usize>,
    },
    /// Renders a function in the intermediate representation.
    Ir {
        /// Path identifying the binary to analyze.
        bin: BinaryRef,
        /// Function address in hexadecimal or decimal.
        addr: String,
    },
    /// Builds a function signature.
    Signature {
        /// Path identifying the binary to analyze.
        bin: BinaryRef,
        /// Function address in hexadecimal or decimal.
        addr: String,
    },
    /// Lists references to a function.
    References {
        /// Path identifying the binary to analyze.
        bin: BinaryRef,
        /// Function address in hexadecimal or decimal.
        addr: String,
    },
    /// Lists strings referenced by a function.
    Strings {
        /// Path identifying the binary to analyze.
        bin: BinaryRef,
        /// Function address in hexadecimal or decimal.
        addr: String,
        /// Include strings recovered from known execution inputs.
        #[serde(default = "decode_strings_default")]
        decode: bool,
    },
    /// Computes a function structure hash.
    ShapeHash {
        /// Path identifying the binary to analyze.
        bin: BinaryRef,
        /// Function address in hexadecimal or decimal.
        addr: String,
    },
    /// Builds a signature database for a binary.
    BuildSignatures {
        /// Path identifying the binary to analyze.
        bin: BinaryRef,
    },
    /// `signatures` is either a database or the path to its JSON file.
    Identify {
        /// Path identifying the binary to analyze.
        bin: BinaryRef,
        /// Signature database or path to its JSON file.
        signatures: Value,
    },
}

fn decode_strings_default() -> bool {
    true
}

/// Executes one request against the session's cached binaries.
pub fn handle(
    session: &mut Session,
    request: Request,
    deadline: Option<std::time::Instant>,
) -> Result<Value> {
    match request {
        Request::Explore {
            bin,
            start,
            options,
        } => {
            let binary = bin.open(session)?;
            crate::symbolic::explore(binary, &start, &options).map(|report| json!(report))
        }
        Request::Solve {
            bin,
            start,
            options,
        } => {
            let binary = bin.open(session)?;
            crate::symbolic::solve(binary, &start, &options).map(|report| json!(report))
        }
        Request::BranchFeasibility {
            bin,
            start,
            options,
        } => {
            let binary = bin.open(session)?;
            crate::symbolic::branch_feasibility(binary, &start, &options)
                .map(|report| json!(report))
        }
        Request::Emulate {
            bin,
            start,
            options,
        } => {
            let binary = bin.open(session)?;
            Ok(json!(crate::emulation::run(
                binary, &start, &options, deadline
            )?))
        }
        Request::Navigate { bin, query } => {
            let binary = bin.open(session)?;
            crate::xrefs::query::run(binary, query, deadline)
        }
        Request::Similar {
            bin,
            target,
            other,
            limit,
        } => similar::search(session, bin, target, other, limit.unwrap_or(10), deadline),
        Request::Compare {
            first,
            second,
            carry_annotations,
        } => compare::compare(session, first, second, carry_annotations, deadline),
        Request::Project { bin, action, value } => {
            project::execute_action(session, bin, action, value, deadline)
        }
        Request::Open {
            path,
            project,
            arch,
            member,
            signature_options,
            raw,
            cache,
            unpack,
        } => {
            let binary = session.open_input_with_signatures(
                &path,
                project.as_deref(),
                &crate::service::OpenOptions {
                    arch,
                    member: member.clone(),
                    raw,
                    cache: cache.clone(),
                    unpack,
                },
                &signature_options,
            )?;
            let image = binary.image();
            Ok(json!({
                "id": { "path": binary.path(), "arch": arch, "member": member, "raw": binary.input_options().raw, "cache": cache, "unpack": binary.input_options().unpack, "signatureOptions": signature_options },
                "path": binary.path(),
                "format": image.format,
                "packing": image.packing,
                "unpacking": binary.unpacking(),
                "arch": image.isa,
                "slices": image.slices,
                "sliceOffset": image.slice_offset,
                "container": image.container,
                "entry": image.entry.map(addr::format),
            }))
        }
        Request::SaveUnpacked { bin, path } => {
            let binary = bin.open(session)?;
            binary.image().save_unpacked(&path)?;
            Ok(json!({"saved": path}))
        }
        Request::LibraryType { bin, name } => {
            let binary = bin.open(session)?;
            Ok(json!(crate::prototypes::record(&name, binary.image())))
        }
        Request::Classes { bin } => {
            let binary = bin.open(session)?;
            Ok(json!(binary.image().classes()))
        }
        Request::Sections { bin } => Ok(json!(bin.open(session)?.image().sections)),
        Request::Functions { bin } => Ok(json!(bin.open(session)?.functions())),
        Request::Find { bin, target } => {
            let binary = bin.open(session)?;
            let addr = binary.find(&target)?.addr;
            Ok(json!(
                binary
                    .functions()
                    .into_iter()
                    .find(|function| function.addr == addr)
            ))
        }
        Request::Card { bin, addr, budget } => {
            let binary = bin.open(session)?;
            let address = parse(&addr)?;
            let card = binary.card(address, budget.unwrap_or(DEFAULT_BUDGET), None, deadline)?;
            Ok(json!(card))
        }
        Request::Decompile {
            bin,
            addr,
            decode_strings,
            addresses,
        } => {
            let binary = bin.open(session)?;
            binary.set_string_decoding(decode_strings);
            binary.set_instruction_addresses(addresses);
            let address = parse(&addr)?;
            Ok(json!(binary.decompile(address, None, deadline)?))
        }
        Request::DecompileMany {
            bin,
            addresses,
            show_addresses,
        } => decompile_many(session, bin, addresses, show_addresses, deadline),
        Request::Disasm { bin, addr, limit } => {
            let binary = bin.open(session)?;
            let address = parse(&addr)?;
            let lines = binary.disasm(address, limit.unwrap_or(usize::MAX))?;
            Ok(json!(lines))
        }
        Request::Ir { bin, addr } => {
            let analysis = analysis(session, &bin, &addr, deadline)?;
            passed(deadline)?;
            Ok(json!(analysis.ir.render()))
        }
        Request::Signature { bin, addr } => {
            let binary = bin.open(session)?;
            let address = parse(&addr)?;
            binary.signature(address, deadline)
        }
        Request::References { bin, addr } => {
            let analysis = analysis(session, &bin, &addr, deadline)?;
            Ok(analysis
                .references
                .iter()
                .map(|reference| {
                    json!({
                        "addr": addr::format(reference.addr),
                        "section": reference.section,
                        "text": reference.text,
                        "pointer": reference.pointer.map(addr::format),
                        "guid": reference.guid,
                    })
                })
                .collect())
        }
        Request::Strings { bin, addr, decode } => strings(session, bin, addr, decode, deadline),
        Request::ShapeHash { bin, addr } => {
            let binary = bin.open(session)?;
            let address = parse(&addr)?;
            let hash = binary.shape_hash(address, deadline)?;
            Ok(json!(hash))
        }
        Request::BuildSignatures { bin } => {
            if bin.arch().is_some() || bin.options().raw.is_some() {
                let binary = bin.open(session)?;
                let result = binary.build_signatures(deadline)?;
                return Ok(
                    json!({ "database": result.database, "failures": failures(&result.failures) }),
                );
            }
            let database = crate::sigs::build(&bin, deadline)?;
            Ok(json!({ "database": database, "failures": [] }))
        }
        Request::Identify { bin, signatures } => {
            let database = match signatures {
                Value::String(path) => Database::load(path.as_ref())?,
                value => Database::from_json(value)?,
            };
            let binary = bin.open(session)?;
            let identification = binary.identify(&database, deadline)?;
            Ok(json!({
                "matches": identification.matches.iter().map(|matched| json!({
                    "addr": addr::format(matched.addr),
                    "size": matched.size,
                    "current": matched.current,
                    "matched": matched.matched,
                    "evidence": matched.evidence,
                })).collect::<Vec<_>>(),
                "candidates": identification.candidates.iter().map(|(address, evidence)| json!({
                    "addr": addr::format(*address), "evidence": evidence,
                })).collect::<Vec<_>>(),
                "failures": failures(&identification.failures),
            }))
        }
    }
}

fn analysis<'a>(
    session: &'a mut Session,
    bin: &BinaryRef,
    text: &str,
    deadline: Option<std::time::Instant>,
) -> Result<&'a crate::analysis::Analysis> {
    let addr = parse(text)?;
    let binary: &'a mut Binary = bin.open(session)?;
    binary.analysis(addr, deadline)
}

fn parse(text: &str) -> Result<u64> {
    addr::parse(text).ok_or_else(|| Error::BadAddress(text.to_owned()))
}

fn failures(failures: &[Failure]) -> Vec<Value> {
    failures
        .iter()
        .map(|failure| json!({ "addr": addr::format(failure.addr), "error": failure.error.to_string() }))
        .collect()
}

fn decompile_many(
    session: &mut Session,
    bin: BinaryRef,
    addresses: Option<Vec<String>>,
    show_addresses: bool,
    deadline: Option<std::time::Instant>,
) -> Result<Value> {
    let binary = bin.open(session)?;
    binary.set_string_decoding(true);
    binary.set_instruction_addresses(show_addresses);
    let addresses = match addresses {
        Some(addresses) => {
            let mut parsed = Vec::with_capacity(addresses.len());
            for address in addresses {
                parsed.push(parse(&address)?)
            }
            parsed
        }
        None => {
            let image = binary.image();
            image
                .functions
                .keys()
                .copied()
                .filter(|addr| image.has_code(*addr))
                .collect()
        }
    };
    let results = binary.decompile_many(&addresses, None, deadline)?;
    let mut output = Vec::with_capacity(results.len());
    for (addr, result) in addresses.into_iter().zip(results) {
        output.push(match result {
                    Ok(code) => json!({ "addr": crate::addr::format(addr), "code": code, "error": null }),
                    Err(error) => json!({ "addr": crate::addr::format(addr), "code": null, "error": error.to_string() }),
                });
    }
    Ok(json!(output))
}

fn strings(
    session: &mut Session,
    bin: BinaryRef,
    addr: String,
    decode: bool,
    deadline: Option<std::time::Instant>,
) -> Result<Value> {
    let mut strings = analysis(session, &bin, &addr, deadline)?.strings();
    if decode {
        let address = parse(&addr)?;
        let binary = bin.open(session)?;
        let decoded = binary.decoded_strings_at(address, deadline)?;
        for string in decoded {
            if !strings.contains(&string.text) {
                strings.push(string.text.clone());
            }
        }
    }
    Ok(json!(strings))
}
