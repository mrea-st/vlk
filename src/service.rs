mod batch;
pub(crate) mod cache;
mod declarations;
mod decompile;
mod indicators;
mod open;
mod signatures;
mod spill;

pub use cache::Location as CacheLocation;

use rustc_hash::FxHashMap;
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::collections::hash_map::Entry;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::{Instant, SystemTime};

use crate::analysis::{self, Analysis};
use crate::card::{self, Card};
use crate::deadline::passed;
use crate::error::{Error, LiftError, Result};
use crate::loader::{self, Function, Image};
use crate::program::Program;
use crate::sigs::{self, Database};
use crate::{disasm, render};

pub(crate) fn function_signature(ir: &crate::ir::FunctionIr) -> serde_json::Value {
    let params: Vec<_> = if let Ok(scalar) = crate::project::scalar_parameters(ir) {
        scalar
            .iter()
            .map(|(name, ty)| serde_json::json!({"name": name, "type": ty.to_string()}))
            .collect()
    } else {
        let mut params: Vec<_> = ir
            .params
            .iter()
            .map(|param| serde_json::json!({"name": param.name, "type": param.ty.to_string()}))
            .collect();
        let mut stack: Vec<_> = ir.stack_params.iter().collect();
        stack.sort_by_key(|param| param.position);
        for param in stack {
            params.insert(
                param.position.min(params.len()),
                serde_json::json!({
                    "name": param.name, "type": param.ty.to_string(),
                }),
            );
        }
        params
    };
    serde_json::json!({
        "return": ir.ret_type.to_string(),
        "parameterCount": params.len(),
        "params": params,
        "callingConvention": format!("{:?}", ir.convention),
        "variadic": ir.variadic,
    })
}

const SHOWN_CANDIDATES: usize = 10;

#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "camelCase", default)]
pub struct SignatureOptions {
    pub defaults: bool,
    /// Additional JSON databases, matched together with the enabled sets.
    pub files: Vec<PathBuf>,
}

impl Default for SignatureOptions {
    fn default() -> Self {
        Self {
            defaults: true,
            files: Vec::new(),
        }
    }
}

/// Loaded binaries, kept across calls so repeated queries reuse the analysis.
#[derive(Default)]
pub struct Session {
    binaries: FxHashMap<(PathBuf, OpenOptions, SignatureOptions), Binary>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OpenOptions {
    pub arch: Option<loader::Architecture>,
    /// The member of a static library or ZIP file to analyze.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub member: Option<String>,
    pub raw: Option<loader::RawOptions>,
    /// Emulation bounds and stop address for ELF unpacking.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unpack: Option<crate::unpack::Options>,
    /// Persistent cache path or false to disable it; omission uses `VLK_CACHE`.
    #[serde(default)]
    pub cache: Option<CacheLocation>,
}

pub struct Binary {
    cache: Option<cache::Cache>,
    source_digest: Option<String>,
    /// What the files behind `source_digest` looked like when it was made.
    stamp: std::sync::Mutex<cache::Stamp>,
    string_decoding: bool,
    instruction_addresses: bool,
    decoded_strings: FxHashMap<u64, Vec<crate::eval::emulation::DecodedString>>,
    navigation: Option<crate::xrefs::Index>,
    similarity: Option<crate::similar::Index>,
    path: PathBuf,
    modified: SystemTime,
    project: Option<crate::project::Project>,
    project_path: PathBuf,
    pub(crate) project_digest: Option<String>,
    program: Program,
    unpacking: Option<crate::unpack::Report>,
    options: OpenOptions,
    signature_options: SignatureOptions,
    signature_database: Cow<'static, Database>,
    symbolic_identifications: OnceLock<BTreeMap<u64, crate::loader::library::Evidence>>,
    symbols: render::Symbols,
    data_ranges: Vec<(u64, u64)>,
    analyses: FxHashMap<u64, Result<Analysis, LiftError>>,
    shared_analyses: FxHashMap<u64, Result<Analysis, LiftError>>,
    /// The structures every function of the binary shares, and whether the
    /// analysis cache lacks them.
    sharing: Option<(std::sync::Arc<analysis::shared_structures::Sharing>, bool)>,
    /// The summaries of the functions an interrupted pass of sharing made, by address,
    /// so that the next request goes on from them.
    summaries: std::sync::Mutex<FxHashMap<u64, Option<analysis::shared_structures::Summary>>>,
    /// What the analysis depends on, while nothing else changed it.
    analysis_key: Option<String>,
}

pub struct Failure {
    pub addr: u64,
    pub error: LiftError,
}

pub struct SignatureBuild {
    pub database: Database,
    pub failures: Vec<Failure>,
}

pub struct Identification {
    pub matches: Vec<Match>,
    pub failures: Vec<Failure>,
    pub candidates: Vec<(u64, crate::loader::library::Evidence)>,
}

pub struct Match {
    pub addr: u64,
    pub size: Option<u64>,
    pub current: Option<String>,
    pub matched: String,
    pub evidence: crate::loader::library::Evidence,
}

impl Binary {
    pub(crate) fn input_options(&self) -> &OpenOptions {
        &self.options
    }

    pub(crate) fn project_path(&self) -> &Path {
        &self.project_path
    }

    /// Lists discovered functions with project names applied.
    /// The functions, keeping to the module `--member` chose in a kernel
    /// collection.
    pub fn functions(&self) -> Vec<Function> {
        let image = &self.program.image;
        image
            .functions
            .values()
            .filter(|function| image.in_scope(function.addr))
            .map(|function| {
                let mut function = function.clone();
                function.name = self.function_name(function.addr).map(str::to_owned);
                function
            })
            .collect()
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn image(&self) -> &Image {
        &self.program.image
    }

    pub fn program(&self) -> &Program {
        &self.program
    }

    /// The names and declarations the printed code uses.
    pub fn symbols(&self) -> &render::Symbols {
        &self.symbols
    }

    pub fn unpacking(&self) -> Option<&crate::unpack::Report> {
        self.unpacking.as_ref()
    }

    pub fn set_string_decoding(&mut self, enabled: bool) {
        self.string_decoding = enabled;
    }

    pub fn set_instruction_addresses(&mut self, enabled: bool) {
        self.instruction_addresses = enabled;
    }

    /// Recovers strings in one function using only known execution inputs.
    pub fn decoded_strings_at(
        &mut self,
        function_address: u64,
        deadline: Option<Instant>,
    ) -> Result<&[crate::eval::emulation::DecodedString]> {
        let function_address = self.program.image.code_address(function_address);
        let strings = match self.decoded_strings.entry(function_address) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                match crate::string_decoding::recover(&self.program, function_address, deadline) {
                    Ok(strings) => entry.insert(strings),
                    Err(error) => return Err(error),
                }
            }
        };
        Ok(strings)
    }

    pub fn decoded_strings(
        &mut self,
        deadline: Option<Instant>,
    ) -> Result<Vec<crate::eval::emulation::DecodedString>> {
        let mut functions: Vec<_> = self.program.image.functions.keys().copied().collect();
        functions.sort_unstable();
        let pending: Vec<_> = functions
            .iter()
            .copied()
            .filter(|function| !self.decoded_strings.contains_key(function))
            .collect();
        let recovered = crate::parallel::map(&pending, |&function| {
            crate::string_decoding::recover(&self.program, function, deadline)
        });
        let mut failed = Ok(());
        for (function, strings) in pending.into_iter().zip(recovered) {
            match strings {
                Ok(strings) => {
                    self.decoded_strings.insert(function, strings);
                }
                Err(error) => failed = Err(error),
            }
        }
        if let Err(error) = failed {
            return Err(error);
        }
        let mut result = Vec::new();
        for function in functions {
            if let Some(strings) = self.decoded_strings.get(&function) {
                result.extend_from_slice(strings);
            }
        }
        result.sort_by(|a, b| {
            (a.function, a.site, a.addr, &a.text).cmp(&(b.function, b.site, b.addr, &b.text))
        });
        result.dedup();
        Ok(result)
    }

    fn function_name(&self, address: u64) -> Option<&str> {
        if let Some(project) = &self.project
            && let Some(annotation) = project.get(&crate::project::Target::Function { address })
        {
            return annotation.name.as_deref();
        }
        self.program
            .image
            .functions
            .get(&address)
            .and_then(|function| function.name.as_deref())
    }

    /// Builds the navigation index once; interrupted builds are never cached.
    ///
    /// # Panics
    ///
    /// Panics if a successful index build leaves the navigation cache empty.
    pub fn navigation(&mut self, deadline: Option<Instant>) -> Result<&crate::xrefs::Index> {
        if let Err(error) = passed(deadline) {
            return Err(error);
        }
        if self.navigation.is_none() {
            self.navigation = self.cache.as_mut().and_then(cache::Cache::read_navigation);
        }
        if self.navigation.is_none() {
            match crate::xrefs::Index::build(&self.program, deadline) {
                Ok(mut index) => {
                    if let Some(project) = &self.project {
                        for annotation in &project.annotations {
                            let (crate::project::Target::Function { address }
                            | crate::project::Target::Global { address }) = annotation.target
                            else {
                                continue;
                            };
                            if let Some(name) = &annotation.name {
                                index.rename(address, name);
                            }
                        }
                    }
                    self.navigation = Some(index);
                }
                Err(error) => return Err(error),
            }
        }
        Ok(self.navigation.as_ref().expect("index was inserted"))
    }

    pub fn find_address(&self, target: &str) -> Result<u64> {
        if let Some(addr) = crate::addr::parse(target) {
            return Ok(addr);
        }
        let matches: std::collections::BTreeSet<_> = self
            .program
            .image
            .imports
            .iter()
            .chain(self.program.image.data_symbols.iter())
            .filter(|(_, name)| name.as_str() == target)
            .map(|(addr, _)| *addr)
            .collect();
        if matches.len() == 1
            && let Some(&addr) = matches.first()
        {
            return Ok(addr);
        }
        if matches.len() > 1 {
            return Err(Error::AmbiguousName {
                name: target.to_owned(),
                shown: matches
                    .iter()
                    .take(SHOWN_CANDIDATES)
                    .map(|addr| crate::addr::format(*addr))
                    .collect(),
                total: matches.len(),
            });
        }
        self.find(target).map(|function| function.addr)
    }

    pub fn signature(&mut self, addr: u64, deadline: Option<Instant>) -> Result<serde_json::Value> {
        let ir = match self.annotated_ir(addr, deadline) {
            Ok(ir) => ir,
            Err(error) => return Err(error),
        };
        Ok(self.signature_of(&ir))
    }

    fn signature_of(&self, ir: &crate::ir::FunctionIr) -> serde_json::Value {
        let mut signature = function_signature(ir);
        if self.symbols.variadic_functions.get(&ir.addr).copied()
            == Some(ir.params.len().saturating_add(ir.stack_params.len()))
        {
            signature["variadic"] = serde_json::Value::Bool(true);
        }
        signature
    }

    pub fn summary(&mut self, addr: u64, deadline: Option<Instant>) -> Result<serde_json::Value> {
        let mut function = match self.function(addr) {
            Ok(function) => function.clone(),
            Err(error) => return Err(error),
        };
        function.name = self.function_name(function.addr).map(str::to_owned);
        let annotated = match self.annotated_ir(addr, deadline) {
            Ok(ir) => ir,
            Err(error) => return Err(error),
        };
        let signature = self.signature_of(&annotated);
        let annotated_signature = self.project.as_ref().is_some_and(|project| {
            project.annotations.iter().any(|entry| {
                matches!(entry.target, crate::project::Target::Signature { function } if function == addr)
            })
        });
        let signature_source = if annotated_signature {
            "annotation"
        } else if crate::loader::dwarf::function_types(&self.program.image, addr).is_some() {
            "debug information"
        } else {
            "recovered"
        };
        let (ir, simplification) = match self.analysis(addr, deadline) {
            Ok(analysis) => (&analysis.ir, analysis.simplification),
            Err(error) => return Err(error),
        };
        let untranslated = ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter(|stmt| matches!(stmt, crate::ir::Stmt::Unsupported { .. }))
            .count();
        let (mut calls, targets) = call_records(ir);
        let unresolved = calls
            .iter()
            .filter(|call| {
                call["target"].is_null() && call["candidates"].as_array().is_none_or(Vec::is_empty)
            })
            .count();
        let unknown_arguments = calls
            .iter()
            .filter(|call| call["argumentCount"].is_null())
            .count();
        let complete = untranslated == 0
            && unresolved == 0
            && unknown_arguments == 0
            && function.size.is_some();
        let gaps = serde_json::json!({
            "untranslatedInstructions": untranslated,
            "unresolvedIndirectCalls": unresolved,
            "unknownArgumentCounts": unknown_arguments,
            "extentUnknown": function.size.is_none(),
        });
        for (position, target) in targets {
            if !calls[position]["signature"].is_null()
                || !self.program.image.functions.contains_key(&target)
            {
                continue;
            }
            let recovered = if target == addr {
                signature.clone()
            } else {
                match self.signature(target, deadline) {
                    Ok(signature) => signature,
                    Err(Error::TimedOut) => return Err(Error::TimedOut),
                    Err(_) => continue,
                }
            };
            calls[position]["signature"] = recovered;
        }
        let api_hashes = match self.shared_analyses.get(&addr) {
            Some(Ok(analysis)) => {
                match crate::api_hashes::recover(&self.program, &analysis.ir, deadline) {
                    Ok(hashes) => hashes,
                    Err(error) => return Err(error),
                }
            }
            _ => Vec::new(),
        };
        let imports: std::collections::BTreeMap<_, _> = self
            .program
            .image
            .imports
            .iter()
            .map(|(addr, name)| (*addr, name.clone()))
            .chain(
                self.program
                    .image
                    .functions
                    .values()
                    .filter(|function| function.sources.contains(&loader::NameSource::Plt))
                    .filter_map(|function| function.name.clone().map(|name| (function.addr, name))),
            )
            .collect();
        let inline_functions = match self.decompile_with_dependencies(addr, None, deadline) {
            Ok(rendered) => rendered.inline_functions,
            Err(error) => return Err(error),
        };
        let index = match self.navigation(deadline) {
            Ok(index) => index,
            Err(error) => return Err(error),
        };
        let outgoing = index.from(addr);
        Ok(serde_json::json!({
            "addr": crate::addr::format(addr), "name": function.name, "size": function.size,
            "status": if complete { "complete" } else { "partial" }, "gaps": gaps,
            "signature": signature, "signatureSource": signature_source,
            "calls": calls, "simplification": simplification,
            "inlineFunctions": inline_functions,
            "apiHashes": api_hashes,
            "callees": index.graph(addr, false, 1).into_iter().map(crate::addr::format).collect::<Vec<_>>(),
            "imports": outgoing.iter().filter_map(|xref| imports.get(&xref.target))
                .collect::<std::collections::BTreeSet<_>>(),
            "strings": index.strings().iter().filter(|string| string.xrefs.iter().any(|xref| xref.function == addr)).collect::<Vec<_>>(),
            "incomingXrefs": index.to(addr).len(), "outgoingXrefs": outgoing.len(),
            "failures": index.failures,
        }))
    }

    /// The direct calls of `addr` that its callers make, with the arguments
    /// each passes as the analysis recovered them, and the callers' C when
    /// `decompile` asks for it.
    pub fn call_sites(
        &mut self,
        addr: u64,
        decompile: bool,
        deadline: Option<Instant>,
    ) -> Result<serde_json::Value> {
        let index = match self.navigation(deadline) {
            Ok(index) => index,
            Err(error) => return Err(error),
        };
        let callers: std::collections::BTreeSet<u64> = index
            .to(addr)
            .into_iter()
            .filter(|xref| xref.kind.call())
            .map(|xref| xref.function)
            .collect();
        let strings: std::collections::BTreeMap<u64, String> = index
            .strings()
            .iter()
            .map(|literal| (literal.addr, literal.text.clone()))
            .collect();
        let mut failures = index.failures.clone();
        let mut sites = Vec::new();
        let mut code = serde_json::Map::new();
        for caller in callers {
            let name = self.function_name(caller).map(str::to_owned);
            let analysis = match self.analysis(caller, deadline) {
                Ok(analysis) => analysis,
                Err(Error::TimedOut) => return Err(Error::TimedOut),
                Err(error) => {
                    failures.push(crate::xrefs::Failure {
                        function: caller,
                        error: error.to_string(),
                    });
                    continue;
                }
            };
            let isa = analysis.ir.isa;
            let mut entry = None;
            for stmt in analysis.ir.blocks.iter().flat_map(|block| &block.stmts) {
                let crate::ir::Stmt::Call {
                    at,
                    target: Some(target),
                    args,
                    ..
                } = stmt
                else {
                    continue;
                };
                if *target != addr {
                    continue;
                }
                let constant = |value: u64| {
                    serde_json::json!({
                        "value": crate::addr::format(value),
                        "string": strings.get(&value),
                    })
                };
                let args = args.as_ref().map(|args| {
                    args.iter()
                        .map(|arg| {
                            let (value, values) = match arg {
                                crate::ir::Expr::Const(value) => (Some(*value), Some(vec![*value])),
                                crate::ir::Expr::Reg { index, width } => {
                                    let entry = entry.get_or_insert_with(|| {
                                        crate::ir::cfg::live_in(&analysis.ir)
                                            .into_iter()
                                            .next()
                                            .unwrap_or_default()
                                    });
                                    (None, register_constants(&analysis.ir, entry, *index, *width))
                                }
                                _ => (None, None),
                            };
                            serde_json::json!({
                                "ir": arg.render(isa),
                                "value": value.map(crate::addr::format),
                                "string": value.and_then(|value| strings.get(&value)),
                                "values": values.map(|values| values.into_iter().map(constant).collect::<Vec<_>>()),
                            })
                        })
                        .collect::<Vec<_>>()
                });
                sites.push(serde_json::json!({
                    "function": crate::addr::format(caller),
                    "name": name,
                    "at": at.map(crate::addr::format),
                    "args": args,
                }));
            }
            if decompile {
                let text = match self.decompile(caller, None, deadline) {
                    Ok(text) => serde_json::Value::String(text),
                    Err(Error::TimedOut) => return Err(Error::TimedOut),
                    Err(error) => {
                        failures.push(crate::xrefs::Failure {
                            function: caller,
                            error: error.to_string(),
                        });
                        serde_json::Value::Null
                    }
                };
                code.insert(crate::addr::format(caller), text);
            }
        }
        let mut result = serde_json::json!({ "sites": sites, "failures": failures });
        if decompile {
            result["code"] = serde_json::Value::Object(code);
        }
        Ok(result)
    }

    /// Resolves an address (`0x1e0` or decimal), an exact name, or a
    /// case-insensitive substring that matches exactly one name.
    pub fn find(&self, target: &str) -> Result<&Function> {
        if let Some(addr) = crate::addr::parse(target) {
            return self.function(addr);
        }
        if let Some(project) = &self.project {
            for annotation in &project.annotations {
                if let crate::project::Target::Function { address } = annotation.target
                    && annotation.name.as_deref() == Some(target)
                {
                    return self.function(address);
                }
            }
        }
        let functions = self.program.image.functions.values();
        if let Some(found) = functions
            .clone()
            .filter(|f| names(f).any(|name| name == target))
            .min_by_key(|f| f.sources.contains(&loader::NameSource::Plt))
        {
            return Ok(found);
        }
        if self.program.image.format == crate::target::Format::MachO
            && let Some(found) = functions
                .clone()
                .find(|f| names(f).any(|name| name.strip_prefix('_') == Some(target)))
        {
            return Ok(found);
        }
        let needle = target.to_lowercase();
        let partial: Vec<&Function> = functions
            .filter(|f| {
                names(f).any(|name| name.to_lowercase().contains(&needle))
                    || self
                        .project
                        .as_ref()
                        .and_then(|project| {
                            project.get(&crate::project::Target::Function { address: f.addr })
                        })
                        .and_then(|entry| entry.name.as_ref())
                        .is_some_and(|name| name.to_lowercase().contains(&needle))
            })
            .collect();
        match partial.as_slice() {
            [] if self.program.image.stripped => Err(Error::StrippedFunctionName {
                name: target.to_owned(),
                entry: self.program.image.entry,
            }),
            [] => Err(Error::NoFunctionNamed(target.to_owned())),
            [only] => Ok(only),
            many => Err(Error::AmbiguousName {
                name: target.to_owned(),
                shown: many
                    .iter()
                    .take(SHOWN_CANDIDATES)
                    .map(|f| {
                        format!(
                            "{} ({})",
                            names(f).collect::<Vec<_>>().join(" / "),
                            crate::addr::format(f.addr)
                        )
                    })
                    .collect(),
                total: many.len(),
            }),
        }
    }

    pub fn function(&self, addr: u64) -> Result<&Function> {
        let addr = self.program.image.code_address(addr);
        self.program
            .image
            .functions
            .get(&addr)
            .ok_or(Error::NoFunctionAt(addr))
    }

    pub fn analysis(&mut self, addr: u64, deadline: Option<Instant>) -> Result<&Analysis> {
        let addr = self.program.image.code_address(addr);
        if !self.program.image.functions.contains_key(&addr) {
            return Err(Error::NoFunctionAt(addr));
        }
        if let Err(error) = self.prepare_structures(addr, deadline) {
            return Err(error);
        }
        let Some(function) = self.program.image.functions.get(&addr) else {
            return Err(Error::NoFunctionAt(addr));
        };
        let analyzed = match cached(&mut self.shared_analyses, &self.program, function, deadline) {
            Ok(analyzed) => analyzed,
            Err(error) => return Err(error),
        };
        analyzed.as_ref().map_err(|source| Error::Lift {
            addr,
            source: source.clone(),
        })
    }

    pub(crate) fn annotated_ir(
        &mut self,
        addr: u64,
        deadline: Option<Instant>,
    ) -> Result<crate::ir::FunctionIr> {
        let mut ir = match self.analysis(addr, deadline) {
            Ok(analysis) => analysis.ir.clone(),
            Err(error) => return Err(error),
        };
        if let Some(project) = &self.project
            && let Err(error) = project.apply(&mut ir, &mut self.symbols.clone())
        {
            return Err(error);
        }
        Ok(ir)
    }

    pub fn card(
        &mut self,
        addr: u64,
        budget: usize,
        signatures: Option<&Database>,
        deadline: Option<Instant>,
    ) -> Result<Card> {
        let addr = self.program.image.code_address(addr);
        if !self.program.image.functions.contains_key(&addr) {
            return Err(Error::NoFunctionAt(addr));
        }
        let identified = match self.identify_selected(addr, signatures, deadline) {
            Ok(identified) => identified,
            Err(error) => return Err(error),
        };
        if let Err(error) = self.prepare_structures(addr, deadline) {
            return Err(error);
        }
        let Some(function) = self.program.image.functions.get(&addr) else {
            return Err(Error::NoFunctionAt(addr));
        };
        let analysis = match cached(&mut self.shared_analyses, &self.program, function, deadline) {
            Ok(analyzed) => analyzed.as_ref(),
            Err(error) => return Err(error),
        };
        if let Err(error) = passed(deadline) {
            return Err(error);
        }
        Ok(card::build(
            &self.program.image,
            function,
            analysis,
            identified,
            budget,
        ))
    }

    fn prepare_structures(&mut self, addr: u64, deadline: Option<Instant>) -> Result<()> {
        crate::timing::scope!("service::prepare_structures");
        if let Err(error) = passed(deadline) {
            return Err(error);
        }
        if self.shared_analyses.contains_key(&addr) {
            return Ok(());
        }
        let Some(function) = self.program.image.functions.get(&addr) else {
            return Err(Error::NoFunctionAt(addr));
        };
        let root = match cached(&mut self.analyses, &self.program, function, deadline) {
            Ok(result) => result,
            Err(error) => return Err(error),
        };
        let Ok(root_analysis) = root else {
            self.shared_analyses.insert(addr, root.clone());
            return Ok(());
        };
        let mut root_analysis = root_analysis.clone();
        let sharing = match self.sharing(deadline) {
            Ok(sharing) => sharing,
            Err(error) => return Err(error),
        };
        sharing.apply(&mut root_analysis.ir);
        let program = &self.program;
        let image = &program.image;
        let analyses = &mut self.analyses;
        let analysis = match batch::shared(program, root_analysis, |address| {
            let Some(function) = image.functions.get(&address) else {
                return Ok(None);
            };
            cached(analyses, program, function, deadline).map(|analysis| {
                analysis.as_ref().ok().cloned().map(|mut analysis| {
                    sharing.apply(&mut analysis.ir);
                    analysis
                })
            })
        }) {
            Ok(analysis) => analysis,
            Err(error) => return Err(error),
        };
        if let Err(error) = passed(deadline) {
            return Err(error);
        }
        self.shared_analyses.insert(addr, Ok(analysis));
        Ok(())
    }

    pub fn disasm(
        &self,
        addr: u64,
        max_lines: usize,
    ) -> Result<Vec<crate::disasm::DisassemblyLine>> {
        let addr = self.program.image.code_address(addr);
        let function = match self.function(addr) {
            Ok(function) => function,
            Err(error) => return Err(error),
        };
        let len = function.size.unwrap_or(analysis::UNKNOWN_SIZE);
        let decoded_strings = self
            .decoded_strings
            .get(&addr)
            .map_or(&[][..], Vec::as_slice);
        disasm::listing(&self.program.image, addr, len, max_lines, decoded_strings)
            .map_err(|source| Error::Lift { addr, source })
    }

    /// Builds a similarity index once, reusing cached function analyses.
    /// Interrupted builds are discarded. Project and signature changes invalidate it.
    ///
    /// # Panics
    ///
    /// Panics if a successful index build leaves the similarity cache empty.
    pub fn similarity_index(
        &mut self,
        deadline: Option<Instant>,
    ) -> Result<&crate::similar::Index> {
        if let Err(error) = self.refresh_project() {
            return Err(error);
        }
        if let Err(error) = passed(deadline) {
            return Err(error);
        }
        if self.similarity.is_none() {
            let index = match crate::similar::Index::build(self, deadline) {
                Ok(index) => index,
                Err(error) => return Err(error),
            };
            self.similarity = Some(index);
        }
        Ok(self
            .similarity
            .as_ref()
            .expect("successful build inserted the index"))
    }

    /// Returns similar functions in this binary, excluding the query itself.
    pub fn similar(
        &mut self,
        addr: u64,
        limit: usize,
        deadline: Option<Instant>,
    ) -> Result<crate::similar::Report> {
        let addr = self.program.image.code_address(addr);
        if let Err(error) = self.analysis(addr, deadline) {
            return Err(error);
        }
        let index = match self.similarity_index(deadline) {
            Ok(index) => index,
            Err(error) => return Err(error),
        };
        let Some(features) = index.features(addr) else {
            return Err(Error::NoFunctionAt(addr));
        };
        index.search(&features, Some(addr), limit, deadline)
    }

    pub fn shape_hash(&mut self, addr: u64, deadline: Option<Instant>) -> Result<String> {
        let analysis = match self.analysis(addr, deadline) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        Ok(sigs::shape_hash(&analysis.ir))
    }
}

/// Every constant `register` can hold where it is read at `width` bits:
/// the ones its writes assign, when each of them assigns one and the
/// function does not bring the register in.
fn register_constants(
    ir: &crate::ir::FunctionIr,
    entry: &rustc_hash::FxHashSet<u16>,
    register: u16,
    width: u8,
) -> Option<Vec<u64>> {
    if entry.contains(&register) {
        return None;
    }
    let mask = |bits: u8| u64::MAX >> (64 - u32::from(bits.clamp(1, 64)));
    let mut values = Vec::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let crate::ir::Stmt::Assign {
            dest,
            value: crate::ir::Expr::Const(value),
            ..
        } = stmt
            && dest.index == register
        {
            values.push(value & mask(dest.width) & mask(width));
            continue;
        }
        let mut written = false;
        crate::ir::visit::for_each_write(stmt, |other| written |= other == register);
        if written {
            return None;
        }
    }
    values.sort_unstable();
    values.dedup();
    (!values.is_empty()).then_some(values)
}

fn call_records(ir: &crate::ir::FunctionIr) -> (Vec<serde_json::Value>, Vec<(usize, u64)>) {
    let mut calls = Vec::new();
    let mut targets = Vec::new();
    for block in &ir.blocks {
        for (position, stmt) in block.stmts.iter().enumerate() {
            let crate::ir::Stmt::Call {
                target,
                through,
                convention,
                args,
                via,
                ..
            } = stmt
            else {
                continue;
            };
            calls.push(serde_json::json!({
                "block": crate::addr::format(block.start),
                "statement": position,
                "target": target.map(crate::addr::format),
                "indirect": through.is_some(),
                "callingConvention": format!("{convention:?}"),
                "argumentCount": args.as_ref().map(Vec::len),
                "candidates": via.iter().flat_map(|via| &via.candidates)
                    .copied().map(crate::addr::format).collect::<Vec<_>>(),
                "signature": target.and_then(|target| ir.callee_signatures.get(&target))
                    .map(|signature| serde_json::json!({
                        "return": signature.ret.to_string(),
                        "params": signature.params.iter().map(|(name, ty)|
                            serde_json::json!({"name": name, "type": ty.to_string()})
                        ).collect::<Vec<_>>(),
                        "parameterCount": signature.params.len(),
                        "callingConvention": format!("{convention:?}"),
                        "variadic": signature.variadic,
                    })),
            }));
            if let Some(target) = target {
                targets.push((calls.len() - 1, *target));
            }
        }
    }
    (calls, targets)
}

fn cached<'a>(
    analyses: &'a mut FxHashMap<u64, Result<Analysis, LiftError>>,
    program: &Program,
    function: &Function,
    deadline: Option<Instant>,
) -> Result<&'a Result<Analysis, LiftError>> {
    if let Err(error) = passed(deadline) {
        return Err(error);
    }
    if let Entry::Vacant(entry) = analyses.entry(function.addr) {
        // Only the analysis the function is kept with records the passes it applies.
        let analyzed = match crate::passes::pipeline(function.addr, || {
            analysis::analyze(program, function, deadline)
        }) {
            Ok(analysis) => Ok(analysis),
            Err(Error::Lift { source, .. }) => Err(source),
            Err(error) => return Err(error),
        };
        if let Err(error) = passed(deadline) {
            return Err(error);
        }
        entry.insert(analyzed);
    }
    Ok(analyses.get(&function.addr).expect("analysis was inserted"))
}

fn names(function: &Function) -> impl Iterator<Item = &str> {
    function
        .name
        .iter()
        .chain(&function.aliases)
        .map(String::as_str)
}

impl crate::emulation::Executable for Binary {
    fn program(&self) -> &Program {
        &self.program
    }

    fn function_address(&self, name: &str) -> Result<u64> {
        self.find(name).map(|function| function.addr)
    }

    fn find_address(&self, name: &str) -> Result<u64> {
        Binary::find_address(self, name)
    }

    fn symbolic_identifications(&self) -> Result<&BTreeMap<u64, crate::loader::library::Evidence>> {
        Binary::symbolic_identifications(self)
    }
}

impl Binary {
    /// Writes what the analysis cache does not hold yet; dropping the binary
    /// does the same.
    pub fn save_cache(&mut self) {
        if let Some(mut cache) = self.cache.take() {
            let structures = self
                .sharing
                .as_ref()
                .filter(|(_, unsaved)| *unsaved)
                .map(|(sharing, _)| sharing.as_ref());
            cache.write(&self.program, self.navigation.as_ref(), structures);
        }
    }
}

impl Drop for Binary {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            self.save_cache();
        }
    }
}

#[cfg(test)]
mod tests;
