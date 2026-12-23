mod annotations;
mod batch;
pub(crate) mod cache;
#[cfg(test)]
mod declarations;
mod decompile;
mod description;
mod indicators;
mod open;
mod signatures;
mod spill;

pub use cache::Location as CacheLocation;
pub(crate) use description::signature as function_signature;
pub use description::{
    Argument, ArgumentValue, Call, CallSite, CallSites, Gaps, Parameter, Signature, Summary,
};

use rustc_hash::FxHashMap;
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::collections::hash_map::Entry;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::Instant;

use crate::analysis::{self, Analysis};
use crate::card::{self, Card};
use crate::deadline::passed;
use crate::error::{Error, LiftError, Result};
use crate::loader::{self, Function, Image};
use crate::program::Program;
use crate::sigs::Database;
use crate::{disasm, render};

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
    binaries: FxHashMap<(PathBuf, OpenOptions), Binary>,
    cache: Option<CacheLocation>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct OpenOptions {
    /// The image of a Mach-O file with several.
    pub arch: Option<loader::Architecture>,
    /// The member of a static library or ZIP file to analyze.
    pub member: Option<String>,
    /// The mapping of headerless code.
    pub raw: Option<loader::RawOptions>,
    /// Emulation bounds and stop address for unpacking.
    pub unpack: Option<crate::unpack::Options>,
    /// Where the analysis is kept for later processes; omission keeps none, or uses what
    /// the session was made with.
    pub cache: Option<CacheLocation>,
    /// The annotation file; omission uses the one beside the binary.
    pub project: Option<PathBuf>,
    pub signatures: SignatureOptions,
}

pub struct Binary {
    /// What is left of opening the file, until all of it is done.
    opening: Option<open::Opening>,
    /// The file opened again for a changed project file, until that is done.
    reopened: Option<Box<Binary>>,
    cache: Option<cache::Cache>,
    sources: cache::Sources,
    string_decoding: bool,
    instruction_addresses: bool,
    path: PathBuf,
    project: Option<crate::project::Project>,
    project_path: PathBuf,
    pub(crate) project_digest: Option<String>,
    program: Program,
    unpacking: Option<crate::unpack::Report>,
    options: OpenOptions,
    signature_database: Cow<'static, Database>,
    symbolic_identifications: OnceLock<BTreeMap<u64, crate::loader::library::Evidence>>,
    symbols: render::Symbols,
    data_ranges: Vec<(u64, u64)>,
    derived: Derived,
}

/// What was found out from the names and functions of the image. It is replaced
/// whole when those change.
#[derive(Default)]
struct Derived {
    decoded_strings: FxHashMap<u64, Vec<crate::eval::emulation::DecodedString>>,
    navigation: Option<crate::xrefs::Index>,
    similarity: Option<crate::similar::Index>,
    analyses: FxHashMap<u64, Result<Analysis, LiftError>>,
    shared_analyses: FxHashMap<u64, Result<Analysis, LiftError>>,
    /// The structures every function of the binary shares, and whether the
    /// analysis cache lacks them.
    sharing: Option<(std::sync::Arc<analysis::shared_structures::Sharing>, bool)>,
    /// The summaries of the functions an interrupted pass of sharing made, by address,
    /// so that the next request goes on from them.
    summaries: std::sync::Mutex<FxHashMap<u64, Option<analysis::shared_structures::Summary>>>,
    /// The annotation project as read for the binary, and the signatures it declares.
    prepared: OnceLock<crate::project::Prepared>,
    declared_signatures: Option<std::sync::Arc<BTreeMap<u64, crate::types::DeclaredSignature>>>,
}

pub struct Identification {
    pub matches: Vec<Match>,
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

    /// The discovered functions with project names applied, keeping to the module
    /// `--member` chose in a kernel collection.
    pub fn functions(&self) -> Vec<Function> {
        let image = self.program.image();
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

    /// The addresses of those of `functions` whose code the image holds.
    pub fn code_functions(&self) -> Vec<u64> {
        let image = self.program.image();
        image
            .functions
            .keys()
            .copied()
            .filter(|addr| image.in_scope(*addr) && image.has_code(*addr))
            .collect()
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn image(&self) -> &Image {
        self.program.image()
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
        let function_address = self.program.image().code_address(function_address);
        let strings = match self.derived.decoded_strings.entry(function_address) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(crate::string_decoding::recover(
                &self.program,
                function_address,
                deadline,
            )?),
        };
        Ok(strings)
    }

    pub fn decoded_strings(
        &mut self,
        deadline: Option<Instant>,
    ) -> Result<Vec<crate::eval::emulation::DecodedString>> {
        let functions = self.code_functions();
        let pending: Vec<_> = functions
            .iter()
            .copied()
            .filter(|function| !self.derived.decoded_strings.contains_key(function))
            .collect();
        let recovered = crate::parallel::map(&pending, |&function| {
            crate::string_decoding::recover(&self.program, function, deadline)
        });
        let mut failed = Ok(());
        for (function, strings) in pending.into_iter().zip(recovered) {
            match strings {
                Ok(strings) => {
                    self.derived.decoded_strings.insert(function, strings);
                }
                Err(error) => failed = Err(error),
            }
        }
        failed?;
        let mut result = Vec::new();
        for function in functions {
            if let Some(strings) = self.derived.decoded_strings.get(&function) {
                result.extend_from_slice(strings);
            }
        }
        result.sort_by(|a, b| {
            (a.function, a.site, a.addr, &a.text).cmp(&(b.function, b.site, b.addr, &b.text))
        });
        result.dedup();
        Ok(result)
    }

    pub(crate) fn function_name(&self, address: u64) -> Option<&str> {
        if let Some(project) = &self.project
            && let Some(annotation) = project.get(&crate::project::Target::Function { address })
        {
            return annotation.name.as_deref();
        }
        self.program
            .image()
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
        passed(deadline)?;
        if self.derived.navigation.is_none() {
            self.derived.navigation = self.cache.as_mut().and_then(cache::Cache::read_navigation);
        }
        if self.derived.navigation.is_none() {
            self.derived.navigation = Some(crate::xrefs::Index::build(&self.program, deadline)?);
        }
        Ok(self
            .derived
            .navigation
            .as_ref()
            .expect("index was inserted"))
    }

    /// The navigation index, whose references carry the names of the binary, and the
    /// names the annotations give in their place.
    pub(crate) fn navigation_with_names(
        &mut self,
        deadline: Option<Instant>,
    ) -> Result<(&crate::xrefs::Index, BTreeMap<u64, &str>)> {
        self.navigation(deadline)?;
        Ok(self.built_navigation())
    }

    fn built_navigation(&self) -> (&crate::xrefs::Index, BTreeMap<u64, &str>) {
        let names = self.project.as_ref().map(crate::project::Project::names);
        let index = self.derived.navigation.as_ref();
        (
            index.expect("the index was built"),
            names.unwrap_or_default(),
        )
    }

    pub fn find_address(&self, target: &str) -> Result<u64> {
        if let Some(addr) = crate::addr::parse(target) {
            return Ok(addr);
        }
        let matches: std::collections::BTreeSet<_> = self
            .program
            .image()
            .imports
            .iter()
            .chain(self.program.image().data_symbols.iter())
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

    /// `find_address` for a target that is code: its address without a mode bit.
    pub(crate) fn find_code(&self, target: &str) -> Result<u64> {
        self.find_address(target)
            .map(|addr| self.program.image().code_address(addr))
    }

    /// The name of the import whose slot or linkage stub is at `addr`.
    fn imported_name(&self, addr: u64) -> Option<&str> {
        let image = self.program.image();
        let stub = image
            .functions
            .get(&addr)
            .filter(|function| function.sources.contains(&loader::NameSource::Plt))
            .and_then(|function| function.name.as_ref());
        stub.or_else(|| image.imports.get(&addr))
            .map(String::as_str)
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
        let functions = self.program.image().functions.values();
        if let Some(found) = functions
            .clone()
            .filter(|f| names(f).any(|name| name == target))
            .min_by_key(|f| f.sources.contains(&loader::NameSource::Plt))
        {
            return Ok(found);
        }
        if self.program.image().format == crate::target::Format::MachO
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
            [] if self.program.image().stripped => Err(Error::StrippedFunctionName {
                name: target.to_owned(),
                entry: self.program.image().entry,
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
        let addr = self.program.image().code_address(addr);
        self.program
            .image()
            .functions
            .get(&addr)
            .ok_or(Error::NoFunctionAt(addr))
    }

    pub fn analysis(&mut self, addr: u64, deadline: Option<Instant>) -> Result<&Analysis> {
        let addr = self.program.image().code_address(addr);
        if !self.program.image().functions.contains_key(&addr) {
            return Err(Error::NoFunctionAt(addr));
        }
        self.prepare_structures(addr, deadline)?;
        let Some(function) = self.program.image().functions.get(&addr) else {
            return Err(Error::NoFunctionAt(addr));
        };
        let analyzed = cached(
            &mut self.derived.shared_analyses,
            &self.program,
            function,
            deadline,
        )?;
        analyzed.as_ref().map_err(|source| Error::Lift {
            addr,
            source: source.clone(),
        })
    }

    /// Makes the analyses of `addresses` on all threads, for `analysis` to find.
    pub(crate) fn prepare_analyses(
        &mut self,
        addresses: &[u64],
        deadline: Option<Instant>,
    ) -> Result<()> {
        let sharing = self.sharing(deadline)?;
        let program = &self.program;
        let Derived {
            analyses,
            shared_analyses,
            ..
        } = &mut self.derived;
        let functions = &program.image().functions;
        let wanted: Vec<&Function> = addresses
            .iter()
            .filter(|addr| !shared_analyses.contains_key(addr))
            .filter_map(|addr| functions.get(addr))
            .collect();
        let missing: Vec<&Function> = wanted
            .iter()
            .copied()
            .filter(|function| !analyses.contains_key(&function.addr))
            .collect();
        let made = crate::parallel::map(&missing, |function| analyzed(program, function, deadline));
        for (function, analysis) in missing.iter().zip(made) {
            analyses.insert(function.addr, analysis?);
        }
        let shared = crate::parallel::map(&wanted, |function| {
            passed(deadline)?;
            let applied = |analysis: &Analysis| {
                let mut analysis = analysis.clone();
                sharing.apply(&mut analysis.ir);
                analysis
            };
            let root = match &analyses[&function.addr] {
                Ok(analysis) => applied(analysis),
                Err(source) => return Ok(Err(source.clone())),
            };
            let analysis = crate::analysis::sharing::shared(program, root, |address| {
                if let Some(analysis) = analyses.get(&address) {
                    return Ok(analysis.as_ref().ok().map(applied));
                }
                let Some(function) = functions.get(&address) else {
                    return Ok(None);
                };
                let analysis = analyzed(program, function, deadline)?;
                Ok(analysis.as_ref().ok().map(applied))
            })?;
            Ok(Ok(analysis))
        });
        for (function, analysis) in wanted.iter().zip(shared) {
            shared_analyses.insert(function.addr, analysis?);
        }
        // Every function was lifted for this; what is asked later lifts again.
        program.facts().lifts.clear();
        Ok(())
    }

    pub(crate) fn annotated_ir(
        &mut self,
        addr: u64,
        deadline: Option<Instant>,
    ) -> Result<crate::ir::FunctionIr> {
        let mut ir = self.analysis(addr, deadline)?.ir.clone();
        if let Some((project, prepared)) = self.annotations()? {
            project.apply(
                prepared,
                &mut ir,
                &mut std::borrow::Cow::Borrowed(&prepared.symbols),
            )?;
        }
        Ok(ir)
    }

    pub fn card(&mut self, addr: u64, budget: usize, deadline: Option<Instant>) -> Result<Card> {
        let addr = self.program.image().code_address(addr);
        if !self.program.image().functions.contains_key(&addr) {
            return Err(Error::NoFunctionAt(addr));
        }
        let identified = self
            .identified(addr)
            .map(|evidence| evidence.candidates[0].name.clone());
        self.prepare_structures(addr, deadline)?;
        let Some(function) = self.program.image().functions.get(&addr) else {
            return Err(Error::NoFunctionAt(addr));
        };
        let analysis = cached(
            &mut self.derived.shared_analyses,
            &self.program,
            function,
            deadline,
        )?
        .as_ref();
        passed(deadline)?;
        Ok(card::build(
            self.program.image(),
            function,
            analysis,
            identified,
            budget,
        ))
    }

    fn prepare_structures(&mut self, addr: u64, deadline: Option<Instant>) -> Result<()> {
        crate::timing::scope!("service::prepare_structures");
        passed(deadline)?;
        if self.derived.shared_analyses.contains_key(&addr) {
            return Ok(());
        }
        let Some(function) = self.program.image().functions.get(&addr) else {
            return Err(Error::NoFunctionAt(addr));
        };
        let root = cached(
            &mut self.derived.analyses,
            &self.program,
            function,
            deadline,
        )?;
        let Ok(root_analysis) = root else {
            self.derived.shared_analyses.insert(addr, root.clone());
            return Ok(());
        };
        let mut root_analysis = root_analysis.clone();
        let sharing = self.sharing(deadline)?;
        sharing.apply(&mut root_analysis.ir);
        let program = &self.program;
        let image = program.image();
        let analyses = &mut self.derived.analyses;
        let analysis = crate::analysis::sharing::shared(program, root_analysis, |address| {
            let Some(function) = image.functions.get(&address) else {
                return Ok(None);
            };
            cached(analyses, program, function, deadline).map(|analysis| {
                analysis.as_ref().ok().cloned().map(|mut analysis| {
                    sharing.apply(&mut analysis.ir);
                    analysis
                })
            })
        })?;
        passed(deadline)?;
        self.derived.shared_analyses.insert(addr, Ok(analysis));
        Ok(())
    }

    pub fn disasm(
        &self,
        addr: u64,
        max_lines: usize,
    ) -> Result<Vec<crate::disasm::DisassemblyLine>> {
        let addr = self.program.image().code_address(addr);
        let function = self.function(addr)?;
        let len = function.size.unwrap_or(analysis::UNKNOWN_SIZE);
        let decoded_strings = self
            .derived
            .decoded_strings
            .get(&addr)
            .map_or(&[][..], Vec::as_slice);
        disasm::listing(self.program.image(), addr, len, max_lines, decoded_strings)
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
        self.refresh_project(deadline)?;
        passed(deadline)?;
        if self.derived.similarity.is_none() {
            let index = crate::similar::Index::build(self, deadline)?;
            self.derived.similarity = Some(index);
        }
        Ok(self
            .derived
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
        let addr = self.program.image().code_address(addr);
        self.analysis(addr, deadline)?;
        let index = self.similarity_index(deadline)?;
        let Some(features) = index.features(addr) else {
            return Err(Error::NoFunctionAt(addr));
        };
        index.search(&features, Some(addr), limit, deadline)
    }

    pub fn shape_hash(&mut self, addr: u64, deadline: Option<Instant>) -> Result<String> {
        let analysis = self.analysis(addr, deadline)?;
        Ok(crate::shape::shape_hash(&analysis.ir))
    }
}

/// The analysis that is kept for `function`; only that one records the passes it applies.
fn analyzed(
    program: &Program,
    function: &Function,
    deadline: Option<Instant>,
) -> Result<Result<Analysis, LiftError>> {
    passed(deadline)?;
    let analyzed = match crate::passes::pipeline(function.addr, || {
        analysis::analyze(program, function, deadline)
    }) {
        Ok(analysis) => Ok(analysis),
        Err(Error::Lift { source, .. }) => Err(source),
        Err(error) => return Err(error),
    };
    passed(deadline)?;
    Ok(analyzed)
}

fn cached<'a>(
    analyses: &'a mut FxHashMap<u64, Result<Analysis, LiftError>>,
    program: &Program,
    function: &Function,
    deadline: Option<Instant>,
) -> Result<&'a Result<Analysis, LiftError>> {
    passed(deadline)?;
    if let Entry::Vacant(entry) = analyses.entry(function.addr) {
        entry.insert(analyzed(program, function, deadline)?);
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
    /// does the same. Gives what stopped it, if anything did.
    pub fn save_cache(&mut self) -> Option<String> {
        let mut cache = self.cache.take()?;
        let structures = self
            .derived
            .sharing
            .as_ref()
            .filter(|(_, unsaved)| *unsaved)
            .map(|(sharing, _)| sharing.as_ref());
        cache.write(&self.program, self.derived.navigation.as_ref(), structures);
        cache.into_warning()
    }
}

impl Drop for Binary {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            let _ = self.save_cache();
        }
    }
}

#[cfg(test)]
mod tests;
