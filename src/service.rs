mod annotations;
mod batch;
pub(crate) mod cache;
#[cfg(test)]
mod declarations;
mod decompile;
mod description;
mod division;
mod indicators;
mod open;
mod signatures;
mod spill;
mod structures;
pub use structures::Recovered;

pub use cache::{Location as CacheLocation, Storage};
pub(crate) use description::parameters;
pub use description::{
    Argument, ArgumentValue, Call, CallSite, CallSites, Gaps, Parameter, Signature, Summary,
};
pub use division::{Part, Step, Work};

use rustc_hash::FxHashMap;
use std::borrow::Cow;
use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};
use std::time::Instant;

use crate::analysis::{self, Analysis};
use crate::card::{self, Card};
use crate::deadline::passed;
use crate::error::{Error, LiftError, Result};
use crate::loader::{self, Function, Image};
use crate::program::Program;
use crate::sigs::Database;
use crate::{disasm, render};
use structures::Structures;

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
    /// Those of `binaries`, the one used last at the end.
    recent: Vec<(PathBuf, OpenOptions)>,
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
    /// Whether the `upx` program on PATH may unpack a variant the built-in decoder does not
    /// support.
    pub upx: bool,
    /// Where the analysis is kept for later processes; omission keeps none, or uses what
    /// the session was made with.
    pub cache: Option<CacheLocation>,
    /// The annotation file; omission uses the one beside the binary.
    pub project: Option<PathBuf>,
    pub signatures: SignatureOptions,
}

impl OpenOptions {
    /// Whether they choose one image of a file that may hold several, or change it.
    pub(crate) fn select_image(&self) -> bool {
        self.arch.is_some() || self.member.is_some() || self.raw.is_some() || self.unpack.is_some()
    }
}

/// What printed functions show beside their statements.
#[derive(Clone, Copy)]
pub(crate) struct Printing {
    pub string_decoding: bool,
    pub instruction_addresses: bool,
}

pub struct Binary {
    /// What is left of opening the file, until all of it is done.
    opening: Option<open::Opening>,
    /// The file opened again for a changed project file, until that is done.
    reopened: Option<Box<Binary>>,
    cache: Option<cache::Cache>,
    sources: cache::Sources,
    printing: Printing,
    source: loader::Source,
    project: Option<crate::project::Project>,
    /// The annotation file; a binary held in memory has one only where the options name it.
    project_path: Option<PathBuf>,
    /// An annotation file under a name no longer used, until that is told.
    former_project: Option<PathBuf>,
    pub(crate) project_digest: Option<String>,
    program: Program,
    unpacking: Option<crate::unpack::Report>,
    options: OpenOptions,
    /// The mapping asked for, which `options` holds too where the project file gives it.
    requested_mapping: Option<loader::RawOptions>,
    /// The signatures the options and requests name; empty where those are only the bundled
    /// ones, which are read again when asked for.
    signature_database: Database,
    symbolic_identifications: OnceLock<BTreeMap<u64, crate::loader::library::Evidence>>,
    /// Made when first asked for. Making them uses all threads, so that they are asked for
    /// before work is shared among those.
    symbols: OnceLock<render::Symbols>,
    data_ranges: Vec<(u64, u64)>,
    derived: Derived,
}

/// What was found out from the names and functions of the image. It is replaced
/// whole when those change.
#[derive(Default)]
struct Derived {
    decoded_strings: FxHashMap<u64, Vec<crate::eval::emulation::DecodedString>>,
    navigation: Option<crate::xrefs::Index>,
    users: OnceLock<crate::xrefs::users::Users>,
    similarity: Option<crate::similar::Index>,
    resolvers: crate::api_hashes::Resolvers,
    analyses: FxHashMap<u64, Result<Analysis, LiftError>>,
    shared_analyses: FxHashMap<u64, Result<Analysis, LiftError>>,
    /// The functions printed so far with what they leave open, which settles what others do;
    /// none where one is not printed.
    unsettled: FxHashMap<u64, Option<render::Unit>>,
    /// The structures every function of the binary shares, and whether the
    /// analysis cache lacks them.
    sharing: Option<(std::sync::Arc<analysis::shared_structures::Sharing>, bool)>,
    /// How the data of the binary are declared by what all its functions do with them.
    data: Option<std::sync::Arc<render::Data>>,
    /// What other processes found of the calls of imports, by the functions with the calls.
    import_calls: FxHashMap<u64, Option<analysis::import_arguments::CallsShown>>,
    /// What another process found of functions for a pass of sharing, by their addresses.
    summaries: std::sync::Mutex<FxHashMap<u64, Option<analysis::shared_structures::Summary>>>,
    /// The analyses a pass over the whole binary made, or a batch that ran out of time, for
    /// what is asked next.
    spill: Option<spill::Spill>,
    /// The annotation project as read for the binary, and how it declares functions.
    prepared: OnceLock<crate::project::Prepared>,
    /// How it calls the structures that are recovered.
    given: Option<Arc<structures::Given>>,
    declared_signatures: Option<std::sync::Arc<decompile::Declared>>,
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

    pub(crate) fn project_path(&self) -> Option<&Path> {
        self.project_path.as_deref()
    }

    pub(crate) fn source(&self) -> &loader::Source {
        &self.source
    }

    /// What to tell once of an annotation file that was not read.
    pub fn take_note(&mut self) -> Option<String> {
        self.former_project.take().map(|former| {
            format!(
                "note: the annotations in {} were not read; name the file with --project, or the \
                 `project` option, if they belong to this slice or member",
                former.display()
            )
        })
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

    /// The sections of the image, or of the module chosen.
    pub fn sections(&self) -> impl Iterator<Item = &loader::Section> {
        let image = self.program.image();
        let sections = image.sections.iter();
        sections.filter(|section| image.in_scope(section.vaddr))
    }

    /// The path of the file, or the name given to one held in memory.
    pub fn path(&self) -> &Path {
        self.source.name()
    }

    pub fn image(&self) -> &Image {
        self.program.image()
    }

    pub fn program(&self) -> &Program {
        &self.program
    }

    /// The names and declarations the printed code uses.
    pub fn symbols(&self) -> &render::Symbols {
        (self.symbols).get_or_init(|| render::callee_names(&self.program))
    }

    pub fn unpacking(&self) -> Option<&crate::unpack::Report> {
        self.unpacking.as_ref()
    }

    pub fn set_string_decoding(&mut self, enabled: bool) {
        self.printing.string_decoding = enabled;
    }

    pub(crate) fn decodes_strings(&self) -> bool {
        self.printing.string_decoding
    }

    pub fn set_instruction_addresses(&mut self, enabled: bool) {
        self.printing.instruction_addresses = enabled;
    }

    /// Prints as `printing` says, and leaves what other requests print as it was.
    pub(crate) fn print_with<T>(
        &mut self,
        printing: Printing,
        print: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let before = std::mem::replace(&mut self.printing, printing);
        let printed = print(self);
        self.printing = before;
        printed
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

    /// The functions that use each function, import and datum, as their instructions alone
    /// show it.
    pub fn users(&self) -> &crate::xrefs::users::Users {
        let users = || crate::xrefs::users::Users::build(self.program.image());
        self.derived.users.get_or_init(users)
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

    /// The index [`Self::navigation`] built, with the names annotations give.
    pub(crate) fn built_navigation(&self) -> (&crate::xrefs::Index, BTreeMap<u64, &str>) {
        let names = self.project.as_ref().map(crate::project::Project::names);
        let index = self.derived.navigation.as_ref();
        (
            index.expect("the index was built"),
            names.unwrap_or_default(),
        )
    }

    /// Resolves an address, or a name of code or data. What the image defines comes before
    /// what it imports, and a call to an import is found at the slot it goes through.
    pub fn find_address(&self, target: &str) -> Result<u64> {
        if let Some(addr) = crate::addr::parse(target) {
            return Ok(addr);
        }
        let image = self.program.image();
        let mut defined = self.defined_functions(target);
        defined.extend(self.named(&image.data_symbols, target));
        for candidates in [defined, self.named(&image.imports, target)] {
            if let Some(addr) = self.found(target, &candidates)? {
                return Ok(addr);
            }
        }
        self.find(target).map(|function| function.addr)
    }

    /// `find_address` for a target that is code: its address without a mode bit.
    pub(crate) fn find_code(&self, target: &str) -> Result<u64> {
        let addr = match self.found(target, &self.defined_functions(target))? {
            Some(addr) => addr,
            None => self.find_address(target)?,
        };
        Ok(self.program.image().code_address(addr))
    }

    /// The addresses `names` gives the name `target`, in the module chosen.
    fn named(&self, names: &BTreeMap<u64, String>, target: &str) -> BTreeSet<u64> {
        let image = self.program.image();
        names
            .iter()
            .filter(|(addr, name)| name.as_str() == target && image.in_scope(**addr))
            .map(|(addr, _)| *addr)
            .collect()
    }

    /// The functions named exactly `target` that are no import stubs. A name an annotation
    /// gives comes before those of the file.
    fn defined_functions(&self, target: &str) -> BTreeSet<u64> {
        let exact = |name: &str| name == target;
        let annotated = self.annotated_functions(exact);
        if annotated.is_empty() {
            self.functions_named(false, exact)
        } else {
            annotated
        }
    }

    /// The functions in the module chosen that an annotation gives a name `wanted` takes.
    fn annotated_functions(&self, wanted: impl Fn(&str) -> bool) -> BTreeSet<u64> {
        let annotations = self.project.iter().flat_map(|project| &project.annotations);
        annotations
            .filter(|annotation| annotation.name.as_deref().is_some_and(&wanted))
            .filter_map(|annotation| match annotation.target {
                crate::project::Target::Function { address } => Some(address),
                _ => None,
            })
            .filter(|address| self.program.image().in_scope(*address))
            .collect()
    }

    /// The functions in the module chosen, either the import stubs or the others, to which
    /// the file gives a name `wanted` takes. A stub of a function of the file is neither: it
    /// has the function's name.
    fn functions_named(&self, stubs: bool, wanted: impl Fn(&str) -> bool) -> BTreeSet<u64> {
        let image = self.program.image();
        let functions = image.functions.values();
        functions
            .filter(|function| function.is_import_stub() == stubs)
            .filter(|function| !image.local_stubs.contains_key(&function.addr))
            .filter(|function| image.in_scope(function.addr) && names(function).any(&wanted))
            .map(|function| function.addr)
            .collect()
    }

    /// The one address of `candidates`, or an error that lists them when there are several.
    fn found(&self, target: &str, candidates: &BTreeSet<u64>) -> Result<Option<u64>> {
        if candidates.len() < 2 {
            return Ok(candidates.first().copied());
        }
        let image = self.program.image();
        let shown = candidates.iter().take(SHOWN_CANDIDATES).map(|addr| {
            let mut shown: Vec<&str> = image
                .functions
                .get(addr)
                .map_or(vec![target], |function| names(function).collect());
            if let Some(name) = self.function_name(*addr)
                && !shown.contains(&name)
            {
                shown.insert(0, name);
            }
            format!("{} ({})", shown.join(" / "), crate::addr::format(*addr))
        });
        Err(Error::AmbiguousName {
            name: target.to_owned(),
            shown: shown.collect(),
            total: candidates.len(),
        })
    }

    /// The name of the import whose slot or linkage stub is at `addr`.
    fn imported_name(&self, addr: u64) -> Option<&str> {
        let image = self.program.image();
        let stub = image
            .functions
            .get(&addr)
            .filter(|function| function.is_import_stub())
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
        let image = self.program.image();
        let macho = image.format == crate::target::Format::MachO;
        let undecorated = |name: &str| macho && name.strip_prefix('_') == Some(target);
        let needle = target.to_lowercase();
        let partial = |name: &str| name.to_lowercase().contains(&needle);
        for candidates in [
            self.defined_functions(target),
            self.functions_named(true, |name| name == target),
            self.functions_named(false, undecorated),
            self.functions_named(true, undecorated),
        ] {
            if let Some(addr) = self.found(target, &candidates)? {
                return self.function(addr);
            }
        }
        let mut candidates = self.annotated_functions(partial);
        candidates.extend(self.functions_named(false, partial));
        candidates.extend(self.functions_named(true, partial));
        match self.found(target, &candidates)? {
            Some(addr) => self.function(addr),
            None if image.stripped => Err(Error::StrippedFunctionName {
                name: target.to_owned(),
                entry: image.entry,
            }),
            None => Err(Error::NoFunctionNamed(target.to_owned())),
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
        self.prepare_structures(addr, deadline)?;
        let analyzed = &self.derived.shared_analyses[&addr];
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
        let given = self.given(deadline)?;
        let program = &self.program;
        let Derived {
            analyses,
            shared_analyses,
            spill,
            prepared,
            ..
        } = &mut self.derived;
        let symbols = (self.symbols).get_or_init(|| render::callee_names(program));
        let structures = Structures::new(&sharing, &given, prepared, symbols, program);
        let spill = spill.as_ref();
        let functions = &program.image().functions;
        let wanted: Vec<&Function> = addresses
            .iter()
            .filter(|addr| !shared_analyses.contains_key(addr))
            .filter_map(|addr| functions.get(addr))
            .collect();
        if wanted.is_empty() {
            return Ok(());
        }
        let applied = |analysis: &Analysis| {
            let mut analysis = analysis.clone();
            structures.apply(&mut analysis.ir);
            Arc::new(analysis)
        };
        analyze_missing(analyses, program, spill, wanted.iter().copied(), deadline)?;
        // Those around several of them are analyzed once.
        let around = crate::parallel::map(&wanted, |function| match &analyses[&function.addr] {
            Ok(analysis) => analysis::sharing::neighbors(program, &applied(analysis)),
            Err(_) => Vec::new(),
        });
        let around: BTreeSet<u64> = around.into_iter().flatten().collect();
        let around = around.iter().filter_map(|addr| functions.get(addr));
        analyze_missing(analyses, program, spill, around, deadline)?;
        let shared = crate::parallel::map(&wanted, |function| {
            passed(deadline)?;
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
                let analysis = analyzed(program, spill, function, deadline)?;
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
        self.prepare_structures(addr, deadline)?;
        let identified = self
            .identified(addr)
            .map(|evidence| evidence.candidates[0].name.clone());
        let recovered = self.structures_of(addr, deadline)?;
        passed(deadline)?;
        let mut card = card::build(
            self.program.image(),
            self.function(addr)?,
            self.derived.shared_analyses[&addr].as_ref(),
            identified,
            budget,
        );
        for layout in &mut card.structure_layouts {
            let mut recovered = recovered.iter();
            if let Some(known) = recovered.find(|known| known.name == layout.name) {
                (layout.place, layout.element) = (known.place.clone(), known.element);
            }
        }
        Ok(card)
    }

    /// Puts what the analysis of `addr` gives into the shared ones.
    fn prepare_structures(&mut self, addr: u64, deadline: Option<Instant>) -> Result<()> {
        crate::timing::scope!("service::prepare_structures");
        passed(deadline)?;
        if self.derived.shared_analyses.contains_key(&addr) {
            return Ok(());
        }
        self.held_sharing();
        let Some(function) = self.program.image().functions.get(&addr) else {
            return Err(Error::NoFunctionAt(addr));
        };
        let root = cached(
            &mut self.derived.analyses,
            &self.program,
            self.derived.spill.as_ref(),
            function,
            deadline,
        )?;
        let Ok(root_analysis) = root else {
            self.derived.shared_analyses.insert(addr, root.clone());
            return Ok(());
        };
        let mut root_analysis = root_analysis.clone();
        let sharing = self.sharing(deadline)?;
        let given = self.given(deadline)?;
        let program = &self.program;
        let image = program.image();
        let Derived {
            analyses,
            spill,
            prepared,
            ..
        } = &mut self.derived;
        let symbols = (self.symbols).get_or_init(|| render::callee_names(program));
        let structures = Structures::new(&sharing, &given, prepared, symbols, program);
        structures.apply(&mut root_analysis.ir);
        let spill = spill.as_ref();
        let analysis =
            crate::analysis::sharing::shared(program, Arc::new(root_analysis), |address| {
                let Some(function) = image.functions.get(&address) else {
                    return Ok(None);
                };
                cached(analyses, program, spill, function, deadline).map(|analysis| {
                    analysis.as_ref().ok().cloned().map(|mut analysis| {
                        structures.apply(&mut analysis.ir);
                        Arc::new(analysis)
                    })
                })
            })?;
        passed(deadline)?;
        self.derived.shared_analyses.insert(addr, Ok(analysis));
        Ok(())
    }

    /// The instructions of a function, with the strings it decodes as comments. Those
    /// [`Self::decoded_strings_at`] found are used again.
    pub fn disasm(
        &self,
        addr: u64,
        max_lines: usize,
    ) -> Result<Vec<crate::disasm::DisassemblyLine>> {
        let addr = self.program.image().code_address(addr);
        let function = self.function(addr)?;
        let image = self.program.image();
        let len = analysis::size_of(image, function);
        let decoded_strings: Cow<'_, [_]> = if self.printing.string_decoding {
            match self.derived.decoded_strings.get(&addr) {
                Some(strings) => Cow::Borrowed(strings.as_slice()),
                None => Cow::Owned(crate::string_decoding::recover(&self.program, addr, None)?),
            }
        } else {
            Cow::default()
        };
        disasm::listing(image, addr, len, max_lines, &decoded_strings)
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
            return Err(Error::NotCompared(addr));
        };
        index.search(&features, Some(addr), limit, deadline)
    }

    pub fn shape_hash(&mut self, addr: u64, deadline: Option<Instant>) -> Result<String> {
        let analysis = self.analysis(addr, deadline)?;
        Ok(crate::shape::shape_hash(&analysis.ir))
    }
}

/// Analyzes those of `functions` that `analyses` lacks, on all threads.
fn analyze_missing<'f>(
    analyses: &mut FxHashMap<u64, Result<Analysis, LiftError>>,
    program: &Program,
    spill: Option<&spill::Spill>,
    functions: impl Iterator<Item = &'f Function>,
    deadline: Option<Instant>,
) -> Result<()> {
    let missing: Vec<&Function> = functions
        .filter(|function| !analyses.contains_key(&function.addr))
        .collect();
    let made = crate::parallel::map(&missing, |function| {
        analyzed(program, spill, function, deadline)
    });
    for (function, analysis) in missing.iter().zip(made) {
        analyses.insert(function.addr, analysis?);
    }
    Ok(())
}

/// What is kept of an analysis: it, or why the function does not lift. Any other error, as
/// that the time ran out, says nothing about the function.
fn settled(analysis: Result<Analysis>) -> Result<Result<Analysis, LiftError>> {
    match analysis {
        Ok(analysis) => Ok(Ok(analysis)),
        Err(Error::Lift { source, .. }) => Ok(Err(source)),
        Err(error) => Err(error),
    }
}

/// The analysis that is kept for `function`: the one in `spill`, or else one made now. Every
/// analysis that is kept is made here, where an observer of the passes sees each once.
fn analyzed(
    program: &Program,
    spill: Option<&spill::Spill>,
    function: &Function,
    deadline: Option<Instant>,
) -> Result<Result<Analysis, LiftError>> {
    passed(deadline)?;
    if let Some(analysis) = spill.and_then(|spill| spill.load(function.addr)) {
        return analysis;
    }
    let analyzed = settled(crate::observer::pipeline(function.addr, || {
        analysis::analyze(program, function, deadline)
    }))?;
    passed(deadline)?;
    Ok(analyzed)
}

fn cached<'a>(
    analyses: &'a mut FxHashMap<u64, Result<Analysis, LiftError>>,
    program: &Program,
    spill: Option<&spill::Spill>,
    function: &Function,
    deadline: Option<Instant>,
) -> Result<&'a Result<Analysis, LiftError>> {
    passed(deadline)?;
    if let Entry::Vacant(entry) = analyses.entry(function.addr) {
        entry.insert(analyzed(program, spill, function, deadline)?);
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
        let Derived {
            navigation,
            sharing,
            spill,
            ..
        } = &self.derived;
        // The pass that made the structures left every analysis in the spill.
        let (structures, analyses) = match sharing {
            Some((sharing, true)) => (Some(sharing.as_ref()), spill.as_ref()),
            _ => (None, None),
        };
        cache.write(&self.program, navigation.as_ref(), structures, analyses);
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
