use std::collections::hash_map::Entry;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::Instant;

use super::{
    Binary, CacheLocation, Derived, OpenOptions, Printing, Session, SignatureOptions, cache,
};
use crate::deadline::passed;
use crate::error::{Error, Result};
use crate::loader::{self, Source};
use crate::program::Program;
use crate::project::{Annotation, Project};
use crate::render;
use crate::sigs::{self, Database, MatchScope, Signatures};

fn canonicalize(path: &Path) -> Result<PathBuf> {
    match std::fs::canonicalize(path) {
        Ok(path) => Ok(path),
        Err(source) => Err(Error::Io {
            path: path.to_owned(),
            source,
        }),
    }
}

/// The most binaries a session keeps. Closing the one unused longest saves its analysis
/// where the session keeps any, and the next request opens it again.
pub(super) const KEPT_BINARIES: usize = 16;

impl Session {
    /// A session that keeps the analysis of each binary at `cache` where its options name
    /// no other place.
    #[must_use]
    pub fn with_cache(cache: CacheLocation) -> Self {
        Self {
            cache: Some(cache),
            ..Self::default()
        }
    }

    /// Does `work`, and answers with an error where it panics. What the binaries hold then
    /// may be half changed, so they are closed, unsaved, and opened again when asked for.
    #[expect(
        clippy::disallowed_methods,
        reason = "one damaged file must not end a server with every other binary it has open"
    )]
    pub(crate) fn guarded<T>(&mut self, work: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let work = std::panic::AssertUnwindSafe(|| work(self));
        std::panic::catch_unwind(work).unwrap_or_else(|panic| {
            for (_, mut binary) in self.binaries.drain() {
                drop(binary.cache.take());
            }
            self.recent.clear();
            let message = panic
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| panic.downcast_ref::<&str>().copied());
            Err(Error::Internal(message.unwrap_or("a panic").to_owned()))
        })
    }

    /// Loads the file, or returns cached analysis when the file is unchanged.
    pub fn open(&mut self, path: &Path) -> Result<&mut Binary> {
        self.open_with(path, &OpenOptions::default())
    }

    /// Opens a file with `options`, whose analysis is kept apart from that with others.
    pub fn open_with(&mut self, path: &Path, options: &OpenOptions) -> Result<&mut Binary> {
        self.open_within(path, options, None)
    }

    /// Opens a file as `open_with` does, or fails once `deadline` passed. The stages
    /// finished are kept, and the next call goes on from there.
    pub fn open_within(
        &mut self,
        path: &Path,
        options: &OpenOptions,
        deadline: Option<Instant>,
    ) -> Result<&mut Binary> {
        let path = canonicalize(path)?;
        let options = &OpenOptions {
            cache: options.cache.clone().or_else(|| self.cache.clone()),
            ..options.clone()
        };
        let key = (path.clone(), options.clone());
        self.recent.retain(|other| *other != key);
        self.recent.push(key.clone());
        if self.recent.len() > KEPT_BINARIES {
            self.binaries.remove(&self.recent.remove(0));
        }
        let mut entry = match self.binaries.entry(key) {
            Entry::Occupied(mut entry) => {
                let binary = entry.get_mut();
                if !binary.sources.unchanged() {
                    passed(deadline)?;
                    let loaded = Binary::load(path.clone().into(), None, options, None)?;
                    binary.cache = None;
                    *binary = loaded;
                }
                entry
            }
            Entry::Vacant(entry) => {
                passed(deadline)?;
                entry.insert_entry(Binary::load(path.clone().into(), None, options, None)?)
            }
        };
        match entry.get_mut().refresh_project(deadline) {
            Ok(()) => Ok(entry.into_mut()),
            Err(Error::TimedOut) => Err(Error::OpeningTimedOut { path }),
            Err(error) => {
                if entry.get().opening.is_some() {
                    entry.remove();
                }
                Err(error)
            }
        }
    }
}

impl Binary {
    pub fn open(path: &Path) -> Result<Self> {
        Self::open_with(path, &OpenOptions::default())
    }

    /// Opens a binary with a mapping, signature databases, annotations or a cache of its own.
    pub fn open_with(path: &Path, options: &OpenOptions) -> Result<Self> {
        Self::open_source(canonicalize(path)?.into(), options)
    }

    /// Opens a binary held in memory. No file is read or written but those `options` name;
    /// `name` stands for the binary in messages.
    pub fn from_bytes(
        name: impl Into<PathBuf>,
        bytes: Vec<u8>,
        options: &OpenOptions,
    ) -> Result<Self> {
        let source = Source::Memory {
            name: name.into(),
            bytes: bytes.into(),
        };
        Self::open_source(source, options)
    }

    fn open_source(source: Source, options: &OpenOptions) -> Result<Self> {
        let mut binary = Self::load(source, None, options, None)?;
        binary.finish_opening(None)?;
        Ok(binary)
    }

    /// Loads the binary, with the project `held` where no file keeps one.
    /// [`Binary::finish_opening`] does the rest.
    pub(super) fn load(
        source: Source,
        mut project_digest: Option<String>,
        options: &OpenOptions,
        held: Option<Project>,
    ) -> Result<Self> {
        // Before the file is read, so that a later change is seen.
        let mut sources = cache::Sources::default();
        if let Some(path) = source.file() {
            sources.add(path);
        }
        let member = options.member.as_deref();
        let input = match options.raw {
            Some(_) => None,
            None => {
                let fallback = match (options.upx, &options.unpack) {
                    (true, _) => loader::packed::Fallback::Upx,
                    (false, Some(_)) => loader::packed::Fallback::Emulation,
                    (false, None) => loader::packed::Fallback::Refuse,
                };
                Some(loader::Input::read(
                    &source,
                    member,
                    fallback,
                    &crate::lift::scan,
                ))
            }
        };
        let (project_path, former_project) = match (&options.project, source.file()) {
            (Some(path), _) => (Some(path.clone()), None),
            (None, Some(path)) => {
                let slice = match &input {
                    Some(Ok(input)) => input.slice_name(options.arch),
                    _ => None,
                };
                let project = crate::project::member_path(path, member, slice.as_deref());
                let former = crate::project::passed_over(path, member, &project);
                (Some(project), former)
            }
            (None, None) => (None, None),
        };
        let project = match &project_path {
            Some(path) => crate::project::load_at(&source, path, &mut project_digest)?,
            None => held,
        };
        let requested_mapping = options.raw.clone();
        let options = options_with_project(options, project.as_ref())?;
        for file in &options.signatures.files {
            sources.add(file);
        }
        let files = InputFiles {
            source: &source,
            project_path: project_path.as_deref(),
            project: project.as_ref(),
        };
        let Loaded {
            mut program,
            cache,
            reused,
        } = load_program(&files, input, &options)?;
        if let Some(debug) = &program.image().debug_path {
            sources.add(debug);
        }
        let unpacking = unpack(&mut program, &options)?;
        Ok(Self {
            opening: Some(Opening {
                stage: if reused {
                    Stage::Signatures
                } else {
                    Stage::Main
                },
                reused,
                cache,
            }),
            reopened: None,
            cache: None,
            sources,
            source,
            project,
            project_path,
            former_project,
            project_digest,
            printing: Printing {
                string_decoding: true,
                instruction_addresses: false,
            },
            symbols: OnceLock::new(),
            data_ranges: Vec::new(),
            program,
            unpacking,
            options,
            requested_mapping,
            signature_database: Database::new(Vec::new()),
            symbolic_identifications: OnceLock::new(),
            derived: Derived::default(),
        })
    }

    /// Does what is left to do after loading. A stage the deadline interrupts is left
    /// out, and the next call goes on with it.
    fn finish_opening(&mut self, deadline: Option<Instant>) -> Result<()> {
        let Some(opening) = &mut self.opening else {
            return Ok(());
        };
        passed(deadline)?;
        if opening.stage == Stage::Main {
            crate::analysis::name_main(&mut self.program);
            opening.stage = Stage::Cases;
        }
        if opening.stage == Stage::Cases {
            crate::analysis::absorb_jump_table_cases(&mut self.program, deadline)?;
            if let Some(project) = &self.project {
                project.classify(self.program.image_mut())?;
            }
            opening.stage = Stage::Signatures;
        }
        passed(deadline)?;
        let reused = opening.reused;
        let signatures = &self.options.signatures;
        let isa = self.program.image().isa;
        if !signatures.files.is_empty() {
            let database = selected_database(signatures, isa)?;
            if !reused {
                let signatures = Signatures::of(&database, isa);
                self.apply_signatures(&signatures, deadline, MatchScope::All)?;
            }
            self.signature_database = database;
        } else if !reused
            && signatures.defaults
            && sigs::has_unnamed_candidates(self.program.image())
        {
            self.apply_signatures(&Signatures::bundled(isa), deadline, MatchScope::Unnamed)?;
        }
        self.symbols = OnceLock::new();
        self.data_ranges = render::data_ranges(self.program.image());
        self.cache = self.opening.take().and_then(|opening| opening.cache);
        if let Some(cache) = &mut self.cache
            && !reused
        {
            cache.write(&self.program, self.derived.navigation.as_ref(), None, None);
        }
        Ok(())
    }

    /// Finishes opening, and follows a change of the project file.
    pub(crate) fn refresh_project(&mut self, deadline: Option<Instant>) -> Result<()> {
        self.finish_opening(deadline)?;
        let Some(project_path) = &self.project_path else {
            return Ok(());
        };
        if self.project.is_none()
            && matches!(std::fs::symlink_metadata(project_path), Err(error) if error.kind() == std::io::ErrorKind::NotFound)
        {
            return Ok(());
        }
        let current =
            crate::project::load_at(&self.source, project_path, &mut self.project_digest)?;
        self.replace_project(current, deadline)
    }

    /// Takes the annotations `current` for those before. What does not follow from them stays;
    /// where they mark code or data otherwise, the binary is opened again.
    pub(super) fn replace_project(
        &mut self,
        current: Option<Project>,
        deadline: Option<Instant>,
    ) -> Result<()> {
        if current == self.project {
            return Ok(());
        }
        let classifications = |project: &Option<Project>| -> Vec<Annotation> {
            let found = project.as_ref().map(Project::classifications);
            found.unwrap_or_default().into_iter().cloned().collect()
        };
        let options = OpenOptions {
            raw: self.requested_mapping.clone(),
            ..self.options.clone()
        };
        if classifications(&current) == classifications(&self.project)
            && options_with_project(&options, current.as_ref())? == self.options
        {
            let names = |project: &Option<Project>| -> Vec<Annotation> {
                let names = project.iter().flat_map(Project::structure_names);
                names.cloned().collect()
            };
            if names(&current) != names(&self.project) {
                self.derived.shared_analyses.clear();
                self.derived.given = None;
            }
            self.project = current;
            self.derived.prepared = OnceLock::new();
            self.derived.declared_signatures = None;
            self.derived.similarity = None;
            self.derived.unsettled.clear();
            return Ok(());
        }
        let mut binary = match self.reopened.take() {
            Some(binary) if binary.project == current => binary,
            _ => {
                passed(deadline)?;
                Box::new(Self::load(
                    self.source.clone(),
                    self.project_digest.clone(),
                    &options,
                    current,
                )?)
            }
        };
        if let Err(error) = binary.finish_opening(deadline) {
            self.reopened = Some(binary);
            return Err(error);
        }
        binary.printing = self.printing;
        self.cache = None;
        *self = *binary;
        Ok(())
    }
}

/// What opening a loaded file still has to do.
pub(super) struct Opening {
    stage: Stage,
    /// Whether the cache gave the functions, with all their names.
    reused: bool,
    cache: Option<cache::Cache>,
}

#[derive(PartialEq, Eq)]
enum Stage {
    /// Finding `main`.
    Main,
    /// Dropping the functions that are cases of a jump table.
    Cases,
    /// Naming functions by signature.
    Signatures,
}

/// The options to load with: those asked for, with the raw mapping the
/// project file records. A different mapping asked for is an error, and so
/// is unpacking a raw image.
fn options_with_project(options: &OpenOptions, project: Option<&Project>) -> Result<OpenOptions> {
    let mut options = options.clone();
    if let Some(raw) = project.and_then(|project| project.raw.as_ref()) {
        if options
            .raw
            .as_ref()
            .is_some_and(|requested| requested != raw)
        {
            return Err(Error::Raw(
                "mapping differs from the project file; select a different project".to_owned(),
            ));
        }
        options.raw = Some(raw.clone());
    }
    if options.raw.is_some() && options.unpack.is_some() {
        return Err(Error::Emulation(
            "emulation based unpacking requires an ELF image".to_owned(),
        ));
    }
    Ok(options)
}

struct InputFiles<'a> {
    source: &'a Source,
    project_path: Option<&'a Path>,
    project: Option<&'a Project>,
}

struct Loaded {
    program: Program,
    cache: Option<cache::Cache>,
    reused: bool,
}

/// Loads the image, restoring what an earlier load saved in the cache when
/// the input is unchanged. The cache is not consulted when unpacking by
/// emulation is asked for.
fn load_program(
    files: &InputFiles,
    input: Option<Result<loader::Input>>,
    options: &OpenOptions,
) -> Result<Loaded> {
    if options.unpack.is_none() {
        cache::check_location(files.source, options)?;
    }
    let mut cache = None;
    let mut reused = false;
    let restore = |image: &mut loader::Image| {
        if options.unpack.is_some() {
            return false;
        }
        cache = cache::Cache::new(
            files.source,
            files.project_path,
            image.debug_path.as_deref(),
            || cache::image_source_digest(image, &options.signatures),
            options,
            files.project,
        );
        reused = cache
            .as_mut()
            .is_some_and(|cache| cache.restore_image(image));
        reused
    };
    let scan = &crate::lift::scan;
    let image = match input {
        Some(input) if options.raw.is_none() => {
            loader::load_input(files.source, input?, options.arch, scan, restore)?
        }
        _ => loader::load(
            files.source,
            options.arch,
            options.member.as_deref(),
            options.raw.as_ref(),
            scan,
            restore,
        )?,
    };
    let facts = match &mut cache {
        Some(cache) if reused => cache.read_facts(),
        _ => None,
    };
    let program = Program::with_facts(image, facts.unwrap_or_default());
    Ok(Loaded {
        program,
        cache,
        reused,
    })
}

fn unpack(program: &mut Program, options: &OpenOptions) -> Result<Option<crate::unpack::Report>> {
    let Some(unpack) = &options.unpack else {
        return Ok(None);
    };
    let output = crate::unpack::run_image(program, unpack)?;
    if let Some(recovered) = output.image {
        *program = Program::new(loader::load_unpacked(
            program.image(),
            recovered,
            &crate::lift::scan,
        )?);
    }
    Ok(Some(output.report))
}

/// The signatures of the files the options name, after the bundled ones for the
/// instruction set where the options ask for those. An entry of a file that names no set
/// takes the file's name as its set.
fn selected_database(signatures: &SignatureOptions, isa: crate::target::Isa) -> Result<Database> {
    let mut database = if signatures.defaults {
        sigs::bundled(isa)
    } else {
        Database::new(Vec::new())
    };
    for path in &signatures.files {
        let mut extra = Database::load(path)?;
        let source = path
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned();
        for entry in &mut extra.entries {
            if entry.set.is_none() {
                entry.set = Some(source.clone());
            }
        }
        database.entries.extend(extra.entries);
        database.sources.extend(extra.sources);
    }
    Ok(database)
}
