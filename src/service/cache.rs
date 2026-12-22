//! Disposable whole-image analysis results, validated before use.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use super::OpenOptions;
use crate::analysis::shared_structures::Sharing;
use crate::loader::{ArmMode, Function, Image, ParameterKinds, Summary};
use crate::program::pairs32::{CallEvidence, FloatReads};
use crate::program::{ImportArguments, Program, Undecided};

const FORMAT: u32 = 8;
const MAX_SIZE: u64 = 256 << 20;
static NEXT: AtomicU64 = AtomicU64::new(0);

/// Persistent cache selection. Omission uses `VLK_CACHE` or the binary sidecar.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Location {
    /// Whether to use the default sidecar; false disables reads and writes.
    Enabled(bool),
    Path(PathBuf),
}

#[derive(Serialize, Deserialize)]
struct Envelope {
    format: u32,
    version: String,
    build: String,
    key: String,
    checksum: String,
    payload: String,
    navigation: Option<Section>,
    structures: Option<Section>,
}

/// Bytes saved after the envelope line, in the order of its fields.
#[derive(Clone, PartialEq, Serialize, Deserialize)]
struct Section {
    checksum: String,
    length: u64,
}

#[derive(Clone)]
struct Placed {
    section: Section,
    offset: u64,
}

/// `ImportArguments`: the summaries, then the calls with what each is known to pass and
/// the registers it hands on.
#[derive(Serialize, Deserialize)]
struct SavedImports {
    shown: BTreeMap<u64, Summary>,
    undecided: BTreeMap<u64, (usize, Vec<u16>)>,
}

/// `CallEvidence`.
#[derive(Serialize, Deserialize)]
struct SavedCalls {
    pairs: u64,
    high_result: bool,
    sources: Vec<Vec<u64>>,
    singles: u8,
    doubles: u8,
    passed: Vec<(u64, u8)>,
    returned: Vec<(u64, u8)>,
}

impl SavedCalls {
    fn of(calls: &CallEvidence) -> Self {
        Self {
            pairs: calls.pairs,
            high_result: calls.high_result,
            sources: calls.sources.to_vec(),
            singles: calls.floats.singles,
            doubles: calls.floats.doubles,
            passed: calls.floats.passed.clone(),
            returned: calls.floats.returned.clone(),
        }
    }

    fn restored(self) -> CallEvidence {
        let mut sources = self.sources.into_iter();
        CallEvidence {
            pairs: self.pairs,
            high_result: self.high_result,
            sources: std::array::from_fn(|_| sources.next().unwrap_or_default()),
            floats: FloatReads {
                singles: self.singles,
                doubles: self.doubles,
                passed: self.passed,
                returned: self.returned,
            },
        }
    }
}

#[derive(Serialize, Deserialize)]
pub(crate) struct Saved {
    needs_defaults: bool,
    entry: Option<u64>,
    classes: Option<Vec<crate::loader::classes::Class>>,
    vtables: Option<BTreeSet<u64>>,
    functions: BTreeMap<u64, Function>,
    arm_modes: BTreeMap<u64, ArmMode>,
    fragments: BTreeMap<u64, u64>,
    objc_selectors: BTreeMap<u64, String>,
    imports: BTreeMap<u64, String>,
    import_addends: BTreeMap<u64, i64>,
    qualified_imports: BTreeMap<u64, String>,
    landing_pads: BTreeMap<u64, Vec<(u64, u64)>>,
    exception_regions: Vec<crate::loader::unwind::Region>,
    exception_handlers: Vec<crate::loader::seh::Handler>,
    go: bool,
    summaries: BTreeMap<u64, Summary>,
    parameter_kinds: BTreeMap<u64, ParameterKinds>,
    unkinded: BTreeMap<u64, Vec<u64>>,
    result_reads: BTreeMap<u64, bool>,
    further_results: Vec<(u64, u8, usize)>,
    branches_to: Option<BTreeMap<u64, Vec<u64>>>,
    addressed: Option<BTreeSet<u64>>,
    go_abi0: Option<BTreeSet<u64>>,
    go_argument_sizes: Option<BTreeMap<u64, u32>>,
    import_arguments: Option<SavedImports>,
    calls: BTreeMap<u64, Option<SavedCalls>>,
}

impl Saved {
    fn capture(program: &Program, needs_defaults: bool) -> Self {
        let image = &program.image;
        Self {
            needs_defaults,
            entry: image.entry,
            classes: image.classes.get().cloned(),
            vtables: image.functions.virtual_tables().points.get().cloned(),
            functions: image.functions.clone(),
            arm_modes: image.arm_modes.clone(),
            fragments: image.fragments.clone(),
            objc_selectors: image.objc_selectors.clone(),
            imports: image.imports.clone(),
            import_addends: image.import_addends.clone(),
            qualified_imports: image
                .qualified_imports
                .iter()
                .map(|(key, value)| (*key, value.clone()))
                .collect(),
            landing_pads: image.landing_pads.clone(),
            exception_regions: image.exception_regions.clone(),
            exception_handlers: image.exception_handlers.clone(),
            go: image.go,
            summaries: program
                .summaries
                .read()
                .expect("summaries lock")
                .iter()
                .map(|(key, value)| (*key, *value))
                .collect(),
            parameter_kinds: program
                .parameter_kinds
                .read()
                .expect("parameter kinds lock")
                .iter()
                .map(|(key, value)| (*key, *value))
                .collect(),
            unkinded: program
                .unkinded
                .lock()
                .expect("parameter kinds lock")
                .iter()
                .map(|(key, value)| (*key, value.clone()))
                .collect(),
            result_reads: program
                .result_reads
                .lock()
                .expect("result reads lock")
                .iter()
                .map(|(key, value)| (*key, *value))
                .collect(),
            further_results: {
                let mut results: Vec<(u64, u8, usize)> = program
                    .further_results
                    .lock()
                    .expect("further results lock")
                    .iter()
                    .map(|(&(addr, passes), &found)| (addr, passes, found))
                    .collect();
                results.sort_unstable();
                results
            },
            branches_to: program.branches_to.get().map(|branches| {
                branches
                    .iter()
                    .map(|(key, value)| (*key, value.clone()))
                    .collect()
            }),
            addressed: program
                .addressed
                .get()
                .map(|set| set.iter().copied().collect()),
            go_abi0: image.go_abi0.get().map(|set| set.iter().copied().collect()),
            go_argument_sizes: image
                .go_argument_sizes
                .get()
                .map(|sizes| sizes.iter().map(|(key, value)| (*key, *value)).collect()),
            import_arguments: program
                .import_arguments
                .get()
                .map(|arguments| SavedImports {
                    shown: arguments
                        .shown
                        .iter()
                        .map(|(key, value)| (*key, *value))
                        .collect(),
                    undecided: arguments
                        .undecided
                        .iter()
                        .map(|(key, call)| (*key, (call.known, call.handed.clone())))
                        .collect(),
                }),
            calls: program
                .word_pairs
                .callers
                .lock()
                .expect("caller evidence")
                .iter()
                .map(|(key, calls)| (*key, calls.as_deref().map(SavedCalls::of)))
                .collect(),
        }
    }

    /// Gives the image what loading would have found in the file. What
    /// the analysis had found stays here for `restore_analysis`.
    pub(crate) fn restore_image(&mut self, image: &mut Image) {
        image.entry = self.entry;
        if let Some(classes) = self.classes.take() {
            let _ = image.classes.set(classes);
        }
        image.functions = std::mem::take(&mut self.functions).into();
        if let Some(vtables) = self.vtables.take() {
            let _ = image.functions.virtual_tables().points.set(vtables);
        }
        image.arm_modes = std::mem::take(&mut self.arm_modes);
        image.fragments = std::mem::take(&mut self.fragments);
        image.objc_selectors = std::mem::take(&mut self.objc_selectors);
        image.imports = std::mem::take(&mut self.imports);
        image.import_addends = std::mem::take(&mut self.import_addends);
        image.qualified_imports = std::mem::take(&mut self.qualified_imports)
            .into_iter()
            .collect();
        image.landing_pads = std::mem::take(&mut self.landing_pads);
        image.exception_regions = std::mem::take(&mut self.exception_regions);
        image.exception_handlers = std::mem::take(&mut self.exception_handlers);
        image.go = self.go;
        if let Some(abi0) = self.go_abi0.take() {
            let _ = image.go_abi0.set(abi0.into_iter().collect());
        }
        // Loading reads these from Go's function table while it finds the
        // functions, which a restored image does not do again.
        if let Some(sizes) = self.go_argument_sizes.take() {
            let _ = image.go_argument_sizes.set(sizes.into_iter().collect());
        }
    }

    pub(crate) fn restore_analysis(self, program: &Program) {
        program
            .summaries
            .write()
            .expect("summaries lock")
            .extend(self.summaries);
        program
            .parameter_kinds
            .write()
            .expect("parameter kinds lock")
            .extend(self.parameter_kinds);
        program
            .unkinded
            .lock()
            .expect("parameter kinds lock")
            .extend(self.unkinded);
        program
            .result_reads
            .lock()
            .expect("result reads lock")
            .extend(self.result_reads);
        program
            .further_results
            .lock()
            .expect("further results lock")
            .extend(
                self.further_results
                    .into_iter()
                    .map(|(addr, passes, found)| ((addr, passes), found)),
            );
        if let Some(saved) = self.import_arguments {
            let _ = program.import_arguments.set(ImportArguments {
                shown: saved.shown.into_iter().collect(),
                undecided: saved
                    .undecided
                    .into_iter()
                    .map(|(at, (known, handed))| (at, Undecided { known, handed }))
                    .collect(),
            });
        }
        program
            .word_pairs
            .callers
            .lock()
            .expect("caller evidence")
            .extend(self.calls.into_iter().map(|(key, calls)| {
                (
                    key,
                    calls.map(|calls| std::sync::Arc::new(calls.restored())),
                )
            }));
        if let Some(branches) = self.branches_to {
            let _ = program.branches_to.set(branches.into_iter().collect());
        }
        if let Some(addressed) = self.addressed {
            let _ = program.addressed.set(addressed.into_iter().collect());
        }
    }
}

#[derive(PartialEq)]
struct Checksums {
    analysis: String,
    navigation: Option<Section>,
    structures: Option<Section>,
}

pub(super) struct Cache {
    pub(super) needs_defaults: bool,
    path: PathBuf,
    key: String,
    warned: bool,
    navigation: Option<Placed>,
    structures: Option<Placed>,
    written: Option<Checksums>,
}

fn digest(bytes: &[u8]) -> String {
    crate::loader::hex(&Sha256::digest(bytes))
}

fn hash_file(hash: &mut Sha256, path: &Path) -> bool {
    use std::io::Read;
    let Ok(mut file) = fs::File::open(path) else {
        return false;
    };
    let mut buffer = [0; 65536];
    loop {
        match file.read(&mut buffer) {
            Ok(0) => return true,
            Ok(size) => hash.update(&buffer[..size]),
            Err(_) => return false,
        }
    }
}

impl Cache {
    pub(super) fn new(
        binary: &Path,
        project_path: &Path,
        debug_path: Option<&Path>,
        source_digest: Option<&str>,
        options: &OpenOptions,
        signatures: &super::SignatureOptions,
        project: Option<&crate::project::Project>,
    ) -> Option<Self> {
        let Some(source_digest) = source_digest else {
            return None;
        };
        let selection = options.cache.clone().or_else(|| {
            std::env::var_os("VLK_CACHE").map(|value| {
                if value == "off" {
                    Location::Enabled(false)
                } else {
                    Location::Path(value.into())
                }
            })
        });
        let path = match selection {
            Some(Location::Enabled(false)) => return None,
            Some(Location::Path(path)) => path,
            _ => {
                let mut name = binary.as_os_str().to_owned();
                name.push(".vlk-cache");
                name.into()
            }
        };
        // A cache must never replace an input, project, or signature database.
        let destination = resolved(&path);
        if destination == resolved(project_path)
            || destination == binary
            || signatures
                .files
                .iter()
                .any(|file| resolved(file) == destination)
        {
            eprintln!("analysis cache: destination is an input file; saving disabled");
            return None;
        }
        if debug_path.is_some_and(|dependency| resolved(dependency) == destination) {
            eprintln!("analysis cache: destination is a debug file; saving disabled");
            return None;
        }
        let Some(key) = analysis_key(source_digest, options, signatures, project) else {
            return None;
        };
        Some(Self {
            path,
            key,
            warned: false,
            navigation: None,
            structures: None,
            needs_defaults: false,
            written: None,
        })
    }

    pub(super) fn read(&mut self) -> Option<Saved> {
        let Ok(metadata) = fs::metadata(&self.path) else {
            return None;
        };
        if metadata.len() > MAX_SIZE {
            return None;
        }
        let Ok(file) = fs::File::open(&self.path) else {
            return None;
        };
        let mut bytes = Vec::new();
        if BufReader::new(file.take(MAX_SIZE + 1))
            .read_until(b'\n', &mut bytes)
            .is_err()
            || bytes.len() as u64 > MAX_SIZE
        {
            return None;
        }
        let Ok(envelope) = serde_json::from_slice::<Envelope>(&bytes) else {
            return None;
        };
        if envelope.format != FORMAT
            || envelope.version != env!("CARGO_PKG_VERSION")
            || envelope.build != env!("VLK_ANALYSIS_BUILD")
            || envelope.key != self.key
            || digest(envelope.payload.as_bytes()) != envelope.checksum
        {
            return None;
        }
        let Ok(saved) = serde_json::from_str::<Saved>(&envelope.payload) else {
            return None;
        };
        self.needs_defaults = saved.needs_defaults;
        let checksums = Checksums {
            analysis: envelope.checksum,
            navigation: envelope.navigation,
            structures: envelope.structures,
        };
        self.place(&checksums, bytes.len() as u64);
        self.written = Some(checksums);
        Some(saved)
    }

    fn place(&mut self, checksums: &Checksums, offset: u64) {
        let navigation_end = offset
            + checksums
                .navigation
                .as_ref()
                .map_or(0, |section| section.length);
        self.navigation = checksums
            .navigation
            .clone()
            .map(|section| Placed { section, offset });
        self.structures = checksums.structures.clone().map(|section| Placed {
            section,
            offset: navigation_end,
        });
    }

    fn section_bytes(&self, placed: Option<&Placed>) -> Option<Vec<u8>> {
        let Some(Placed { section, offset }) = placed else {
            return None;
        };
        let Ok(mut file) = fs::File::open(&self.path) else {
            return None;
        };
        if section.length > MAX_SIZE || file.seek(SeekFrom::Start(*offset)).is_err() {
            return None;
        }
        let mut bytes = Vec::new();
        if file.take(section.length).read_to_end(&mut bytes).is_err()
            || bytes.len() as u64 != section.length
            || digest(&bytes) != section.checksum
        {
            return None;
        }
        Some(bytes)
    }

    pub(super) fn read_navigation(&mut self) -> Option<crate::xrefs::Index> {
        let result = self
            .section_bytes(self.navigation.as_ref())
            .and_then(|bytes| serde_json::from_slice::<crate::xrefs::SavedIndex>(&bytes).ok());
        if result.is_none() {
            self.navigation = None;
        }
        result.map(crate::xrefs::SavedIndex::restore)
    }

    pub(super) fn holds_structures(&self) -> bool {
        self.structures.is_some()
    }

    pub(super) fn read_structures(&mut self) -> Option<Sharing> {
        let result = self
            .section_bytes(self.structures.as_ref())
            .and_then(|bytes| serde_json::from_slice::<Sharing>(&bytes).ok());
        if result.is_none() {
            self.structures = None;
        }
        result
    }

    /// Saves the analysis with `navigation` and `structures`, or with those saved
    /// before where they are None.
    pub(super) fn write(
        &mut self,
        program: &Program,
        navigation: Option<&crate::xrefs::Index>,
        structures: Option<&Sharing>,
    ) {
        if self.warned {
            return;
        }
        let saved = Saved::capture(program, self.needs_defaults);
        let Ok(payload) = serde_json::to_string(&saved) else {
            return;
        };
        let checksum = digest(payload.as_bytes());
        let Ok(navigation_bytes) = navigation
            .map(|index| serde_json::to_vec(&crate::xrefs::SavedIndex::capture(index)))
            .transpose()
        else {
            return;
        };
        let Ok(structures_bytes) = structures.map(serde_json::to_vec).transpose() else {
            return;
        };
        let section =
            |placed: &Option<Placed>| placed.as_ref().map(|placed| placed.section.clone());
        if navigation_bytes.is_none()
            && structures_bytes.is_none()
            && self.written.as_ref()
                == Some(&Checksums {
                    analysis: checksum.clone(),
                    navigation: section(&self.navigation),
                    structures: section(&self.structures),
                })
        {
            return;
        }
        let navigation_bytes =
            navigation_bytes.or_else(|| self.section_bytes(self.navigation.as_ref()));
        let structures_bytes =
            structures_bytes.or_else(|| self.section_bytes(self.structures.as_ref()));
        let section = |bytes: &Option<Vec<u8>>| {
            bytes.as_ref().map(|bytes| Section {
                checksum: digest(bytes),
                length: bytes.len() as u64,
            })
        };
        let checksums = Checksums {
            analysis: checksum.clone(),
            navigation: section(&navigation_bytes),
            structures: section(&structures_bytes),
        };
        if self.written.as_ref() == Some(&checksums) {
            return;
        }
        let envelope = Envelope {
            format: FORMAT,
            version: env!("CARGO_PKG_VERSION").to_owned(),
            build: env!("VLK_ANALYSIS_BUILD").to_owned(),
            key: self.key.clone(),
            checksum,
            payload,
            navigation: checksums.navigation.clone(),
            structures: checksums.structures.clone(),
        };
        let Ok(mut bytes) = serde_json::to_vec(&envelope) else {
            return;
        };
        bytes.push(b'\n');
        let offset = bytes.len() as u64;
        bytes.extend(navigation_bytes.into_iter().flatten());
        bytes.extend(structures_bytes.into_iter().flatten());
        if bytes.len() as u64 > MAX_SIZE {
            return;
        }
        let mut name = self.path.as_os_str().to_owned();
        name.push(format!(
            ".{}.{}.tmp",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let temporary = PathBuf::from(name);
        let (result, created) = match fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temporary)
        {
            Ok(mut file) => (
                file.write_all(&bytes)
                    .and_then(|()| fs::rename(&temporary, &self.path)),
                true,
            ),
            Err(error) => (Err(error), false),
        };
        if let Err(error) = result {
            if created {
                let _ = fs::remove_file(&temporary);
            }
            eprintln!(
                "analysis cache: cannot save {}: {error}",
                self.path.display()
            );
            self.warned = true;
        } else {
            self.place(&checksums, offset);
            self.written = Some(checksums);
        }
    }
}

/// The size and modification time of every file the source digest reads,
/// for telling that none changed without reading them again.
pub(super) struct Stamp {
    /// When the files were looked at, before any of them was read.
    taken: std::time::SystemTime,
    files: Vec<(PathBuf, Option<(std::time::SystemTime, u64)>)>,
}

impl Stamp {
    /// A file changed twice within one tick of a coarse file clock keeps
    /// its time, so a time this close to when it was looked at is not
    /// trusted.
    const SETTLED: std::time::Duration = std::time::Duration::from_secs(3);

    /// Looks at the files. `taken` is when their contents were, or are
    /// about to be, read for the digest.
    pub(super) fn take(
        taken: std::time::SystemTime,
        binary: &Path,
        debug: Option<&Path>,
        signatures: &super::SignatureOptions,
    ) -> Self {
        let files = std::iter::once(binary)
            .chain(debug)
            .chain(signatures.files.iter().map(PathBuf::as_path))
            .map(|path| (path.to_owned(), Self::look(path)))
            .collect();
        Self { taken, files }
    }

    fn look(path: &Path) -> Option<(std::time::SystemTime, u64)> {
        let Ok(metadata) = fs::metadata(path) else {
            return None;
        };
        let Ok(modified) = metadata.modified() else {
            return None;
        };
        metadata.is_file().then_some((modified, metadata.len()))
    }

    pub(super) fn holds(&self) -> bool {
        self.files.iter().all(|(path, seen)| {
            Self::look(path) == *seen
                && seen.is_none_or(|(modified, _)| {
                    modified
                        .checked_add(Self::SETTLED)
                        .is_some_and(|settled| settled <= self.taken)
                })
        })
    }
}

/// What an analysis of the binary depends on: its contents and those of the
/// files it reads, the options it was opened with, and the project.
pub(super) fn analysis_key(
    source_digest: &str,
    options: &OpenOptions,
    signatures: &super::SignatureOptions,
    project: Option<&crate::project::Project>,
) -> Option<String> {
    let mut hash = Sha256::new();
    let settings = (
        &options.arch,
        &options.raw,
        signatures,
        project,
        std::env::consts::ARCH,
        std::env::consts::OS,
    );
    let Ok(settings) = serde_json::to_vec(&settings) else {
        return None;
    };
    hash.update(settings);
    if let Some(member) = &options.member {
        hash.update(b"member\0");
        hash.update(member.as_bytes());
    }
    hash.update(source_digest.as_bytes());
    Some(crate::loader::hex(&hash.finalize()))
}

pub(super) fn source_digest(binary: &Path, signatures: &super::SignatureOptions) -> Option<String> {
    let Ok(bytes) = fs::read(binary) else {
        return None;
    };
    let input_digest: [u8; 32] = Sha256::digest(&bytes).into();
    dependency_digest(
        input_digest,
        crate::loader::debug_path(binary, &bytes).as_deref(),
        signatures,
    )
}

pub(super) fn image_source_digest(
    image: &Image,
    signatures: &super::SignatureOptions,
) -> Option<String> {
    dependency_digest(image.input_digest, image.debug_path.as_deref(), signatures)
}

fn dependency_digest(
    input_digest: [u8; 32],
    debug_path: Option<&Path>,
    signatures: &super::SignatureOptions,
) -> Option<String> {
    let mut hash = Sha256::new();
    hash.update(input_digest);
    if let Some(dependency) = debug_path {
        if dependency.is_file() {
            let mut content = Sha256::new();
            if !hash_file(&mut content, dependency) {
                return None;
            }
            hash.update(content.finalize());
        } else {
            hash.update(b"missing debug file");
        }
    }
    for file in &signatures.files {
        let mut content = Sha256::new();
        if !hash_file(&mut content, file) {
            return None;
        }
        hash.update(content.finalize());
    }
    Some(crate::loader::hex(&hash.finalize()))
}

fn resolved(path: &Path) -> PathBuf {
    if let Ok(path) = fs::canonicalize(path) {
        return path;
    }
    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    match (fs::canonicalize(parent), path.file_name()) {
        (Ok(parent), Some(name)) => parent.join(name),
        _ => path.to_owned(),
    }
}

#[cfg(test)]
mod tests;
