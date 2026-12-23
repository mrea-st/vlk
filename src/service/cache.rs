//! Disposable whole-image analysis results, validated before use.

use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use super::OpenOptions;
use crate::analysis::shared_structures::Sharing;
use crate::loader::{ArmMode, Function, Image};
use crate::program::{Facts, Program};
use crate::project::Project;

const MAX_SIZE: u64 = 256 << 20;
/// Longer than any header line.
const MAX_HEADER: u64 = 4096;

/// Where the analysis of a binary is kept between processes.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Location {
    /// Whether to use `<binary>.vlk-cache`; false disables reads and writes.
    Enabled(bool),
    Path(PathBuf),
}

impl Location {
    /// What the command line and the servers use unless told otherwise: `VLK_CACHE`, a path
    /// or `off`, or else the file beside the binary.
    #[must_use]
    pub fn of_tools() -> Self {
        std::env::var_os("VLK_CACHE").map_or(Self::Enabled(true), |value| {
            if value == "off" {
                Self::Enabled(false)
            } else {
                Self::Path(value.into())
            }
        })
    }
}

/// The file the analysis of `binary` is kept in, if any.
fn location(binary: &Path, options: &OpenOptions) -> Option<PathBuf> {
    match &options.cache {
        None | Some(Location::Enabled(false)) => None,
        Some(Location::Path(path)) => Some(path.clone()),
        Some(Location::Enabled(true)) => {
            let mut name = binary.as_os_str().to_owned();
            name.push(".vlk-cache");
            Some(name.into())
        }
    }
}

/// Fails where saving the analysis would replace a file that holds something else.
pub(super) fn check_location(binary: &Path, options: &OpenOptions) -> crate::error::Result<()> {
    match location(binary, options) {
        Some(path) if holds_other(&path) => Err(crate::error::Error::Io {
            path,
            source: std::io::Error::new(std::io::ErrorKind::AlreadyExists, NOT_SAVED_HERE),
        }),
        _ => Ok(()),
    }
}

const NOT_SAVED_HERE: &str = "the file is no saved analysis and is not overwritten";

/// Whether a file is there that is not empty and does not begin as a saved analysis of this
/// or an earlier version.
fn holds_other(path: &Path) -> bool {
    if fs::metadata(path).is_err() {
        return false;
    }
    let mut start = Vec::new();
    let read = fs::File::open(path).and_then(|file| file.take(MAX_HEADER).read_to_end(&mut start));
    let begins = [b"{\"build\":\"".as_slice(), b"{\"format\":"]
        .iter()
        .any(|field| start.starts_with(field));
    let key = b"\",\"key\":\"";
    read.is_err()
        || !start.is_empty() && !(begins && start.windows(key.len()).any(|field| field == key))
}

/// The parts of the file, in the order they follow the header line.
#[derive(Clone, Copy)]
enum Part {
    /// What loading found in the input.
    Image,
    /// What the analysis filled in so far.
    Facts,
    Navigation,
    /// As JSON, whose reader limits how deep the types nest.
    Structures,
}

const PARTS: usize = 4;

/// The first line of the file. The build stands for the format as well.
#[derive(Serialize, Deserialize)]
struct Header {
    build: String,
    key: String,
    needs_defaults: bool,
    sections: [Option<Section>; PARTS],
}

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

#[derive(Serialize, Deserialize)]
struct SavedImage {
    entry: Option<u64>,
    classes: Option<Vec<crate::loader::classes::Class>>,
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
    unread: crate::loader::Unread,
    go: bool,
    go_argument_sizes: Option<BTreeMap<u64, u32>>,
}

impl SavedImage {
    fn capture(image: &Image) -> Self {
        Self {
            entry: image.entry,
            classes: image.classes.get().map(|classes| classes.to_vec()),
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
            unread: image.unread.clone(),
            go: image.go,
            go_argument_sizes: image
                .go_argument_sizes
                .get()
                .map(|sizes| sizes.iter().map(|(key, value)| (*key, *value)).collect()),
        }
    }

    /// Gives the image what loading would have found in the file.
    fn restore(self, image: &mut Image) {
        image.entry = self.entry;
        if let Some(classes) = self.classes {
            let _ = image.classes.set(classes.into());
        }
        image.functions = self.functions;
        image.arm_modes = self.arm_modes;
        image.fragments = self.fragments;
        image.objc_selectors = self.objc_selectors;
        image.imports = self.imports;
        image.import_addends = self.import_addends;
        image.qualified_imports = self.qualified_imports.into_iter().collect();
        image.landing_pads = self.landing_pads;
        image.exception_regions = self.exception_regions;
        image.exception_handlers = self.exception_handlers;
        image.unread = self.unread;
        image.go = self.go;
        // Loading reads these from Go's function table while it finds the
        // functions, which a restored image does not do again.
        if let Some(sizes) = self.go_argument_sizes {
            let _ = image.go_argument_sizes.set(sizes.into_iter().collect());
        }
    }
}

pub(super) struct Cache {
    pub(super) needs_defaults: bool,
    path: PathBuf,
    key: String,
    /// Why the file cannot be used; nothing is read or written then.
    warning: Option<String>,
    placed: [Option<Placed>; PARTS],
    /// How much had been found when the facts in the file were saved.
    found: Option<usize>,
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
        project: Option<&Project>,
    ) -> Option<Self> {
        let source_digest = source_digest?;
        let path = location(binary, options)?;
        // A cache must never replace an input, project, or signature database.
        let destination = resolved(&path);
        let is_debug_file = |file: &Path| resolved(file) == destination;
        let warning = if destination == resolved(project_path)
            || destination == binary
            || options
                .signatures
                .files
                .iter()
                .any(|file| resolved(file) == destination)
        {
            Some("destination is an input file; saving disabled".to_owned())
        } else if debug_path.is_some_and(is_debug_file) {
            Some("destination is a debug file; saving disabled".to_owned())
        } else {
            None
        };
        let key = analysis_key(source_digest, options, project)?;
        Some(Self {
            path,
            key,
            warning,
            placed: Default::default(),
            needs_defaults: false,
            found: None,
        })
    }

    /// Gives `image` what an earlier load found, where the file holds that.
    pub(super) fn restore_image(&mut self, image: &mut Image) -> bool {
        let Some(header) = self.read_header() else {
            return false;
        };
        let saved = self
            .section_bytes(Part::Image)
            .and_then(|bytes| serde_json::from_slice::<SavedImage>(&bytes).ok());
        let Some(saved) = saved else {
            self.placed = Default::default();
            return false;
        };
        self.needs_defaults = header.needs_defaults;
        saved.restore(image);
        true
    }

    /// What the analysis had found.
    pub(super) fn read_facts(&mut self) -> Option<Facts> {
        let bytes = self.section_bytes(Part::Facts)?;
        let facts = postcard::from_bytes::<Facts>(&bytes).ok()?;
        self.found = Some(facts.found());
        Some(facts)
    }

    fn read_header(&mut self) -> Option<Header> {
        if self.warning.is_some() {
            return None;
        }
        let file = fs::File::open(&self.path).ok()?;
        let mut line = Vec::new();
        BufReader::new(file.take(MAX_HEADER))
            .read_until(b'\n', &mut line)
            .ok()?;
        let header = serde_json::from_slice::<Header>(&line).ok()?;
        if header.build != env!("VLK_ANALYSIS_BUILD") || header.key != self.key {
            return None;
        }
        self.place(&header.sections, line.len() as u64);
        Some(header)
    }

    fn place(&mut self, sections: &[Option<Section>; PARTS], mut offset: u64) {
        for (placed, section) in self.placed.iter_mut().zip(sections) {
            *placed = section.clone().map(|section| {
                let length = section.length;
                let placed = Placed { section, offset };
                offset = offset.saturating_add(length);
                placed
            });
        }
    }

    fn section_bytes(&self, part: Part) -> Option<Vec<u8>> {
        let Placed { section, offset } = self.placed[part as usize].as_ref()?;
        let mut file = fs::File::open(&self.path).ok()?;
        if section.length > MAX_SIZE {
            return None;
        }
        file.seek(SeekFrom::Start(*offset)).ok()?;
        let mut bytes = Vec::new();
        file.take(section.length).read_to_end(&mut bytes).ok()?;
        (bytes.len() as u64 == section.length && digest(&bytes) == section.checksum)
            .then_some(bytes)
    }

    pub(super) fn read_navigation(&mut self) -> Option<crate::xrefs::Index> {
        let saved = self
            .section_bytes(Part::Navigation)
            .and_then(|bytes| postcard::from_bytes::<crate::xrefs::SavedIndex>(&bytes).ok());
        if saved.is_none() {
            self.placed[Part::Navigation as usize] = None;
        }
        saved.map(crate::xrefs::SavedIndex::restore)
    }

    pub(super) fn read_structures(&mut self) -> Option<Sharing> {
        let saved = self
            .section_bytes(Part::Structures)
            .and_then(|bytes| serde_json::from_slice::<Sharing>(&bytes).ok());
        if saved.is_none() {
            self.placed[Part::Structures as usize] = None;
        }
        saved
    }

    /// What stopped the analysis from being saved.
    pub(super) fn into_warning(self) -> Option<String> {
        self.warning
    }

    /// Saves what the file does not hold yet; the rest of it is copied.
    pub(super) fn write(
        &mut self,
        program: &Program,
        navigation: Option<&crate::xrefs::Index>,
        structures: Option<&Sharing>,
    ) {
        if self.warning.is_some() {
            return;
        }
        let found = Some(program.facts().found());
        let holds = |part: Part| self.placed[part as usize].is_some();
        let navigation = navigation.filter(|_| !holds(Part::Navigation));
        if holds(Part::Image) && self.found == found && navigation.is_none() && structures.is_none()
        {
            return;
        }
        let kept = |part: Part| self.section_bytes(part);
        let image = kept(Part::Image)
            .or_else(|| serde_json::to_vec(&SavedImage::capture(program.image())).ok());
        let facts = (self.found == found)
            .then(|| kept(Part::Facts))
            .flatten()
            .or_else(|| postcard::to_stdvec(program.facts()).ok());
        let navigation = match navigation {
            Some(index) => postcard::to_stdvec(&crate::xrefs::SavedIndex::capture(index)).ok(),
            None => kept(Part::Navigation),
        };
        let structures = match structures {
            Some(sharing) => serde_json::to_vec(sharing).ok(),
            None => kept(Part::Structures),
        };
        let parts = [image, facts, navigation, structures];
        let sections = std::array::from_fn(|part| {
            parts[part].as_ref().map(|bytes| Section {
                checksum: digest(bytes),
                length: bytes.len() as u64,
            })
        });
        let header = Header {
            build: env!("VLK_ANALYSIS_BUILD").to_owned(),
            key: self.key.clone(),
            needs_defaults: self.needs_defaults,
            sections,
        };
        let Ok(mut bytes) = serde_json::to_vec(&header) else {
            return;
        };
        bytes.push(b'\n');
        let offset = bytes.len() as u64;
        bytes.extend(parts.into_iter().flatten().flatten());
        if bytes.len() as u64 > MAX_SIZE {
            self.warning = Some(format!(
                "cannot save {}: the analysis takes more than {} MiB",
                self.path.display(),
                MAX_SIZE >> 20
            ));
            return;
        }
        if holds_other(&self.path) {
            self.warning = Some(format!("{}: {NOT_SAVED_HERE}", self.path.display()));
        } else if let Err(error) = crate::replace::file(&self.path, &bytes, false) {
            self.warning = Some(format!("cannot save {}: {error}", self.path.display()));
        } else {
            self.place(&header.sections, offset);
            self.found = found;
        }
    }
}

/// The files an analysis was made from, as they were before they were read.
#[derive(Default)]
pub(super) struct Sources(Vec<Source>);

struct Source {
    path: PathBuf,
    seen: Option<Seen>,
    /// The contents, where the size and time do not decide or did not once.
    digest: Option<[u8; 32]>,
}

#[derive(Clone, Copy)]
struct Seen {
    modified: std::time::SystemTime,
    length: u64,
    /// A file changed twice within one tick of a coarse file clock keeps its time, so one
    /// changed shortly before it was looked at is told by its contents.
    settled: bool,
}

const SETTLED: std::time::Duration = std::time::Duration::from_secs(3);

impl Sources {
    pub(super) fn add(&mut self, path: &Path) {
        let seen = Seen::look(path);
        let digest = seen
            .filter(|seen| !seen.settled)
            .and_then(|_| contents(path));
        self.0.push(Source {
            path: path.to_owned(),
            seen,
            digest,
        });
    }

    pub(super) fn unchanged(&mut self) -> bool {
        self.0.iter_mut().all(Source::unchanged)
    }
}

impl Source {
    fn unchanged(&mut self) -> bool {
        let now = Seen::look(&self.path);
        match (self.seen, now) {
            (None, None) => return true,
            (Some(before), Some(now))
                if before.settled
                    && (before.modified, before.length) == (now.modified, now.length) =>
            {
                return true;
            }
            _ => {}
        }
        if self.digest.is_none() || contents(&self.path) != self.digest {
            return false;
        }
        self.seen = now;
        true
    }
}

impl Seen {
    fn look(path: &Path) -> Option<Self> {
        let now = std::time::SystemTime::now();
        let metadata = fs::metadata(path).ok()?;
        let modified = metadata.modified().ok()?;
        metadata.is_file().then(|| Self {
            modified,
            length: metadata.len(),
            settled: modified
                .checked_add(SETTLED)
                .is_some_and(|settled| settled <= now),
        })
    }
}

fn contents(path: &Path) -> Option<[u8; 32]> {
    let mut content = Sha256::new();
    hash_file(&mut content, path).then(|| content.finalize().into())
}

/// What an analysis of the binary depends on: its contents and those of the
/// files it reads, the options it was opened with, and what the project classifies.
pub(super) fn analysis_key(
    source_digest: &str,
    options: &OpenOptions,
    project: Option<&Project>,
) -> Option<String> {
    let mut hash = Sha256::new();
    let settings = (
        &options.arch,
        &options.raw,
        &options.signatures,
        project.map(Project::classifications).unwrap_or_default(),
        std::env::consts::ARCH,
        std::env::consts::OS,
    );
    let settings = serde_json::to_vec(&settings).ok()?;
    hash.update(settings);
    if let Some(member) = &options.member {
        hash.update(b"member\0");
        hash.update(member.as_bytes());
    }
    hash.update(source_digest.as_bytes());
    Some(crate::loader::hex(&hash.finalize()))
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
            hash.update(contents(dependency)?);
        } else {
            hash.update(b"missing debug file");
        }
    }
    for file in &signatures.files {
        hash.update(contents(file)?);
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
