//! Disposable whole-image analysis results, validated before use.

use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use super::OpenOptions;
use super::spill::Spill;
use crate::analysis::Analysis;
use crate::analysis::shared_structures::Sharing;
use crate::loader::{self, ArmMode, Function, Image};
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
fn location(binary: &loader::Source, options: &OpenOptions) -> Option<PathBuf> {
    match &options.cache {
        None | Some(Location::Enabled(false)) => None,
        Some(Location::Path(path)) => Some(path.clone()),
        Some(Location::Enabled(true)) => {
            let mut name = binary.file()?.as_os_str().to_owned();
            name.push(".vlk-cache");
            Some(name.into())
        }
    }
}

/// Fails where saving the analysis would replace a file that holds something else.
pub(super) fn check_location(
    binary: &loader::Source,
    options: &OpenOptions,
) -> crate::error::Result<()> {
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
    /// Where the analysis of each function is in what follows the parts.
    Analyses,
}

const PARTS: usize = 5;

/// The first line of the file. The build stands for the format as well.
#[derive(Serialize, Deserialize)]
struct Header {
    build: String,
    key: String,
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

/// Bytes that lie outside of a [`super::Binary`].
pub trait Storage: Send + Sync {
    /// The `length` bytes from `start` on, if they are there.
    fn read(&self, start: u64, length: u64) -> Option<Vec<u8>>;
}

/// Analyses that a pass over functions made, each read only when asked for.
pub(super) struct Analyses {
    storage: Box<dyn Storage>,
    /// Where in it they begin.
    offset: u64,
    places: BTreeMap<u64, Place>,
}

#[derive(Serialize, Deserialize)]
struct Place {
    start: u64,
    length: u64,
    checksum: [u8; 32],
}

impl Analyses {
    /// Those that [`packed`] put into `storage`.
    pub(super) fn unpacked(storage: Box<dyn Storage>) -> Option<Self> {
        let length = u64::from_le_bytes(storage.read(0, 8)?.try_into().ok()?);
        Some(Self {
            places: postcard::from_bytes(&storage.read(8, length)?).ok()?,
            offset: length.checked_add(8)?,
            storage,
        })
    }

    /// The analysis of the function at `addr`, if the storage still holds it undamaged.
    pub(super) fn load(&self, addr: u64) -> Option<Analysis> {
        let place = self.places.get(&addr)?;
        let start = self.offset.checked_add(place.start)?;
        let bytes = self.storage.read(start, place.length)?;
        (Sha256::digest(&bytes)[..] == place.checksum)
            .then(|| postcard::from_bytes(&bytes).ok())
            .flatten()
    }
}

/// The analyses in `spill` as one run of bytes, for [`Analyses::unpacked`].
pub(super) fn packed(spill: &Spill) -> Option<Vec<u8>> {
    let (places, _) = saved_analyses(spill)?;
    let analyses = spill.read(0, spill.length().ok()?.try_into().ok()?).ok()?;
    let length = (places.len() as u64).to_le_bytes();
    Some([&length[..], &places, &analyses].concat())
}

struct File(PathBuf);

impl Storage for File {
    fn read(&self, start: u64, length: u64) -> Option<Vec<u8>> {
        read(&self.0, start, length)
    }
}

/// `length` bytes from `start` on in the file at `path`.
fn read(path: &Path, start: u64, length: u64) -> Option<Vec<u8>> {
    if length > MAX_SIZE {
        return None;
    }
    let mut file = fs::File::open(path).ok()?;
    file.seek(SeekFrom::Start(start)).ok()?;
    let mut bytes = Vec::new();
    file.take(length).read_to_end(&mut bytes).ok()?;
    (bytes.len() as u64 == length).then_some(bytes)
}

#[derive(Serialize, Deserialize)]
struct SavedImage {
    entry: Option<u64>,
    classes: Option<Vec<crate::loader::classes::Class>>,
    functions: BTreeMap<u64, Function>,
    arm_modes: BTreeMap<u64, ArmMode>,
    fragments: BTreeMap<u64, u64>,
    data_symbols: BTreeMap<u64, String>,
    objc_selectors: BTreeMap<u64, String>,
    objc_methods: Vec<crate::loader::Method>,
    imports: BTreeMap<u64, String>,
    import_addends: BTreeMap<u64, i64>,
    qualified_imports: BTreeMap<u64, String>,
    landing_pads: BTreeMap<u64, Vec<(u64, u64)>>,
    exception_regions: Vec<crate::loader::unwind::Region>,
    exception_handlers: Vec<crate::loader::seh::Handler>,
    unread: crate::loader::Unread,
    go: bool,
    go_argument_sizes: BTreeMap<u64, u32>,
}

impl SavedImage {
    fn capture(image: &Image) -> Self {
        Self {
            entry: image.entry,
            classes: image.classes.get().map(|classes| classes.to_vec()),
            functions: image.functions.clone(),
            arm_modes: image.arm_modes.clone(),
            fragments: image.fragments.clone(),
            data_symbols: image.data_symbols.clone(),
            objc_selectors: image.objc_selectors.clone(),
            objc_methods: image.objc_methods.clone(),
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
                .iter()
                .map(|(key, value)| (*key, *value))
                .collect(),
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
        image.data_symbols = self.data_symbols;
        image.objc_selectors = self.objc_selectors;
        image.objc_methods = self.objc_methods;
        image.imports = self.imports;
        image.import_addends = self.import_addends;
        image.qualified_imports = self.qualified_imports.into_iter().collect();
        image.landing_pads = self.landing_pads;
        image.exception_regions = self.exception_regions;
        image.exception_handlers = self.exception_handlers;
        image.unread = self.unread;
        image.go = self.go;
        image.go_argument_sizes = self.go_argument_sizes.into_iter().collect();
    }
}

pub(super) struct Cache {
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
        binary: &loader::Source,
        project_path: Option<&Path>,
        debug_path: Option<&Path>,
        source_digest: impl FnOnce() -> Option<String>,
        options: &OpenOptions,
        project: Option<&Project>,
    ) -> Option<Self> {
        let path = location(binary, options)?;
        // A cache must never replace an input, project, or signature database.
        let destination = resolved(&path);
        let is_destination = |file: &Path| resolved(file) == destination;
        let warning = if project_path.is_some_and(is_destination)
            || binary.file() == Some(&*destination)
            || options
                .signatures
                .files
                .iter()
                .any(|file| is_destination(file))
        {
            Some("destination is an input file; saving disabled".to_owned())
        } else if debug_path.is_some_and(is_destination) {
            Some("destination is a debug file; saving disabled".to_owned())
        } else {
            None
        };
        let key = analysis_key(&source_digest()?, options, project)?;
        Some(Self {
            path,
            key,
            warning,
            placed: Default::default(),
            found: None,
        })
    }

    /// Gives `image` what an earlier load found, where the file holds that.
    pub(super) fn restore_image(&mut self, image: &mut Image) -> bool {
        if self.read_header().is_none() {
            return false;
        }
        let saved = self
            .section_bytes(Part::Image)
            .and_then(|bytes| serde_json::from_slice::<SavedImage>(&bytes).ok());
        let Some(saved) = saved else {
            self.placed = Default::default();
            return false;
        };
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

    /// Finds the parts of the file, where it is of this build and key.
    fn read_header(&mut self) -> Option<()> {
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
        Some(())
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
        let bytes = read(&self.path, *offset, section.length)?;
        (digest(&bytes) == section.checksum).then_some(bytes)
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

    pub(super) fn read_analyses(&mut self) -> Option<Analyses> {
        let places = self
            .section_bytes(Part::Analyses)
            .and_then(|bytes| postcard::from_bytes(&bytes).ok());
        let Some(places) = places else {
            self.placed[Part::Analyses as usize] = None;
            return None;
        };
        Some(Analyses {
            storage: Box::new(File(self.path.clone())),
            offset: self.end()?,
            places,
        })
    }

    /// Where the parts end, the last of which tells where each analysis is.
    fn end(&self) -> Option<u64> {
        let last = self.placed[Part::Analyses as usize].as_ref()?;
        last.offset.checked_add(last.section.length)
    }

    /// The analyses the file holds, after the part that tells where each is.
    fn kept_analyses(&self) -> Option<(Vec<u8>, Following<'static>)> {
        let places = self.section_bytes(Part::Analyses)?;
        let mut file = fs::File::open(&self.path).ok()?;
        file.seek(SeekFrom::Start(self.end()?)).ok()?;
        Some((places, Following::Kept(file)))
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
        analyses: Option<&Spill>,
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
        let (places, mut analyses) = match analyses {
            Some(analyses) => saved_analyses(analyses),
            None => self.kept_analyses(),
        }
        .unzip();
        let mut parts = [image, facts, navigation, structures, places];
        let size = |parts: &[Option<Vec<u8>>]| -> u64 {
            parts.iter().flatten().map(|part| part.len() as u64).sum()
        };
        // They only save time, and are most of the file.
        let following = analyses.as_ref().map_or(Some(0), Following::length);
        if following.is_none_or(|following| size(&parts) + following + MAX_HEADER > MAX_SIZE) {
            parts[Part::Analyses as usize] = None;
            analyses = None;
        }
        let sections = std::array::from_fn(|part| {
            parts[part].as_ref().map(|bytes| Section {
                checksum: digest(bytes),
                length: bytes.len() as u64,
            })
        });
        let header = Header {
            build: env!("VLK_ANALYSIS_BUILD").to_owned(),
            key: self.key.clone(),
            sections,
        };
        let Ok(mut bytes) = serde_json::to_vec(&header) else {
            return;
        };
        bytes.push(b'\n');
        let offset = bytes.len() as u64;
        if offset + size(&parts) > MAX_SIZE {
            self.warning = Some(format!(
                "cannot save {}: the analysis takes more than {} MiB",
                self.path.display(),
                MAX_SIZE >> 20
            ));
            return;
        }
        let write = |file: &mut fs::File| {
            file.write_all(&bytes)?;
            for part in parts.iter().flatten() {
                file.write_all(part)?;
            }
            analyses.map_or(Ok(()), |analyses| analyses.copy(file))
        };
        if holds_other(&self.path) {
            self.warning = Some(format!("{}: {NOT_SAVED_HERE}", self.path.display()));
        } else if let Err(error) = crate::replace::file(&self.path, write, false) {
            self.warning = Some(format!("cannot save {}: {error}", self.path.display()));
        } else {
            self.place(&header.sections, offset);
            self.found = found;
        }
    }
}

/// The analyses in `spill`, ahead of them where each is.
fn saved_analyses(spill: &Spill) -> Option<(Vec<u8>, Following<'_>)> {
    let mut places: BTreeMap<u64, Place> = BTreeMap::new();
    for (addr, start, length) in spill.places() {
        let place = Place {
            start,
            length: length as u64,
            checksum: Sha256::digest(spill.read(start, length).ok()?).into(),
        };
        places.insert(addr, place);
    }
    Some((postcard::to_stdvec(&places).ok()?, Following::Made(spill)))
}

/// The analyses that follow the parts, copied without having them all in memory.
enum Following<'a> {
    Made(&'a Spill),
    /// Those of the file before, from where it stands on.
    Kept(fs::File),
}

impl Following<'_> {
    fn length(&self) -> Option<u64> {
        match self {
            Self::Made(spill) => spill.length().ok(),
            Self::Kept(file) => {
                let mut file = file;
                let start = file.stream_position().ok()?;
                file.metadata().ok()?.len().checked_sub(start)
            }
        }
    }

    fn copy(self, to: &mut fs::File) -> std::io::Result<()> {
        match self {
            Self::Made(spill) => spill.copy(to),
            Self::Kept(mut file) => std::io::copy(&mut file, to).map(|_| ()),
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
    dependency_digest(
        image.input_digest.get(),
        image.debug_path.as_deref(),
        signatures,
    )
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
