use std::fs;
use std::ops::{Deref, Range};
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

#[cfg(target_os = "linux")]
use memmap2::Mmap;

use vlk_base::error::{Error, Result};

/// A part of a file's bytes, which its copies share.
#[derive(Debug, Clone)]
pub struct Bytes {
    storage: Storage,
    range: Range<usize>,
}

#[derive(Debug, Clone)]
enum Storage {
    #[cfg(target_os = "linux")]
    Mapped(Arc<Mmap>),
    #[expect(
        clippy::rc_buffer,
        reason = "a slice would take a second copy of the file to make"
    )]
    Owned(Arc<Vec<u8>>),
}

/// What a binary is read from.
#[derive(Debug, Clone)]
pub enum Source {
    File(PathBuf),
    /// Bytes under a name for messages, which is never looked up as a file.
    Memory {
        name: PathBuf,
        bytes: Bytes,
    },
}

impl From<PathBuf> for Source {
    fn from(path: PathBuf) -> Self {
        Self::File(path)
    }
}

impl From<&Path> for Source {
    fn from(path: &Path) -> Self {
        Self::File(path.to_owned())
    }
}

impl Source {
    /// The path of the file, or the name of the bytes.
    #[must_use]
    pub fn name(&self) -> &Path {
        match self {
            Self::File(path) | Self::Memory { name: path, .. } => path,
        }
    }

    /// The file, beside which others that belong to it may lie.
    #[must_use]
    pub fn file(&self) -> Option<&Path> {
        match self {
            Self::File(path) => Some(path),
            Self::Memory { .. } => None,
        }
    }

    pub fn read(&self) -> Result<Bytes> {
        match self {
            Self::File(path) => Bytes::read(path),
            Self::Memory { bytes, .. } => Ok(bytes.clone()),
        }
    }
}

impl From<Vec<u8>> for Bytes {
    fn from(bytes: Vec<u8>) -> Self {
        Self {
            range: 0..bytes.len(),
            storage: Storage::Owned(Arc::new(bytes)),
        }
    }
}

impl Bytes {
    pub fn read(path: &Path) -> Result<Self> {
        #[cfg(target_os = "linux")]
        if let Ok(map) = snapshot(path) {
            return Ok(Self {
                range: 0..map.len(),
                storage: Storage::Mapped(Arc::new(map)),
            });
        }
        match fs::read(path) {
            Ok(bytes) => Ok(Self::from(bytes)),
            Err(source) => Err(Error::Io {
                path: path.to_owned(),
                source,
            }),
        }
    }

    pub(super) fn slice(&self, offset: u64, len: usize) -> Option<Self> {
        let start = self
            .range
            .start
            .checked_add(usize::try_from(offset).ok()?)?;
        let end = start.checked_add(len)?;
        (end <= self.range.end).then(|| Self {
            storage: self.storage.clone(),
            range: start..end,
        })
    }

    pub(super) fn digest(&self) -> Digest {
        Digest {
            bytes: self.clone(),
            value: OnceLock::new(),
        }
    }

    pub(super) fn as_slice(&self) -> &[u8] {
        self
    }

    #[cfg(test)]
    pub(super) fn extend(&mut self, bytes: Vec<u8>) {
        *self = Self::from([self.as_slice(), &bytes].concat());
    }
}

/// The SHA-256 of a file, found when it is first asked for.
#[derive(Debug, Clone)]
pub struct Digest {
    bytes: Bytes,
    value: OnceLock<[u8; 32]>,
}

impl From<[u8; 32]> for Digest {
    fn from(value: [u8; 32]) -> Self {
        Self {
            bytes: Bytes::from(Vec::new()),
            value: value.into(),
        }
    }
}

impl Digest {
    #[must_use]
    pub fn get(&self) -> [u8; 32] {
        use sha2::Digest;
        *self
            .value
            .get_or_init(|| sha2::Sha256::digest(self.bytes.as_slice()).into())
    }
}

impl Deref for Bytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        match &self.storage {
            #[cfg(target_os = "linux")]
            Storage::Mapped(map) => &map[self.range.clone()],
            Storage::Owned(bytes) => &bytes[self.range.clone()],
        }
    }
}

/// What changes is a copy of the part alone, unless nothing else shares the bytes.
impl std::ops::DerefMut for Bytes {
    fn deref_mut(&mut self) -> &mut [u8] {
        let alone = match &self.storage {
            #[cfg(target_os = "linux")]
            Storage::Mapped(_) => false,
            Storage::Owned(bytes) => {
                self.range == (0..bytes.len()) && Arc::strong_count(bytes) == 1
            }
        };
        if !alone {
            *self = Self::from(self.to_vec());
        }
        match &mut self.storage {
            Storage::Owned(bytes) => Arc::make_mut(bytes).as_mut_slice(),
            #[cfg(target_os = "linux")]
            Storage::Mapped(_) => unreachable!("converted to owned bytes"),
        }
    }
}

#[cfg(target_os = "linux")]
fn snapshot(path: &Path) -> std::io::Result<Mmap> {
    use rustix::fs::{self, MemfdFlags, SealFlags};
    use std::fs::File;
    use std::io;

    let mut input = File::open(path)?;
    let descriptor =
        fs::memfd_create("vlk-input", MemfdFlags::CLOEXEC | MemfdFlags::ALLOW_SEALING)?;
    let mut snapshot = File::from(descriptor);
    if io::copy(&mut input, &mut snapshot)? == 0 {
        return Err(io::Error::new(io::ErrorKind::Unsupported, "empty input"));
    }
    fs::fcntl_add_seals(
        &snapshot,
        SealFlags::WRITE | SealFlags::GROW | SealFlags::SHRINK | SealFlags::SEAL,
    )?;
    // SAFETY: The sealed snapshot cannot be written or resized, including through
    // another descriptor. A safe file API cannot provide a borrowed mapped slice.
    unsafe { memmap2::MmapOptions::new().map(&snapshot) }
}

pub fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut text = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(text, "{byte:02x}").expect("writing to a string");
    }
    text
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(target_os = "linux")]
    #[test]
    fn mapped_snapshot_survives_input_truncation() {
        let path = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("target/mapped-input-test");
        fs::write(&path, b"original bytes").unwrap();
        let bytes = Bytes::read(&path).unwrap();
        assert!(matches!(bytes.storage, Storage::Mapped(_)));
        fs::write(&path, b"changed").unwrap();
        fs::remove_file(&path).unwrap();
        assert_eq!(&*bytes, b"original bytes");
        assert_eq!(&*bytes.slice(2, 6).unwrap(), b"iginal");
    }

    #[test]
    fn a_part_shares_the_bytes_until_it_is_written() {
        let whole = Bytes::from(b"original bytes".to_vec());
        let mut part = whole.slice(2, 6).unwrap();
        assert_eq!(part.as_ptr(), whole[2..].as_ptr());
        assert_eq!(&*part.slice(2, 4).unwrap(), b"inal");
        assert!(part.slice(2, 5).is_none());
        assert!(part.slice(u64::MAX, 1).is_none());
        part[0] = b'I';
        assert_eq!(&*part, b"Iginal");
        assert_eq!(&*whole, b"original bytes");
    }

    #[test]
    fn an_empty_file_reads_as_empty() {
        let path = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("target/empty-input-test");
        fs::write(&path, []).unwrap();
        let bytes = Bytes::read(&path).unwrap();
        fs::remove_file(&path).unwrap();
        assert!(bytes.is_empty());
    }
}
