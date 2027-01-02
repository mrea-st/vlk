use std::fs;
use std::ops::{Deref, Range};
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use vlk_base::error::{Error, Result};

/// A part of a file's bytes, which its copies share.
#[derive(Debug, Clone)]
pub struct Bytes {
    #[expect(
        clippy::rc_buffer,
        reason = "a slice would take a second copy of the file to make"
    )]
    whole: Arc<Vec<u8>>,
    range: Range<usize>,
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
            whole: Arc::new(bytes),
        }
    }
}

impl Bytes {
    pub fn read(path: &Path) -> Result<Self> {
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
            whole: Arc::clone(&self.whole),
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
        &self.whole[self.range.clone()]
    }
}

/// What changes is a copy of the part alone, unless nothing else shares the bytes.
impl std::ops::DerefMut for Bytes {
    fn deref_mut(&mut self) -> &mut [u8] {
        if self.range != (0..self.whole.len()) || Arc::strong_count(&self.whole) != 1 {
            *self = Self::from(self.to_vec());
        }
        Arc::make_mut(&mut self.whole).as_mut_slice()
    }
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().flat_map(|byte| digits(*byte)).collect()
}

/// The same with a space between the bytes.
pub fn spaced_hex(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(bytes.len() * 3);
    for byte in bytes {
        if !text.is_empty() {
            text.push(' ');
        }
        text.extend(digits(*byte));
    }
    text
}

fn digits(byte: u8) -> [char; 2] {
    [byte >> 4, byte & 15].map(|digit| char::from(b"0123456789abcdef"[usize::from(digit)]))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_bytes_outlive_a_change_of_the_file() {
        let path = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("target/changed-input-test");
        fs::write(&path, b"original bytes").unwrap();
        let bytes = Bytes::read(&path).unwrap();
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
