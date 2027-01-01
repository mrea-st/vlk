use rustc_hash::FxHashMap;
use std::fs::File;
use std::io::Write;
use std::path::PathBuf;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

use super::cache::Analyses;
use crate::analysis::Analysis;
use crate::error::{Error, LiftError, Result};

/// How many bytes are copied at once.
const COPIED: u64 = 1 << 20;

/// Analyses kept out of memory until they are asked for, one after the other in a file.
pub(super) struct Spill {
    bytes: Bytes,
    stored: Mutex<FxHashMap<u64, Stored>>,
    /// Those an earlier process made.
    saved: Vec<Analyses>,
}

enum Bytes {
    /// Written and read by any number of threads at once, each at a place of its own.
    File {
        /// It is removed with this.
        path: PathBuf,
        file: File,
        length: AtomicU64,
    },
    Memory(Mutex<Vec<u8>>),
}

impl Bytes {
    /// In a new file, or in memory where none can be made.
    fn new() -> Self {
        // A browser has no files, and the standard library panics where it is asked for the
        // directory of temporary ones.
        let made = (!cfg!(target_family = "wasm")).then(|| {
            let stem = std::env::temp_dir().join("vlk");
            crate::replace::unused(stem.as_os_str(), |path| File::create_new(path))
        });
        match made {
            Some(Ok((path, file))) => Self::File {
                path,
                file,
                length: AtomicU64::new(0),
            },
            _ => Self::Memory(Mutex::default()),
        }
    }

    fn length(&self) -> u64 {
        match self {
            Self::File { length, .. } => length.load(Ordering::Relaxed),
            Self::Memory(bytes) => bytes.lock().expect("spill lock").len() as u64,
        }
    }

    /// Adds `bytes` at the end and gives where they start.
    fn append(&self, bytes: &[u8]) -> std::io::Result<u64> {
        match self {
            Self::File { file, length, .. } => {
                let start = length.fetch_add(bytes.len() as u64, Ordering::Relaxed);
                write_at(file, bytes, start)?;
                Ok(start)
            }
            Self::Memory(held) => {
                let mut held = held.lock().expect("spill lock");
                let start = held.len() as u64;
                held.extend(bytes);
                Ok(start)
            }
        }
    }

    fn read(&self, start: u64, len: usize) -> std::io::Result<Vec<u8>> {
        match self {
            Self::File { file, .. } => {
                let mut bytes = vec![0; len];
                read_at(file, &mut bytes, start)?;
                Ok(bytes)
            }
            Self::Memory(held) => {
                let held = held.lock().expect("spill lock");
                let start = start as usize;
                let bytes = held.get(start..start.saturating_add(len));
                bytes
                    .map(<[u8]>::to_vec)
                    .ok_or_else(|| std::io::ErrorKind::UnexpectedEof.into())
            }
        }
    }
}

#[cfg(unix)]
fn write_at(file: &File, bytes: &[u8], start: u64) -> std::io::Result<()> {
    std::os::unix::fs::FileExt::write_all_at(file, bytes, start)
}

#[cfg(unix)]
fn read_at(file: &File, bytes: &mut [u8], start: u64) -> std::io::Result<()> {
    std::os::unix::fs::FileExt::read_exact_at(file, bytes, start)
}

#[cfg(not(any(unix, windows)))]
fn write_at(_: &File, _: &[u8], _: u64) -> std::io::Result<()> {
    Err(std::io::ErrorKind::Unsupported.into())
}

#[cfg(not(any(unix, windows)))]
fn read_at(_: &File, _: &mut [u8], _: u64) -> std::io::Result<()> {
    Err(std::io::ErrorKind::Unsupported.into())
}

#[cfg(windows)]
fn write_at(file: &File, mut bytes: &[u8], mut start: u64) -> std::io::Result<()> {
    while !bytes.is_empty() {
        let written = std::os::windows::fs::FileExt::seek_write(file, bytes, start)?;
        if written == 0 {
            return Err(std::io::ErrorKind::WriteZero.into());
        }
        bytes = &bytes[written..];
        start += written as u64;
    }
    Ok(())
}

#[cfg(windows)]
fn read_at(file: &File, mut bytes: &mut [u8], mut start: u64) -> std::io::Result<()> {
    while !bytes.is_empty() {
        let read = std::os::windows::fs::FileExt::seek_read(file, bytes, start)?;
        if read == 0 {
            return Err(std::io::ErrorKind::UnexpectedEof.into());
        }
        bytes = &mut bytes[read..];
        start += read as u64;
    }
    Ok(())
}

#[derive(Clone)]
enum Stored {
    At { start: u64, len: usize },
    Failed(LiftError),
}

impl Spill {
    /// One in a new file, or in memory where none can be made.
    pub(super) fn new() -> Self {
        Self {
            bytes: Bytes::new(),
            stored: Mutex::default(),
            saved: Vec::new(),
        }
    }

    /// The same, where `saved` holds analyses already.
    pub(super) fn over(saved: Analyses) -> Self {
        let mut spill = Self::new();
        spill.add(saved);
        spill
    }

    pub(super) fn add(&mut self, saved: Analyses) {
        self.saved.push(saved);
    }

    /// Where in what [`Self::copy`] writes the analysis of each function made here is.
    pub(super) fn places(&self) -> Vec<(u64, u64, usize)> {
        let stored = self.stored.lock().expect("spill lock");
        let places = stored.iter().filter_map(|(addr, stored)| match stored {
            Stored::At { start, len } => Some((*addr, *start, *len)),
            Stored::Failed(_) => None,
        });
        places.collect()
    }

    /// The bytes [`Self::copy`] writes.
    pub(super) fn length(&self) -> u64 {
        self.bytes.length()
    }

    /// Writes every analysis made here to `to`.
    pub(super) fn copy(&self, to: &mut File) -> std::io::Result<()> {
        let length = self.length();
        for start in (0..length).step_by(COPIED as usize) {
            to.write_all(&self.read(start, COPIED.min(length - start) as usize)?)?;
        }
        Ok(())
    }

    pub(super) fn store(&self, addr: u64, analysis: &Result<Analysis, LiftError>) -> Result<()> {
        let stored = match analysis {
            Ok(analysis) => postcard::to_stdvec(analysis)
                .map_err(std::io::Error::other)
                .and_then(|bytes| self.append(&bytes))
                .map_err(|source| self.error(source))?,
            Err(error) => Stored::Failed(error.clone()),
        };
        self.stored.lock().expect("spill lock").insert(addr, stored);
        Ok(())
    }

    /// The analysis stored for `addr`, or None for one not stored or nested too deeply to be
    /// read back, which is made again.
    pub(super) fn load(&self, addr: u64) -> Option<Result<Result<Analysis, LiftError>>> {
        let stored = self.stored.lock().expect("spill lock").get(&addr).cloned();
        let Some(stored) = stored else {
            let analysis = self.saved.iter().find_map(|saved| saved.load(addr))?;
            return Some(Ok(Ok(analysis)));
        };
        let (start, len) = match stored {
            Stored::At { start, len } => (start, len),
            Stored::Failed(error) => return Some(Ok(Err(error))),
        };
        match self.read(start, len) {
            Ok(bytes) => postcard::from_bytes(&bytes).ok().map(|read| Ok(Ok(read))),
            Err(source) => Some(Err(self.error(source))),
        }
    }

    fn append(&self, bytes: &[u8]) -> std::io::Result<Stored> {
        let len = bytes.len();
        let start = self.bytes.append(bytes)?;
        Ok(Stored::At { start, len })
    }

    pub(super) fn read(&self, start: u64, len: usize) -> std::io::Result<Vec<u8>> {
        self.bytes.read(start, len)
    }

    fn error(&self, source: std::io::Error) -> Error {
        let path = match &self.bytes {
            Bytes::File { path, .. } => path.clone(),
            Bytes::Memory(_) => PathBuf::new(),
        };
        Error::Io { path, source }
    }
}

impl Drop for Spill {
    fn drop(&mut self) {
        if let Bytes::File { path, .. } = &self.bytes {
            let _ = std::fs::remove_file(path);
        }
    }
}
