use rustc_hash::FxHashMap;
use std::fs::File;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::PathBuf;
use std::sync::Mutex;

use crate::analysis::Analysis;
use crate::error::{Error, LiftError, Result};

/// The analyses of one request kept out of memory until it renders them, one after the
/// other in a file that goes when the request does.
pub(super) struct Spill {
    path: PathBuf,
    file: Mutex<File>,
    stored: Mutex<FxHashMap<u64, Stored>>,
}

#[derive(Clone)]
enum Stored {
    At { start: u64, len: usize },
    Failed(LiftError),
}

impl Spill {
    pub(super) fn new() -> Result<Self> {
        let stem = std::env::temp_dir().join("vlk");
        let (path, file) = crate::replace::unused(stem.as_os_str(), |path| File::create_new(path))
            .map_err(|source| Error::Io { path: stem, source })?;
        Ok(Self {
            path,
            file: Mutex::new(file),
            stored: Mutex::default(),
        })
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

    /// The analysis stored for `addr`, or None for one not stored.
    pub(super) fn load(&self, addr: u64) -> Option<Result<Result<Analysis, LiftError>>> {
        let stored = self.stored.lock().expect("spill lock").get(&addr)?.clone();
        let (start, len) = match stored {
            Stored::At { start, len } => (start, len),
            Stored::Failed(error) => return Some(Ok(Err(error))),
        };
        let read = self.read(start, len).and_then(|bytes| {
            postcard::from_bytes::<Analysis>(&bytes)
                .map_err(|error| std::io::Error::new(std::io::ErrorKind::InvalidData, error))
        });
        Some(read.map(Ok).map_err(|source| self.error(source)))
    }

    fn append(&self, bytes: &[u8]) -> std::io::Result<Stored> {
        let mut file = self.file.lock().expect("spill file lock");
        let start = file.seek(SeekFrom::End(0))?;
        file.write_all(bytes)?;
        let len = bytes.len();
        Ok(Stored::At { start, len })
    }

    fn read(&self, start: u64, len: usize) -> std::io::Result<Vec<u8>> {
        let mut bytes = vec![0; len];
        let mut file = self.file.lock().expect("spill file lock");
        file.seek(SeekFrom::Start(start))?;
        file.read_exact(&mut bytes)?;
        Ok(bytes)
    }

    fn error(&self, source: std::io::Error) -> Error {
        Error::Io {
            path: self.path.clone(),
            source,
        }
    }
}

impl Drop for Spill {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}
