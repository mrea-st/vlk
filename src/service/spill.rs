use rustc_hash::FxHashMap;
use std::path::PathBuf;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::analysis::Analysis;
use crate::error::{Error, LiftError, Result};

static NEXT: AtomicU64 = AtomicU64::new(0);

/// The analyses of one request kept out of memory until it renders them, each in a
/// file of a directory that goes when the request does.
pub(super) struct Spill {
    dir: PathBuf,
    stored: Mutex<FxHashMap<u64, Stored>>,
}

enum Stored {
    File(PathBuf),
    Failed(LiftError),
}

impl Spill {
    pub(super) fn new() -> Result<Self> {
        let dir = std::env::temp_dir().join(format!(
            "vlk-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        if let Err(source) = std::fs::create_dir(&dir) {
            return Err(Error::Io { path: dir, source });
        }
        Ok(Self {
            dir,
            stored: Mutex::new(FxHashMap::default()),
        })
    }

    pub(super) fn holds(&self, addr: u64) -> bool {
        self.stored.lock().expect("spill lock").contains_key(&addr)
    }

    pub(super) fn store(&self, addr: u64, analysis: &Result<Analysis, LiftError>) -> Result<()> {
        let stored = match analysis {
            Ok(analysis) => {
                let path = self.dir.join(format!("{addr:x}"));
                let written = postcard::to_stdvec(analysis)
                    .map_err(std::io::Error::other)
                    .and_then(|bytes| std::fs::write(&path, bytes));
                if let Err(source) = written {
                    return Err(Error::Io { path, source });
                }
                Stored::File(path)
            }
            Err(error) => Stored::Failed(error.clone()),
        };
        self.stored.lock().expect("spill lock").insert(addr, stored);
        Ok(())
    }

    /// The analysis stored for `addr`, or None for one not stored.
    pub(super) fn load(&self, addr: u64) -> Option<Result<Result<Analysis, LiftError>>> {
        let path = match self.stored.lock().expect("spill lock").get(&addr)? {
            Stored::File(path) => path.clone(),
            Stored::Failed(error) => return Some(Ok(Err(error.clone()))),
        };
        let read = std::fs::read(&path).and_then(|bytes| {
            postcard::from_bytes::<Analysis>(&bytes)
                .map_err(|error| std::io::Error::new(std::io::ErrorKind::InvalidData, error))
        });
        Some(match read {
            Ok(analysis) => Ok(Ok(analysis)),
            Err(source) => Err(Error::Io { path, source }),
        })
    }
}

impl Drop for Spill {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}
