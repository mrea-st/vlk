use std::io::Read as _;
use std::path::Path;

use serde::{Deserialize, Serialize};

use vlk_base::error::{Error, Result};
use vlk_base::target::Isa;

mod bundled;
mod bytes;
mod signatures;
pub use bundled::bundled;
pub use bytes::build;
pub use bytes::{MatchScope, discover_arm32, has_unnamed_candidates, identify, image_entries};
pub use signatures::Signatures;
const VERSION: u32 = 4;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Entry {
    pub name: String,
    pub isa: Isa,
    pub size: u64,
    /// Normalized instruction bytes.
    pub bytes: Vec<u8>,
    /// Direct destination names in instruction order.
    #[serde(default)]
    pub calls: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub set: Option<String>,
    /// Exact bytes read through supported PC-relative constant loads, in instruction order.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub constants: Vec<Vec<u8>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Database {
    pub version: u32,
    pub entries: Vec<Entry>,
    /// Input file names and archive member names.
    #[serde(default)]
    pub sources: Vec<String>,
}

impl Database {
    /// Creates a database sorted by function name.
    #[must_use]
    pub fn new(mut entries: Vec<Entry>) -> Self {
        entries.sort_by(|a, b| a.name.cmp(&b.name));
        Self {
            version: VERSION,
            entries,
            sources: Vec::new(),
        }
    }

    /// Reads and validates a JSON or gzip-compressed JSON database.
    pub fn load(path: &Path) -> Result<Self> {
        let file_bytes = match std::fs::read(path) {
            Ok(data) => data,
            Err(source) => {
                return Err(Error::Io {
                    path: path.to_owned(),
                    source,
                });
            }
        };
        let mut decoded = Vec::new();
        let json_bytes = if file_bytes.starts_with(&[0x1f, 0x8b]) {
            let mut decoder = flate2::read::GzDecoder::new(file_bytes.as_slice());
            if let Err(source) = decoder.read_to_end(&mut decoded) {
                return Err(Error::Io {
                    path: path.to_owned(),
                    source,
                });
            }
            decoded.as_slice()
        } else {
            file_bytes.as_slice()
        };
        #[derive(Deserialize)]
        struct Header {
            #[serde(default)]
            version: serde_json::Value,
        }
        let header: Header = match serde_json::from_slice(json_bytes) {
            Ok(header) => header,
            Err(source) => {
                return Err(Error::SignatureFile {
                    path: path.to_owned(),
                    source,
                });
            }
        };
        let found = header.version.as_u64();
        if found != Some(u64::from(VERSION)) {
            return Err(Error::SignatureVersion {
                found,
                expected: VERSION,
            });
        }
        match serde_json::from_slice(json_bytes) {
            Ok(database) => Ok(database),
            Err(source) => Err(Error::SignatureFile {
                path: path.to_owned(),
                source,
            }),
        }
    }

    pub fn from_json(value: serde_json::Value) -> Result<Self> {
        let found = value.get("version").and_then(serde_json::Value::as_u64);
        if found != Some(u64::from(VERSION)) {
            return Err(Error::SignatureVersion {
                found,
                expected: VERSION,
            });
        }
        serde_json::from_value(value).map_err(Error::SignatureData)
    }
}
