use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

use serde::{Deserialize, Serialize, de::DeserializeOwned};

pub struct Cache {
    pub context: Option<String>,
    pub root: PathBuf,
}

#[derive(Serialize, Deserialize)]
pub struct Entry {
    pub input: String,
    pub output: String,
    pub checksum: u64,
}

pub fn hash(value: &str) -> u64 {
    let mut hash = DefaultHasher::new();
    value.hash(&mut hash);
    hash.finish()
}

pub fn compiler_identity() -> Option<String> {
    use std::os::unix::fs::PermissionsExt;
    let selected = super::compiler();
    let compiler = if selected.components().count() > 1 {
        Some(selected)
    } else {
        let Some(paths) = std::env::var_os("PATH") else {
            return None;
        };
        std::env::split_paths(&paths)
            .map(|path| path.join(&selected))
            .find(|path| {
                path.metadata().is_ok_and(|metadata| {
                    metadata.is_file() && metadata.permissions().mode() & 0o111 != 0
                })
            })
    };
    let Some(compiler) = compiler else {
        return None;
    };
    let Ok(compiler) = compiler.canonicalize() else {
        return None;
    };
    let Ok(version) = Command::new(&compiler).arg("--version").output() else {
        return None;
    };
    if !version.status.success() {
        return None;
    }
    Some(format!(
        "{compiler:?}\n{:?}\n{:?}\n{}\n{}",
        version.stdout,
        version.stderr,
        std::env::consts::OS,
        std::env::consts::ARCH
    ))
}

/// The sources that decide what the interpreter gives a function: itself,
/// the crates it is built on, and the harness that chooses the inputs.
const INTERPRETER: [&str; 8] = [
    "crates/eval/src",
    "crates/analysis/src/lift/pairs32",
    "crates/analysis/src/lift/pairs32.rs",
    "crates/ir/src",
    "crates/arch/src",
    "crates/types/src",
    "crates/base/src",
    "tests/support/execution",
];

pub const MAX_CACHE_BYTES: u64 = 1024 * 1024 * 1024;
pub const MAX_ENTRY_BYTES: usize = 16 * 1024 * 1024;

pub fn prune(root: &Path, limit: u64) {
    let Ok(entries) = std::fs::read_dir(root) else {
        return;
    };
    let mut files = Vec::new();
    let mut bytes = 0_u64;
    for entry in entries {
        let Ok(entry) = entry else { continue };
        let name = entry.file_name();
        let name = name.to_string_lossy();
        if name.len() != 16 || !name.bytes().all(|byte| byte.is_ascii_hexdigit()) {
            continue;
        }
        let Ok(metadata) = entry.metadata() else {
            continue;
        };
        if !metadata.is_file() {
            continue;
        }
        bytes = bytes.saturating_add(metadata.len());
        files.push((metadata.modified().ok(), entry.path(), metadata.len()));
    }
    files.sort();
    for (_, path, size) in files {
        if bytes <= limit {
            break;
        }
        if std::fs::remove_file(path).is_ok() {
            bytes = bytes.saturating_sub(size);
        }
    }
}

impl Cache {
    pub fn new(program: &str, inputs: &impl Serialize, compiler_args: &[&str]) -> Self {
        static COMPILER: OnceLock<Option<String>> = OnceLock::new();
        let context =
            if std::env::var_os("VLK_RECOMPILE_NO_CACHE").is_some_and(|value| value == "1") {
                None
            } else {
                COMPILER
                    .get_or_init(compiler_identity)
                    .as_ref()
                    .map(|compiler| {
                        serde_json::to_string(&(
                            program,
                            inputs,
                            compiler,
                            super::FLAGS,
                            super::LEVELS,
                            ["-fsyntax-only", "-ferror-limit=0", "-o"],
                            compiler_args,
                            [
                                "CPATH",
                                "C_INCLUDE_PATH",
                                "LIBRARY_PATH",
                                "COMPILER_PATH",
                                "SDKROOT",
                                "DEVELOPER_DIR",
                                "MACOSX_DEPLOYMENT_TARGET",
                                "CCC_OVERRIDE_OPTIONS",
                                "LD_LIBRARY_PATH",
                                "DYLD_LIBRARY_PATH",
                            ]
                            .map(|name| (name, format!("{:?}", std::env::var_os(name)))),
                            include_str!("mod.rs"),
                            include_str!("cache.rs"),
                        ))
                        .expect("serializable cache context")
                    })
            };
        let root = crate::common::root().join("target/recompile-cache");
        if context.is_some() {
            static PRUNED: OnceLock<()> = OnceLock::new();
            PRUNED.get_or_init(|| prune(&root, MAX_CACHE_BYTES));
        }
        Self { context, root }
    }

    pub fn expectations() -> Self {
        static SOURCE: OnceLock<u64> = OnceLock::new();
        let context =
            if std::env::var_os("VLK_RECOMPILE_NO_CACHE").is_some_and(|value| value == "1") {
                None
            } else {
                Some(format!(
                    "expectations {:016x}",
                    *SOURCE.get_or_init(|| {
                        let mut hasher = DefaultHasher::new();
                        for directory in INTERPRETER {
                            crate::common::hash_tree(
                                &crate::common::root().join(directory),
                                &mut hasher,
                            );
                        }
                        hasher.finish()
                    })
                ))
            };
        Self {
            context,
            root: crate::common::root().join("target/recompile-cache"),
        }
    }

    pub fn get_or_compute<T: Serialize + DeserializeOwned>(
        &self,
        stage: &str,
        input: &impl Serialize,
        compute: impl FnOnce() -> T,
    ) -> T {
        self.get_or_compute_if(stage, input, compute, |_| true)
    }

    pub fn get_or_compute_if<T: Serialize + DeserializeOwned>(
        &self,
        stage: &str,
        input: &impl Serialize,
        compute: impl FnOnce() -> T,
        cacheable: impl Fn(&T) -> bool,
    ) -> T {
        let Some(context) = &self.context else {
            return compute();
        };
        let input =
            serde_json::to_string(&(context, stage, input)).expect("serializable cache input");
        let path = self.root.join(format!("{:016x}", hash(&input)));
        if let Ok(bytes) = std::fs::read(&path)
            && let Ok(entry) = serde_json::from_slice::<Entry>(&bytes)
            && entry.input == input
            && entry.checksum == hash(&entry.output)
            && let Ok(output) = serde_json::from_str(&entry.output)
            && cacheable(&output)
        {
            return output;
        }
        let output = compute();
        if !cacheable(&output) {
            return output;
        }
        let text = serde_json::to_string(&output).expect("serializable cache output");
        let entry = Entry {
            input,
            checksum: hash(&text),
            output: text,
        };
        let bytes = serde_json::to_vec(&entry).expect("serializable cache entry");
        if bytes.len() > MAX_ENTRY_BYTES {
            return output;
        }
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let temporary = self.root.join(format!(
            ".{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        if std::fs::create_dir_all(&self.root).is_ok() {
            if std::fs::write(&temporary, bytes).is_ok() {
                let _ = std::fs::rename(&temporary, &path);
            }
            let _ = std::fs::remove_file(&temporary);
            // Eviction only removes complete entries; concurrent readers can recompute a miss.
            static WRITES: AtomicU64 = AtomicU64::new(0);
            if WRITES.fetch_add(1, Ordering::Relaxed).is_multiple_of(16) {
                prune(&self.root, MAX_CACHE_BYTES);
            }
        }
        output
    }
}
