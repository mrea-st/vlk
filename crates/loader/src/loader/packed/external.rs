//! The `upx` program on PATH, bounded in time, memory and output.

use std::fs;
use std::os::unix::fs::DirBuilderExt;
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use super::{MAX_FILE_SIZE, validate};
use vlk_base::error::{Error, Result};

const TIME_LIMIT: Duration = Duration::from_secs(10);
const MEMORY_LIMIT_KIB: u64 = 512 << 10;
static NEXT_SEQUENCE: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn scratch() -> Result<Scratch> {
    for _ in 0..32 {
        let sequence = NEXT_SEQUENCE.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("vlk-unpack-{}-{sequence}", std::process::id()));
        let mut builder = fs::DirBuilder::new();
        builder.mode(0o700);
        match builder.create(&path) {
            Ok(()) => return Ok(Scratch(path)),
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => {
                return Err(Error::Packed(format!(
                    "cannot create temporary directory: {error}"
                )));
            }
        }
    }
    Err(Error::Packed(
        "cannot create a unique temporary directory".to_owned(),
    ))
}

struct Decoder(Child);

impl Drop for Decoder {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// A command that runs `program` with its time, memory and output limited.
fn limited(program: &str) -> Command {
    // Some shells count in 1,024 bytes, which allows twice as much.
    let blocks = MAX_FILE_SIZE / 512;
    let mut limits = format!("ulimit -c 0 && ulimit -t 5 && ulimit -f {blocks}");
    if cfg!(target_os = "linux") {
        limits += &format!(" && ulimit -v {MEMORY_LIMIT_KIB}");
    }
    let mut command = Command::new("sh");
    command.args(["-c", &format!("{limits} && exec \"$0\" \"$@\""), program]);
    command
}

/// The resident memory in KiB, which macOS has no limit for. None once the process has ended.
#[cfg(target_os = "macos")]
fn decoder_memory(child: &Child) -> Option<u64> {
    let mut ps = Command::new("ps");
    ps.args(["-o", "rss=", "-p", &child.id().to_string()]);
    let output = ps.output().ok()?;
    str::from_utf8(&output.stdout).ok()?.trim().parse().ok()
}

fn wait_decoder(child: &mut Decoder, time_limit: Duration) -> Result<()> {
    let start = Instant::now();
    loop {
        if start.elapsed() >= time_limit {
            return Err(Error::Packed(format!(
                "UPX decoder exceeded the {}-millisecond time limit; no recovered image",
                time_limit.as_millis()
            )));
        }
        match child.0.try_wait() {
            Ok(Some(status)) if status.success() => return Ok(()),
            // The shell did not find it.
            Ok(Some(status)) if status.code() == Some(127) => {
                return Err(Error::Packed(
                    "UPX detected; install upx on PATH to recover the executable".to_owned(),
                ));
            }
            Ok(Some(status)) => {
                return Err(Error::Packed(format!(
                    "UPX decoding failed ({status}); damaged, unsupported, or resource limit exceeded; no recovered image"
                )));
            }
            Ok(None) => {}
            Err(error) => {
                return Err(Error::Packed(format!(
                    "cannot wait for UPX decoder: {error}"
                )));
            }
        }
        #[cfg(target_os = "macos")]
        if decoder_memory(&child.0).is_some_and(|memory| memory > MEMORY_LIMIT_KIB) {
            return Err(Error::Packed(
                "UPX decoder exceeded 512 MiB resident memory; no recovered image".to_owned(),
            ));
        }
        std::thread::sleep(Duration::from_millis(1));
    }
}

pub(super) fn unpack(bytes: &[u8]) -> Result<Vec<u8>> {
    let scratch = scratch()?;
    let input = scratch.0.join("input");
    let output = scratch.0.join("output");
    if let Err(error) = fs::write(&input, bytes) {
        return Err(Error::Packed(format!(
            "cannot write decoder input: {error}"
        )));
    }
    let mut command = limited("upx");
    command.env_remove("UPX");
    command
        .args(["-qq", "-d", "-o"])
        .arg(&output)
        .arg(&input)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    let child = command.spawn().map_err(|error| {
        Error::Packed(format!(
            "UPX detected; cannot start bounded decoder: {error}"
        ))
    })?;
    let mut child = Decoder(child);
    wait_decoder(&mut child, TIME_LIMIT)?;
    let metadata = match fs::symlink_metadata(&output) {
        Ok(metadata) => metadata,
        Err(error) => {
            return Err(Error::Packed(format!(
                "UPX produced no recovered file: {error}"
            )));
        }
    };
    if !metadata.is_file() || metadata.len() == 0 || metadata.len() > MAX_FILE_SIZE {
        return Err(Error::Packed(
            "UPX output is empty or exceeds 128 MiB".to_owned(),
        ));
    }
    let recovered = match fs::read(&output) {
        Ok(bytes) => bytes,
        Err(error) => return Err(Error::Packed(format!("cannot read UPX output: {error}"))),
    };
    validate(bytes, &recovered)?;
    Ok(recovered)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_decoder_that_never_finishes_is_stopped_and_reaped() {
        let mut command = limited("sh");
        command.args(["-c", "while :; do :; done"]);
        let mut child = Decoder(command.spawn().unwrap());
        let start = Instant::now();
        let error = wait_decoder(&mut child, Duration::from_millis(20)).unwrap_err();
        assert!(error.to_string().contains("time limit"), "{error}");
        let pid = child.0.id();
        drop(child);
        assert!(start.elapsed() < Duration::from_secs(2));
        let mut left = Command::new("sh");
        left.args(["-c", &format!("kill -0 {pid}")]);
        assert!(!left.output().unwrap().status.success());
    }
    #[test]
    fn a_decoder_writes_no_more_than_its_limit() {
        let scratch = scratch().unwrap();
        let mut command = limited("dd");
        let output = scratch.0.join("output");
        command.args(["if=/dev/zero", "bs=1048576", "count=300"]);
        command.arg(format!("of={}", output.display()));
        command.stderr(Stdio::null());
        let mut child = Decoder(command.spawn().unwrap());
        assert!(wait_decoder(&mut child, TIME_LIMIT).is_err());
        assert!(fs::metadata(&output).unwrap().len() <= 2 * MAX_FILE_SIZE);
    }

    #[test]
    fn a_missing_decoder_is_named() {
        let mut child = Decoder(limited("no-such-decoder").spawn().unwrap());
        let error = wait_decoder(&mut child, TIME_LIMIT).unwrap_err();
        assert!(error.to_string().contains("install upx"), "{error}");
    }
}
