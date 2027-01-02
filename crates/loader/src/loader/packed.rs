mod elf;
#[cfg(any(target_os = "linux", target_os = "macos"))]
mod external;
mod filter;
mod format;
pub(super) use format::adler32;
mod lzma;
mod nrv;
mod pe;
#[cfg(test)]
mod tests;

use std::borrow::Cow;

use object::{Object, ObjectSection};
use serde::Serialize;

use vlk_base::error::{Error, Result};

const MAX_FILE_SIZE: u64 = 128 << 20;

#[derive(Debug)]
enum DecodeError {
    Invalid {
        offset: usize,
        cause: Cow<'static, str>,
    },
    Unsupported(String),
}

impl DecodeError {
    fn invalid(offset: usize, cause: impl Into<Cow<'static, str>>) -> Self {
        Self::Invalid {
            offset,
            cause: cause.into(),
        }
    }
}

fn decompress(input: &[u8], size: usize, method: u8) -> std::result::Result<Vec<u8>, DecodeError> {
    match method {
        14 => lzma::decode(input, size),
        _ => nrv::decode(input, size, method),
    }
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Report {
    pub packer: String,
    pub version: Option<String>,
    pub method: String,
}

/// Recognizes UPX identification and known header structures in ELF and PE images.
/// A match is only a detection candidate until decoding succeeds.
#[must_use]
pub fn detect(bytes: &[u8]) -> Option<Report> {
    let prefix = &bytes[..bytes.len().min(4096)];
    let magic = prefix.windows(4).any(|window| window == b"UPX!");
    let elf = bytes.starts_with(b"\x7fELF");
    let pe = bytes.starts_with(b"MZ");
    let mut version = None;
    if pe {
        for offset in memchr::memmem::find_iter(prefix, b"UPX!") {
            let Some(start) = offset.checked_sub(5) else {
                continue;
            };
            let text = &prefix[start..offset];
            if text[0].is_ascii_digit()
                && text[1] == b'.'
                && text[2].is_ascii_digit()
                && text[3].is_ascii_digit()
                && text[4] == 0
            {
                version = Some(String::from_utf8_lossy(&text[..4]).into_owned());
                break;
            }
        }
    }
    let sections = if pe {
        match object::File::parse(bytes) {
            Ok(file) => file
                .sections()
                .any(|section| matches!(section.name(), Ok("UPX0" | "UPX1" | "UPX2"))),
            Err(_) => false,
        }
    } else {
        false
    };
    let sectionless_elf = elf
        && magic
        && match object::File::parse(bytes) {
            Ok(file) => file.sections().next().is_none(),
            Err(_) => true,
        };
    if !(sectionless_elf
        || sections
        || version.is_some()
        || (elf && self::elf::recognizes(bytes))
        || (pe && self::pe::recognizes(bytes)))
    {
        return None;
    }
    // The banner contains the release string; the numeric pack header version
    // describes the format and is not a release number.
    for offset in memchr::memmem::find_iter(bytes, b"$Id: UPX ") {
        let rest = &bytes[offset + 9..];
        let length = rest
            .iter()
            .take(32)
            .take_while(|byte| byte.is_ascii_digit() || **byte == b'.')
            .count();
        if length != 0 && rest[0].is_ascii_digit() {
            version = Some(String::from_utf8_lossy(&rest[..length]).into_owned());
            break;
        }
    }
    Some(Report {
        packer: "UPX".to_owned(),
        version,
        method: "UPX decoder (pending)".to_owned(),
    })
}

/// What to do with a packed file that the built-in decoder does not recover.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fallback {
    Refuse,
    /// Let the `upx` program on PATH read the file, which is untrusted input to it.
    Upx,
    /// Load the file as it is, which emulation recovers or has recovered.
    Emulation,
}

/// Recovers the original file, or returns `None` where that is left to emulation.
pub(super) fn unpack(
    bytes: &[u8],
    report: &mut Report,
    fallback: Fallback,
) -> Result<Option<Vec<u8>>> {
    if bytes.len() as u64 > MAX_FILE_SIZE {
        return Err(Error::Packed("UPX input exceeds 128 MiB".to_owned()));
    }
    let decoded = if bytes.starts_with(b"\x7fELF") {
        elf::unpack(bytes)
    } else {
        pe::unpack(bytes)
    };
    let cause = match decoded {
        Ok(output) => {
            validate(bytes, &output)?;
            report.method = "built-in UPX (direct decoder)".to_owned();
            return Ok(Some(output));
        }
        Err(_) if fallback == Fallback::Emulation => return Ok(None),
        Err(DecodeError::Invalid { offset, cause }) => {
            return Err(Error::Packed(format!("at offset 0x{offset:x}: {cause}")));
        }
        Err(DecodeError::Unsupported(cause)) => cause,
    };
    if fallback == Fallback::Refuse {
        return Err(Error::Packed(format!(
            "unsupported built-in UPX variant ({cause}); the upx program on PATH may recover it: open the file with --upx, or with upx: true from a script or MCP"
        )));
    }
    report.method = "upx -d (direct decoder fallback)".to_owned();
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    let recovered = external::unpack(bytes);
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    let recovered: Result<_> = Err(Error::Packed(
        "bounded UPX decoding is currently supported on Linux and macOS only".to_owned(),
    ));
    match recovered {
        Ok(output) => Ok(Some(output)),
        Err(error) => Err(Error::Packed(format!(
            "unsupported built-in UPX variant ({cause}); external fallback failed: {error}"
        ))),
    }
}

fn validate(bytes: &[u8], recovered: &[u8]) -> Result<()> {
    let original = match object::FileKind::parse(bytes) {
        Ok(kind) => kind,
        Err(error) => {
            return Err(Error::Packed(format!(
                "invalid packed file header: {error}"
            )));
        }
    };
    let file = match object::File::parse(recovered) {
        Ok(file) => file,
        Err(error) => {
            return Err(Error::Packed(format!(
                "UPX output is not a complete executable: {error}"
            )));
        }
    };
    if object::FileKind::parse(recovered).ok() != Some(original)
        || (file.entry() == 0 && file.kind() != object::ObjectKind::Dynamic)
        || detect(recovered).is_some()
    {
        return Err(Error::Packed(
            "UPX output has no entry, changed format, or remains packed; no recovered image"
                .to_owned(),
        ));
    }
    Ok(())
}
