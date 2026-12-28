//! Selects bounded Mach-O slices before ordinary object loading.

use object::read::macho::{FatArch, MachOFatFile32, MachOFatFile64};
use serde::{Deserialize, Serialize};

use vlk_base::error::{Error, Result};

/// Architecture requested when opening a Mach-O file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Deserialize, Serialize)]
#[cfg_attr(feature = "clap", derive(clap::ValueEnum))]
#[serde(rename_all = "lowercase")]
pub enum Architecture {
    /// `AArch64`, including the arm64e subtype.
    Arm64,
    /// `AArch64` with pointer authentication.
    Arm64e,
    /// 64-bit x86.
    #[cfg_attr(feature = "clap", value(name = "x86_64"))]
    #[serde(rename = "x86_64")]
    X86_64,
}

/// The bits of a CPU subtype beside those that tell its capabilities.
const SUBTYPE: u32 = 0x00ff_ffff;

impl Architecture {
    fn matches(self, cpu: u32, subtype: u32) -> bool {
        match self {
            Self::Arm64 => object::macho::CpuType(cpu) == object::macho::CPU_TYPE_ARM64,
            Self::Arm64e => {
                object::macho::CpuType(cpu) == object::macho::CPU_TYPE_ARM64
                    && subtype & SUBTYPE == 2
            }
            Self::X86_64 => object::macho::CpuType(cpu) == object::macho::CPU_TYPE_X86_64,
        }
    }

    fn host() -> Option<Self> {
        match std::env::consts::ARCH {
            "aarch64" => Some(Self::Arm64),
            "x86_64" => Some(Self::X86_64),
            _ => None,
        }
    }
}

/// An available architecture and its byte range in a universal Mach-O file.
#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Slice {
    /// Architecture name, preserving the arm64e subtype.
    pub arch: String,
    pub cpu_type: u32,
    /// Mach-O CPU subtype, including capability bits.
    pub cpu_subtype: u32,
    pub offset: u64,
    pub size: u64,
}

fn slices<F: FatArch>(arches: &[F]) -> Vec<Slice> {
    let mut slices = Vec::new();
    for arch in arches {
        let cpu = arch.cputype();
        let subtype = arch.cpusubtype().0;
        let name = match cpu {
            object::macho::CPU_TYPE_ARM64 => match subtype & SUBTYPE {
                0 | 1 => "arm64".to_owned(),
                2 => "arm64e".to_owned(),
                other => format!("arm64-subtype-{other:#x}"),
            },
            object::macho::CPU_TYPE_X86_64 => "x86_64".to_owned(),
            _ => format!("cpu-{cpu:#x}-subtype-{subtype:#x}"),
        };
        let (offset, size) = arch.file_range();
        slices.push(Slice {
            arch: name,
            cpu_type: cpu.0,
            cpu_subtype: subtype,
            offset,
            size,
        });
    }
    slices
}

/// The architectures a universal file has code for; none for any other file.
fn available(bytes: &[u8]) -> Result<Option<Vec<Slice>>> {
    match object::FileKind::parse(bytes) {
        Ok(object::FileKind::MachOFat32) => match MachOFatFile32::parse(bytes) {
            Ok(file) => Ok(Some(slices(file.arches()))),
            Err(error) => Err(Error::Architecture(format!("invalid fat header: {error}"))),
        },
        Ok(object::FileKind::MachOFat64) => match MachOFatFile64::parse(bytes) {
            Ok(file) => Ok(Some(slices(file.arches()))),
            Err(error) => Err(Error::Architecture(format!(
                "invalid fat64 header: {error}"
            ))),
        },
        _ => Ok(None),
    }
}

/// The architectures of the universal file `bytes` that can be opened; none for any other
/// file.
pub fn architectures(bytes: &[u8]) -> Result<Vec<Architecture>> {
    let slices = available(bytes)?.unwrap_or_default();
    let known = [
        Architecture::Arm64,
        Architecture::Arm64e,
        Architecture::X86_64,
    ];
    let has = |known: &Architecture| {
        slices.iter().any(|slice| match known {
            Architecture::Arm64 => {
                known.matches(slice.cpu_type, slice.cpu_subtype)
                    && !Architecture::Arm64e.matches(slice.cpu_type, slice.cpu_subtype)
            }
            _ => known.matches(slice.cpu_type, slice.cpu_subtype),
        })
    };
    Ok(known.into_iter().filter(has).collect())
}

pub(super) fn select(
    bytes: &[u8],
    requested: Option<Architecture>,
) -> Result<(&[u8], Vec<Slice>, u64)> {
    let Some(available) = available(bytes)? else {
        if let Some(requested) = requested {
            use object::Object as _;
            let matches = match object::File::parse(bytes) {
                Ok(file) => match requested {
                    Architecture::Arm64 => file.architecture() == object::Architecture::Aarch64,
                    Architecture::X86_64 => file.architecture() == object::Architecture::X86_64,
                    Architecture::Arm64e => {
                        matches!(&file, object::File::MachO64(macho) if requested.matches(macho.macho_header().cputype.get(macho.endian()).0, macho.macho_header().cpusubtype.get(macho.endian()).0))
                    }
                },
                Err(_) => return Ok((bytes, Vec::new(), 0)),
            };
            if !matches {
                return Err(Error::Architecture(format!(
                    "requested {requested:?} does not match the input architecture"
                )));
            }
        }
        return Ok((bytes, Vec::new(), 0));
    };
    let names: Vec<&str> = available.iter().map(|slice| slice.arch.as_str()).collect();
    let error = |detail: String| {
        Error::Architecture(format!("{detail}; available slices: {}", names.join(", ")))
    };
    let only = || match architectures(bytes).as_deref() {
        Ok([only]) => Some(*only),
        _ => None,
    };
    let Some(wanted) = requested.or_else(Architecture::host).or_else(only) else {
        return Err(error(
            "host architecture is unsupported; select --arch explicitly".to_owned(),
        ));
    };
    // Plain code before code for a later subtype, which any ARM64 request takes.
    let Some(slice) = available
        .iter()
        .filter(|slice| wanted.matches(slice.cpu_type, slice.cpu_subtype))
        .min_by_key(|slice| wanted == Architecture::Arm64 && slice.cpu_subtype & SUBTYPE > 1)
    else {
        return Err(error(format!("no slice matching {wanted:?}")));
    };
    let range = usize::try_from(slice.offset)
        .ok()
        .zip(usize::try_from(slice.size).ok());
    let slice_bytes = range.and_then(|(offset, size)| {
        offset
            .checked_add(size)
            .and_then(|end| bytes.get(offset..end))
    });
    let Some(slice_bytes) = slice_bytes else {
        return Err(error(format!(
            "{} slice at {:#x} with size {:#x} is outside the file",
            slice.arch, slice.offset, slice.size
        )));
    };
    let header = match object::File::parse(slice_bytes) {
        Ok(object::File::MachO64(file)) => {
            let header = file.macho_header();
            (
                header.cputype.get(file.endian()).0,
                header.cpusubtype.get(file.endian()).0,
            )
        }
        Ok(object::File::MachO32(file)) => {
            let header = file.macho_header();
            (
                header.cputype.get(file.endian()).0,
                header.cpusubtype.get(file.endian()).0,
            )
        }
        Ok(_) => return Err(error("slice is not Mach-O".to_owned())),
        Err(cause) => return Err(error(format!("invalid {} slice: {cause}", slice.arch))),
    };
    if (header.0, header.1 & SUBTYPE) != (slice.cpu_type, slice.cpu_subtype & SUBTYPE) {
        return Err(error(
            "slice header disagrees with its architecture table".to_owned(),
        ));
    }
    let offset = slice.offset;
    Ok((slice_bytes, available, offset))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_universal_file_names_what_can_be_opened() {
        let file = |kinds: &[(u32, u32)]| {
            let mut bytes = 0xcafe_babe_u32.to_be_bytes().to_vec();
            bytes.extend((kinds.len() as u32).to_be_bytes());
            for (cpu, subtype) in kinds {
                for word in [*cpu, *subtype, 0x1000, 0, 12] {
                    bytes.extend(word.to_be_bytes());
                }
            }
            bytes
        };
        let arm64 = object::macho::CPU_TYPE_ARM64.0;
        let x86_64 = object::macho::CPU_TYPE_X86_64.0;
        let i386 = object::macho::CPU_TYPE_X86.0;
        let both = architectures(&file(&[(i386, 3), (x86_64, 3), (arm64, 0)])).unwrap();
        assert_eq!(both, [Architecture::Arm64, Architecture::X86_64]);
        let later = architectures(&file(&[(arm64, 0x8000_0002)])).unwrap();
        assert_eq!(later, [Architecture::Arm64e]);
        assert_eq!(architectures(b"\0asm\x01\0\0\0").unwrap(), []);
    }
}
