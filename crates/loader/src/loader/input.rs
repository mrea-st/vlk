//! Explicit mapping of headerless code into the analysis address space.

use std::path::Path;

use serde::{Deserialize, Serialize};

use super::{ArmMode, Image, NameSource, bytes, discover, upsert};
use vlk_base::error::{Error, Result};
use vlk_base::target::{Format, Isa};

/// The instruction set of headerless code.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(feature = "clap", derive(clap::ValueEnum))]
pub enum RawArchitecture {
    /// 64-bit x86, using the System V calling convention.
    #[serde(rename = "x86_64")]
    #[cfg_attr(feature = "clap", value(name = "x86_64", alias = "x86-64"))]
    X86_64,
    /// 32-bit x86, using cdecl.
    #[serde(rename = "i386")]
    #[cfg_attr(feature = "clap", value(name = "i386", alias = "x86-32"))]
    I386,
    /// `AArch64`, using AAPCS64.
    #[serde(rename = "aarch64")]
    Aarch64,
    /// A32 instructions, using AAPCS32.
    #[serde(rename = "arm32")]
    Arm32,
    /// T32 instructions, using AAPCS32.
    #[serde(rename = "thumb")]
    Thumb,
    /// 64-bit RISC-V (RV64GC), using the LP64D calling convention.
    #[serde(rename = "riscv64")]
    #[cfg_attr(feature = "clap", value(name = "riscv64"))]
    Riscv64,
    /// 32-bit RISC-V (RV32GC), using the ILP32D calling convention.
    #[serde(rename = "riscv32")]
    #[cfg_attr(feature = "clap", value(name = "riscv32"))]
    Riscv32,
    /// 32-bit little-endian MIPS (MIPS32 release 2), using the o32
    /// calling convention.
    #[serde(rename = "mips32")]
    #[cfg_attr(feature = "clap", value(name = "mips32"))]
    Mips32,
    /// 64-bit MIPS (MIPS64 release 2), using the n64 calling convention.
    #[serde(rename = "mips64")]
    #[cfg_attr(feature = "clap", value(name = "mips64"))]
    Mips64,
    /// 32-bit big-endian PowerPC, using the System V calling convention.
    #[serde(rename = "powerpc")]
    #[cfg_attr(feature = "clap", value(name = "powerpc"))]
    PowerPc,
    /// 64-bit PowerPC, using the ELF v2 calling convention.
    #[serde(rename = "powerpc64")]
    #[cfg_attr(feature = "clap", value(name = "powerpc64"))]
    PowerPc64,
}

/// Byte order requested for a raw image.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(feature = "clap", derive(clap::ValueEnum))]
#[serde(rename_all = "lowercase")]
pub enum ByteOrder {
    /// Least significant byte first.
    #[default]
    Little,
    /// Most significant byte first; for mips32, mips64 and powerpc64, and
    /// always for powerpc.
    Big,
}

/// Mapping and entry points for a headerless image.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct RawOptions {
    pub arch: RawArchitecture,
    /// Address of the first input byte. Use a string for full 64-bit precision.
    #[serde(
        serialize_with = "vlk_base::addr::serialize",
        deserialize_with = "deserialize_address"
    )]
    pub base: u64,
    /// Entry addresses; an empty list selects the base. Odd ARM addresses select Thumb.
    #[serde(
        default,
        serialize_with = "serialize_entries",
        deserialize_with = "deserialize_entries"
    )]
    pub entries: Vec<u64>,
    /// Data and instruction byte order; defaults to little endian.
    #[serde(default)]
    pub byte_order: ByteOrder,
}

fn serialize_entries<S: serde::Serializer>(
    entries: &[u64],
    serializer: S,
) -> std::result::Result<S::Ok, S::Error> {
    let entries: Vec<String> = entries
        .iter()
        .map(|entry| vlk_base::addr::format(*entry))
        .collect();
    entries.serialize(serializer)
}

fn deserialize_address<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> std::result::Result<u64, D::Error> {
    let word = vlk_base::addr::Word::deserialize(deserializer)?;
    word.value().map_err(serde::de::Error::custom)
}

impl RawArchitecture {
    fn isa(self) -> Isa {
        match self {
            RawArchitecture::X86_64 => Isa::X86_64,
            RawArchitecture::I386 => Isa::I386,
            RawArchitecture::Aarch64 => Isa::AArch64,
            RawArchitecture::Arm32 | RawArchitecture::Thumb => Isa::Arm32,
            RawArchitecture::Riscv64 => Isa::RiscV64,
            RawArchitecture::Riscv32 => Isa::RiscV32,
            RawArchitecture::Mips32 => Isa::Mips32,
            RawArchitecture::Mips64 => Isa::Mips64,
            RawArchitecture::PowerPc => Isa::PowerPc,
            RawArchitecture::PowerPc64 => Isa::PowerPc64,
        }
    }

    /// The number of bytes every instruction address is a multiple of.
    fn instruction_alignment(self) -> u64 {
        match self {
            RawArchitecture::Aarch64
            | RawArchitecture::Arm32
            | RawArchitecture::Mips32
            | RawArchitecture::Mips64
            | RawArchitecture::PowerPc
            | RawArchitecture::PowerPc64 => 4,
            RawArchitecture::Thumb | RawArchitecture::Riscv64 | RawArchitecture::Riscv32 => 2,
            RawArchitecture::X86_64 | RawArchitecture::I386 => 1,
        }
    }
}

fn deserialize_entries<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> std::result::Result<Vec<u64>, D::Error> {
    let words = Vec::<vlk_base::addr::Word>::deserialize(deserializer)?;
    words
        .into_iter()
        .map(|word| word.value().map_err(serde::de::Error::custom))
        .collect()
}

pub(super) fn load_raw(
    path: &Path,
    options: &RawOptions,
    scan: &dyn Fn(vlk_base::target::Isa) -> Option<&'static dyn super::Scan>,
    restore: impl FnOnce(&mut Image) -> bool,
) -> Result<Image> {
    if options.byte_order != ByteOrder::Little
        && !matches!(
            options.arch,
            RawArchitecture::Mips32
                | RawArchitecture::Mips64
                | RawArchitecture::PowerPc
                | RawArchitecture::PowerPc64
        )
    {
        return Err(Error::Raw(
            "big-endian code is supported for mips32, mips64, powerpc and powerpc64 only"
                .to_owned(),
        ));
    }
    let bytes = bytes::Bytes::read(path)?;
    if bytes.is_empty() {
        return Err(Error::Raw("the file is empty".to_owned()));
    }
    if object::FileKind::parse(bytes.as_slice()).is_ok() {
        return Err(Error::Raw(
            "the file has a recognized header; open it without raw options".to_owned(),
        ));
    }
    let isa = options.arch.isa();
    let Some(end) = options.base.checked_add(bytes.len() as u64) else {
        return Err(Error::Raw(
            "load address plus file size overflows".to_owned(),
        ));
    };
    if vlk_arch::arch::pointer_bytes(isa) == 4 && end > 1 << 32 {
        return Err(Error::Raw(
            "image exceeds the 32-bit address space".to_owned(),
        ));
    }
    let alignment = options.arch.instruction_alignment();
    if !options.base.is_multiple_of(alignment) {
        return Err(Error::Raw(format!(
            "load address must be aligned to {alignment} bytes"
        )));
    }
    let mut image = Image::code_image(isa, options.base, bytes);
    if options.byte_order == ByteOrder::Big || options.arch == RawArchitecture::PowerPc {
        image.byte_order = Some(object::Endianness::Big);
    }
    image.format = Format::Raw;
    image.stripped = true;
    image.sections[0].name = "raw".to_owned();
    if isa == Isa::Arm32 {
        image.arm_modes.insert(
            options.base,
            if options.arch == RawArchitecture::Thumb {
                ArmMode::Thumb
            } else {
                ArmMode::Arm
            },
        );
    }
    let entries = if options.entries.is_empty() {
        &[options.base][..]
    } else {
        &options.entries
    };
    let mut entry_modes = std::collections::BTreeMap::new();
    for &entry in entries {
        let address = image.code_address(entry);
        let thumb = isa == Isa::Arm32 && (entry & 1 != 0 || options.arch == RawArchitecture::Thumb);
        let alignment = if thumb { 2 } else { alignment };
        if !(options.base..end).contains(&address) || !address.is_multiple_of(alignment) {
            return Err(Error::Raw(format!(
                "entry 0x{entry:x} is outside the image or misaligned"
            )));
        }
        if isa == Isa::Arm32 {
            let mode = if thumb { ArmMode::Thumb } else { ArmMode::Arm };
            if entry_modes
                .insert(address, mode)
                .is_some_and(|previous| previous != mode)
            {
                return Err(Error::Raw(format!(
                    "conflicting ARM modes at entry 0x{address:x}"
                )));
            }
            image.arm_modes.insert(address, mode);
        }
        if image.entry.is_none() {
            image.entry = Some(address);
        }
        upsert(&mut image.functions, address, None, None, NameSource::Entry);
    }
    if restore(&mut image) {
        return Ok(image);
    }
    if let Some(scan) = scan(image.isa) {
        image.scan_prologues(scan);
    }
    discover::estimate_sizes(&image.sections, &mut image.functions);
    Ok(image)
}
