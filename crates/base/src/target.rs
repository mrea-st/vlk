use std::fmt;

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Format {
    Elf,
    Pe,
    Coff,
    MachO,
    Wasm,
    Other,
    Raw,
}

impl fmt::Display for Format {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Format::Elf => "elf",
            Format::Pe => "pe",
            Format::Coff => "coff",
            Format::MachO => "macho",
            Format::Wasm => "wasm",
            Format::Other => "other",
            Format::Raw => "raw",
        })
    }
}

/// The floats a convention passes in float registers; the others go
/// as integers of their size.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, serde::Serialize, serde::Deserialize)]
pub enum FloatAbi {
    Soft,
    Single,
    #[default]
    Double,
}

impl FloatAbi {
    #[must_use]
    pub fn in_registers(self, bytes: u64) -> bool {
        match self {
            Self::Soft => false,
            Self::Single => bytes <= 4,
            Self::Double => bytes <= 8,
        }
    }
}

/// The format of a `long double` whose 16 bytes a call passes as one value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LongDouble {
    /// The 128-bit format of IEEE 754.
    Quad,
    /// The sum of two doubles, the larger first.
    Pair,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Isa {
    #[serde(rename = "x86_64")]
    X86_64,
    I386,
    AArch64,
    Arm32,
    RiscV32,
    RiscV64,
    Mips32,
    Mips64,
    PowerPc,
    PowerPc64,
    Wasm32,
    Unsupported,
}

impl fmt::Display for Isa {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Isa::X86_64 => "x86_64",
            Isa::I386 => "i386",
            Isa::AArch64 => "aarch64",
            Isa::Arm32 => "arm32",
            Isa::RiscV32 => "riscv32",
            Isa::RiscV64 => "riscv64",
            Isa::Mips32 => "mips32",
            Isa::Mips64 => "mips64",
            Isa::PowerPc => "powerpc",
            Isa::PowerPc64 => "powerpc64",
            Isa::Wasm32 => "wasm32",
            Isa::Unsupported => "unsupported",
        })
    }
}

impl Isa {
    /// Whether the instruction set is MIPS of either register width.
    #[must_use]
    pub fn mips(self) -> bool {
        matches!(self, Isa::Mips32 | Isa::Mips64)
    }

    /// Whether the instruction set is `PowerPC` of either register width.
    #[must_use]
    pub fn powerpc(self) -> bool {
        matches!(self, Isa::PowerPc | Isa::PowerPc64)
    }
}
