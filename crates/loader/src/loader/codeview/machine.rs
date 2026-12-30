//! What differs between the processors whose code `CodeView` describes.

use object::Architecture;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_types::types::Convention;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum Machine {
    X86,
    #[default]
    X64,
    Arm64,
}

/// What the place of a variable in memory is counted from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Base {
    /// The stack pointer once the prologue has run.
    Stack,
    /// The frame register.
    Frame,
    /// What the frame data of the function say.
    FrameData,
}

impl Machine {
    pub fn of(architecture: Architecture) -> Option<Self> {
        match architecture {
            Architecture::I386 => Some(Self::X86),
            Architecture::X86_64 => Some(Self::X64),
            Architecture::Aarch64 => Some(Self::Arm64),
            _ => None,
        }
    }

    /// The number that stands for the processor in the header of a file.
    pub fn number(self) -> u16 {
        match self {
            Self::X86 => 0x14c,
            Self::X64 => 0x8664,
            Self::Arm64 => 0xaa64,
        }
    }

    pub fn isa(self) -> Isa {
        match self {
            Self::X86 => Isa::I386,
            Self::X64 => Isa::X86_64,
            Self::Arm64 => Isa::AArch64,
        }
    }

    pub fn pointer_bytes(self) -> u8 {
        if self == Self::X86 { 4 } else { 8 }
    }

    /// The kind of a plain pointer in its own record, and in the number of a basic type.
    pub fn pointer_kinds(self) -> (u32, u32) {
        if self == Self::X86 {
            (10, 0x400)
        } else {
            (12, 0x600)
        }
    }

    /// The convention that `number` in the type of a function stands for.
    pub fn convention(self, number: u8) -> Option<Convention> {
        match (self, number) {
            (Self::X86, 0) => Some(Convention::Cdecl),
            (Self::X86, 4) => Some(Convention::Fastcall),
            (Self::X86, 7) => Some(Convention::Stdcall),
            (Self::X86, 11) => Some(Convention::Thiscall),
            (Self::X64, 0 | 4) => Some(Convention::Win64),
            (Self::Arm64, 0) => Some(Convention::WindowsArm64),
            _ => None,
        }
    }

    /// The conventions a structure can be passed by.
    pub fn conventions(self) -> &'static [Convention] {
        match self {
            Self::X86 => &[
                Convention::Cdecl,
                Convention::Stdcall,
                Convention::Fastcall,
                Convention::Thiscall,
            ],
            Self::X64 => &[Convention::SysV, Convention::Win64],
            Self::Arm64 => &[Convention::WindowsArm64],
        }
    }

    /// The register that holds a value, as the analysis counts them.
    pub fn register(self, number: u16) -> Option<RegisterIndex> {
        let number = RegisterIndex::from(number);
        match (self, number) {
            (Self::Arm64, 10..=40) => Some(number - 10),
            (Self::Arm64, 50..=80) => Some(number - 50),
            // The same register by its size: s0, d0 and q0.
            (Self::Arm64, 100..=131 | 140..=171 | 180..=211) => {
                Some(vlk_arch::arch::aarch64::V0 + (number - 100) % 40 * 2)
            }
            (Self::Arm64, _) => None,
            (_, 17..=24) => Some(number - 17),
            (_, 154..=161) => Some(vlk_arch::arch::x86::XMM0 + (number - 154) * 2),
            (Self::X64, 328..=335) => Some([0, 3, 1, 2, 6, 7, 5, 4][(number - 328) as usize]),
            (Self::X64, 336..=343) => Some(number - 328),
            _ => None,
        }
    }

    /// What the register `number` holds in the body of a function.
    pub fn base(self, number: u16) -> Option<Base> {
        match (self, number) {
            (Self::X86, 22) | (Self::X64, 334) | (Self::Arm64, 79) => Some(Base::Frame),
            (Self::X86, 21) | (Self::X64, 335) | (Self::Arm64, 81) => Some(Base::Stack),
            (Self::X86, 30006) => Some(Base::FrameData),
            _ => None,
        }
    }

    /// The register that two bits in the description of a frame stand for.
    pub fn encoded_base(self, bits: u32) -> Option<Base> {
        match (self, bits) {
            (Self::X64, 1) => Some(Base::Stack),
            (Self::X86, 1) => Some(Base::FrameData),
            (Self::X86 | Self::X64, 2) => Some(Base::Frame),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Machine;

    #[test]
    fn the_registers_of_arm64_are_the_same_by_each_of_their_names() {
        for (number, register) in [
            (10, Some(0)),
            (50, Some(0)),
            (79, Some(29)),
            (81, None),
            (100, Some(32)),
            (131, Some(94)),
            (132, None),
            (141, Some(34)),
            (211, Some(94)),
        ] {
            assert_eq!(Machine::Arm64.register(number), register, "{number}");
        }
    }
}
