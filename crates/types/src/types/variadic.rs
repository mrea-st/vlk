//! How each convention passes the arguments after the named ones of a variadic
//! function, and the list through which the callee reads them.

use super::Convention;

/// How an ABI lays out a variable argument list.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum ListLayout {
    /// The x86-64 System V list: the integer and the floating-point
    /// register counts, 4 bytes each, as byte offsets into the register save
    /// area, then the overflow area and the register save area.
    SysV,
    /// The AAPCS64 list: the next stack argument, the tops of the integer
    /// and the floating-point register save areas, then each area's offset
    /// below its top, negative while registers remain.
    Aapcs64,
    /// The 32-bit `PowerPC` list: the counts of the general and the
    /// floating-point registers taken, a byte each, then the overflow area
    /// and the register save area, which holds r3 to r10 and then f1 to f8.
    PowerPc,
    /// A pointer, `word` bytes wide, to the next argument, and whether one of
    /// two words begins at a multiple of two words.
    Pointer { word: u8, pairs_aligned: bool },
}

/// The places and numbers of a layout, by class where two are given:
/// integers first, then floating-point values.
pub struct Descriptor {
    /// The register count of each class, from the list's address.
    pub offsets: [Option<i64>; 2],
    /// The pointer to the next argument past the registers.
    pub stack: i64,
    /// The pointer each class's register count counts from.
    pub tops: [i64; 2],
    /// The count at which each class's registers are spent.
    pub limits: [i64; 2],
    pub fields: &'static [(i64, u8)],
    pub size: i64,
    /// The width of each register count and of each pointer field.
    pub counter: u8,
    pub pointer: u8,
    /// A store that sets both counts at once.
    pub counters: Option<(i64, u8)>,
    /// How far a count moves for each register an argument takes, and the
    /// address of the save of the register at count `c`: top + bias + c * scale.
    pub steps: [i64; 2],
    pub slots: [(i64, i64); 2],
    /// The bytes an argument takes past the registers, and the alignment
    /// the list first rounds its address up to, where that is more than the
    /// pointer's.
    pub stack_slots: [(i64, Option<i64>); 2],
}

impl ListLayout {
    #[must_use]
    pub fn descriptor(self) -> Descriptor {
        match self {
            Self::SysV => Descriptor {
                offsets: [Some(0), Some(4)],
                stack: 8,
                tops: [16, 16],
                limits: [48, 176],
                fields: &[(0, 4), (4, 4), (8, 8), (16, 8)],
                size: 24,
                counter: 4,
                pointer: 8,
                counters: Some((0, 8)),
                steps: [8, 16],
                slots: [(0, 1), (0, 1)],
                stack_slots: [(8, None), (8, None)],
            },
            Self::Aapcs64 => Descriptor {
                offsets: [Some(24), Some(28)],
                stack: 0,
                tops: [8, 16],
                limits: [0, 0],
                fields: &[(0, 8), (8, 8), (16, 8), (24, 4), (28, 4)],
                size: 32,
                counter: 4,
                pointer: 8,
                counters: Some((24, 8)),
                steps: [8, 16],
                slots: [(0, 1), (0, 1)],
                stack_slots: [(8, None), (8, None)],
            },
            Self::PowerPc => Descriptor {
                offsets: [Some(0), Some(1)],
                stack: 4,
                tops: [8, 8],
                limits: [8, 8],
                fields: &[(0, 1), (1, 1), (4, 4), (8, 4)],
                size: 12,
                counter: 1,
                pointer: 4,
                counters: Some((0, 2)),
                steps: [1, 1],
                slots: [(0, 4), (32, 8)],
                stack_slots: [(4, None), (8, Some(8))],
            },
            Self::Pointer {
                word,
                pairs_aligned,
            } => Descriptor {
                offsets: [None, None],
                stack: 0,
                tops: [i64::from(word), 2 * i64::from(word)],
                limits: [0, 0],
                fields: if word == 8 { &[(0, 8)] } else { &[(0, 4)] },
                size: i64::from(word),
                counter: 4,
                pointer: word,
                counters: None,
                steps: [i64::from(word), 2 * i64::from(word)],
                slots: [(0, 1), (0, 1)],
                stack_slots: if word == 8 {
                    [(8, None), (8, None)]
                } else {
                    [(4, None), (8, pairs_aligned.then_some(8))]
                },
            },
        }
    }

    /// The save areas the list points to, as the inputs of `va_start`
    /// give them.
    #[must_use]
    pub fn areas(self) -> usize {
        match self {
            Self::SysV | Self::PowerPc => 1,
            Self::Aapcs64 => 2,
            Self::Pointer { .. } => 0,
        }
    }

    /// The words each floating-point register takes in its save area.
    #[must_use]
    pub fn float_halves(self) -> usize {
        match self {
            Self::SysV | Self::Aapcs64 => 2,
            Self::PowerPc | Self::Pointer { .. } => 1,
        }
    }

    /// The bits of an address the list holds.
    #[must_use]
    pub fn address_mask(self) -> u64 {
        u64::MAX >> (64 - 8 * u32::from(self.descriptor().pointer))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Variadic {
    pub list: ListLayout,
    /// The argument registers the callee saves. Without any, every further
    /// argument is on the stack, whatever registers the named ones leave.
    pub saves: Option<Saves>,
    pub stack: StackWords,
    pub floats: FurtherFloats,
}

/// Where a variadic function saves the argument registers, those of
/// [`Convention::arguments`] and [`Convention::float_arguments`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Saves {
    /// The bytes each general register takes.
    pub word: u8,
    pub floats: Option<FloatSaves>,
    pub area: SaveArea,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FloatSaves {
    /// The bytes saved of each floating-point register.
    pub bytes: u8,
    /// How far the save of each is from the one before.
    pub spacing: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SaveArea {
    /// The place of the first argument register is this far from the stack
    /// pointer on entry, and the arguments on the stack follow the last.
    Joined(i64),
    /// In the callee's frame, wherever it chooses.
    Separate,
}

/// The arguments on the stack.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StackWords {
    /// Where the first is, from the stack pointer on entry.
    pub start: i64,
    pub word: u8,
    /// Whether a value of two words begins at a multiple of two words. Of Apple's 32-bit
    /// ARM code only the watch's has it so, which counts as not known to.
    pub pairs_aligned: bool,
}

/// Where the callee finds a further floating-point argument.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FurtherFloats {
    /// In the next floating-point register.
    Float,
    /// In the next general register. A Windows x64 or ELF v2 caller fills the
    /// floating-point register too.
    General,
    Stack,
}

impl Variadic {
    /// Where the list starts after `named` arguments in general registers,
    /// from the stack pointer on entry.
    #[must_use]
    pub fn incoming(&self, named: i64) -> i64 {
        self.joined_saves()
            .map_or(self.stack.start, |(area, word)| {
                area + i64::from(word) * named
            })
    }

    /// Where the save of the first argument register is and the bytes each
    /// takes, if the arguments on the stack follow the saves.
    #[must_use]
    pub fn joined_saves(&self) -> Option<(i64, u8)> {
        match self.saves {
            Some(Saves {
                word,
                area: SaveArea::Joined(area),
                ..
            }) => Some((area, word)),
            _ => None,
        }
    }

    /// Whether the list points to saves apart from the arguments on the stack.
    #[must_use]
    pub fn has_register_area(&self) -> bool {
        self.saves
            .is_some_and(|saves| saves.area == SaveArea::Separate)
    }
}

impl Convention {
    /// Whether every argument past the named ones of a variadic function is on the stack,
    /// whatever registers those leave.
    #[must_use]
    pub fn further_on_stack(self) -> bool {
        self.variadic()
            .is_some_and(|variadic| variadic.saves.is_none())
    }

    /// How a variadic function of the convention takes its further arguments.
    /// None for a convention without variadic functions of C.
    #[must_use]
    pub fn variadic(self) -> Option<Variadic> {
        use FurtherFloats::{Float, General, Stack};
        use SaveArea::{Joined, Separate};

        let word = self.stack_slot_bytes() as u8;
        let general = |area| Saves {
            word,
            floats: None,
            area,
        };
        let with_floats = |bytes, spacing| Saves {
            word,
            floats: Some(FloatSaves { bytes, spacing }),
            area: Separate,
        };
        let pairs_aligned = !matches!(self, Self::Cdecl | Self::Win64 | Self::AppleArm32);
        let pointer = ListLayout::Pointer {
            word,
            pairs_aligned,
        };
        let (list, saves, floats) = match self {
            Self::SysV => (ListLayout::SysV, Some(with_floats(16, 16)), Float),
            Self::Aapcs64 => (ListLayout::Aapcs64, Some(with_floats(16, 16)), Float),
            Self::PowerPc => (ListLayout::PowerPc, Some(with_floats(8, 8)), Float),
            Self::AppleArm64 => (pointer, None, Stack),
            Self::Cdecl => (pointer, None, Stack),
            // The caller provides the places of the registers.
            Self::Win64 => (pointer, Some(general(Joined(8))), General),
            Self::Elfv2 => (pointer, Some(general(Joined(32))), General),
            Self::O32 => (pointer, Some(general(Joined(0))), General),
            // The callee makes them just below its arguments on the stack.
            Self::Aapcs32
            | Self::AppleArm32
            | Self::WindowsArm64
            | Self::Ilp32
            | Self::Lp64
            | Self::N64 => {
                let below = -(self.arguments().len() as i64) * i64::from(word);
                (pointer, Some(general(Joined(below))), General)
            }
            Self::Stdcall
            | Self::Fastcall
            | Self::Thiscall
            | Self::Regparm
            | Self::GoAmd64
            | Self::GoArm64
            | Self::GoAbi0
            | Self::GoAbi0Arm64
            | Self::GoWriteBarrier
            | Self::GoWriteBarrierArm64
            | Self::SyscallI386
            | Self::SyscallX86
            | Self::SyscallArm
            | Self::SyscallMips
            | Self::SyscallMips64
            | Self::SyscallRiscv
            | Self::SyscallPowerPc
            | Self::SyscallPowerPc64
            | Self::Wasm => return None,
        };
        Some(Variadic {
            list,
            saves,
            stack: StackWords {
                start: self.stack_arguments()?,
                word,
                pairs_aligned,
            },
            floats,
        })
    }
}

#[cfg(test)]
mod tests;
