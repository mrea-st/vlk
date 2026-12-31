//! What the system instructions of x86 do.

use super::{Accessed, MachineAccess};

/// A register of the processor's state that is copied to or from a general register.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum State {
    Control(u8),
    Debug(u8),
    /// A segment register by its number in an instruction: es, cs, ss, ds, fs, gs.
    Segment(u8),
    /// The base of fs or, with `gs`, of gs.
    SegmentBase {
        gs: bool,
    },
    /// The selectors of the local descriptor table and of the task.
    LocalTable,
    Task,
    /// The low half of cr0, by `smsw` and `lmsw`.
    MachineStatus,
    /// The control and status register of the vector floats.
    FloatControl,
    ProtectionKeys,
    /// The number the system gave the processor, by `rdpid`.
    ProcessorId,
}

impl State {
    /// The name of a register that `mov` copies.
    #[must_use]
    pub fn name(self) -> Option<String> {
        Some(match self {
            Self::Control(number) => format!("cr{number}"),
            Self::Debug(number) => format!("db{number}"),
            Self::Segment(number) => {
                (*["es", "cs", "ss", "ds", "fs", "gs"].get(usize::from(number))?).to_owned()
            }
            _ => return None,
        })
    }

    /// The instruction that copies it to a general register or, with `write`, from one.
    #[must_use]
    pub fn mnemonic(self, write: bool) -> &'static str {
        match (self, write) {
            (Self::SegmentBase { gs: false }, false) => "rdfsbase",
            (Self::SegmentBase { gs: true }, false) => "rdgsbase",
            (Self::SegmentBase { gs: false }, true) => "wrfsbase",
            (Self::SegmentBase { gs: true }, true) => "wrgsbase",
            (Self::LocalTable, false) => "sldt",
            (Self::LocalTable, true) => "lldt",
            (Self::Task, false) => "str",
            (Self::Task, true) => "ltr",
            (Self::MachineStatus, false) => "smsw",
            (Self::MachineStatus, true) => "lmsw",
            (Self::ProcessorId, _) => "rdpid",
            (Self::ProtectionKeys, false) => "rdpkru",
            (Self::ProtectionKeys, true) => "wrpkru",
            (Self::FloatControl, false) => "stmxcsr",
            (Self::FloatControl, true) => "ldmxcsr",
            (Self::Control(_) | Self::Debug(_) | Self::Segment(_), _) => "mov",
        }
    }
}

/// The registers that are read and written by a number in ecx.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Bank {
    ModelSpecific,
    /// The performance counters, which are only read.
    Counter,
    /// The extended control registers, written here; [`super::MachineInstruction::Xgetbv`]
    /// reads them.
    Extended,
}

/// An instruction without operands.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Plain {
    DisableInterrupts,
    EnableInterrupts,
    /// `hlt`, which waits for an interrupt.
    Wait,
    ClearTaskSwitched,
    WriteBackCaches,
    /// The same without emptying the caches.
    CleanCaches,
    DropCaches,
    AllowUserAccess,
    RefuseUserAccess,
    Serialize,
    /// `fninit`, which empties the x87 register stack and sets its control word to 0x37f.
    ResetFloats,
    ClearFloatExceptions,
}

impl Plain {
    #[must_use]
    pub fn mnemonic(self) -> &'static str {
        match self {
            Self::DisableInterrupts => "cli",
            Self::EnableInterrupts => "sti",
            Self::Wait => "hlt",
            Self::ClearTaskSwitched => "clts",
            Self::WriteBackCaches => "wbinvd",
            Self::CleanCaches => "wbnoinvd",
            Self::DropCaches => "invd",
            Self::AllowUserAccess => "stac",
            Self::RefuseUserAccess => "clac",
            Self::Serialize => "serialize",
            Self::ResetFloats => "fninit",
            Self::ClearFloatExceptions => "fnclex",
        }
    }
}

/// A call into software of a higher privilege. Which registers it takes and gives back is for
/// that software to say.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Call {
    Interrupt(u8),
    /// `vmcall`, or `vmmcall` of the processors of AMD.
    Hypervisor,
    HypervisorOfAmd,
}

impl Call {
    #[must_use]
    pub fn text(self) -> String {
        match self {
            Self::Interrupt(vector) => format!("int $0x{vector:x}"),
            Self::Hypervisor => "vmcall".to_owned(),
            Self::HypervisorOfAmd => "vmmcall".to_owned(),
        }
    }
}

/// What is done to the cache line or the page that holds an address.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Place {
    FlushLine,
    /// The same without the order of `clflush`.
    FlushLineUnordered,
    WriteBackLine,
    /// Drops the translation of the page.
    InvalidatePage,
}

impl Place {
    #[must_use]
    pub fn mnemonic(self) -> &'static str {
        match self {
            Self::FlushLine => "clflush",
            Self::FlushLineUnordered => "clflushopt",
            Self::WriteBackLine => "clwb",
            Self::InvalidatePage => "invlpg",
        }
    }
}

/// What is asked of the segment a selector names.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Selector {
    Rights,
    Limit,
    Readable,
    Writable,
}

impl Selector {
    #[must_use]
    pub fn mnemonic(self) -> &'static str {
        match self {
            Self::Rights => "lar",
            Self::Limit => "lsl",
            Self::Readable => "verr",
            Self::Writable => "verw",
        }
    }
}

/// An estimate of a reciprocal, or with `square_root` of a reciprocal square root, of each
/// float of `bits` in a half, or in a `scalar` one of the lowest alone. The manual bounds
/// its error only, to twelve bits or with `finer` to fourteen, and processors differ in it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Estimate {
    pub square_root: bool,
    pub finer: bool,
    pub bits: u8,
    pub scalar: bool,
}

impl Estimate {
    #[must_use]
    pub fn mnemonic(self) -> String {
        let (root, finer) = match (self.square_root, self.finer) {
            (false, false) => ("rcp", ""),
            (true, false) => ("rsqrt", ""),
            (false, true) => ("rcp", "14"),
            (true, true) => ("rsqrt", "14"),
        };
        let lanes = if self.scalar { 's' } else { 'p' };
        let format = match self.bits {
            16 => 'h',
            32 => 's',
            _ => 'd',
        };
        format!("{root}{finer}{lanes}{format}")
    }
}

/// An instruction on the state of an x86 processor, or whose result is the processor's own.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum System {
    /// The register copied to the output or, with `write`, from the input. A selector
    /// written to fs or gs gives the new base as the output.
    State {
        register: State,
        write: bool,
    },
    /// The register of the bank with the number in the first input: its halves of 32 bits,
    /// the lower first, are the outputs or, with `write`, the other inputs.
    Numbered {
        bank: Bank,
        write: bool,
    },
    /// The register of the global or, with `interrupt`, of the interrupt descriptor table
    /// stored at the address or loaded from it: a limit of two bytes and a base of `base`.
    Table {
        interrupt: bool,
        store: bool,
        base: u8,
    },
    Plain(Plain),
    Call(Call),
    /// The base of gs exchanged with the one kept for the kernel: the output is the new one.
    SwapBase,
    /// The input is the address.
    Place(Place),
    /// `monitor` of the address in the first input, or `mwait`, with hints in the others.
    Monitor {
        wait: bool,
    },
    /// So many bytes from the port in the first input, or the second input written to it.
    Port {
        width: u8,
        write: bool,
    },
    /// A random number of `bits`, which is zero where the processor had none, and whether it
    /// had one.
    Random {
        seed: bool,
        bits: u8,
    },
    /// Whether the segment of the selector in the input is as asked, as the last output, one
    /// or zero. The rights or the limit come before it, zero where it is not.
    Selector(Selector),
    /// The shadow stack pointer, of `bits`, or where there is no such stack the input; or with
    /// `drop` as many entries of `bits` as the input says taken off that stack.
    ShadowStack {
        drop: bool,
        bits: u8,
    },
    Estimate(Estimate),
}

impl System {
    #[must_use]
    pub fn access(self) -> MachineAccess {
        match self {
            Self::Table { store, base, .. } => MachineAccess::Known(Accessed {
                bytes: 2 + base,
                element: 2,
                reads: !store,
                writes: store,
            }),
            Self::Call(_) => MachineAccess::Unknown,
            _ => MachineAccess::None,
        }
    }

    /// Whether it only gives a value, of the processor or of its inputs.
    #[must_use]
    pub fn only_reads(self) -> bool {
        matches!(
            self,
            Self::State { write: false, .. }
                | Self::Numbered { write: false, .. }
                | Self::Random { .. }
                | Self::Selector(Selector::Rights | Selector::Limit | Selector::Readable)
                | Self::ShadowStack { drop: false, .. }
                | Self::Estimate(_)
        )
    }

    #[must_use]
    pub fn uses_float_environment(self) -> bool {
        matches!(
            self,
            Self::State {
                register: State::FloatControl,
                ..
            } | Self::Plain(Plain::ResetFloats | Plain::ClearFloatExceptions)
        )
    }
}
