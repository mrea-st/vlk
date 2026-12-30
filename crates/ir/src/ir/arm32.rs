//! What the system instructions of 32-bit ARM name.

use std::fmt;

use vlk_arch::arch::RegisterIndex;

const GENERAL: [&str; 16] = [
    "r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11", "r12", "sp", "lr",
    "pc",
];

/// The name of a general register, by the low four bits of its number.
#[must_use]
pub fn general_register(number: u8) -> &'static str {
    GENERAL[usize::from(number & 15)]
}

/// The name of a system register of the floating-point unit.
#[must_use]
pub fn float_register(number: u8) -> &'static str {
    match number {
        0 => "fpsid",
        1 => "fpscr",
        5 => "mvfr2",
        6 => "mvfr1",
        7 => "mvfr0",
        8 => "fpexc",
        9 => "fpinst",
        _ => "fpinst2",
    }
}

/// A status register, or a register of another mode, that MRS and MSR name.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Special {
    /// The current or the saved status, with the fields a write changes: the control bits
    /// in the lowest byte, and one bit for each byte above it.
    Status { saved: bool, fields: u8 },
    /// A register of another processor mode, by the encoding's mode and number.
    Banked { saved: bool, encoding: u8 },
    /// A special register of the M profile. The mask names the parts of the application's
    /// status a write changes: 1 the GE flags, 2 the others.
    System { number: u8, mask: u8 },
}

impl Special {
    #[must_use]
    pub fn banked(saved: bool, encoding: u8) -> Option<Self> {
        let named = if saved {
            matches!(encoding, 14 | 16 | 18 | 20 | 22 | 28 | 30)
        } else {
            matches!(encoding, 0..=6 | 8..=14 | 16..=23 | 28..=31)
        };
        named.then_some(Self::Banked { saved, encoding })
    }

    #[must_use]
    pub fn system(number: u8, mask: u8) -> Option<Self> {
        system_register(number).map(|_| Self::System { number, mask })
    }

    /// Its name in an instruction that reads it.
    #[must_use]
    pub fn read_name(self) -> String {
        match self {
            // The name that both the A and the M profile have.
            Self::Status { saved: false, .. } => "apsr".to_owned(),
            Self::Status { saved: true, .. } => "spsr".to_owned(),
            other => other.to_string(),
        }
    }

    /// Whether the condition flags are among its bits.
    #[must_use]
    pub fn holds_flags(self) -> bool {
        matches!(
            self,
            Self::Status { saved: false, .. } | Self::System { number: 0..=3, .. }
        )
    }

    /// The general registers that may be others after a write: those each processor mode
    /// has of its own, or the stack pointer, which is one of two in the M profile.
    #[must_use]
    pub fn replaces(self) -> std::ops::Range<RegisterIndex> {
        match self {
            Self::Status {
                saved: false,
                fields,
            } if fields & 1 != 0 => BANKED,
            Self::System {
                number: 8 | 9 | 20, ..
            } => 13..14,
            _ => 0..0,
        }
    }
}

/// The general registers some processor mode has of its own.
pub const BANKED: std::ops::Range<RegisterIndex> = 8..15;

fn status_fields(saved: bool, fields: u8) -> String {
    match (saved, fields) {
        (false, 0b1000) => "apsr_nzcvq".to_owned(),
        (false, 0b0100) => "apsr_g".to_owned(),
        (false, 0b1100) => "apsr_nzcvqg".to_owned(),
        _ => {
            let named: String = [(8, 'f'), (4, 's'), (2, 'x'), (1, 'c')]
                .into_iter()
                .filter(|(bit, _)| fields & bit != 0)
                .map(|(_, name)| name)
                .collect();
            format!("{}_{named}", if saved { "spsr" } else { "cpsr" })
        }
    }
}

fn system_register(number: u8) -> Option<&'static str> {
    Some(match number {
        0 => "apsr",
        1 => "iapsr",
        2 => "eapsr",
        3 => "xpsr",
        5 => "ipsr",
        6 => "epsr",
        7 => "iepsr",
        8 => "msp",
        9 => "psp",
        10 => "msplim",
        11 => "psplim",
        16 => "primask",
        17 => "basepri",
        18 => "basepri_max",
        19 => "faultmask",
        20 => "control",
        0x88 => "msp_ns",
        0x89 => "psp_ns",
        0x8a => "msplim_ns",
        0x8b => "psplim_ns",
        0x90 => "primask_ns",
        0x91 => "basepri_ns",
        0x93 => "faultmask_ns",
        0x94 => "control_ns",
        0x98 => "sp_ns",
        _ => return None,
    })
}

fn banked_register(saved: bool, encoding: u8) -> String {
    let mode = |code: u8| match code {
        0 => "irq",
        1 => "svc",
        2 => "abt",
        _ => "und",
    };
    if saved {
        return match encoding {
            0b01110 => "spsr_fiq".to_owned(),
            0b11100 => "spsr_mon".to_owned(),
            0b11110 => "spsr_hyp".to_owned(),
            _ => format!("spsr_{}", mode(encoding >> 1 & 3)),
        };
    }
    let general = general_register;
    match encoding {
        0b00000..=0b00110 => format!("{}_usr", general(8 + encoding)),
        0b01000..=0b01110 => format!("{}_fiq", general(encoding)),
        0b11100 | 0b11101 => format!("{}_mon", general(14 - (encoding & 1))),
        0b11110 => "elr_hyp".to_owned(),
        0b11111 => "sp_hyp".to_owned(),
        _ => format!(
            "{}_{}",
            general(14 - (encoding & 1)),
            mode(encoding >> 1 & 3)
        ),
    }
}

/// As an instruction that writes it names it.
impl fmt::Display for Special {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&match *self {
            Self::Status { saved, fields } => status_fields(saved, fields),
            Self::Banked { saved, encoding } => banked_register(saved, encoding),
            Self::System { number, mask } => {
                let part = match (number, mask) {
                    (0..=3, 1) => "_g",
                    (0..=3, 2) => "_nzcvq",
                    (0..=3, 3) => "_nzcvqg",
                    _ => "",
                };
                format!("{}{part}", system_register(number).unwrap_or_default())
            }
        })
    }
}

/// CPS: whether the interrupts `mask` names are enabled, if any are, and the mode changed
/// to, if one is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct StateChange {
    pub enable: Option<bool>,
    pub mask: u8,
    pub mode: Option<u8>,
}

impl StateChange {
    #[must_use]
    pub fn mnemonic(self) -> &'static str {
        match self.enable {
            Some(true) => "cpsie",
            Some(false) => "cpsid",
            None => "cps",
        }
    }

    /// The letters of the interrupts it masks or unmasks.
    #[must_use]
    pub fn interrupts(self) -> String {
        [(4, 'a'), (2, 'i'), (1, 'f')]
            .into_iter()
            .filter(|(bit, _)| self.mask & bit != 0)
            .map(|(_, name)| name)
            .collect()
    }
}

/// What an instruction has a coprocessor do. The general registers it names and the
/// address are the inputs and outputs of its statement.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Coprocessor {
    /// CDP, which uses nothing but the coprocessor's registers.
    Operation {
        opc1: u8,
        d: u8,
        n: u8,
        m: u8,
        opc2: u8,
    },
    /// MRC when `load`, MCR otherwise. With `flags` the output has the condition flags the
    /// coprocessor gives in its bits 31 to 28.
    Transfer {
        load: bool,
        flags: bool,
        opc1: u8,
        n: u8,
        m: u8,
        opc2: u8,
    },
    /// MRRC and MCRR.
    TransferPair { load: bool, opc1: u8, m: u8 },
    /// LDC and STC, which access as many words as the coprocessor asks for.
    Memory {
        load: bool,
        long: bool,
        d: u8,
        option: Option<u8>,
    },
}

/// A call into the software of a more privileged level.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum PrivilegedCall {
    Supervisor,
    Hypervisor,
    Monitor,
}

impl PrivilegedCall {
    #[must_use]
    pub fn mnemonic(self) -> &'static str {
        match self {
            Self::Supervisor => "svc",
            Self::Hypervisor => "hvc",
            Self::Monitor => "smc",
        }
    }
}
