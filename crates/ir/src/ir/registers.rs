pub(super) mod by_word;
pub mod temporaries;

use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;

use super::cfg::{Cfg, UnusedStarts};
use super::{Block, FunctionIr, Stmt};

impl FunctionIr {
    /// The statements of a block that runs once, as the function is entered: the
    /// first, or a new one before it where another block leads back there.
    pub fn entry_statements(&mut self) -> &mut Vec<Stmt> {
        let entered_again = self
            .code
            .blocks
            .first()
            .is_some_and(|first| Cfg::of(self).entries(first.start) != 0);
        if entered_again || self.code.blocks.is_empty() {
            let start = UnusedStarts::of(self).take();
            self.code.blocks.insert(
                0,
                Block {
                    start,
                    stmts: Vec::new(),
                },
            );
        }
        &mut self.code.blocks[0].stmts
    }

    /// The first of [`Self::unused_variables`].
    #[must_use]
    pub fn unused_variable(&self) -> Option<RegisterIndex> {
        self.unused_variables().next()
    }

    /// The variable registers above every one the function names.
    #[must_use]
    pub fn unused_variables(&self) -> std::ops::Range<RegisterIndex> {
        let mut next = VARIABLE_BASE;
        let mut used = |register: RegisterIndex| {
            if (VARIABLE_BASE..VALUE_BASE).contains(&register) {
                next = next.max(register + 1);
            }
        };
        self.declaration
            .params
            .iter()
            .for_each(|param| used(param.index));
        self.code
            .variable_registers
            .keys()
            .copied()
            .for_each(&mut used);
        self.code
            .variable_registers
            .values()
            .copied()
            .for_each(&mut used);
        self.types.value_types.keys().copied().for_each(&mut used);
        for stmt in self.code.blocks.iter().flat_map(|block| &block.stmts) {
            super::visit::for_each_write(stmt, &mut used);
            super::visit::for_each_read(stmt, &mut used);
        }
        next..VALUE_BASE
    }
}

const X86_NAMES64: [&str; 82] = [
    "rax",
    "rcx",
    "rdx",
    "rbx",
    "rsp",
    "rbp",
    "rsi",
    "rdi",
    "r8",
    "r9",
    "r10",
    "r11",
    "r12",
    "r13",
    "r14",
    "r15",
    "fs_base",
    "gs_base",
    "xmm0",
    "xmm0_hi",
    "xmm1",
    "xmm1_hi",
    "xmm2",
    "xmm2_hi",
    "xmm3",
    "xmm3_hi",
    "xmm4",
    "xmm4_hi",
    "xmm5",
    "xmm5_hi",
    "xmm6",
    "xmm6_hi",
    "xmm7",
    "xmm7_hi",
    "xmm8",
    "xmm8_hi",
    "xmm9",
    "xmm9_hi",
    "xmm10",
    "xmm10_hi",
    "xmm11",
    "xmm11_hi",
    "xmm12",
    "xmm12_hi",
    "xmm13",
    "xmm13_hi",
    "xmm14",
    "xmm14_hi",
    "xmm15",
    "xmm15_hi",
    "ymm0_128",
    "ymm0_192",
    "ymm1_128",
    "ymm1_192",
    "ymm2_128",
    "ymm2_192",
    "ymm3_128",
    "ymm3_192",
    "ymm4_128",
    "ymm4_192",
    "ymm5_128",
    "ymm5_192",
    "ymm6_128",
    "ymm6_192",
    "ymm7_128",
    "ymm7_192",
    "ymm8_128",
    "ymm8_192",
    "ymm9_128",
    "ymm9_192",
    "ymm10_128",
    "ymm10_192",
    "ymm11_128",
    "ymm11_192",
    "ymm12_128",
    "ymm12_192",
    "ymm13_128",
    "ymm13_192",
    "ymm14_128",
    "ymm14_192",
    "ymm15_128",
    "ymm15_192",
];

/// Register indices from here up are per-function CSE temporaries, printed as
/// `t<n>`.
pub const TEMP_BASE: RegisterIndex = 0x1000;

/// A parameter a 32-bit target passes in the register pair from `r` up is
/// register `PARAMETER_BASE + r`; an Arm single-precision one in `s<n>` that
/// shares its double register is `SINGLE_PARAMETER_BASE + n`.
pub const PARAMETER_BASE: RegisterIndex = temporaries::PARAMETERS;
pub const SINGLE_PARAMETER_BASE: RegisterIndex = temporaries::SINGLE_PARAMETERS;

/// The registers holding the operands the flags were set from, by one instruction or
/// by several that each set some, and those of the condition that chose between flags,
/// after the instruction that sets the flags, or a later one, overwrites what they read.
pub const FLAG_OPERANDS: [RegisterIndex; 8] = [
    TEMP_BASE + 0x40,
    TEMP_BASE + 0x41,
    TEMP_BASE + 0x43,
    TEMP_BASE + 0x44,
    TEMP_BASE + 0x66,
    TEMP_BASE + 0x67,
    TEMP_BASE + 0x68,
    TEMP_BASE + 0x69,
];

/// The registers that carry the operands the flags were set from into a
/// block that reads them, from the end of each block before it.
pub const FLAG_CARRIED: [RegisterIndex; 8] = [
    TEMP_BASE + 0x45,
    TEMP_BASE + 0x46,
    TEMP_BASE + 0x47,
    TEMP_BASE + 0x48,
    TEMP_BASE + 0x6a,
    TEMP_BASE + 0x6b,
    TEMP_BASE + 0x6c,
    TEMP_BASE + 0x6d,
];

/// The register holding a value an exchange overwrites before it is written
/// back.
pub const EXCHANGE: RegisterIndex = TEMP_BASE + 0x42;

/// The register holding a jump table's index where the code computing the
/// target overwrites the register it came in.
pub const SWITCH_INDEX: RegisterIndex = TEMP_BASE + 0x49;

/// What a landing pad receives: the exception being thrown, and the value
/// that chooses among its handlers.
pub const EXCEPTION: RegisterIndex = TEMP_BASE + 0x4a;
pub const SELECTOR: RegisterIndex = TEMP_BASE + 0x4b;

/// Register indices from here up are the variables a parameter register
/// holds once its parameter is dead, printed as `v<n>`.
pub const VARIABLE_BASE: RegisterIndex = TEMP_BASE + 0x100;

/// Register indices from here up are SSA values, printed as `s<n>`. More statements
/// than there are variables below it, or values above, fit no memory.
pub const VALUE_BASE: RegisterIndex = 1 << 30;

#[must_use]
pub fn is_temp(index: RegisterIndex) -> bool {
    index >= TEMP_BASE
}

#[must_use]
pub fn temp_id(index: RegisterIndex) -> u64 {
    u64::from(index - TEMP_BASE) + 1
}

/// The name of x86 register slot `index` at its full 64 bits: the zmm
/// parts past the ymm ones are named by the bit they start at, after the
/// names of the ymm upper halves.
fn x86_name(index: RegisterIndex) -> std::borrow::Cow<'static, str> {
    use vlk_arch::arch::x86::{
        K0, ST0, X87_FLOATS, X87_RESULT, X87_STATUS, ZMM_UPPER, vector_part,
    };
    if let Some(name) = X86_NAMES64.get(index as usize) {
        return (*name).into();
    }
    match index {
        _ if (K0..ST0).contains(&index) => format!("k{}", index - K0).into(),
        X87_RESULT => "x87_result".into(),
        X87_STATUS => "x87_status".into(),
        _ if (X87_FLOATS..X87_RESULT).contains(&index) => {
            let float = index - X87_FLOATS;
            let precision = if float.is_multiple_of(2) {
                "single"
            } else {
                "double"
            };
            format!("x87_{}_{precision}", float / 2).into()
        }
        _ if (ST0..X87_FLOATS).contains(&index) => {
            let position = (index - ST0) / 2;
            if (index - ST0).is_multiple_of(2) {
                format!("st{position}").into()
            } else {
                format!("st{position}_hi").into()
            }
        }
        _ if index >= ZMM_UPPER
            && let Some((number, part)) = vector_part(index) =>
        {
            match part {
                0 => format!("xmm{number}").into(),
                1 => format!("xmm{number}_hi").into(),
                2 | 3 => format!("ymm{number}_{}", part * 64).into(),
                _ => format!("zmm{number}_{}", part * 64).into(),
            }
        }
        _ => "reg".into(),
    }
}

#[must_use]
pub fn reg_name(isa: Isa, index: RegisterIndex, width: u8) -> String {
    if index >= VALUE_BASE {
        return format!("s{}", index - VALUE_BASE);
    }
    if index >= VARIABLE_BASE {
        return format!("v{}", index - VARIABLE_BASE + 1);
    }
    match index {
        EXCEPTION => return "exception".to_owned(),
        SELECTOR => return "selector".to_owned(),
        _ => {}
    }
    if is_temp(index) {
        return format!("t{}", temp_id(index));
    }
    match isa {
        Isa::AArch64 if index == vlk_arch::arch::aarch64::TPIDR_EL0 => "tpidr_el0".to_owned(),
        Isa::AArch64 if index >= vlk_arch::arch::aarch64::V0 => {
            let number = (index - vlk_arch::arch::aarch64::V0) / 2;
            match ((index - vlk_arch::arch::aarch64::V0) % 2, width) {
                (1, _) => format!("v{number}_hi"),
                (_, 32) => format!("s{number}"),
                _ => format!("d{number}"),
            }
        }
        Isa::AArch64 => {
            if index == 31 && width == 64 {
                "sp".to_owned()
            } else if width == 32 {
                format!("w{index}")
            } else {
                format!("x{index}")
            }
        }
        Isa::I386 | Isa::X86_64 => {
            let base = x86_name(index);
            let index = index as usize;
            if width == 32 || (isa == Isa::I386 && index < 8) {
                match index {
                    0..=7 => format!("e{}", &base[1..]),
                    8..=15 => format!("{base}d"),
                    // The segment bases and xmm halves have no 32-bit names.
                    _ => format!("(uint32_t){base}"),
                }
            } else {
                base.into_owned()
            }
        }
        Isa::Arm32 => match index {
            64..=95 => format!("d{}", index - vlk_arch::arch::arm32::D0),
            vlk_arch::arch::arm32::GE => "ge".into(),
            vlk_arch::arch::arm32::Q => "qflag".into(),
            vlk_arch::arch::arm32::FPSCR_FLAGS => "fpflags".into(),
            vlk_arch::arch::arm32::QC => "qc".into(),
            13 => "sp".into(),
            14 => "lr".into(),
            15 => "pc".into(),
            _ => format!("r{index}"),
        },
        Isa::RiscV32 | Isa::RiscV64 => match vlk_arch::arch::riscv64::NAMES.get(index as usize) {
            Some(name) => (*name).to_owned(),
            None if (vlk_arch::arch::riscv64::F0..vlk_arch::arch::riscv64::F0 + 32)
                .contains(&index) =>
            {
                vlk_arch::arch::riscv64::FLOAT_NAMES[(index - vlk_arch::arch::riscv64::F0) as usize]
                    .to_owned()
            }
            None => format!("reg{index}"),
        },
        Isa::Mips32 => match vlk_arch::arch::mips32::NAMES.get(index as usize) {
            Some(name) => (*name).to_owned(),
            None => format!("reg{index}"),
        },
        Isa::Mips64 => match vlk_arch::arch::mips64::NAMES.get(index as usize) {
            Some(name) => (*name).to_owned(),
            None => format!("reg{index}"),
        },
        Isa::PowerPc | Isa::PowerPc64 => match vlk_arch::arch::powerpc::NAMES.get(index as usize) {
            Some(name) => (*name).to_owned(),
            None if (vlk_arch::arch::powerpc::F0..vlk_arch::arch::powerpc::F0 + 32)
                .contains(&index) =>
            {
                format!("f{}", index - vlk_arch::arch::powerpc::F0)
            }
            None if (vlk_arch::arch::powerpc::VS_SECOND..vlk_arch::arch::powerpc::V0)
                .contains(&index) =>
            {
                format!("vs{}_dw1", index - vlk_arch::arch::powerpc::VS_SECOND)
            }
            None if (vlk_arch::arch::powerpc::V0..vlk_arch::arch::powerpc::V0 + 64)
                .contains(&index) =>
            {
                let offset = index - vlk_arch::arch::powerpc::V0;
                format!("v{}_dw{}", offset / 2, offset % 2)
            }
            None => vlk_arch::arch::powerpc::condition_name(index)
                .unwrap_or_else(|| format!("reg{index}")),
        },
        Isa::Wasm32 => {
            use vlk_arch::arch::wasm::{LOCAL0, SP, TRANSFER};
            match index {
                _ if index < TRANSFER => format!("x{index}"),
                SP => "sp".to_owned(),
                _ if index >= LOCAL0 => format!("l{}", index - LOCAL0),
                _ => format!("reg{index}"),
            }
        }
        Isa::Unsupported => format!("reg{index}"),
    }
}

#[cfg(test)]
mod tests;
