//! The temporaries the lifters keep values in apart from the machine's own
//! registers, from `TEMP_BASE`. Two share a number only where no instruction
//! set uses both; `ALL` lists each with the instruction sets that use it.

use super::{EXCEPTION, EXCHANGE, FLAG_CARRIED, FLAG_OPERANDS, SELECTOR, SWITCH_INDEX, TEMP_BASE};
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;

/// Whether the zero flag a block receives from the blocks before it is set.
pub const ZERO_CARRIED: RegisterIndex = TEMP_BASE + 0x4c;
/// The x86 direction flag. The emulator keeps it across calls as machine
/// state on every instruction set, so no other instruction set uses it.
pub const DIRECTION: RegisterIndex = TEMP_BASE + 0x4d;
/// The flags an x86 string compare leaves, as `lahf` lays them out, and the
/// overflow flag.
pub const STRING_FLAGS: RegisterIndex = TEMP_BASE + 0x4e;
pub const STRING_OVERFLOW: RegisterIndex = TEMP_BASE + 0x4f;
/// A flag the x86 string compare saves where the flags before it do not
/// decide it.
pub const STRING_UNKNOWN: RegisterIndex = TEMP_BASE + 0x57;
/// The arguments, the remainder and the result of a call that passes or
/// returns a doubleword in a pair of 32-bit registers.
pub const PAIR_RESULTS: [RegisterIndex; 4] = [
    TEMP_BASE + 0x50,
    TEMP_BASE + 0x51,
    TEMP_BASE + 0x52,
    TEMP_BASE + 0x53,
];
/// The outputs of an `AArch64` system register read or exclusive access.
pub const AARCH64_OUTPUTS: RegisterIndex = TEMP_BASE + 0x50;
/// The flags carried into a block as a byte laid out as x86's `lahf` gives
/// them, and the overflow flag.
pub const CONDITION_BYTE: RegisterIndex = TEMP_BASE + 0x55;
pub const CONDITION_OVERFLOW: RegisterIndex = TEMP_BASE + 0x56;
/// The value of a register the flags pass in, while the values of several
/// that read each other are assigned.
pub const FLAG_DISPLACED: RegisterIndex = TEMP_BASE + 0x54;
/// The outputs of x86 `cpuid`, `rdtsc` and the other machine instructions.
pub const X86_OUTPUTS: RegisterIndex = TEMP_BASE + 0x58;
/// The operands of an ARM32 floating-point compare, and the status it sets.
pub const ARM32_COMPARE_LEFT: RegisterIndex = TEMP_BASE + 0x5c;
pub const ARM32_COMPARE_RIGHT: RegisterIndex = TEMP_BASE + 0x5d;
pub const ARM32_FLOAT_STATUS: RegisterIndex = TEMP_BASE + 0x5e;
/// The old value an `AArch64` atomic access reads.
pub const AARCH64_ATOMIC: RegisterIndex = TEMP_BASE + 0x60;
/// The output of a MIPS or RISC-V machine instruction: an exclusive access
/// or a floating-point control register access.
pub const MIPS_OUTPUT: RegisterIndex = TEMP_BASE + 0x60;
pub const RISCV_OUTPUT: RegisterIndex = TEMP_BASE + 0x60;
/// What a compare-exchange found that replaces an exclusive load and store of
/// ARM32, MIPS, PowerPC or RISC-V.
pub const EXCLUSIVE_OBSERVED: RegisterIndex = TEMP_BASE + 0x61;
/// The outputs of an x86 atomic instruction, and the accumulator and data
/// registers `cmpxchg16b` writes.
pub const X86_ATOMIC: RegisterIndex = TEMP_BASE + 0x60;
/// The values a MIPS instruction holds while it writes their sources, the
/// address of an unaligned halfword, and a byte-swapped word.
pub const MIPS_HELD: [RegisterIndex; 2] = [TEMP_BASE + 0x62, TEMP_BASE + 0x63];
pub const MIPS_HALF_ADDRESS: RegisterIndex = TEMP_BASE + 0x64;
pub const MIPS_SWAPPED: RegisterIndex = TEMP_BASE + 0x65;
/// The values an x86 EVEX instruction holds while it writes their sources.
pub const X86_HELD: RegisterIndex = TEMP_BASE + 0x70;
pub const X86_HELD_COUNT: RegisterIndex = 32;
/// What an x86 instruction that uses its operand in memory more than once read there.
pub const X86_READ: std::ops::Range<RegisterIndex> = TEMP_BASE + 0x90..TEMP_BASE + 0x98;
/// The values an ARM32 vector instruction holds while it writes their
/// sources.
pub const ARM32_HELD: RegisterIndex = TEMP_BASE + 0x70;
pub const ARM32_HELD_COUNT: RegisterIndex = 16;
/// The PowerPC temporaries whose values outlive the instruction that sets
/// them: the reservation, held values, a condition field and the single
/// each float register holds.
pub const POWERPC: std::ops::Range<RegisterIndex> = TEMP_BASE + 0x80..TEMP_BASE + 0xc0;
/// A parameter passed in a pair of 32-bit core registers, numbered from
/// here by its first register, and a float passed in a single register
/// that shares its double register, numbered by the single.
pub const PARAMETERS: RegisterIndex = TEMP_BASE + 0xc0;
pub const SINGLE_PARAMETERS: RegisterIndex = TEMP_BASE + 0xe0;

/// A run of temporaries and the instruction sets that use it.
pub struct Temporary {
    pub name: &'static str,
    pub first: RegisterIndex,
    pub count: RegisterIndex,
    pub isas: &'static [Isa],
}

const EVERY: &[Isa] = &[
    Isa::X86_64,
    Isa::I386,
    Isa::AArch64,
    Isa::Arm32,
    Isa::RiscV32,
    Isa::RiscV64,
    Isa::Mips32,
    Isa::Mips64,
    Isa::PowerPc,
    Isa::PowerPc64,
    Isa::Wasm32,
];
const X86: &[Isa] = &[Isa::X86_64, Isa::I386];
/// The instruction sets with flags that carry between blocks.
const FLAGS: &[Isa] = &[Isa::Arm32, Isa::AArch64, Isa::I386, Isa::X86_64];
/// The instruction sets that pass a doubleword in two registers.
const PAIRS: &[Isa] = &[
    Isa::I386,
    Isa::Arm32,
    Isa::RiscV32,
    Isa::Mips32,
    Isa::PowerPc,
];
const MIPS: &[Isa] = &[Isa::Mips32, Isa::Mips64];

const fn one(name: &'static str, first: RegisterIndex, isas: &'static [Isa]) -> Temporary {
    Temporary {
        name,
        first,
        count: 1,
        isas,
    }
}

pub const ALL: &[Temporary] = &[
    one("flag operand 0", FLAG_OPERANDS[0], EVERY),
    one("flag operand 1", FLAG_OPERANDS[1], EVERY),
    one("flag operand 2", FLAG_OPERANDS[2], EVERY),
    one("flag operand 3", FLAG_OPERANDS[3], EVERY),
    Temporary {
        name: "flag operands of earlier instructions",
        first: FLAG_OPERANDS[4],
        count: 4,
        isas: EVERY,
    },
    one("exchange", EXCHANGE, EVERY),
    Temporary {
        name: "flags carried",
        first: FLAG_CARRIED[0],
        count: 4,
        isas: EVERY,
    },
    Temporary {
        name: "flags of earlier instructions carried",
        first: FLAG_CARRIED[4],
        count: 4,
        isas: EVERY,
    },
    one("switch index", SWITCH_INDEX, EVERY),
    one("exception", EXCEPTION, EVERY),
    one("selector", SELECTOR, EVERY),
    one(
        "zero carried",
        ZERO_CARRIED,
        &[Isa::Arm32, Isa::I386, Isa::X86_64],
    ),
    one("direction", DIRECTION, EVERY),
    one("string flags", STRING_FLAGS, X86),
    one("string overflow", STRING_OVERFLOW, X86),
    one("string unknown", STRING_UNKNOWN, X86),
    Temporary {
        name: "pair results",
        first: PAIR_RESULTS[0],
        count: 4,
        isas: PAIRS,
    },
    Temporary {
        name: "aarch64 outputs",
        first: AARCH64_OUTPUTS,
        count: 2,
        isas: &[Isa::AArch64],
    },
    one("condition byte", CONDITION_BYTE, FLAGS),
    one("condition overflow", CONDITION_OVERFLOW, FLAGS),
    one("flag displaced", FLAG_DISPLACED, EVERY),
    Temporary {
        name: "x86 outputs",
        first: X86_OUTPUTS,
        count: 4,
        isas: X86,
    },
    one("arm32 compare left", ARM32_COMPARE_LEFT, &[Isa::Arm32]),
    one("arm32 compare right", ARM32_COMPARE_RIGHT, &[Isa::Arm32]),
    one("arm32 float status", ARM32_FLOAT_STATUS, &[Isa::Arm32]),
    one("aarch64 atomic", AARCH64_ATOMIC, &[Isa::AArch64]),
    one("mips output", MIPS_OUTPUT, MIPS),
    one("riscv output", RISCV_OUTPUT, &[Isa::RiscV32, Isa::RiscV64]),
    one(
        "exclusive observed",
        EXCLUSIVE_OBSERVED,
        &[
            Isa::Arm32,
            Isa::RiscV32,
            Isa::RiscV64,
            Isa::Mips32,
            Isa::Mips64,
            Isa::PowerPc,
            Isa::PowerPc64,
        ],
    ),
    Temporary {
        name: "x86 atomic",
        first: X86_ATOMIC,
        count: 6,
        isas: X86,
    },
    Temporary {
        name: "mips held",
        first: MIPS_HELD[0],
        count: 2,
        isas: MIPS,
    },
    one("mips half address", MIPS_HALF_ADDRESS, MIPS),
    one("mips swapped", MIPS_SWAPPED, MIPS),
    Temporary {
        name: "x86 held",
        first: X86_HELD,
        count: X86_HELD_COUNT,
        isas: X86,
    },
    Temporary {
        name: "x86 read",
        first: X86_READ.start,
        count: X86_READ.end - X86_READ.start,
        isas: X86,
    },
    Temporary {
        name: "arm32 held",
        first: ARM32_HELD,
        count: ARM32_HELD_COUNT,
        isas: &[Isa::Arm32],
    },
    Temporary {
        name: "powerpc",
        first: POWERPC.start,
        count: POWERPC.end - POWERPC.start,
        isas: &[Isa::PowerPc, Isa::PowerPc64],
    },
    Temporary {
        name: "parameters",
        first: PARAMETERS,
        count: 32,
        isas: PAIRS,
    },
    Temporary {
        name: "single parameters",
        first: SINGLE_PARAMETERS,
        count: 32,
        isas: &[Isa::Arm32],
    },
];

#[cfg(test)]
mod tests;
