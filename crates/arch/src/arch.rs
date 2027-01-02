use vlk_base::target::Isa;

/// The number of a register: one of the machine, a temporary, a variable or an SSA value.
pub type RegisterIndex = u32;

pub const RETURN: RegisterIndex = 0;

/// How far on either side of the stack pointer a function starts with an
/// address is taken to be in the stack.
pub const STACK_SPAN: u64 = 1 << 24;

pub mod x86 {
    use super::RegisterIndex;

    #[must_use]
    pub fn bits(isa: super::Isa) -> u32 {
        if isa == super::Isa::I386 { 32 } else { 64 }
    }

    pub const RAX: RegisterIndex = 0;
    pub const RCX: RegisterIndex = 1;
    pub const RDX: RegisterIndex = 2;
    pub const RBX: RegisterIndex = 3;
    pub const RSP: RegisterIndex = 4;
    pub const RBP: RegisterIndex = 5;
    pub const FS_BASE: RegisterIndex = 16;
    pub const GS_BASE: RegisterIndex = 17;
    /// The low 64 bits of xmm0; each xmm register is a pair of slots, low
    /// half first.
    pub const XMM0: RegisterIndex = 18;
    /// Bits 128 to 191 of ymm0, then 192 to 255; each ymm register's upper
    /// half is a pair of slots in the same order as the xmm ones.
    pub const YMM_UPPER: RegisterIndex = 50;

    /// The bytes of a `long double` that hold its value, as a summary counts the float a
    /// function returns.
    pub const EXTENDED_BYTES: u8 = 10;

    /// Bits 256 to 511 of zmm0 to zmm15, four slots each, lowest first.
    pub const ZMM_UPPER: RegisterIndex = 82;
    /// zmm16 to zmm31, eight slots each, lowest first.
    pub const ZMM16: RegisterIndex = 146;
    /// The opmask registers k0 to k7, one slot each.
    pub const K0: RegisterIndex = 274;
    /// The x87 registers by their place on the register stack, st(0) to
    /// st(7), two slots each: the 64-bit significand, then the sign and the
    /// exponent in the low 16 bits.
    pub const ST0: RegisterIndex = 282;
    /// The floats the values of the ten places above were widened from, which no
    /// instruction names: the single and then the double of each register of the
    /// x87 stack, and of the two values an instruction may hold aside.
    pub const X87_FLOATS: RegisterIndex = 298;
    /// The `float` or `double` a call on i386 returned, as its bits. The
    /// convention returns it in st(0), widened; no instruction names this one.
    pub const X87_RESULT: RegisterIndex = 318;
    /// The condition bits C0 to C3 of the status word, as the last x87 comparison or
    /// remainder left them.
    pub const X87_STATUS: RegisterIndex = 319;
    pub const SLOTS: RegisterIndex = 320;

    /// The slot of st(`position`): its significand, or, where `high` is
    /// set, its sign and exponent.
    #[must_use]
    pub fn st(position: u16, high: bool) -> RegisterIndex {
        ST0 + 2 * RegisterIndex::from(position) + RegisterIndex::from(high)
    }

    /// The slot that holds the bits 128 above those of an xmm slot.
    #[must_use]
    pub fn upper(slot: RegisterIndex) -> RegisterIndex {
        YMM_UPPER + (slot - XMM0)
    }

    /// The slot holding bits `64 * part` to `64 * part + 63` of vector
    /// register `number`, zmm0 to zmm31; None past them.
    #[must_use]
    pub fn vector_slot(number: RegisterIndex, part: RegisterIndex) -> Option<RegisterIndex> {
        Some(match (number, part) {
            (0..16, 0..2) => XMM0 + 2 * number + part,
            (0..16, 2..4) => YMM_UPPER + 2 * number + part - 2,
            (0..16, 4..8) => ZMM_UPPER + 4 * number + part - 4,
            (16..32, 0..8) => ZMM16 + 8 * (number - 16) + part,
            _ => return None,
        })
    }

    #[must_use]
    pub fn vector_part(slot: RegisterIndex) -> Option<(RegisterIndex, RegisterIndex)> {
        Some(match slot {
            _ if (XMM0..YMM_UPPER).contains(&slot) => ((slot - XMM0) / 2, (slot - XMM0) % 2),
            _ if (YMM_UPPER..ZMM_UPPER).contains(&slot) => {
                ((slot - YMM_UPPER) / 2, 2 + (slot - YMM_UPPER) % 2)
            }
            _ if (ZMM_UPPER..ZMM16).contains(&slot) => {
                ((slot - ZMM_UPPER) / 4, 4 + (slot - ZMM_UPPER) % 4)
            }
            _ if (ZMM16..K0).contains(&slot) => (16 + (slot - ZMM16) / 8, (slot - ZMM16) % 8),
            _ => return None,
        })
    }

    #[cfg(test)]
    mod tests;
}

pub mod aarch64 {
    use super::RegisterIndex;

    /// The EL0 software thread identifier, used as the thread-local base.
    pub const TPIDR_EL0: RegisterIndex = 96;
    pub const LR: RegisterIndex = 30;
    pub const SP: RegisterIndex = 31;
    /// The low 64 bits of v0; each vector register is a pair of slots, low
    /// half first.
    pub const V0: RegisterIndex = 32;

    /// The page the instruction `word` at `pc` forms, where it is an `adrp`.
    pub fn page(word: u32, pc: u64) -> Option<u64> {
        let immediate = (word >> 5 & 0x7_ffff) << 2 | word >> 29 & 3;
        let pages = i64::from((immediate << 11) as i32 >> 11);
        (word & 0x9f00_0000 == 0x9000_0000).then(|| (pc & !0xfff).wrapping_add_signed(pages << 12))
    }

    /// What an `add` (immediate, 64-bit) adds.
    pub fn added(word: u32) -> Option<u64> {
        let shift = if word & (1 << 22) != 0 { 12 } else { 0 };
        (word & 0xff80_0000 == 0x9100_0000).then(|| u64::from((word >> 10) & 0xfff) << shift)
    }

    /// The target of a `b` or `bl` at `pc`.
    pub fn branch_target(word: u32, pc: u64) -> Option<u64> {
        let offset = i64::from((word << 6) as i32 >> 6) * 4;
        (word & 0x7c00_0000 == 0x1400_0000)
            .then(|| pc.checked_add_signed(offset))
            .flatten()
    }
}

pub mod riscv64 {
    use super::RegisterIndex;

    /// a0 to a7 come first, so that a0 is the return register; then the
    /// temporaries t0 to t6, the saved s0 to s11, and ra, sp, gp and tp.
    pub const RA: RegisterIndex = 27;
    pub const SP: RegisterIndex = 28;
    pub const GP: RegisterIndex = 29;
    pub const TP: RegisterIndex = 30;
    pub const S0: RegisterIndex = 15;
    /// f0; each float register is one slot.
    pub const F0: RegisterIndex = 32;

    /// The slot of integer register `number`; None for x0, which is zero.
    #[must_use]
    pub fn slot(number: u8) -> Option<RegisterIndex> {
        let number = RegisterIndex::from(number & 31);
        Some(match number {
            0 => return None,
            1 => RA,
            2 => SP,
            3 => GP,
            4 => TP,
            5..=7 => number + 3,
            8 | 9 => number + 7,
            10..=17 => number - 10,
            18..=27 => number - 1,
            _ => number - 17,
        })
    }

    pub const NAMES: [&str; 31] = [
        "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7", "t0", "t1", "t2", "t3", "t4", "t5", "t6",
        "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "ra", "sp", "gp",
        "tp",
    ];

    pub const FLOAT_NAMES: [&str; 32] = [
        "ft0", "ft1", "ft2", "ft3", "ft4", "ft5", "ft6", "ft7", "fs0", "fs1", "fa0", "fa1", "fa2",
        "fa3", "fa4", "fa5", "fa6", "fa7", "fs2", "fs3", "fs4", "fs5", "fs6", "fs7", "fs8", "fs9",
        "fs10", "fs11", "ft8", "ft9", "ft10", "ft11",
    ];
}

pub mod mips32 {
    use super::RegisterIndex;

    /// v0 and v1 come first, so that v0 is the return register; then a0 to
    /// a3, t0 to t9, s0 to s7, and at, k0, k1, gp, sp, fp and ra.
    pub const GP: RegisterIndex = 27;
    pub const SP: RegisterIndex = 28;
    pub const FP: RegisterIndex = 29;
    pub const RA: RegisterIndex = 30;
    /// The two halves of a product, or a remainder and its quotient.
    pub const HI: RegisterIndex = 31;
    pub const LO: RegisterIndex = 32;
    /// The thread pointer, read through hardware register 29.
    pub const THREAD: RegisterIndex = 33;
    /// f0 and f1; each pair of float registers, which together hold one
    /// double, is one slot, with the even register in its low half.
    pub const F0: RegisterIndex = 34;
    /// The first of the eight condition flags a float comparison sets.
    pub const FLAG0: RegisterIndex = 50;
    /// f1: where each float register holds a double, as in release 6, the
    /// odd registers have slots of their own, f1 to f31 in order; the even
    /// ones keep the slots of their pairs.
    pub const F1: RegisterIndex = 58;

    /// The slot of general register `number`; None for $zero.
    #[must_use]
    pub fn slot(number: u8) -> Option<RegisterIndex> {
        let number = RegisterIndex::from(number & 31);
        Some(match number {
            0 => return None,
            1 => 24,
            2..=15 => number - 2,
            16..=23 => number,
            24 | 25 => number - 10,
            26 | 27 => number - 1,
            28 => GP,
            29 => SP,
            30 => FP,
            _ => RA,
        })
    }

    pub const NAMES: [&str; 74] = [
        "v0", "v1", "a0", "a1", "a2", "a3", "t0", "t1", "t2", "t3", "t4", "t5", "t6", "t7", "t8",
        "t9", "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "at", "k0", "k1", "gp", "sp", "fp",
        "ra", "hi", "lo", "tp", "f0", "f2", "f4", "f6", "f8", "f10", "f12", "f14", "f16", "f18",
        "f20", "f22", "f24", "f26", "f28", "f30", "fcc0", "fcc1", "fcc2", "fcc3", "fcc4", "fcc5",
        "fcc6", "fcc7", "f1", "f3", "f5", "f7", "f9", "f11", "f13", "f15", "f17", "f19", "f21",
        "f23", "f25", "f27", "f29", "f31",
    ];
}

pub mod mips64 {
    //! The general registers, HI, LO and the thread pointer have the slots
    //! they have on MIPS32; each of the 32 float registers is one slot.
    use super::RegisterIndex;

    pub use super::mips32::{FP, GP, HI, LO, RA, SP, THREAD, slot};

    pub const F0: RegisterIndex = 34;
    pub const FLAG0: RegisterIndex = 66;

    pub const NAMES: [&str; 74] = [
        "v0", "v1", "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7", "t0", "t1", "t2", "t3", "t8",
        "t9", "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "at", "k0", "k1", "gp", "sp", "fp",
        "ra", "hi", "lo", "tp", "f0", "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9", "f10",
        "f11", "f12", "f13", "f14", "f15", "f16", "f17", "f18", "f19", "f20", "f21", "f22", "f23",
        "f24", "f25", "f26", "f27", "f28", "f29", "f30", "f31", "fcc0", "fcc1", "fcc2", "fcc3",
        "fcc4", "fcc5", "fcc6", "fcc7",
    ];
}

pub mod powerpc {
    //! r3 to r10 come first, so that r3 is the return register; then r11,
    //! r12, r0, the saved r14 to r31, sp (r1), r2 and r13. Then the link and
    //! count registers, the carry and summary overflow bits of XER, f0 to
    //! f31, a slot each, and the 32 bits of the condition register, from cr0's
    //! less-than bit to cr7's summary overflow bit. Past those, the vector
    //! registers: f0 to f31 are the first doublewords of vs0 to vs31, whose
    //! second doublewords follow, and then v0 to v31 (vs32 to vs63), two
    //! slots each, the first doubleword before the second.
    use super::RegisterIndex;

    pub const R0: RegisterIndex = 10;
    pub const R31: RegisterIndex = 28;
    pub const SP: RegisterIndex = 29;
    pub const R2: RegisterIndex = 30;
    pub const R13: RegisterIndex = 31;
    pub const LR: RegisterIndex = 32;
    pub const CTR: RegisterIndex = 33;
    pub const CA: RegisterIndex = 34;
    pub const SO: RegisterIndex = 35;
    pub const F0: RegisterIndex = 36;
    pub const CR0: RegisterIndex = 68;
    pub const SLOTS: RegisterIndex = 100;
    pub const VS_SECOND: RegisterIndex = 100;
    pub const V0: RegisterIndex = 132;

    /// The slots of the first and second doublewords of vector-scalar
    /// register `number`.
    #[must_use]
    pub fn doublewords(number: u8) -> (RegisterIndex, RegisterIndex) {
        let number = RegisterIndex::from(number & 63);
        if number < 32 {
            (F0 + number, VS_SECOND + number)
        } else {
            let first = V0 + 2 * (number - 32);
            (first, first + 1)
        }
    }

    /// The slot of general register `number`.
    #[must_use]
    pub fn slot(number: u8) -> RegisterIndex {
        let number = RegisterIndex::from(number & 31);
        match number {
            0 => R0,
            1 => SP,
            2 => R2,
            3..=10 => number - 3,
            11 | 12 => number - 3,
            13 => R13,
            _ => number - 3,
        }
    }

    /// The slot of condition register bit `bit`, 0 being cr0's less-than.
    #[must_use]
    pub fn condition(bit: u8) -> RegisterIndex {
        CR0 + RegisterIndex::from(bit & 31)
    }

    pub const NAMES: [&str; 36] = [
        "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11", "r12", "r0", "r14", "r15", "r16",
        "r17", "r18", "r19", "r20", "r21", "r22", "r23", "r24", "r25", "r26", "r27", "r28", "r29",
        "r30", "r31", "sp", "r2", "r13", "lr", "ctr", "ca", "so",
    ];

    /// The name of a condition register bit's slot, as `cr0_lt`.
    #[must_use]
    pub fn condition_name(index: RegisterIndex) -> Option<String> {
        let bit = index.checked_sub(CR0).filter(|bit| *bit < 32)?;
        let kind = ["lt", "gt", "eq", "so"][(bit % 4) as usize];
        Some(format!("cr{}_{kind}", bit / 4))
    }
}

pub mod wasm {
    //! The first registers carry a call's arguments and results, the first
    //! argument and result in the same register. The stack pointer, a global
    //! of the module, follows them. A function's locals, and past them its
    //! operand stack, are registers of their own, past every slot a register
    //! set holds: no call reaches them.

    use super::RegisterIndex;

    /// How many parameters or results a function may have: as many slots as
    /// a register set holds beside the stack pointer.
    pub const TRANSFER: RegisterIndex = 383;
    pub const SP: RegisterIndex = TRANSFER;
    pub const LOCAL0: RegisterIndex = 0x200;
    /// The first register past those a function may name.
    pub const LOCAL_END: RegisterIndex = 0x1000;
    /// How far past the register of a vector's lower half that of its upper half lies: a
    /// function that holds a vector has half as many locals and slots.
    pub const UPPER: RegisterIndex = (LOCAL_END - LOCAL0) / 2;

    /// Where the code, the imported functions and the globals lie: past
    /// the 4 GiB of linear memory a 32-bit address reaches, which keeps its
    /// own addresses. Code lies at its offset in the file.
    pub const CODE: u64 = 1 << 32;
    pub const IMPORTS: u64 = 2 << 32;
    pub const GLOBALS: u64 = 3 << 32;
}

pub mod arm32 {
    use super::RegisterIndex;

    /// D0; each pair of D registers also forms one Q register.
    pub const D0: RegisterIndex = 64;
    /// The four GE flags, as a mask with each byte all ones where its flag
    /// is set.
    pub const GE: RegisterIndex = 16;
    /// The sticky Q flag, zero or one.
    pub const Q: RegisterIndex = 17;
    /// The floating-point status register's condition flags, in its bits 31
    /// to 28, the other bits zero.
    pub const FPSCR_FLAGS: RegisterIndex = 18;
    /// The floating-point status register's sticky saturation flag, zero or
    /// one.
    pub const QC: RegisterIndex = 19;
}

/// The supported architectures' register slots: general registers, segment
/// bases, vector parts, mask and x87 registers; x86's are the most.
#[must_use]
pub fn machine_registers() -> std::ops::Range<RegisterIndex> {
    0..x86::SLOTS
}

/// Whether `register` is one of the slots AVX-512 adds (the zmm bits above
/// the ymm ones, zmm16 to zmm31 and the mask registers), or past every slot
/// `isa` has otherwise. A function pays for them only once it names them.
#[must_use]
pub fn rarely_named_slot(isa: Isa, register: RegisterIndex) -> bool {
    match isa {
        Isa::X86_64 => (x86::ZMM_UPPER..x86::ST0).contains(&register),
        Isa::PowerPc | Isa::PowerPc64 => register >= powerpc::SLOTS,
        _ => register >= aarch64::V0 + 64,
    }
}

/// The slots of the registers that hold integers and addresses, the stack pointer and the
/// link register among them.
#[must_use]
pub fn integer_registers(isa: Isa) -> std::ops::Range<RegisterIndex> {
    match isa {
        Isa::I386 => 0..8,
        Isa::X86_64 => 0..16,
        Isa::AArch64 | Isa::RiscV32 | Isa::RiscV64 => 0..31,
        Isa::Arm32 => 0..15,
        Isa::Mips32 | Isa::Mips64 => 0..33,
        Isa::PowerPc | Isa::PowerPc64 => 0..powerpc::F0,
        // And the operand stack.
        Isa::Wasm32 => 0..wasm::LOCAL_END,
        Isa::Unsupported => 0..0,
    }
}

/// The slots of the x87 register stack.
#[must_use]
pub fn x87_registers(isa: Isa) -> std::ops::Range<RegisterIndex> {
    match isa {
        Isa::I386 | Isa::X86_64 => x86::ST0..x86::SLOTS,
        _ => 0..0,
    }
}

#[must_use]
pub fn mask_registers(isa: Isa) -> std::ops::Range<RegisterIndex> {
    match isa {
        Isa::I386 | Isa::X86_64 => x86::K0..x86::ST0,
        _ => 0..0,
    }
}

/// Whether a store of the constant `value` needs no register to hold it.
#[must_use]
pub fn stores_constant(isa: Isa, value: u64) -> bool {
    match isa {
        Isa::X86_64 | Isa::I386 | Isa::Wasm32 => true,
        // The zero register.
        Isa::AArch64 | Isa::RiscV32 | Isa::RiscV64 | Isa::Mips32 | Isa::Mips64 => value == 0,
        Isa::Arm32 | Isa::PowerPc | Isa::PowerPc64 | Isa::Unsupported => false,
    }
}

/// The high half of the vector register whose low half is `low`, where instructions name the
/// two only together.
#[must_use]
pub fn high_half(isa: Isa, low: RegisterIndex) -> Option<RegisterIndex> {
    let high = match isa {
        Isa::Arm32 => return None,
        Isa::PowerPc | Isa::PowerPc64 if (powerpc::F0..powerpc::F0 + 32).contains(&low) => {
            low - powerpc::F0 + powerpc::VS_SECOND
        }
        _ => low + 1,
    };
    (vector_half(isa, low) == Some(false) && vector_half(isa, high) == Some(true)).then_some(high)
}

/// The slots of the lowest `bytes` of the vector register whose low half is `low`, lowest first.
#[must_use]
pub fn vector_slots(isa: Isa, low: RegisterIndex, bytes: u64) -> Vec<RegisterIndex> {
    let wide = matches!(isa, Isa::I386 | Isa::X86_64)
        .then(|| x86::vector_part(low))
        .flatten();
    (0..(bytes / 8) as RegisterIndex)
        .map(|part| match wide {
            Some((number, _)) => x86::vector_slot(number, part).expect("eight parts at most"),
            None => low + part,
        })
        .collect()
}

/// Whether `index` is half of a vector register: Some(true) for a high
/// half, Some(false) for a low one, which also holds a scalar float.
#[must_use]
pub fn vector_half(isa: Isa, index: RegisterIndex) -> Option<bool> {
    let (base, length) = match isa {
        // Past the xmm and ymm halves, only the low half of an xmm register
        // holds a scalar float.
        Isa::I386 | Isa::X86_64 if (x86::ZMM_UPPER..x86::K0).contains(&index) => {
            return x86::vector_part(index).map(|(_, part)| part != 0);
        }
        Isa::I386 | Isa::X86_64 => (x86::XMM0, 64),
        Isa::AArch64 => (aarch64::V0, 64),
        Isa::Arm32 => (arm32::D0, 32),
        Isa::RiscV32 | Isa::RiscV64 => {
            return (riscv64::F0..riscv64::F0 + 32)
                .contains(&index)
                .then_some(false);
        }
        // Each slot is a pair of float registers: one double, or two
        // singles.
        Isa::Mips32 => {
            return ((mips32::F0..mips32::F0 + 16).contains(&index)
                || (mips32::F1..mips32::F1 + 16).contains(&index))
            .then_some(false);
        }
        Isa::Mips64 => {
            return (mips64::F0..mips64::F0 + 32)
                .contains(&index)
                .then_some(false);
        }
        // The first doubleword of a vector-scalar register holds a scalar.
        Isa::PowerPc | Isa::PowerPc64 => {
            return if (powerpc::F0..powerpc::F0 + 32).contains(&index) {
                Some(false)
            } else if (powerpc::VS_SECOND..powerpc::VS_SECOND + 32).contains(&index) {
                Some(true)
            } else {
                (powerpc::V0..powerpc::V0 + 64)
                    .contains(&index)
                    .then(|| (index - powerpc::V0) % 2 == 1)
            };
        }
        Isa::Wasm32 | Isa::Unsupported => return None,
    };
    (base..base + length)
        .contains(&index)
        .then(|| (index - base) % 2 == 1)
}

#[must_use]
pub fn frame_pointer(isa: Isa) -> RegisterIndex {
    match isa {
        Isa::AArch64 => 29,
        Isa::Arm32 => 11,
        Isa::RiscV32 | Isa::RiscV64 => riscv64::S0,
        Isa::Mips32 | Isa::Mips64 => mips32::FP,
        Isa::PowerPc | Isa::PowerPc64 => powerpc::R31,
        // No register is set up as a frame pointer: the stack pointer.
        Isa::Wasm32 => wasm::SP,
        Isa::I386 | Isa::X86_64 | Isa::Unsupported => 5,
    }
}

#[must_use]
pub fn stack_pointer(isa: Isa) -> RegisterIndex {
    match isa {
        Isa::AArch64 => aarch64::SP,
        Isa::Arm32 => 13,
        Isa::RiscV32 | Isa::RiscV64 => riscv64::SP,
        Isa::Mips32 | Isa::Mips64 => mips32::SP,
        Isa::PowerPc | Isa::PowerPc64 => powerpc::SP,
        Isa::Wasm32 => wasm::SP,
        Isa::I386 | Isa::X86_64 | Isa::Unsupported => x86::RSP,
    }
}

/// The register that holds the return address where a function begins;
/// none on x86, where the call pushes it.
#[must_use]
pub fn link_register(isa: Isa) -> Option<RegisterIndex> {
    match isa {
        Isa::AArch64 => Some(aarch64::LR),
        Isa::Arm32 => Some(14),
        Isa::RiscV32 | Isa::RiscV64 => Some(riscv64::RA),
        Isa::Mips32 | Isa::Mips64 => Some(mips32::RA),
        Isa::PowerPc | Isa::PowerPc64 => Some(powerpc::LR),
        Isa::I386 | Isa::X86_64 | Isa::Wasm32 | Isa::Unsupported => None,
    }
}

#[inline]
pub fn code_address(isa: Isa, address: u64) -> u64 {
    if isa == Isa::Arm32 {
        address & !1
    } else {
        address
    }
}

/// Whether code keeps a 32-bit value sign-extended in its 64-bit register,
/// as RISC-V and MIPS64 do: there a sign extension from 32 bits is how any
/// `int` is held, and does not show a 64-bit value.
#[must_use]
pub fn extends_words(isa: Isa) -> bool {
    matches!(isa, Isa::RiscV64 | Isa::Mips64)
}

/// Whether the ABI leaves the upper half of a 64-bit register that holds an
/// `int` unspecified.
#[must_use]
pub fn leaves_upper_half(isa: Isa) -> bool {
    matches!(isa, Isa::X86_64 | Isa::AArch64)
}

/// The general registers that the IR keeps to 32 bits: reading one gives
/// no more than its low 32 bits.
#[must_use]
#[inline]
pub fn narrow_registers(isa: Isa) -> std::ops::Range<RegisterIndex> {
    match isa {
        Isa::I386 => 0..8,
        Isa::Arm32 => 0..16,
        Isa::X86_64
        | Isa::AArch64
        | Isa::RiscV32
        | Isa::RiscV64
        | Isa::Mips32
        | Isa::Mips64
        | Isa::PowerPc
        | Isa::PowerPc64
        | Isa::Wasm32
        | Isa::Unsupported => 0..0,
    }
}

/// The integer registers that a 32-bit instruction set keeps as 64-bit IR
/// registers holding zero-extended 32-bit values, the frame registers aside.
#[must_use]
pub fn word_registers(isa: Isa) -> std::ops::RangeInclusive<RegisterIndex> {
    match isa {
        Isa::Mips32 => 0..=mips32::LO,
        Isa::RiscV32 => 0..=riscv64::TP,
        Isa::PowerPc => 0..=powerpc::CTR,
        #[expect(clippy::reversed_empty_ranges, reason = "no registers")]
        Isa::X86_64
        | Isa::I386
        | Isa::AArch64
        | Isa::Arm32
        | Isa::RiscV64
        | Isa::Mips64
        | Isa::PowerPc64
        | Isa::Wasm32
        | Isa::Unsupported => 1..=0,
    }
}

/// The bits of `register` that the IR holds: 32 for the general registers
/// of a 32-bit instruction set, 64 for the rest, float registers included.
#[must_use]
pub fn register_bits(isa: Isa, register: RegisterIndex) -> u8 {
    if narrow_registers(isa).contains(&register) || word_registers(isa).contains(&register) {
        32
    } else {
        64
    }
}

/// The stack pointer and the register a compiler sets up as the frame
/// pointer, which the stack analysis follows at full width where the other
/// registers are word registers.
#[must_use]
pub fn frame_registers(isa: Isa) -> &'static [RegisterIndex] {
    match isa {
        Isa::Mips32 => &[mips32::SP, mips32::FP],
        Isa::RiscV32 => &[riscv64::SP, riscv64::S0],
        Isa::PowerPc => &[powerpc::SP, powerpc::R31],
        Isa::X86_64
        | Isa::I386
        | Isa::AArch64
        | Isa::Arm32
        | Isa::RiscV64
        | Isa::Mips64
        | Isa::PowerPc64
        | Isa::Wasm32
        | Isa::Unsupported => &[],
    }
}

/// Whether a 64-bit integer takes a pair of 32-bit registers.
#[must_use]
pub fn register_pairs(isa: Isa) -> bool {
    pointer_bytes(isa) == 4 && isa != Isa::Wasm32
}

/// Whether the division instructions fault where the divisor is zero.
#[must_use]
pub fn division_faults(isa: Isa) -> bool {
    matches!(isa, Isa::X86_64 | Isa::I386 | Isa::Wasm32)
}

/// The size of a pointer and an integer stack slot, in bytes.
#[must_use]
pub fn pointer_bytes(isa: Isa) -> u8 {
    match isa {
        Isa::I386 | Isa::Arm32 | Isa::RiscV32 | Isa::Mips32 | Isa::PowerPc | Isa::Wasm32 => 4,
        Isa::X86_64
        | Isa::AArch64
        | Isa::RiscV64
        | Isa::Mips64
        | Isa::PowerPc64
        | Isa::Unsupported => 8,
    }
}

/// The width of a pointer, and of a register that holds one, in bits.
#[must_use]
pub fn pointer_bits(isa: Isa) -> u8 {
    pointer_bytes(isa) * 8
}

/// The sizes, in bytes, of the C types whose size differs between targets.
/// `size_t`, `ptrdiff_t` and `intptr_t` are as wide as a pointer, and
/// `long long` and `intmax_t` are 8 bytes, on every target here.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DataModel {
    pub pointer: u8,
    /// 4 on ILP32 and Windows (LLP64), the pointer's size elsewhere (LP64).
    pub long: u8,
    pub long_double: u8,
}

impl DataModel {
    /// That of Linux on machines of 64-bit words.
    pub const LP64: Self = Self {
        pointer: 8,
        long: 8,
        long_double: 16,
    };
    /// That of Linux on machines of 32-bit words.
    pub const ILP32: Self = Self {
        pointer: 4,
        long: 4,
        long_double: 8,
    };

    #[must_use]
    pub fn of(isa: Isa, format: vlk_base::target::Format) -> Self {
        use vlk_base::target::Format;
        let pointer = pointer_bytes(isa);
        let windows = matches!(format, Format::Pe | Format::Coff);
        let apple = format == Format::MachO;
        let long_double = match isa {
            // The x87 extended format: 10 bytes, padded to 12 on 32-bit
            // Linux and to 16 elsewhere; Windows makes `long double` a double.
            Isa::X86_64 | Isa::I386 if windows => 8,
            Isa::I386 if !apple => 12,
            Isa::X86_64 | Isa::I386 => 16,
            Isa::AArch64 if windows || apple => 8,
            Isa::Arm32 | Isa::Mips32 => 8,
            Isa::AArch64
            | Isa::RiscV32
            | Isa::RiscV64
            | Isa::Mips64
            | Isa::PowerPc
            | Isa::PowerPc64
            | Isa::Wasm32
            | Isa::Unsupported => 16,
        };
        Self {
            pointer,
            long: if windows { 4 } else { pointer },
            long_double,
        }
    }
}

/// The format of C's `long double` on the target, where a file does not record another.
#[must_use]
pub fn long_double(
    isa: Isa,
    format: vlk_base::target::Format,
) -> Option<vlk_base::target::LongDouble> {
    use vlk_base::target::{Format, LongDouble};
    match isa {
        Isa::AArch64 if matches!(format, Format::Pe | Format::Coff | Format::MachO) => None,
        Isa::RiscV64 | Isa::AArch64 => Some(LongDouble::Quad),
        Isa::PowerPc64 => Some(LongDouble::Pair),
        _ => None,
    }
}

/// The sizes in bytes of the vectors the platforms of the instruction set pass in one
/// vector register, where the code is built for registers that wide.
#[must_use]
pub fn vector_sizes(isa: Isa) -> &'static [u64] {
    match isa {
        Isa::AArch64 => &[8, 16],
        Isa::X86_64 => &[16, 32, 64],
        Isa::PowerPc64 => &[16],
        _ => &[],
    }
}

#[cfg(test)]
mod tests;
