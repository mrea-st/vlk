use super::Registers;

/// The integer calling convention a call follows: which registers carry
/// its arguments and which it may overwrite.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Convention {
    Aapcs64,
    Aapcs32,
    /// The RISC-V convention with 64-bit integers and floats in registers:
    /// integers in a0 to a7 and floats in fa0 to fa7.
    Lp64,
    /// The RISC-V convention with 32-bit integers, and floats up to doubles
    /// in fa0 to fa7; a 64-bit integer takes two registers, low word first.
    Ilp32,
    /// The 32-bit MIPS convention: four integer arguments in a0 to a3, the
    /// rest on the stack past the 16 bytes kept for those four.
    O32,
    /// The 64-bit MIPS convention: eight arguments in a0 to a7, or the
    /// float registers f12 to f19 of the same places.
    N64,
    SysV,
    Win64,
    Cdecl,
    Stdcall,
    Fastcall,
    Thiscall,
    /// Go's internal register ABI on x86-64.
    GoAmd64,
    /// Go's internal register ABI on `AArch64`: integers in x0 to x15 and
    /// floating-point values in v0 to v15, both ways.
    GoArm64,
    /// A Linux system call on x86-64: the number in rax, then the
    /// arguments; it overwrites rax, rcx and r11.
    SyscallX86,
    /// A Linux i386 interrupt: eax, ebx, ecx, edx, esi, edi, ebp.
    SyscallI386,
    /// A Linux system call on `AArch64`: the number in x8, then the
    /// arguments; it overwrites x0.
    SyscallArm,
    /// A Linux system call on 32-bit MIPS: the number in v0, then the
    /// arguments in a0 to a3; it overwrites v0, v1 and a3.
    SyscallMips,
    /// A Linux system call on 64-bit MIPS: the number in v0, then the
    /// arguments in a0 to a5; it overwrites v0, v1 and a3.
    SyscallMips64,
    /// A Linux system call on RISC-V: the number in a7, then the arguments
    /// in a0 to a5; it overwrites a0.
    SyscallRiscv,
    /// The 32-bit PowerPC System V convention: eight integer arguments in
    /// r3 to r10 and eight floats in f1 to f8; a 64-bit integer takes two
    /// registers, high word first.
    PowerPc,
    /// A Linux system call on 32-bit PowerPC: the number in r0, then the
    /// arguments in r3 to r8; it overwrites r0 and r3 to r12, and sets cr0's
    /// summary overflow bit when the call failed.
    SyscallPowerPc,
    /// The 64-bit PowerPC ELF v2 convention: each argument has a doubleword
    /// place, an integer in r3 to r10 by its place and a float in the next of
    /// f1 to f13; the stack holds the places past the eighth.
    Elfv2,
    /// A Linux system call on 64-bit PowerPC, passed as on 32-bit PowerPC.
    SyscallPowerPc64,
    /// Go's write barrier on x86-64: it takes nothing, keeps every other
    /// register, and returns in r11 where to record the pointers about to
    /// be written.
    GoWriteBarrier,
    /// Go's assembly ABI on x86-64: arguments and results on the stack.
    GoAbi0,
    /// Go's assembly ABI on `AArch64`: arguments and results on the stack,
    /// past the slot at the stack pointer, which the call pushes nothing to.
    GoAbi0Arm64,
    /// A WebAssembly call: the arguments in the transfer registers in order,
    /// whatever their types, and the results from the first of them. A
    /// callee reaches nothing else of its caller but the stack pointer,
    /// which it keeps.
    Wasm,
}

/// The registers that carry a WebAssembly call's arguments and results.
const TRANSFER: [u16; 32] = {
    let mut registers = [0; 32];
    let mut index = 0;
    while index < registers.len() {
        registers[index] = index as u16;
        index += 1;
    }
    registers
};

/// What a function knows of its stack pointer on entry: it leaves
/// `residue` when divided by `modulus`, a power of two.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EntryAlignment {
    pub residue: u64,
    pub modulus: u64,
}

/// How a register holds an integer narrower than itself: its low `bits`,
/// and up to bit `width` copies of the top one of those when `signed`, else
/// zeros. The bits above `width`, if any, are not known.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Extension {
    pub bits: u8,
    pub width: u8,
    pub signed: bool,
}

impl Extension {
    /// `value` with the bits from `bits` up to `width` set as the extension
    /// sets them, and those above left as they are.
    #[must_use]
    pub fn apply(self, value: u64) -> u64 {
        let unused = 64 - u32::from(self.bits);
        let extended = if self.signed {
            (((value << unused) as i64) >> unused) as u64
        } else {
            (value << unused) >> unused
        };
        let field = u64::MAX >> (64 - u32::from(self.width));
        (value & !field) | (extended & field)
    }
}

impl Convention {
    /// How a register that passes an argument of type `ty` holds it, where
    /// the processor-specific ABI has the caller fix the bits above the
    /// type's. `format` tells Apple's `AArch64` ABI, which Mach-O files
    /// follow, from the standard one.
    ///
    /// - RISC-V widens a type narrower than 32 bits by its own signedness to
    ///   32 bits, then sign-extends every 32-bit value to the register's
    ///   width, `unsigned int` too (LP64 and ILP32).
    /// - MIPS n64 keeps every 32-bit value sign-extended, `unsigned int` too,
    ///   and extends narrower types by their own signedness; o32 promotes
    ///   bytes and halfwords to words.
    /// - PowerPC extends every integer narrower than its register by its
    ///   own signedness (ELF v2 and the 32-bit System V supplement).
    /// - The 32-bit Arm ABI extends an integer narrower than a word to a word.
    /// - Apple's `AArch64` ABI has the caller extend an argument narrower
    ///   than 32 bits to 32 bits, and leaves the bits above undefined.
    ///
    /// None where the ABI leaves those bits undefined: x86-64, under System V
    /// and Win64, the standard `AArch64` ABI, and the i386 System V ABI; and
    /// for Go's conventions and system calls.
    #[must_use]
    pub fn argument_extension(
        self,
        ty: &super::CType,
        format: vlk_base::target::Format,
    ) -> Option<Extension> {
        match self {
            Self::Aapcs64 if format == vlk_base::target::Format::MachO => extended(ty, 32, true),
            Self::O32 => extended(ty, 32, true),
            _ => self.result_extension(ty),
        }
    }

    /// How a register that returns a result of type `ty` holds it, where the
    /// processor-specific ABI has the callee fix the bits above the type's:
    /// as the first argument of that type for RISC-V, MIPS n64, the 32-bit
    /// Arm ABI and PowerPC. MIPS o32 and Apple's `AArch64` ABI say nothing of
    /// the bits a narrow result leaves.
    #[must_use]
    pub fn result_extension(self, ty: &super::CType) -> Option<Extension> {
        // RISC-V and MIPS n64 sign-extend a 32-bit value whatever its type.
        let word_signed = |extension: Extension| Extension {
            signed: extension.signed || extension.bits == 32,
            ..extension
        };
        match self {
            Self::Lp64 => extended(ty, 64, false).map(word_signed),
            Self::N64 => extended(ty, 64, true).map(word_signed),
            Self::Elfv2 => extended(ty, 64, false),
            Self::Ilp32 | Self::PowerPc | Self::Aapcs32 => extended(ty, 32, false),
            _ => None,
        }
    }

    /// The processor-specific ABIs align the stack before the call, so on x86-64 the return
    /// address leaves it 8 past a multiple of 16. None for Go's and the system call
    /// conventions, which promise nothing.
    #[must_use]
    pub fn entry_alignment(self) -> Option<EntryAlignment> {
        let (residue, modulus) = match self {
            Self::SysV | Self::Win64 => (8, 16),
            Self::Aapcs64
            | Self::Lp64
            | Self::Ilp32
            | Self::N64
            | Self::PowerPc
            | Self::Elfv2
            | Self::Wasm => (0, 16),
            Self::Aapcs32 | Self::O32 => (0, 8),
            Self::Cdecl | Self::Stdcall | Self::Fastcall | Self::Thiscall => (0, 4),
            Self::GoAmd64
            | Self::GoArm64
            | Self::GoAbi0
            | Self::GoAbi0Arm64
            | Self::GoWriteBarrier
            | Self::SyscallX86
            | Self::SyscallI386
            | Self::SyscallArm
            | Self::SyscallMips
            | Self::SyscallMips64
            | Self::SyscallRiscv
            | Self::SyscallPowerPc
            | Self::SyscallPowerPc64 => return None,
        };
        Some(EntryAlignment { residue, modulus })
    }

    #[must_use]
    pub fn of(isa: vlk_base::target::Isa, format: vlk_base::target::Format, go: bool) -> Self {
        use vlk_base::target::{Format, Isa};
        match isa {
            Isa::AArch64 if go => Self::GoArm64,
            Isa::AArch64 => Self::Aapcs64,
            Isa::Arm32 => Self::Aapcs32,
            Isa::RiscV32 => Self::Ilp32,
            Isa::RiscV64 => Self::Lp64,
            Isa::Mips32 => Self::O32,
            Isa::Mips64 => Self::N64,
            Isa::PowerPc => Self::PowerPc,
            Isa::PowerPc64 => Self::Elfv2,
            Isa::Wasm32 => Self::Wasm,
            Isa::I386 => Self::Cdecl,
            _ if go => Self::GoAmd64,
            _ if matches!(format, Format::Pe | Format::Coff) => Self::Win64,
            _ => Self::SysV,
        }
    }

    #[must_use]
    pub fn arguments(self) -> &'static [u16] {
        match self {
            Self::Cdecl | Self::Stdcall => &[],
            Self::Fastcall => &[1, 2],
            Self::Thiscall => &[1],
            Self::Aapcs64 | Self::Lp64 | Self::Ilp32 | Self::PowerPc | Self::Elfv2 => {
                &[0, 1, 2, 3, 4, 5, 6, 7]
            }
            Self::Aapcs32 => &[0, 1, 2, 3],
            Self::O32 => &[2, 3, 4, 5],
            Self::N64 => &[2, 3, 4, 5, 6, 7, 8, 9],
            Self::SysV => &[7, 6, 2, 1, 8, 9],
            Self::Win64 => &[1, 2, 8, 9],
            // rax, rbx, rcx, rdi, rsi, r8, r9, r10, r11.
            Self::GoAmd64 => &[0, 3, 1, 7, 6, 8, 9, 10, 11],
            Self::GoArm64 => &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
            Self::SyscallX86 => &[0, 7, 6, 2, 10, 8, 9],
            Self::SyscallI386 => &[0, 3, 1, 2, 6, 7, 5],
            Self::SyscallArm => &[8, 0, 1, 2, 3, 4, 5],
            Self::SyscallRiscv => &[7, 0, 1, 2, 3, 4, 5],
            Self::SyscallMips => &[0, 2, 3, 4, 5],
            Self::SyscallMips64 => &[0, 2, 3, 4, 5, 6, 7],
            Self::SyscallPowerPc | Self::SyscallPowerPc64 => &[10, 0, 1, 2, 3, 4, 5],
            Self::GoWriteBarrier | Self::GoAbi0 | Self::GoAbi0Arm64 => &[],
            Self::Wasm => &TRANSFER,
        }
    }

    /// Whether a 64-bit integer argument travels as two 32-bit words, in a pair of registers
    /// or on the stack.
    #[must_use]
    pub fn splits_wide_arguments(self) -> bool {
        matches!(
            self,
            Self::Cdecl | Self::Aapcs32 | Self::O32 | Self::Ilp32 | Self::PowerPc
        )
    }

    /// Whether a floating-point argument past the named ones of a variadic call takes the
    /// next integer register or stack slot, as the bits of its value or, on Windows x64 and
    /// PowerPC ELF v2, beside a copy in a float register. System V x86-64, `AArch64` and
    /// 32-bit PowerPC pass it in a float register instead.
    #[must_use]
    pub fn unnamed_floats_take_integer_places(self) -> bool {
        matches!(
            self,
            Self::Cdecl
                | Self::Aapcs32
                | Self::O32
                | Self::Ilp32
                | Self::Lp64
                | Self::N64
                | Self::Win64
                | Self::Elfv2
        )
    }

    /// How many leading arguments travel in registers whatever their types. A 64-bit argument
    /// split in two takes a pair, which some conventions align by skipping a register after an
    /// odd count, so the first `n` arguments take at most `2n` registers.
    #[must_use]
    pub fn register_arguments(self) -> usize {
        let registers = self.arguments().len();
        if self.splits_wide_arguments() {
            registers / 2
        } else {
            registers
        }
    }

    #[must_use]
    pub fn go_assembly(self) -> bool {
        matches!(self, Self::GoAbi0 | Self::GoAbi0Arm64)
    }

    /// Whether a function may return more than one integer in registers:
    /// Go's register ABI returns each result in one, and the System V,
    /// `AArch64` and ELF v2 conventions return a value of two words in two.
    #[must_use]
    pub fn several_results(self) -> bool {
        self.go_registers() || matches!(self, Self::SysV | Self::Aapcs64 | Self::Lp64 | Self::Elfv2)
    }

    /// Whether the convention is Go's register ABI, whose callee spills its
    /// register arguments to the area the caller reserves for them.
    #[must_use]
    pub fn go_registers(self) -> bool {
        matches!(self, Self::GoAmd64 | Self::GoArm64)
    }

    /// Where the arguments past the registers start, from the stack pointer
    /// on entry: past the return address on x86-64, and past the space
    /// Windows reserves for the register ones.
    #[must_use]
    pub fn stack_arguments(self) -> Option<i64> {
        match self {
            Self::Cdecl | Self::Stdcall | Self::Fastcall | Self::Thiscall => Some(4),
            Self::SysV | Self::PowerPc => Some(8),
            // Past the back chain, the condition and link register words,
            // the TOC pointer and the places of the register arguments.
            Self::Elfv2 => Some(96),
            Self::Win64 => Some(40),
            Self::Aapcs64 | Self::Aapcs32 | Self::Lp64 | Self::Ilp32 | Self::N64 => Some(0),
            Self::O32 => Some(16),
            Self::GoAbi0 | Self::GoAbi0Arm64 | Self::GoAmd64 | Self::GoArm64 => Some(8),
            Self::SyscallI386
            | Self::SyscallX86
            | Self::SyscallArm
            | Self::SyscallMips
            | Self::SyscallMips64
            | Self::SyscallRiscv
            | Self::SyscallPowerPc
            | Self::SyscallPowerPc64
            | Self::GoWriteBarrier
            | Self::Wasm => None,
        }
    }

    /// Bytes a call pushes before the callee runs: the return address.
    #[must_use]
    pub fn pushed_by_call(self) -> i64 {
        match self {
            Self::Cdecl | Self::Stdcall | Self::Fastcall | Self::Thiscall => 4,
            Self::Aapcs32
            | Self::Aapcs64
            | Self::Lp64
            | Self::Ilp32
            | Self::O32
            | Self::N64
            | Self::SyscallI386
            | Self::SyscallX86
            | Self::SyscallArm
            | Self::SyscallMips
            | Self::SyscallMips64
            | Self::SyscallRiscv
            | Self::PowerPc
            | Self::SyscallPowerPc
            | Self::Elfv2
            | Self::SyscallPowerPc64
            | Self::GoArm64
            | Self::GoAbi0Arm64
            | Self::Wasm => 0,
            Self::SysV | Self::Win64 | Self::GoAmd64 | Self::GoWriteBarrier | Self::GoAbi0 => 8,
        }
    }

    /// Floating-point argument registers, in order: the low halves of xmm0
    /// to xmm7 (xmm3 on Windows, xmm14 in Go's ABI), or of v0 to v7.
    #[must_use]
    pub fn float_arguments(self) -> &'static [u16] {
        match self {
            Self::Aapcs64 => &[32, 34, 36, 38, 40, 42, 44, 46],
            Self::Lp64 | Self::Ilp32 => &[42, 43, 44, 45, 46, 47, 48, 49],
            // f12 and f14.
            Self::O32 => &[40, 41],
            // f12 to f19.
            Self::N64 => &[46, 47, 48, 49, 50, 51, 52, 53],
            // f1 to f8.
            Self::PowerPc => &[37, 38, 39, 40, 41, 42, 43, 44],
            // f1 to f13.
            Self::Elfv2 => &[37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49],
            Self::SysV => &[18, 20, 22, 24, 26, 28, 30, 32],
            Self::Win64 => &[18, 20, 22, 24],
            Self::GoAmd64 => &[18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46],
            Self::GoArm64 => &[
                32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62,
            ],
            Self::Cdecl
            | Self::Stdcall
            | Self::Fastcall
            | Self::Thiscall
            | Self::Aapcs32
            | Self::SyscallI386
            | Self::SyscallX86
            | Self::SyscallArm
            | Self::SyscallMips
            | Self::SyscallMips64
            | Self::SyscallRiscv
            | Self::SyscallPowerPc
            | Self::SyscallPowerPc64
            | Self::GoWriteBarrier
            | Self::GoAbi0
            | Self::GoAbi0Arm64
            | Self::Wasm => &[],
        }
    }

    pub fn call_reads(self) -> impl Iterator<Item = u16> {
        self.arguments()
            .iter()
            .chain(self.float_arguments())
            .chain(self.call_extra())
            .copied()
    }

    /// A register holding the address called (from `addressing`) is no vector count: a
    /// variadic call sets al after choosing another register for the address. With
    /// `floats_named`, the floating-point arguments are named apart.
    #[must_use]
    pub fn call_reads_through(
        self,
        addressing: &rustc_hash::FxHashSet<u16>,
        floats_named: bool,
    ) -> Vec<u16> {
        let floats: &[u16] = if floats_named {
            &[]
        } else {
            self.float_arguments()
        };
        self.arguments()
            .iter()
            .chain(floats)
            .copied()
            .chain(
                self.call_extra()
                    .iter()
                    .copied()
                    .filter(|register| !addressing.contains(register)),
            )
            .collect()
    }

    /// The floating-point arguments, unless `floats_named`, and `AArch64`'s indirect result
    /// register. `SysV`'s vector count in al is left out: only a variadic callee reads it,
    /// and the pseudo-C leaves its setting out.
    #[must_use]
    pub fn unnamed_reads(self, floats_named: bool) -> Vec<u16> {
        let extra: &[u16] = match self {
            Self::SysV => &[],
            other => other.call_extra(),
        };
        let floats: &[u16] = if floats_named {
            &[]
        } else {
            self.float_arguments()
        };
        floats.iter().chain(extra).copied().collect()
    }

    /// The register a caller passes the address of a result returned in
    /// memory in, where that is no argument register.
    #[must_use]
    pub fn indirect_result(self) -> Option<u16> {
        (self == Self::Aapcs64).then_some(8)
    }

    /// Registers a call may read besides its arguments: `AArch64`'s indirect
    /// result register and the vector count a variadic `SysV` call takes in al.
    #[must_use]
    pub fn call_extra(self) -> &'static [u16] {
        match self {
            Self::Aapcs64 => &[8],
            Self::SysV => &[0],
            Self::Cdecl
            | Self::Stdcall
            | Self::Fastcall
            | Self::Thiscall
            | Self::Aapcs32
            | Self::Lp64
            | Self::Ilp32
            | Self::O32
            | Self::N64
            | Self::SyscallMips
            | Self::SyscallMips64
            | Self::Win64
            | Self::GoAmd64
            | Self::GoArm64
            | Self::SyscallI386
            | Self::SyscallX86
            | Self::SyscallArm
            | Self::SyscallRiscv
            | Self::PowerPc
            | Self::SyscallPowerPc
            | Self::Elfv2
            | Self::SyscallPowerPc64
            | Self::GoWriteBarrier
            | Self::GoAbi0
            | Self::GoAbi0Arm64
            | Self::Wasm => &[],
        }
    }

    /// The first, and those that carry a second half or further results. A call into Go's
    /// assembly ABI returns on the stack; the lifter moves its results there from the
    /// registers of Go's register ABI, which the call leaves changed.
    #[must_use]
    pub fn results(self) -> &'static [u16] {
        match self {
            Self::Cdecl | Self::Stdcall | Self::Fastcall | Self::Thiscall => &[0, 2],
            Self::SysV => &[0, 2, 18, 20],
            Self::Win64 => &[0, 18],
            Self::Aapcs64 => &[0, 1, 32, 34],
            Self::Aapcs32 => &[0, 1],
            // v0 and v1; f0 and f2.
            Self::O32 => &[0, 1, 34, 35],
            // v0 and v1; f0 and f2.
            Self::N64 => &[0, 1, 34, 36],
            Self::Lp64 | Self::Ilp32 => &[0, 1, 42, 43],
            // r3 and r4; f1 and f2.
            Self::PowerPc | Self::Elfv2 => &[0, 1, 37, 38],
            Self::GoAmd64 => &[0, 3, 1, 7, 6, 8, 9, 10, 11, 18, 20, 22, 24],
            Self::GoArm64 => &[
                0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 34, 36, 38,
            ],
            Self::SyscallI386 | Self::SyscallX86 | Self::SyscallArm | Self::SyscallRiscv => &[0],
            // v0, v1, which a call such as pipe gives a second value in,
            // and a3, which is not zero when the call failed.
            Self::SyscallMips | Self::SyscallMips64 => &[0, 1, 5],
            // r3, and cr0's summary overflow bit, set when the call failed.
            Self::SyscallPowerPc | Self::SyscallPowerPc64 => &[0, 71],
            Self::GoWriteBarrier => &[11],
            Self::GoAbi0 => &[0, 3, 1, 7, 6, 8, 9, 10, 11],
            Self::GoAbi0Arm64 => &[0, 1, 2, 3, 4, 5, 6, 7, 9],
            Self::Wasm => &[0],
        }
    }

    /// Registers a call may leave changed: those the callee's summary
    /// names, when it knows them, or else those the convention lets it.
    #[must_use]
    pub fn clobbered_by(self, known: Option<Registers>) -> Vec<u16> {
        match known {
            Some(known) => known.iter().collect(),
            None => self.clobbered().to_vec(),
        }
    }

    /// Whether a call may leave `register` changed: what [`Self::clobbered_by`]
    /// holds, asked of one register without building the list.
    #[must_use]
    pub fn clobbers_register(self, known: Option<Registers>, register: u16) -> bool {
        match known {
            Some(known) => known.contains(register),
            None => self.clobbered().contains(&register),
        }
    }

    /// Registers the convention keeps whatever the callee does: the stack
    /// pointer, and under Go's register ABI the goroutine, in r14 or x28,
    /// and on x86-64 the zero in xmm15.
    #[must_use]
    pub fn fixed(self) -> &'static [u16] {
        match self {
            Self::Cdecl | Self::Stdcall | Self::Fastcall | Self::Thiscall => &[4],
            Self::GoAmd64 => &[4, 14, 48, 49],
            Self::Aapcs32 => &[13],
            Self::Aapcs64 | Self::SyscallArm | Self::GoAbi0Arm64 => &[31],
            // And gp and tp, which no function changes.
            Self::Lp64 | Self::Ilp32 | Self::SyscallRiscv => &[28, 29, 30],
            Self::O32 | Self::N64 | Self::SyscallMips | Self::SyscallMips64 => &[28],
            // And r2 and r13, which hold the thread pointer and small data.
            // Under ELF v2, r2 holds the TOC pointer, which a caller
            // restores after the call.
            Self::PowerPc | Self::SyscallPowerPc | Self::Elfv2 | Self::SyscallPowerPc64 => {
                &[29, 30, 31]
            }
            Self::GoArm64 => &[28, 31],
            // The stack pointer, past the transfer registers.
            Self::Wasm => &[32],
            Self::SysV
            | Self::Win64
            | Self::SyscallI386
            | Self::SyscallX86
            | Self::GoWriteBarrier
            | Self::GoAbi0 => &[4],
        }
    }

    #[must_use]
    pub fn clobbered(self) -> &'static [u16] {
        match self {
            // And the link register x30, v0 to v7 and v16 to v31, and the
            // high halves of v8 to v15.
            Self::Aapcs64 => &[
                0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 30, 32, 33, 34,
                35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 55, 57, 59, 61, 63,
                64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84,
                85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
            ],
            // And every xmm and ymm register.
            Self::SysV => &[
                0, 1, 2, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30,
                31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51,
                52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72,
                73, 74, 75, 76, 77, 78, 79, 80, 81,
            ],
            // And xmm0 to xmm5, and the upper halves of every ymm register.
            Self::Win64 => &[
                0, 1, 2, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 50, 51, 52,
                53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73,
                74, 75, 76, 77, 78, 79, 80, 81,
            ],
            // Everything but rsp, rbp, r14 (the goroutine), r15 and xmm15,
            // which stays zero.
            Self::GoAmd64 | Self::GoAbi0 => &[
                0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
                29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 50, 51,
                52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72,
                73, 74, 75, 76, 77, 78, 79, 80, 81,
            ],
            // And the GE and Q flags and the floating-point condition and
            // saturation flags.
            Self::Aapcs32 => &[
                0, 1, 2, 3, 12, 14, 16, 17, 18, 19, 64, 65, 66, 67, 68, 69, 70, 71, 80, 81, 82, 83,
                84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
            ],
            Self::Cdecl | Self::Stdcall | Self::Fastcall | Self::Thiscall => &[
                0, 1, 2, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33,
            ],
            // a0 to a7, t0 to t6 and ra; ft0 to ft7, fa0 to fa7 and ft8 to
            // ft11.
            Self::Lp64 | Self::Ilp32 => &[
                0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 27, 32, 33, 34, 35, 36, 37, 38,
                39, 42, 43, 44, 45, 46, 47, 48, 49, 60, 61, 62, 63,
            ],
            // v0, v1, a0 to a3, t0 to t9, at, gp, which a callee sets for
            // itself, ra, HI and LO; f0 to f18, the condition flags, and the
            // odd float registers where each holds a double.
            Self::O32 => &[
                0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24, 27, 30, 31, 32, 34, 35,
                36, 37, 38, 39, 40, 41, 42, 43, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62,
                63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73,
            ],
            // v0, v1, a0 to a7, t0 to t3, t8, t9, at, ra, HI and LO; f0 to
            // f23 and the condition flags. Unlike o32, gp is the callee's
            // to keep.
            Self::N64 => &[
                0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24, 30, 31, 32, 34, 35, 36,
                37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57,
                66, 67, 68, 69, 70, 71, 72, 73,
            ],
            Self::SyscallMips | Self::SyscallMips64 => &[0, 1, 5],
            // r3 to r12, r0, ctr and cr0.
            Self::SyscallPowerPc | Self::SyscallPowerPc64 => {
                &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 33, 68, 69, 70, 71]
            }
            // r3 to r12, r0, lr, ctr, the XER bits, f0 to f13, cr0, cr1 and
            // cr5 to cr7, the second doublewords of vs0 to vs31, and v0 to
            // v19.
            Self::PowerPc | Self::Elfv2 => &[
                0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43,
                44, 45, 46, 47, 48, 49, 68, 69, 70, 71, 72, 73, 74, 75, 88, 89, 90, 91, 92, 93, 94,
                95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111,
                112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127,
                128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143,
                144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159,
                160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171,
            ],
            Self::SyscallX86 => &[0, 1, 11],
            Self::SyscallArm | Self::SyscallI386 | Self::SyscallRiscv => &[0],
            Self::GoWriteBarrier => &[11],
            Self::Wasm => &TRANSFER,
            // Everything but the stack pointer, the goroutine in x28 and the
            // frame pointer in x29, as on x86-64. A function that does set
            // x28, as setg, says so in the summary of its code.
            Self::GoArm64 | Self::GoAbi0Arm64 => &[
                0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
                23, 24, 25, 26, 27, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
                47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67,
                68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88,
                89, 90, 91, 92, 93, 94, 95,
            ],
        }
    }
}

/// How control reaches a callee, which decides what the transfer pushes
/// on the stack before the callee's first instruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CallKind {
    /// A call that returns here.
    Invoke,
    /// A jump to the callee in place of this function's return: the callee
    /// finds the stack as this function found it.
    Tail,
    /// A system call, which takes nothing on the stack.
    Syscall,
}

impl CallKind {
    /// Bytes the transfer pushes before the callee runs; None when the kind
    /// does not go with the ISA and convention.
    #[must_use]
    pub fn push_bytes(self, isa: vlk_base::target::Isa, convention: Convention) -> Option<i64> {
        use vlk_base::target::Isa;
        let syscall = match (isa, convention) {
            (Isa::AArch64, Convention::Aapcs64 | Convention::GoArm64 | Convention::GoAbi0Arm64)
            | (Isa::Arm32, Convention::Aapcs32)
            | (Isa::RiscV64, Convention::Lp64)
            | (Isa::RiscV32, Convention::Ilp32)
            | (Isa::Mips32, Convention::O32)
            | (Isa::Mips64, Convention::N64)
            | (Isa::PowerPc, Convention::PowerPc)
            | (Isa::PowerPc64, Convention::Elfv2)
            | (Isa::Wasm32, Convention::Wasm) => false,
            (
                Isa::I386,
                Convention::Cdecl
                | Convention::Stdcall
                | Convention::Fastcall
                | Convention::Thiscall,
            ) => false,
            (
                Isa::X86_64,
                Convention::SysV
                | Convention::Win64
                | Convention::GoAmd64
                | Convention::GoWriteBarrier
                | Convention::GoAbi0,
            ) => false,
            (Isa::AArch64, Convention::SyscallArm)
            | (Isa::RiscV32 | Isa::RiscV64, Convention::SyscallRiscv)
            | (Isa::Mips32, Convention::SyscallMips)
            | (Isa::Mips64, Convention::SyscallMips64)
            | (Isa::PowerPc, Convention::SyscallPowerPc)
            | (Isa::PowerPc64, Convention::SyscallPowerPc64)
            | (Isa::I386, Convention::SyscallI386)
            | (Isa::X86_64, Convention::SyscallX86) => true,
            _ => return None,
        };
        match (self, syscall) {
            (Self::Invoke, false) => Some(convention.pushed_by_call()),
            (Self::Tail, false) | (Self::Syscall, true) => Some(0),
            _ => None,
        }
    }

    /// Where the stack slot the callee finds at `callee_offset` from its
    /// entry stack pointer lies from the stack pointer at the transfer;
    /// None for a system call, a kind that does not fit, or an overflow.
    #[must_use]
    pub fn stack_offset(
        self,
        isa: vlk_base::target::Isa,
        convention: Convention,
        callee_offset: i64,
    ) -> Option<i64> {
        if self == Self::Syscall {
            return None;
        }
        let Some(pushed) = self.push_bytes(isa, convention) else {
            return None;
        };
        callee_offset.checked_sub(pushed)
    }
}

/// How a register `width` bits wide holds an integer of type `ty` narrower
/// than itself, extended by the type's own signedness; a plain `char` is
/// signed where `signed_char` says.
fn extended(ty: &super::CType, width: u8, signed_char: bool) -> Option<Extension> {
    let (bits, signed) = ty.integer()?;
    // A plain `char` is as signed as the ABI makes it, which its name does
    // not tell.
    let plain_char = matches!(
        ty,
        super::CType::Named(name)
            if name.split_whitespace().filter(|word| !matches!(*word, "const" | "volatile")).eq(["char"])
    );
    let bits = u8::try_from(bits).ok().filter(|bits| *bits < width)?;
    Some(Extension {
        bits,
        width,
        signed: if plain_char { signed_char } else { signed },
    })
}

#[cfg(test)]
mod tests {
    use super::{CallKind, Convention, Extension};
    use crate::types::CType;
    use vlk_base::target::{Format, Isa};

    fn named(name: &str) -> CType {
        CType::Named(name.to_owned())
    }

    fn extended(bits: u8, width: u8, signed: bool) -> Option<Extension> {
        Some(Extension {
            bits,
            width,
            signed,
        })
    }

    /// The extension of an argument of type `ty` and of a result of it.
    fn both(convention: Convention, ty: &str) -> (Option<Extension>, Option<Extension>) {
        let ty = named(ty);
        (
            convention.argument_extension(&ty, Format::Elf),
            convention.result_extension(&ty),
        )
    }

    #[test]
    fn risc_v_and_mips64_sign_extend_every_32_bit_integer() {
        for convention in [Convention::Lp64, Convention::N64] {
            for ty in [
                named("int"),
                named("unsigned int"),
                named("uint32_t"),
                CType::int(4, false),
                CType::I32,
            ] {
                assert_eq!(
                    convention.argument_extension(&ty, Format::Elf),
                    extended(32, 64, true),
                    "{ty:?}"
                );
                assert_eq!(
                    convention.result_extension(&ty),
                    extended(32, 64, true),
                    "{ty:?}"
                );
            }
            for (ty, bits, signed) in [
                ("unsigned short", 16, false),
                ("short", 16, true),
                ("unsigned char", 8, false),
                ("signed char", 8, true),
                ("_Bool", 8, false),
            ] {
                let expected = extended(bits, 64, signed);
                assert_eq!(both(convention, ty), (expected, expected), "{ty}");
            }
        }
    }

    #[test]
    fn power_elf_v2_extends_by_the_type_s_own_signedness() {
        for (ty, bits, signed) in [
            ("int", 32, true),
            ("unsigned int", 32, false),
            ("const short", 16, true),
            ("uint8_t", 8, false),
        ] {
            let expected = extended(bits, 64, signed);
            assert_eq!(both(Convention::Elfv2, ty), (expected, expected), "{ty}");
        }
    }

    /// The 32-bit Arm, RISC-V and PowerPC ABIs extend a narrow argument and
    /// result to the word by the type's signedness; a word is the register.
    #[test]
    fn the_32_bit_abis_extend_bytes_and_halfwords_both_ways() {
        for convention in [Convention::Aapcs32, Convention::Ilp32, Convention::PowerPc] {
            for (ty, bits, signed) in [
                ("short", 16, true),
                ("unsigned short", 16, false),
                ("signed char", 8, true),
                ("uint8_t", 8, false),
                ("_Bool", 8, false),
            ] {
                let expected = extended(bits, 32, signed);
                assert_eq!(both(convention, ty), (expected, expected), "{ty}");
            }
            for ty in ["int", "unsigned int", "long", "long long"] {
                assert_eq!(both(convention, ty), (None, None), "{convention:?} {ty}");
            }
        }
    }

    /// The o32 supplement has the caller promote bytes and halfwords, and
    /// says nothing of the bits above a narrow result.
    #[test]
    fn mips_o32_extends_narrow_arguments_alone() {
        assert_eq!(
            both(Convention::O32, "short"),
            (extended(16, 32, true), None)
        );
        assert_eq!(
            both(Convention::O32, "unsigned char"),
            (extended(8, 32, false), None)
        );
        assert_eq!(both(Convention::O32, "int"), (None, None));
    }

    /// Apple's `AArch64` ABI has the caller extend an argument narrower than
    /// 32 bits to 32 bits; the bits above, and a result's, stay undefined,
    /// as everything does under the standard ABI.
    #[test]
    fn apple_aarch64_extends_narrow_arguments_to_32_bits() {
        let apple = |ty: &str| Convention::Aapcs64.argument_extension(&named(ty), Format::MachO);
        assert_eq!(apple("short"), extended(16, 32, true));
        assert_eq!(apple("unsigned short"), extended(16, 32, false));
        assert_eq!(apple("bool"), extended(8, 32, false));
        assert_eq!(apple("int"), None);
        assert_eq!(apple("unsigned int"), None);
        assert_eq!(Convention::Aapcs64.result_extension(&named("short")), None);
        assert_eq!(both(Convention::Aapcs64, "short"), (None, None));
    }

    #[test]
    fn a_plain_char_is_as_signed_as_the_abi_makes_it() {
        for (convention, signed) in [
            (Convention::N64, true),
            (Convention::O32, true),
            (Convention::Lp64, false),
            (Convention::Ilp32, false),
            (Convention::Elfv2, false),
            (Convention::PowerPc, false),
            (Convention::Aapcs32, false),
        ] {
            let width = if convention.splits_wide_arguments() {
                32
            } else {
                64
            };
            assert_eq!(
                convention.argument_extension(&named("const char"), Format::Elf),
                extended(8, width, signed),
                "{convention:?}"
            );
        }
        assert_eq!(
            Convention::Aapcs64.argument_extension(&named("char"), Format::MachO),
            extended(8, 32, true)
        );
    }

    #[test]
    fn nothing_is_known_of_wide_values_or_where_the_abi_leaves_the_bits_open() {
        for convention in [Convention::Lp64, Convention::N64, Convention::Elfv2] {
            for ty in [
                named("long"),
                named("unsigned long"),
                named("uint64_t"),
                CType::U64,
                CType::pointer_to(named("int")),
                named("double"),
                named("float"),
                named("enum colour"),
                named("struct pair"),
                CType::Void,
            ] {
                assert_eq!(
                    convention.argument_extension(&ty, Format::Elf),
                    None,
                    "{convention:?} {ty:?}"
                );
                assert_eq!(convention.result_extension(&ty), None, "{ty:?}");
            }
        }
        for convention in [
            Convention::SysV,
            Convention::Win64,
            Convention::Aapcs64,
            Convention::GoAmd64,
            Convention::GoArm64,
            Convention::SyscallRiscv,
            Convention::SyscallMips64,
            Convention::SyscallPowerPc64,
            Convention::SyscallArm,
            Convention::SyscallMips,
            Convention::SyscallPowerPc,
            Convention::Wasm,
            Convention::Cdecl,
            Convention::Stdcall,
            Convention::Fastcall,
        ] {
            for ty in ["int", "unsigned char", "short"] {
                assert_eq!(both(convention, ty), (None, None), "{convention:?} {ty}");
            }
        }
    }

    #[test]
    fn an_extension_repeats_the_top_bit_or_clears_the_bits_above() {
        let word = Extension {
            bits: 32,
            width: 64,
            signed: true,
        };
        assert_eq!(word.apply(0x1234_5678_8000_0000), 0xffff_ffff_8000_0000);
        assert_eq!(word.apply(0xffff_ffff_7fff_ffff), 0x7fff_ffff);
        let byte = Extension {
            bits: 8,
            width: 64,
            signed: false,
        };
        assert_eq!(byte.apply(0xffff_ffff_ffff_ff80), 0x80);
        let half = Extension {
            bits: 16,
            width: 64,
            signed: true,
        };
        assert_eq!(half.apply(0x8000), 0xffff_ffff_ffff_8000);
    }

    /// An extension to 32 bits leaves the bits above as they were.
    #[test]
    fn an_extension_to_a_word_keeps_the_bits_above_it() {
        let half = Extension {
            bits: 16,
            width: 32,
            signed: true,
        };
        assert_eq!(half.apply(0x1234_5678_0000_8000), 0x1234_5678_ffff_8000);
        assert_eq!(half.apply(0x0000_0000_ffff_7fff), 0x7fff);
        let byte = Extension {
            bits: 8,
            width: 32,
            signed: false,
        };
        assert_eq!(byte.apply(0xffff_ffff_ffff_ff80), 0xffff_ffff_0000_0080);
    }

    #[test]
    fn call_stack_coordinates_distinguish_invoke_tail_and_syscall() {
        for (isa, convention, entry, invoke) in [
            (Isa::I386, Convention::Cdecl, 4, 0),
            (Isa::X86_64, Convention::SysV, 8, 0),
            (Isa::X86_64, Convention::Win64, 40, 32),
            (Isa::X86_64, Convention::GoAbi0, 8, 0),
            (Isa::AArch64, Convention::Aapcs64, 0, 0),
            (Isa::AArch64, Convention::GoAbi0Arm64, 8, 8),
            (Isa::AArch64, Convention::GoArm64, 8, 8),
        ] {
            assert_eq!(
                CallKind::Invoke.stack_offset(isa, convention, entry),
                Some(invoke)
            );
            assert_eq!(
                CallKind::Tail.stack_offset(isa, convention, entry),
                Some(entry)
            );
            assert_eq!(CallKind::Tail.push_bytes(isa, convention), Some(0));
        }
        for (isa, convention) in [
            (Isa::X86_64, Convention::SyscallX86),
            (Isa::AArch64, Convention::SyscallArm),
        ] {
            assert_eq!(CallKind::Syscall.push_bytes(isa, convention), Some(0));
            assert_eq!(CallKind::Syscall.stack_offset(isa, convention, 0), None);
            assert_eq!(CallKind::Invoke.push_bytes(isa, convention), None);
            assert_eq!(CallKind::Tail.push_bytes(isa, convention), None);
        }
    }

    #[test]
    fn call_stack_coordinates_refuse_a_mismatch_and_an_overflow() {
        for convention in [
            Convention::SysV,
            Convention::Win64,
            Convention::GoAmd64,
            Convention::GoAbi0,
            Convention::GoWriteBarrier,
        ] {
            assert_eq!(CallKind::Invoke.push_bytes(Isa::AArch64, convention), None);
        }
        for (kind, isa, convention) in [
            (CallKind::Invoke, Isa::X86_64, Convention::Aapcs64),
            (CallKind::Syscall, Isa::X86_64, Convention::SyscallArm),
            (CallKind::Syscall, Isa::AArch64, Convention::SyscallX86),
            (CallKind::Invoke, Isa::Unsupported, Convention::SysV),
            (CallKind::Syscall, Isa::X86_64, Convention::SysV),
        ] {
            assert_eq!(kind.push_bytes(isa, convention), None);
        }
        assert_eq!(
            CallKind::Invoke.stack_offset(Isa::X86_64, Convention::SysV, i64::MIN),
            None
        );
        assert_eq!(
            CallKind::Tail.stack_offset(Isa::X86_64, Convention::SysV, i64::MIN),
            Some(i64::MIN)
        );
    }
}
