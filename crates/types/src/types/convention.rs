use super::Registers;
use vlk_arch::arch::RegisterIndex;

/// The integer calling convention a call follows: which registers carry
/// its arguments and which it may overwrite.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Convention {
    Aapcs64,
    /// The standard `AArch64` convention as Apple changed it: arguments on the
    /// stack take only their own size, unnamed ones always go there, and an
    /// argument narrower than 32 bits is extended to them.
    AppleArm64,
    Aapcs32,
    /// Apple's changes to the 32-bit one: a callee need not keep r9, and a plain `char`
    /// is signed.
    AppleArm32,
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
    /// The i386 convention compilers give functions no other module calls:
    /// three words in eax, edx and ecx, where a 64-bit integer takes the next
    /// two, and once an argument does not fit, it and the rest on the stack.
    /// The caller removes them.
    Regparm,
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
    /// arguments in a0 to a3 and on the stack, where o32 has them; it
    /// overwrites v0, v1 and a3.
    SyscallMips,
    /// A Linux system call on 64-bit MIPS: the number in v0, then the
    /// arguments in a0 to a5; it overwrites v0, v1 and a3.
    SyscallMips64,
    /// A Linux system call on RISC-V: the number in a7, then the arguments
    /// in a0 to a5; it overwrites a0.
    SyscallRiscv,
    /// The 32-bit `PowerPC` System V convention: eight integer arguments in
    /// r3 to r10 and eight floats in f1 to f8; a 64-bit integer takes two
    /// registers, high word first.
    PowerPc,
    /// A Linux system call on 32-bit `PowerPC`: the number in r0, then the
    /// arguments in r3 to r8; it overwrites r0 and r3 to r12, and sets cr0's
    /// summary overflow bit when the call failed.
    SyscallPowerPc,
    /// The 64-bit `PowerPC` ELF v2 convention: each argument has a doubleword
    /// place, an integer in r3 to r10 by its place and a float in the next of
    /// f1 to f13; the stack holds the places past the eighth.
    Elfv2,
    /// A Linux system call on 64-bit `PowerPC`, passed as on 32-bit `PowerPC`.
    SyscallPowerPc64,
    /// Go's write barrier on x86-64: it takes nothing, keeps every other
    /// general register, and returns in r11 where to record the pointers
    /// about to be written. The runtime keeps no vector register over it.
    GoWriteBarrier,
    /// Go's write barrier on `AArch64`: as on x86-64, but it returns the
    /// buffer in x25 and uses x27 on the way, and a linker's veneer may use
    /// x16 and x17.
    GoWriteBarrierArm64,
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
    /// The standard `AArch64` convention as Windows changed it: a variadic call
    /// passes every argument, also a float, in x0 to x7 and then on the stack.
    WindowsArm64,
}

/// The registers that carry a WebAssembly call's arguments and results.
const TRANSFER: [RegisterIndex; vlk_arch::arch::wasm::TRANSFER as usize] = {
    let mut registers = [0; vlk_arch::arch::wasm::TRANSFER as usize];
    let mut index = 0;
    while index < registers.len() {
        registers[index] = index as RegisterIndex;
        index += 1;
    }
    registers
};
const _: () = assert!(
    vlk_arch::arch::wasm::SP < Registers::LIMIT && Registers::LIMIT <= vlk_arch::arch::wasm::LOCAL0
);

/// What a function knows of its stack pointer on entry: it leaves
/// `residue` when divided by `modulus`, a power of two.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct EntryAlignment {
    pub residue: u64,
    pub modulus: u64,
}

/// How a register holds an integer narrower than itself: its low `bits`,
/// and up to bit `width` copies of the top one of those when `signed`, else
/// zeros. The bits above `width`, if any, are not known.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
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
    /// Whether it is that of an instruction that calls the system.
    #[must_use]
    pub fn is_system_call(self) -> bool {
        matches!(
            self,
            Self::SyscallX86
                | Self::SyscallI386
                | Self::SyscallArm
                | Self::SyscallMips
                | Self::SyscallMips64
                | Self::SyscallRiscv
                | Self::SyscallPowerPc
                | Self::SyscallPowerPc64
        )
    }

    /// How a register that passes an argument of type `ty` holds it, where
    /// the processor-specific ABI has the caller fix the bits above the
    /// type's.
    ///
    /// - RISC-V widens a type narrower than 32 bits by its own signedness to
    ///   32 bits, then sign-extends every 32-bit value to the register's
    ///   width, `unsigned int` too (LP64 and ILP32).
    /// - MIPS n64 keeps every 32-bit value sign-extended, `unsigned int` too,
    ///   and extends narrower types by their own signedness; o32 promotes
    ///   bytes and halfwords to words.
    /// - `PowerPC` extends every integer narrower than its register by its
    ///   own signedness (ELF v2 and the 32-bit System V supplement).
    /// - The 32-bit Arm ABI extends an integer narrower than a word to a word.
    /// - Apple's `AArch64` ABI has the caller extend an argument narrower
    ///   than 32 bits to 32 bits, and leaves the bits above undefined.
    ///
    /// None where the ABI leaves those bits undefined: x86-64, under System V
    /// and Win64, the standard `AArch64` ABI, and the i386 System V ABI; and
    /// for Go's conventions and system calls.
    #[must_use]
    pub fn argument_extension(self, ty: &super::CType) -> Option<Extension> {
        match self {
            Self::AppleArm64 | Self::AppleArm32 => extended(ty, 32, true),
            Self::O32 => extended(ty, 32, true),
            _ => self.result_extension(ty),
        }
    }

    /// How a stack slot `width` bits wide holds an argument of type `ty`. Where
    /// the ABI leaves the bits above the type's undefined no code depends on
    /// them, and they are taken to extend the value.
    #[must_use]
    pub fn slot_extension(self, ty: &super::CType, width: u8) -> Option<Extension> {
        self.argument_extension(ty)
            .or_else(|| extended(ty, width, true))
    }

    /// How a register that returns a result of type `ty` holds it, where the
    /// processor-specific ABI has the callee fix the bits above the type's:
    /// as the first argument of that type for RISC-V, MIPS n64, the 32-bit
    /// Arm ABI and `PowerPC`. MIPS o32 and Apple's `AArch64` ABI say nothing of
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
            | Self::AppleArm64
            | Self::WindowsArm64
            | Self::Lp64
            | Self::Ilp32
            | Self::N64
            | Self::PowerPc
            | Self::Elfv2
            | Self::Wasm => (0, 16),
            Self::Aapcs32 | Self::O32 => (0, 8),
            Self::Cdecl
            | Self::Stdcall
            | Self::Fastcall
            | Self::Thiscall
            | Self::Regparm
            | Self::AppleArm32 => (0, 4),
            Self::GoAmd64
            | Self::GoArm64
            | Self::GoAbi0
            | Self::GoAbi0Arm64
            | Self::GoWriteBarrier
            | Self::GoWriteBarrierArm64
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
            Isa::AArch64 if format == Format::MachO => Self::AppleArm64,
            Isa::AArch64 if matches!(format, Format::Pe | Format::Coff) => Self::WindowsArm64,
            Isa::AArch64 => Self::Aapcs64,
            Isa::Arm32 if format == Format::MachO => Self::AppleArm32,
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

    /// What a declaration in C names the convention by, with a space after it.
    #[must_use]
    pub fn attribute(self) -> &'static str {
        match self {
            Self::Stdcall => "__attribute__((stdcall)) ",
            Self::Fastcall => "__attribute__((fastcall)) ",
            Self::Thiscall => "__attribute__((thiscall)) ",
            Self::Regparm => "__attribute__((regparm(3))) ",
            Self::Win64 => "__attribute__((ms_abi)) ",
            Self::SysV => "__attribute__((sysv_abi)) ",
            _ => "",
        }
    }

    /// The convention of C functions on the target whose code follows this
    /// one: a target has one layout of its types, whatever a call follows.
    #[must_use]
    pub fn platform(self) -> Self {
        match self {
            Self::Stdcall | Self::Fastcall | Self::Thiscall | Self::Regparm | Self::SyscallI386 => {
                Self::Cdecl
            }
            Self::GoAmd64 | Self::GoAbi0 | Self::GoWriteBarrier | Self::SyscallX86 => Self::SysV,
            Self::AppleArm64
            | Self::WindowsArm64
            | Self::GoArm64
            | Self::GoAbi0Arm64
            | Self::GoWriteBarrierArm64
            | Self::SyscallArm => Self::Aapcs64,
            Self::AppleArm32 => Self::Aapcs32,
            Self::SyscallMips => Self::O32,
            Self::SyscallMips64 => Self::N64,
            Self::SyscallRiscv => Self::Lp64,
            Self::SyscallPowerPc => Self::PowerPc,
            Self::SyscallPowerPc64 => Self::Elfv2,
            Self::Aapcs64
            | Self::Aapcs32
            | Self::Lp64
            | Self::Ilp32
            | Self::O32
            | Self::N64
            | Self::SysV
            | Self::Win64
            | Self::Cdecl
            | Self::PowerPc
            | Self::Elfv2
            | Self::Wasm => self,
        }
    }

    #[must_use]
    pub fn arguments(self) -> &'static [RegisterIndex] {
        match self {
            Self::Cdecl | Self::Stdcall => &[],
            Self::Fastcall => &[1, 2],
            Self::Thiscall => &[1],
            Self::Regparm => &[0, 2, 1],
            Self::Aapcs64
            | Self::AppleArm64
            | Self::WindowsArm64
            | Self::Lp64
            | Self::Ilp32
            | Self::PowerPc
            | Self::Elfv2 => &[0, 1, 2, 3, 4, 5, 6, 7],
            Self::Aapcs32 | Self::AppleArm32 => &[0, 1, 2, 3],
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
            Self::GoWriteBarrier | Self::GoWriteBarrierArm64 | Self::GoAbi0 | Self::GoAbi0Arm64 => {
                &[]
            }
            Self::Wasm => &TRANSFER,
        }
    }

    /// The register that takes the word after the one in `register`: that of
    /// the next number but on i386, where edx follows eax, and ecx edx.
    #[must_use]
    pub fn register_after(self, register: RegisterIndex) -> RegisterIndex {
        match (self, register) {
            (Self::Regparm, 0) => 2,
            (Self::Regparm, 2) => 1,
            _ => register + 1,
        }
    }

    /// Whether a 64-bit integer argument travels as two 32-bit words, in a pair of registers
    /// or on the stack.
    #[must_use]
    pub fn splits_wide_arguments(self) -> bool {
        matches!(
            self,
            Self::Cdecl
                | Self::Stdcall
                | Self::Fastcall
                | Self::Thiscall
                | Self::Regparm
                | Self::Aapcs32
                | Self::AppleArm32
                | Self::O32
                | Self::Ilp32
                | Self::PowerPc
        )
    }

    /// Whether 32-bit ARM code follows the procedure call standard before AAPCS, which
    /// aligns nothing to more than a word: Apple's does, but for the watch's, which alone
    /// passes floats in float registers.
    #[must_use]
    pub fn apcs(self, floats: vlk_base::target::FloatAbi) -> bool {
        self == Self::AppleArm32 && floats == vlk_base::target::FloatAbi::Soft
    }

    /// Whether an argument in a floating-point register uses up the integer register of
    /// its position.
    #[must_use]
    pub fn counts_floats_with_integers(self) -> bool {
        matches!(self, Self::Win64 | Self::N64 | Self::Elfv2)
    }

    /// The positions of the first `floats` floating-point arguments among all, where each has
    /// one position whatever its kind but the floating-point registers are taken in order: a
    /// position whose integer register is not `read` holds the next float.
    pub fn float_positions(
        self,
        floats: usize,
        read: impl Fn(RegisterIndex) -> bool,
    ) -> impl Iterator<Item = usize> {
        let integers = self.arguments();
        let free =
            (0..).filter(move |at| integers.get(*at).is_none_or(|register| !read(*register)));
        free.take(if self == Self::Elfv2 { floats } else { 0 })
    }

    /// Whether a floating-point argument past the named ones of a variadic call takes the
    /// next integer register or stack slot, as the bits of its value or, on Windows x64 and
    /// `PowerPC` ELF v2, beside a copy in a float register. System V x86-64, `AArch64` other than
    /// on Windows, and 32-bit `PowerPC` pass it in a float register instead.
    #[must_use]
    pub fn unnamed_floats_take_integer_places(self) -> bool {
        matches!(
            self,
            Self::Cdecl
                | Self::Aapcs32
                | Self::AppleArm32
                | Self::O32
                | Self::Ilp32
                | Self::Lp64
                | Self::N64
                | Self::Win64
                | Self::WindowsArm64
                | Self::Elfv2
        )
    }

    /// How many leading arguments travel in registers whatever their types. A 64-bit argument
    /// split in two takes a pair, which some conventions align by skipping a register after an
    /// odd count, so the first `n` arguments take at most `2n` registers. The registers of
    /// i386 hold single words.
    #[must_use]
    pub fn register_arguments(self) -> usize {
        let registers = self.arguments().len();
        if self.splits_wide_arguments() && !matches!(self, Self::Fastcall | Self::Thiscall) {
            registers / 2
        } else {
            registers
        }
    }

    #[must_use]
    pub fn go_write_barrier(self) -> bool {
        matches!(self, Self::GoWriteBarrier | Self::GoWriteBarrierArm64)
    }

    #[must_use]
    pub fn go_assembly(self) -> bool {
        matches!(self, Self::GoAbi0 | Self::GoAbi0Arm64)
    }

    /// Whether a function may return more than one integer in registers:
    /// Go's register ABI returns each result in one, and the System V,
    /// `AArch64`, RISC-V, n64 and ELF v2 conventions return a value of two
    /// words in two.
    #[must_use]
    pub fn several_results(self) -> bool {
        self.go_registers()
            || matches!(
                self,
                Self::SysV
                    | Self::Aapcs64
                    | Self::AppleArm64
                    | Self::WindowsArm64
                    | Self::Lp64
                    | Self::N64
                    | Self::Elfv2
            )
    }

    /// Whether a function may return more than one value in registers. Under ilp32 two
    /// integer registers hold one of two words, but floats come back in registers of
    /// their own.
    #[must_use]
    pub fn several_values(self) -> bool {
        self.several_results() || self == Self::Ilp32
    }

    /// Whether a structure of an integer and a float comes back in a register of either
    /// kind.
    #[must_use]
    pub fn mixed_results(self) -> bool {
        matches!(self, Self::SysV | Self::Lp64 | Self::Ilp32)
    }

    /// The first doublewords of the registers that pass vectors, where scalar floats go in
    /// others: v2 to v13 under ELF v2, of which the first eight return them.
    #[must_use]
    pub fn vector_arguments(self) -> &'static [RegisterIndex] {
        match self {
            Self::Elfv2 => &[136, 138, 140, 142, 144, 146, 148, 150, 152, 154, 156, 158],
            _ => &[],
        }
    }

    /// The registers that return floats. A structure of floats of one type comes back in
    /// one for each: it may have four members under AAPCS64, eight under ELF v2.
    #[must_use]
    pub fn float_results(self) -> &'static [RegisterIndex] {
        match self {
            // d0 to d3.
            Self::Aapcs64 | Self::AppleArm64 | Self::WindowsArm64 => &[32, 34, 36, 38],
            // f1 to f8.
            Self::Elfv2 => &[37, 38, 39, 40, 41, 42, 43, 44],
            _ => &self.results()[self.integer_results().len()..],
        }
    }

    /// The registers of `results` that hold integers, which come before
    /// those that hold floats.
    #[must_use]
    pub fn integer_results(self) -> &'static [RegisterIndex] {
        let results = self.results();
        let count = match self {
            // f0 and f2 return floats and pass no argument.
            Self::O32 | Self::N64 => 2,
            _ => results
                .iter()
                .take_while(|register| !self.float_arguments().contains(register))
                .count(),
        };
        &results[..count]
    }

    /// The registers a landing pad finds the exception and the selector of its handler in.
    #[must_use]
    pub fn landing_pad_registers(self) -> Option<(RegisterIndex, RegisterIndex)> {
        let registers = match self {
            Self::Cdecl
            | Self::Stdcall
            | Self::Fastcall
            | Self::Thiscall
            | Self::Regparm
            | Self::SysV
            | Self::Win64 => return Some((0, 2)),
            Self::Aapcs64
            | Self::AppleArm64
            | Self::WindowsArm64
            | Self::Lp64
            | Self::Ilp32
            | Self::O32
            | Self::N64
            | Self::PowerPc
            | Self::Elfv2 => self.arguments(),
            _ => return None,
        };
        Some((registers[0], registers[1]))
    }

    /// The first register that is not one of the general registers, which hold 32 bits,
    /// of a 32-bit instruction set; 0 for the others.
    #[must_use]
    pub fn first_other_register(self) -> RegisterIndex {
        match self {
            Self::Cdecl
            | Self::Stdcall
            | Self::Fastcall
            | Self::Thiscall
            | Self::Regparm
            | Self::Aapcs32
            | Self::AppleArm32 => 16,
            // The general registers; HI and LO follow them.
            Self::O32 => vlk_arch::arch::mips32::HI,
            Self::Ilp32 => vlk_arch::arch::riscv64::F0,
            Self::PowerPc => vlk_arch::arch::powerpc::F0,
            _ => 0,
        }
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
            Self::Cdecl | Self::Stdcall | Self::Fastcall | Self::Thiscall | Self::Regparm => {
                Some(4)
            }
            Self::SysV | Self::PowerPc => Some(8),
            // Past the back chain, the condition and link register words,
            // the TOC pointer and the places of the register arguments.
            Self::Elfv2 => Some(96),
            Self::Win64 => Some(40),
            Self::Aapcs64
            | Self::AppleArm64
            | Self::WindowsArm64
            | Self::Aapcs32
            | Self::AppleArm32
            | Self::Lp64
            | Self::Ilp32
            | Self::N64 => Some(0),
            Self::O32 | Self::SyscallMips => Some(16),
            Self::GoAbi0 | Self::GoAbi0Arm64 | Self::GoAmd64 | Self::GoArm64 => Some(8),
            Self::SyscallI386
            | Self::SyscallX86
            | Self::SyscallArm
            | Self::SyscallMips64
            | Self::SyscallRiscv
            | Self::SyscallPowerPc
            | Self::SyscallPowerPc64
            | Self::GoWriteBarrier
            | Self::GoWriteBarrierArm64
            | Self::Wasm => None,
        }
    }

    /// The bytes of one stack slot an argument takes.
    #[must_use]
    pub fn stack_slot_bytes(self) -> i64 {
        match self {
            Self::Cdecl
            | Self::Stdcall
            | Self::Fastcall
            | Self::Thiscall
            | Self::Regparm
            | Self::Aapcs32
            | Self::AppleArm32
            | Self::O32
            | Self::SyscallMips
            | Self::Ilp32
            | Self::PowerPc => 4,
            _ => 8,
        }
    }

    /// The bytes from the stack pointer at a call, from and to, that a callee leaves
    /// alone although they lie below the end of its stack arguments. Go's arm64 ABI
    /// saves the caller's frame pointer just below its stack pointer, at the top of
    /// each callee's frame, which a callee keeps clear, and the caller's return
    /// address at its stack pointer, below the callee's arguments.
    #[must_use]
    pub fn kept_at_call(self) -> (i64, i64) {
        match self {
            Self::GoArm64 => (-8, 8),
            _ => (0, 0),
        }
    }

    /// Whether a variadic function finds integers and floats in registers of
    /// their own, each counted without the other.
    #[must_use]
    pub fn counts_floats_apart(self) -> bool {
        matches!(self, Self::SysV | Self::Aapcs64 | Self::PowerPc)
    }

    /// Whether the callee takes its stack arguments off the stack.
    #[must_use]
    pub fn callee_removes_arguments(self) -> bool {
        matches!(self, Self::Stdcall | Self::Fastcall | Self::Thiscall)
    }

    /// Bytes a call pushes before the callee runs: the return address.
    #[must_use]
    pub fn pushed_by_call(self) -> i64 {
        match self {
            Self::Cdecl | Self::Stdcall | Self::Fastcall | Self::Thiscall | Self::Regparm => 4,
            Self::Aapcs32
            | Self::AppleArm32
            | Self::Aapcs64
            | Self::AppleArm64
            | Self::WindowsArm64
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
            | Self::GoWriteBarrierArm64
            | Self::Wasm => 0,
            Self::SysV | Self::Win64 | Self::GoAmd64 | Self::GoWriteBarrier | Self::GoAbi0 => 8,
        }
    }

    /// Floating-point argument registers, in order: the low halves of xmm0
    /// to xmm7 (xmm3 on Windows, xmm14 in Go's ABI), or of v0 to v7.
    #[must_use]
    pub fn float_arguments(self) -> &'static [RegisterIndex] {
        match self {
            Self::Aapcs64 | Self::AppleArm64 | Self::WindowsArm64 => {
                &[32, 34, 36, 38, 40, 42, 44, 46]
            }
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
            | Self::Regparm
            | Self::Aapcs32
            | Self::AppleArm32
            | Self::SyscallI386
            | Self::SyscallX86
            | Self::SyscallArm
            | Self::SyscallMips
            | Self::SyscallMips64
            | Self::SyscallRiscv
            | Self::SyscallPowerPc
            | Self::SyscallPowerPc64
            | Self::GoWriteBarrier
            | Self::GoWriteBarrierArm64
            | Self::GoAbi0
            | Self::GoAbi0Arm64
            | Self::Wasm => &[],
        }
    }

    /// The registers past those for arguments in which a compiler passes more to a function
    /// that only the code it compiles with it calls: ones a call may change that serve
    /// nothing else in one.
    #[must_use]
    pub fn outside_arguments(self) -> &'static [RegisterIndex] {
        match self {
            // xmm0 to xmm7.
            Self::Cdecl | Self::Stdcall | Self::Fastcall | Self::Thiscall | Self::Regparm => {
                &[18, 20, 22, 24, 26, 28, 30, 32]
            }
            // t2 to t6, ft0 to ft7 and ft8 to ft11.
            Self::Lp64 | Self::Ilp32 => &[
                10, 11, 12, 13, 14, 32, 33, 34, 35, 36, 37, 38, 39, 60, 61, 62, 63,
            ],
            // v1, t0 to t8, and f0 to f18 without f12 and f14.
            Self::O32 => &[
                1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 34, 35, 36, 37, 38, 39, 42, 43,
            ],
            // v1, t0 to t3, t8, f0 to f11 and f20 to f23.
            Self::N64 => &[
                1, 10, 11, 12, 13, 14, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 54, 55, 56,
                57,
            ],
            _ => &[],
        }
    }

    /// The register that holds the return address where a function begins, unless the
    /// call pushes it.
    #[must_use]
    pub fn link_register(self) -> Option<RegisterIndex> {
        match self {
            Self::Aapcs32 | Self::AppleArm32 => Some(14),
            Self::Aapcs64
            | Self::AppleArm64
            | Self::WindowsArm64
            | Self::GoArm64
            | Self::GoAbi0Arm64 => Some(30),
            Self::Lp64 | Self::Ilp32 => Some(27),
            Self::O32 | Self::N64 => Some(30),
            Self::PowerPc | Self::Elfv2 => Some(32),
            _ => None,
        }
    }

    /// The register of the global pointer, where each function sets it to its own module's
    /// and gives its caller's back.
    #[must_use]
    pub fn kept_global_pointer(self) -> Option<RegisterIndex> {
        (self == Self::N64).then_some(vlk_arch::arch::mips64::GP)
    }

    /// The register Go keeps its frame pointer in.
    #[must_use]
    pub fn go_frame_pointer(self) -> Option<RegisterIndex> {
        match self {
            Self::GoAmd64 | Self::GoAbi0 => Some(5),
            Self::GoArm64 | Self::GoAbi0Arm64 => Some(29),
            _ => None,
        }
    }

    /// The bytes below the stack pointer of a caller that no callee writes: on arm64 a
    /// function of Go saves its frame pointer there.
    #[must_use]
    pub fn kept_below_stack(self) -> i64 {
        match self {
            Self::GoArm64 | Self::GoAbi0Arm64 => 8,
            _ => 0,
        }
    }

    /// The register that holds the running goroutine, which every function of Go may read.
    #[must_use]
    pub fn goroutine(self) -> Option<RegisterIndex> {
        match self {
            Self::GoAmd64 => Some(14),
            Self::GoArm64 | Self::GoAbi0Arm64 => Some(28),
            _ => None,
        }
    }

    /// The register a call through a function value of Go passes the value in, whose
    /// variables its code finds there.
    #[must_use]
    pub fn closure(self) -> Option<RegisterIndex> {
        match self {
            Self::GoAmd64 | Self::GoAbi0 => Some(2),
            Self::GoArm64 | Self::GoAbi0Arm64 => Some(26),
            _ => None,
        }
    }

    /// The registers the convention keeps that Swift passes its context, error and self in.
    #[must_use]
    pub fn context_registers(self) -> &'static [RegisterIndex] {
        match self {
            Self::SysV | Self::Win64 => &[12, 13, 14],
            Self::Aapcs64 | Self::AppleArm64 | Self::WindowsArm64 => &[20, 21, 22],
            Self::Aapcs32 | Self::AppleArm32 => &[8, 10],
            _ => &[],
        }
    }

    /// The register a caller passes the address of a result returned in
    /// memory in, where that is no argument register.
    #[must_use]
    pub fn indirect_result(self) -> Option<RegisterIndex> {
        matches!(self, Self::Aapcs64 | Self::AppleArm64 | Self::WindowsArm64).then_some(8)
    }

    /// The bits a call reads of a register it does not name: `SysV` passes the vector
    /// count in al alone.
    #[must_use]
    pub fn unnamed_bits(self, register: RegisterIndex) -> u64 {
        if matches!(self, Self::SysV) && self.call_extra().contains(&register) {
            0xff
        } else {
            u64::MAX
        }
    }

    /// Registers a call may read besides its arguments: `AArch64`'s indirect
    /// result register and the vector count a variadic `SysV` call takes in al.
    #[must_use]
    pub fn call_extra(self) -> &'static [RegisterIndex] {
        match self {
            Self::Aapcs64 | Self::AppleArm64 | Self::WindowsArm64 => &[8],
            Self::SysV => &[0],
            Self::Cdecl
            | Self::Stdcall
            | Self::Fastcall
            | Self::Thiscall
            | Self::Regparm
            | Self::Aapcs32
            | Self::AppleArm32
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
            | Self::GoWriteBarrierArm64
            | Self::GoAbi0
            | Self::GoAbi0Arm64
            | Self::Wasm => &[],
        }
    }

    /// The first, and those that carry a second half or further results. A call into Go's
    /// assembly ABI returns on the stack; the lifter moves its results there from the
    /// registers of Go's register ABI, which the call leaves changed.
    #[must_use]
    pub fn results(self) -> &'static [RegisterIndex] {
        match self {
            Self::Cdecl | Self::Stdcall | Self::Fastcall | Self::Thiscall | Self::Regparm => {
                &[0, 2]
            }
            Self::SysV => &[0, 2, 18, 20],
            Self::Win64 => &[0, 18],
            Self::Aapcs64 | Self::AppleArm64 | Self::WindowsArm64 => &[0, 1, 32, 34],
            Self::Aapcs32 | Self::AppleArm32 => &[0, 1],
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
            Self::GoWriteBarrierArm64 => &[25],
            Self::GoAbi0 => &[0, 3, 1, 7, 6, 8, 9, 10, 11],
            Self::GoAbi0Arm64 => &[0, 1, 2, 3, 4, 5, 6, 7, 9],
            Self::Wasm => &[0],
        }
    }

    /// The register that returns a float or a double where the image passes
    /// floats in float registers.
    #[must_use]
    pub fn float_result(self) -> Option<RegisterIndex> {
        match self {
            Self::SysV | Self::Win64 | Self::GoAmd64 => Some(18),
            Self::Aapcs64 | Self::AppleArm64 | Self::WindowsArm64 | Self::GoArm64 => Some(32),
            // d0.
            Self::Aapcs32 | Self::AppleArm32 => Some(64),
            // f0.
            Self::O32 | Self::N64 => Some(34),
            // fa0.
            Self::Lp64 | Self::Ilp32 => Some(42),
            // f1.
            Self::PowerPc | Self::Elfv2 => Some(37),
            // The top of the x87 stack, as the caller finds it.
            Self::Cdecl | Self::Stdcall | Self::Fastcall | Self::Thiscall | Self::Regparm => {
                Some(318)
            }
            _ => None,
        }
    }

    /// Registers a call may leave changed: those the callee's summary
    /// names, when it knows them, or else those the convention lets it.
    #[must_use]
    pub fn clobbered_by(self, known: Option<Registers>) -> Registers {
        known.unwrap_or_else(|| self.clobbered())
    }

    /// Whether a call may leave `register` changed: whether [`Self::clobbered_by`]
    /// holds it.
    #[must_use]
    pub fn clobbers_register(self, known: Option<Registers>, register: RegisterIndex) -> bool {
        self.clobbered_by(known).contains(register)
    }

    /// Registers the convention keeps whatever the callee does: the stack
    /// pointer, and under Go's register ABI on x86-64 the zero in xmm15.
    #[must_use]
    pub fn fixed(self) -> &'static [RegisterIndex] {
        match self {
            Self::Cdecl | Self::Stdcall | Self::Fastcall | Self::Thiscall | Self::Regparm => &[4],
            Self::GoAmd64 => &[4, 48, 49],
            Self::Aapcs32 | Self::AppleArm32 => &[13],
            Self::Aapcs64
            | Self::AppleArm64
            | Self::WindowsArm64
            | Self::SyscallArm
            | Self::GoArm64
            | Self::GoAbi0Arm64
            | Self::GoWriteBarrierArm64 => &[31],
            // And gp and tp, which no function changes.
            Self::Lp64 | Self::Ilp32 | Self::SyscallRiscv => &[28, 29, 30],
            Self::O32 | Self::N64 | Self::SyscallMips | Self::SyscallMips64 => &[28],
            // And r2 and r13, which hold the thread pointer and small data.
            // Under ELF v2, r2 holds the TOC pointer, which a caller
            // restores after the call.
            Self::PowerPc | Self::SyscallPowerPc | Self::Elfv2 | Self::SyscallPowerPc64 => {
                &[29, 30, 31]
            }
            Self::Wasm => &[vlk_arch::arch::wasm::SP],
            Self::SysV
            | Self::Win64
            | Self::SyscallI386
            | Self::SyscallX86
            | Self::GoWriteBarrier
            | Self::GoAbi0 => &[4],
        }
    }

    /// The registers the convention lets a call leave changed.
    #[must_use]
    pub fn clobbered(self) -> Registers {
        match self {
            // And the link register x30, v0 to v7 and v16 to v31, and the
            // high halves of v8 to v15.
            Self::Aapcs64 | Self::AppleArm64 | Self::WindowsArm64 => {
                const {
                    Registers::of(&[
                        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 30, 32,
                        33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 55,
                        57, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78,
                        79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
                    ])
                }
            }
            // And every xmm and ymm register, and the x87 registers, whose
            // stack a call leaves empty.
            Self::SysV => {
                const {
                    Registers::of(&[
                        0, 1, 2, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
                        29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
                        48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66,
                        67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 282, 283, 284,
                        285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297,
                    ])
                }
            }
            // And xmm0 to xmm5, the upper halves of every ymm register, and
            // the x87 registers.
            Self::Win64 => {
                const {
                    Registers::of(&[
                        0, 1, 2, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 50,
                        51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
                        70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 282, 283, 284, 285, 286,
                        287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297,
                    ])
                }
            }
            // Everything but rsp, rbp, r14 (the goroutine), r15 and xmm15,
            // which stays zero.
            Self::GoAmd64 | Self::GoAbi0 => {
                const {
                    Registers::of(&[
                        0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26,
                        27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
                        46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66,
                        67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 282, 283, 284,
                        285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297,
                    ])
                }
            }
            // And the GE and Q flags and the floating-point condition and
            // saturation flags.
            Self::Aapcs32 => {
                const {
                    Registers::of(&[
                        0, 1, 2, 3, 12, 14, 16, 17, 18, 19, 64, 65, 66, 67, 68, 69, 70, 71, 80, 81,
                        82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
                    ])
                }
            }
            // And r9.
            Self::AppleArm32 => {
                const {
                    Registers::of(&[
                        0, 1, 2, 3, 9, 12, 14, 16, 17, 18, 19, 64, 65, 66, 67, 68, 69, 70, 71, 80,
                        81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
                    ])
                }
            }
            // And xmm0 to xmm7, the x87 registers and the float a call returns there.
            Self::Cdecl | Self::Stdcall | Self::Fastcall | Self::Thiscall | Self::Regparm => {
                const {
                    Registers::of(&[
                        0, 1, 2, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33,
                        282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296,
                        297, 318,
                    ])
                }
            }
            // a0 to a7, t0 to t6 and ra; ft0 to ft7, fa0 to fa7 and ft8 to
            // ft11.
            Self::Lp64 | Self::Ilp32 => {
                const {
                    Registers::of(&[
                        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 27, 32, 33, 34, 35, 36,
                        37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 60, 61, 62, 63,
                    ])
                }
            }
            // v0, v1, a0 to a3, t0 to t9, at, gp, which a callee sets for
            // itself, ra, HI and LO; f0 to f18, the condition flags, and the
            // odd float registers where each holds a double.
            Self::O32 => {
                const {
                    Registers::of(&[
                        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24, 27, 30, 31, 32,
                        34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 50, 51, 52, 53, 54, 55, 56, 57, 58,
                        59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73,
                    ])
                }
            }
            // v0, v1, a0 to a7, t0 to t3, t8, t9, at, ra, HI and LO; f0 to
            // f23 and the condition flags. Unlike o32, gp is the callee's
            // to keep.
            Self::N64 => {
                const {
                    Registers::of(&[
                        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24, 30, 31, 32, 34,
                        35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53,
                        54, 55, 56, 57, 66, 67, 68, 69, 70, 71, 72, 73,
                    ])
                }
            }
            Self::SyscallMips | Self::SyscallMips64 => const { Registers::of(&[0, 1, 5]) },
            // r3 to r12, r0, ctr and cr0.
            Self::SyscallPowerPc | Self::SyscallPowerPc64 => {
                const { Registers::of(&[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 33, 68, 69, 70, 71]) }
            }
            // r3 to r12, r0, lr, ctr, the XER bits, f0 to f13, cr0, cr1 and
            // cr5 to cr7, the second doublewords of vs0 to vs31, and v0 to
            // v19.
            Self::PowerPc | Self::Elfv2 => {
                const {
                    Registers::of(&[
                        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
                        42, 43, 44, 45, 46, 47, 48, 49, 68, 69, 70, 71, 72, 73, 74, 75, 88, 89, 90,
                        91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107,
                        108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122,
                        123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137,
                        138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152,
                        153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167,
                        168, 169, 170, 171,
                    ])
                }
            }
            Self::SyscallX86 => const { Registers::of(&[0, 1, 11]) },
            Self::SyscallArm | Self::SyscallI386 | Self::SyscallRiscv => {
                const { Registers::of(&[0]) }
            }
            // And what Go's register ABI leaves changed but the general registers.
            Self::GoWriteBarrier => {
                const {
                    Registers::of(&[
                        11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35,
                        36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 50, 51, 52, 53, 54, 55, 56,
                        57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75,
                        76, 77, 78, 79, 80, 81, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291,
                        292, 293, 294, 295, 296, 297,
                    ])
                }
            }
            Self::GoWriteBarrierArm64 => {
                const {
                    Registers::of(&[
                        16, 17, 25, 27, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
                        46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
                        65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83,
                        84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
                    ])
                }
            }
            Self::Wasm => const { Registers::of(&TRANSFER) },
            // Everything but the stack pointer, the goroutine in x28 and the
            // frame pointer in x29, as on x86-64. A function that does set
            // x28, as setg, says so in the summary of its code.
            Self::GoArm64 | Self::GoAbi0Arm64 => {
                const {
                    Registers::of(&[
                        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
                        21, 22, 23, 24, 25, 26, 27, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
                        43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61,
                        62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
                        81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
                    ])
                }
            }
        }
    }
}

/// How control reaches a callee, which decides what the transfer pushes
/// on the stack before the callee's first instruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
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
            (
                Isa::AArch64,
                Convention::Aapcs64
                | Convention::AppleArm64
                | Convention::WindowsArm64
                | Convention::GoArm64
                | Convention::GoAbi0Arm64
                | Convention::GoWriteBarrierArm64,
            )
            | (Isa::Arm32, Convention::Aapcs32 | Convention::AppleArm32)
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
                | Convention::Thiscall
                | Convention::Regparm,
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
    /// None for a system call without stack arguments, a kind that does not
    /// fit, or an overflow.
    #[must_use]
    pub fn stack_offset(
        self,
        isa: vlk_base::target::Isa,
        convention: Convention,
        callee_offset: i64,
    ) -> Option<i64> {
        if self == Self::Syscall && convention.stack_arguments().is_none() {
            return None;
        }
        let pushed = self.push_bytes(isa, convention)?;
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
    let plain_char = ty.is_plain_char();
    let bits = u8::try_from(bits).ok().filter(|bits| *bits < width)?;
    Some(Extension {
        bits,
        width,
        signed: if plain_char { signed_char } else { signed },
    })
}

#[cfg(test)]
mod tests;
