use vlk_base::target::Isa;
use vlk_types::types::Convention;

mod arm;
mod generic;
mod mips;
mod powerpc;
mod x86;

/// The number of a system call, its name and how many registers its arguments take:
/// two for a 64-bit value in 32-bit code, the first of an even number where the ABI
/// aligns it, with the one it skips counted.
type Row = (u64, &'static str, u8);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SystemCall {
    pub name: &'static str,
    /// How many registers its arguments take.
    pub arguments: usize,
}

/// The Linux system call `number` stands for in code for `isa`, as the library function
/// `syscall` takes it.
#[must_use]
pub fn of(isa: Isa, number: u64) -> Option<SystemCall> {
    let table = match isa {
        Isa::X86_64 => x86::X86_64,
        Isa::I386 => x86::I386,
        Isa::AArch64 | Isa::RiscV64 => generic::GENERIC,
        Isa::RiscV32 => generic::RISCV32,
        Isa::Arm32 => arm::ARM,
        Isa::Mips32 => mips::O32,
        Isa::Mips64 => mips::N64,
        Isa::PowerPc => powerpc::PPC32,
        Isa::PowerPc64 => powerpc::PPC64,
        Isa::Wasm32 | Isa::Unsupported => return None,
    };
    let row = table.binary_search_by_key(&number, |row| row.0).ok()?;
    let (_, name, arguments) = table[row];
    Some(SystemCall {
        name,
        arguments: usize::from(arguments),
    })
}

/// The system call an instruction in code for `isa` makes under `convention`: 64-bit x86
/// code can make those of 32-bit code too.
#[must_use]
pub fn called(isa: Isa, convention: Convention, number: u64) -> Option<SystemCall> {
    match convention {
        Convention::SyscallI386 => of(Isa::I386, number),
        _ if convention.is_system_call() => of(isa, number),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ISAS: [Isa; 10] = [
        Isa::X86_64,
        Isa::I386,
        Isa::AArch64,
        Isa::RiscV64,
        Isa::RiscV32,
        Isa::Arm32,
        Isa::Mips32,
        Isa::Mips64,
        Isa::PowerPc,
        Isa::PowerPc64,
    ];

    #[test]
    fn tables_are_sorted_by_number() {
        for table in [
            x86::X86_64,
            x86::I386,
            arm::ARM,
            generic::GENERIC,
            generic::RISCV32,
            mips::O32,
            mips::N64,
            powerpc::PPC32,
            powerpc::PPC64,
        ] {
            assert!(table.is_sorted_by(|a, b| a.0 < b.0));
        }
    }

    #[test]
    fn a_64_bit_offset_takes_the_registers_its_abi_gives_it() {
        for (name, numbers, registers) in [
            (
                "pread64",
                [17, 180, 67, 67, 67, 180, 4200, 5016, 179, 179],
                [4, 5, 4, 4, 6, 6, 6, 4, 6, 4],
            ),
            (
                "lookup_dcookie",
                [212, 253, 18, 18, 18, 249, 4247, 5206, 235, 235],
                [3, 4, 3, 3, 4, 4, 4, 3, 4, 3],
            ),
        ] {
            for ((isa, number), arguments) in ISAS.into_iter().zip(numbers).zip(registers) {
                assert_eq!(
                    of(isa, number),
                    Some(SystemCall { name, arguments }),
                    "{isa:?}"
                );
            }
        }
    }

    #[test]
    fn code_for_64_bit_x86_can_make_the_calls_of_32_bit_code() {
        let name = |convention, number| Some(called(Isa::X86_64, convention, number)?.name);
        assert_eq!(name(Convention::SyscallX86, 1), Some("write"));
        assert_eq!(name(Convention::SyscallI386, 1), Some("exit"));
        assert_eq!(name(Convention::SysV, 1), None);
    }
}
