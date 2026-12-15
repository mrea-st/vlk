use vlk_base::target::Isa;
use vlk_loader::loader::Image;
use vlk_loader::loader::discover::{Decode, Scan, Step, read_word};

mod aarch64;
mod arm32;
pub(crate) use arm32::direct_transfers as arm32_direct_transfers;
#[cfg(test)]
mod tests;
mod x86;

struct X86(u32);

impl Scan for X86 {
    fn function_starts(&self, _: &Image, bytes: &[u8], base: u64) -> Vec<u64> {
        x86::function_starts(bytes, base, self.0)
    }

    fn opens(&self, bytes: &[u8]) -> bool {
        bytes
            .first()
            .is_some_and(|byte| !matches!(byte, 0x90 | 0xcc | 0x00))
    }

    fn decoder(&self) -> Option<&dyn Decode> {
        Some(self)
    }

    fn startup_main(&self, image: &Image) -> Option<u64> {
        if self.0 == 32 {
            x86::startup_main_32(image)
        } else {
            x86::startup_main_64(image)
        }
    }
}

impl Decode for X86 {
    fn step(&self, bytes: &[u8], address: u64) -> Option<Step> {
        x86::step(bytes, address, self.0)
    }
}

struct AArch64;

impl Scan for AArch64 {
    fn function_starts(&self, image: &Image, bytes: &[u8], base: u64) -> Vec<u64> {
        aarch64::function_starts(bytes, base, &image.relocated_branches())
    }

    fn opens(&self, bytes: &[u8]) -> bool {
        read_word(bytes, 0).is_some_and(|word| !aarch64::is_padding(word))
    }

    fn startup_main(&self, image: &Image) -> Option<u64> {
        aarch64::startup_main(image)
    }
}

struct Arm32;

impl Scan for Arm32 {
    fn function_starts(&self, image: &Image, bytes: &[u8], base: u64) -> Vec<u64> {
        arm32::function_starts(image, bytes, base)
    }

    // The mode of code at the start of a section is not known from its first word.
    fn opens(&self, _: &[u8]) -> bool {
        false
    }
}

struct RiscV(super::riscv64::decode::Xlen);

impl Scan for RiscV {
    // RISC-V and MIPS images often carry no unwind entries, so the names
    // they export do not stand for the functions inside.
    fn scans_beside_exports(&self) -> bool {
        true
    }

    fn function_starts(&self, _: &Image, bytes: &[u8], base: u64) -> Vec<u64> {
        super::riscv64::function_starts(bytes, base, self.0)
    }

    fn opens(&self, bytes: &[u8]) -> bool {
        super::riscv64::opens(bytes)
    }

    fn global_pointer(&self, image: &Image) -> Option<u64> {
        super::riscv64::global_pointer_at_entry(image)
    }
}

struct Mips32;

impl Scan for Mips32 {
    // RISC-V and MIPS images often carry no unwind entries, so the names
    // they export do not stand for the functions inside.
    fn scans_beside_exports(&self) -> bool {
        true
    }

    fn function_starts(&self, image: &Image, bytes: &[u8], base: u64) -> Vec<u64> {
        super::mips32::function_starts(
            bytes,
            base,
            super::mips32::decode::Variant::of(image),
            &image.code_addresses_in_data(),
            &image.outside_calls.keys().copied().collect(),
        )
    }

    // The padding between functions is the zero word, `nop`.
    fn opens(&self, bytes: &[u8]) -> bool {
        read_word(bytes, 0).is_some_and(|word| word != 0)
    }
}

struct PowerPc;

impl Scan for PowerPc {
    fn scans_beside_exports(&self) -> bool {
        true
    }

    fn function_starts(&self, image: &Image, bytes: &[u8], base: u64) -> Vec<u64> {
        super::powerpc::function_starts(bytes, base, super::powerpc::Variant::of(image))
    }

    fn opens(&self, bytes: &[u8]) -> bool {
        bytes
            .get(..4)
            .is_some_and(|word| !matches!(word, [0, 0, 0, 0] | [0x60, 0, 0, 0] | [0, 0, 0, 0x60]))
    }

    fn global_pointer(&self, image: &Image) -> Option<u64> {
        super::powerpc::toc_from_code(image)
    }
}

/// What finds the functions in code of `isa`.
#[must_use]
pub fn scan(isa: Isa) -> Option<&'static dyn Scan> {
    match isa {
        Isa::X86_64 => Some(&X86(64)),
        Isa::I386 => Some(&X86(32)),
        Isa::AArch64 => Some(&AArch64),
        Isa::RiscV32 => Some(&RiscV(super::riscv64::decode::Xlen::Rv32)),
        Isa::RiscV64 => Some(&RiscV(super::riscv64::decode::Xlen::Rv64)),
        Isa::Mips32 | Isa::Mips64 => Some(&Mips32),
        Isa::PowerPc | Isa::PowerPc64 => Some(&PowerPc),
        Isa::Arm32 => Some(&Arm32),
        Isa::Wasm32 | Isa::Unsupported => None,
    }
}
