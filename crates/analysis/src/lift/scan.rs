use std::collections::BTreeMap;

use vlk_base::target::Isa;
use vlk_loader::loader::discover::{Decode, Reference, Scan, Step, read_word};
use vlk_loader::loader::{Image, X87Precision};

mod aarch64;
mod arm32;
mod entries;
pub(super) mod starts;
pub(crate) use arm32::direct_transfers as arm32_direct_transfers;
pub(crate) use arm32::handlers as arm32_handlers;
#[cfg(test)]
mod tests;
mod x86;
mod x87;

struct X86(u32);

impl Scan for X86 {
    fn references(&self, code: &[u8], start: u64, found: &mut dyn FnMut(Reference)) {
        x86::references(code, start, self.0, found);
    }

    fn called_entries(&self, image: &mut Image, entries: &BTreeMap<u64, String>) -> Vec<u64> {
        entries::called(image, entries)
    }

    fn function_starts(&self, image: &Image, bytes: &[u8], base: u64) -> Vec<u64> {
        x86::function_starts(bytes, base, self.0, &image.functions)
    }

    fn opens(&self, bytes: &[u8]) -> bool {
        bytes
            .first()
            .is_some_and(|byte| !matches!(byte, 0x90 | 0xcc | 0x00))
    }

    fn decoder(&self) -> Option<&dyn Decode> {
        Some(self)
    }

    fn start_precision(&self, image: &Image) -> Option<X87Precision> {
        x87::start_precision(image)
    }

    // The debug information of i386 code tells where ebp points.
    fn frame_register(&self, prologue: &[u8]) -> Option<(u64, i64)> {
        (self.0 == 64)
            .then(|| x86::frame_register(prologue))
            .flatten()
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
    fn references(&self, code: &[u8], start: u64, found: &mut dyn FnMut(Reference)) {
        aarch64::references(code, start, found);
    }

    fn called_entries(&self, image: &mut Image, entries: &BTreeMap<u64, String>) -> Vec<u64> {
        entries::called(image, entries)
    }

    fn function_starts(&self, image: &Image, bytes: &[u8], base: u64) -> Vec<u64> {
        aarch64::function_starts(bytes, base, &image.relocated_branches())
    }

    fn opens(&self, bytes: &[u8]) -> bool {
        read_word(bytes, 0).is_some_and(aarch64::opens)
    }

    fn startup_main(&self, image: &Image) -> Option<u64> {
        aarch64::startup_main(image)
    }
}

struct Arm32;

impl Scan for Arm32 {
    fn called_entries(&self, image: &mut Image, entries: &BTreeMap<u64, String>) -> Vec<u64> {
        entries::called(image, entries)
    }

    fn function_starts(&self, image: &Image, bytes: &[u8], base: u64) -> Vec<u64> {
        arm32::function_starts(image, bytes, base)
    }

    fn trailing_data(&self, image: &Image, bytes: &[u8], base: u64) -> Option<u64> {
        arm32::trailing_data(image, bytes, base)
    }

    // The mode of code at the start of a section is not known from its first word.
    fn opens(&self, _: &[u8]) -> bool {
        false
    }
}

/// The code of a MIPS, PowerPC or RISC-V image as the searches see it.
fn units(image: &Image, bytes: &[u8], base: u64) -> Vec<starts::Unit> {
    match image.isa {
        Isa::RiscV32 | Isa::RiscV64 => {
            super::riscv64::units(bytes, base, super::riscv64::decode::Xlen::of(image.isa))
        }
        Isa::Mips32 | Isa::Mips64 => super::mips32::units(
            bytes,
            base,
            super::mips32::decode::Variant::of(image),
            &image.outside_calls.keys().copied().collect(),
        ),
        Isa::PowerPc | Isa::PowerPc64 => {
            super::powerpc::units(bytes, base, super::powerpc::Variant::of(image))
        }
        _ => Vec::new(),
    }
}

fn starts_of(image: &Image, bytes: &[u8], base: u64) -> Vec<u64> {
    starts::function_starts(
        &units(image, bytes, base),
        base,
        bytes.len() as u64,
        &image.code_addresses_in_data(),
    )
}

/// Every direct call and jump in the code of a MIPS, PowerPC or RISC-V image,
/// as its address and its target.
pub(crate) fn direct_transfers(image: &Image, bytes: &[u8], base: u64) -> Vec<(u64, u64)> {
    starts::direct_transfers(&units(image, bytes, base))
}

struct RiscV;

impl Scan for RiscV {
    fn called_entries(&self, image: &mut Image, entries: &BTreeMap<u64, String>) -> Vec<u64> {
        entries::called(image, entries)
    }

    // RISC-V and MIPS images often carry no unwind entries, so the names
    // they export do not stand for the functions inside.
    fn scans_beside_exports(&self) -> bool {
        true
    }

    fn function_starts(&self, image: &Image, bytes: &[u8], base: u64) -> Vec<u64> {
        starts_of(image, bytes, base)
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
        starts_of(image, bytes, base)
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
        starts_of(image, bytes, base)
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
        Isa::RiscV32 | Isa::RiscV64 => Some(&RiscV),
        Isa::Mips32 | Isa::Mips64 => Some(&Mips32),
        Isa::PowerPc | Isa::PowerPc64 => Some(&PowerPc),
        Isa::Arm32 => Some(&Arm32),
        Isa::Wasm32 | Isa::Unsupported => None,
    }
}
