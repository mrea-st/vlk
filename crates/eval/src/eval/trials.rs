//! The inputs the behavior checks run a function on: argument registers
//! with small, boundary and hashed values, in the calling convention of the
//! image's code, and the state Go code expects on entry.

use super::{Convention, Setup, hash};
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_loader::loader::Image;
use vlk_types::types::CType;

pub const TRIALS: u64 = 12;
pub const STEP_LIMIT: usize = 20_000;
const BOUNDARY_VALUES: [u64; 10] = [
    0,
    1,
    2,
    7,
    u64::MAX,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_ffff,
    0x8000_0000_0000_0000,
    0x7fff_ffff_ffff_ffff,
];

/// Go keeps the current goroutine in r14 on x86-64 and x28 on `AArch64`, and every function first compares
/// the stack pointer with the goroutine's stack guard; a zero guard always passes.
const GO_GOROUTINE_ADDRESS: u64 = 0x5000_0000;
const GO_STACK_GUARD: u64 = 0x10;

pub fn initial_memory(image: &Image) -> Vec<(u64, u64)> {
    if image.go {
        return vec![(GO_GOROUTINE_ADDRESS + GO_STACK_GUARD, 0)];
    }
    // A MIPS image's global offset table holds what the image gives it:
    // the passes read its fixed entries as constants.
    if image.isa.mips()
        && let Some(table) = image.sections.iter().find(|section| section.name == ".got")
        && let Some(bytes) = image.bytes_from(table.vaddr, table.size)
    {
        return bytes
            .chunks(8)
            .enumerate()
            .map(|(index, chunk)| {
                let mut word = [0; 8];
                word[..chunk.len()].copy_from_slice(chunk);
                // The interpreter stores each in the image's byte order.
                let value = if image.byte_order() == Some(object::Endianness::Big) {
                    u64::from_be_bytes(word)
                } else {
                    u64::from_le_bytes(word)
                };
                (table.vaddr + index as u64 * 8, value)
            })
            .collect();
    }
    Vec::new()
}

pub fn convention(image: &Image) -> Convention<'static> {
    let convention = vlk_types::types::Convention::of(image.isa, image.format, image.go);
    Convention {
        arguments: convention.arguments(),
        clobbered: convention.clobbered(),
    }
}

pub fn setup<'a>(
    image: &Image,
    trial: u64,
    registers: &'a [(RegisterIndex, u64)],
    memory: &'a [(u64, u64)],
) -> Setup<'a> {
    Setup {
        seed: trial,
        convention: convention(image),
        registers,
        memory,
        step_limit: STEP_LIMIT,
    }
}

/// Argument registers for one trial. A third of the trials use small values,
/// so loops over a count finish; the rest use boundary values or hashed ones.
pub fn registers(image: &Image, trial: u64) -> Vec<(RegisterIndex, u64)> {
    convention(image)
        .arguments
        .iter()
        .enumerate()
        .map(|(position, register)| {
            let pick = hash(trial, position as u64);
            let value = match trial % 3 {
                0 => pick % 16,
                1 => BOUNDARY_VALUES[pick as usize % BOUNDARY_VALUES.len()],
                _ => pick,
            };
            // The 32-bit lifters keep each 32-bit register zero-extended.
            let value = if matches!(image.isa, Isa::Mips32 | Isa::RiscV32 | Isa::PowerPc) {
                value & 0xffff_ffff
            } else {
                value
            };
            (*register, value)
        })
        .chain(entry_state(image))
        .collect()
}

/// The registers Go code expects set on entry: r14 or x28 holds the goroutine,
/// and on x86-64 xmm15 is zero.
pub fn entry_state(image: &Image) -> Vec<(RegisterIndex, u64)> {
    let goroutine = image.go.then_some((
        if image.isa == Isa::AArch64 { 28 } else { 14 },
        GO_GOROUTINE_ADDRESS,
    ));
    let zero = (image.go && image.isa == Isa::X86_64)
        .then_some([
            (vlk_arch::arch::x86::XMM0 + 30, 0),
            (vlk_arch::arch::x86::XMM0 + 31, 0),
        ])
        .into_iter()
        .flatten();
    goroutine.into_iter().chain(zero).collect()
}

/// The first core register of a logical parameter held in two
/// registers: on ARM32 one of r0 to r3, on MIPS one of a0 to a3, on RV32
/// one of a0 to a7, on PowerPC one of r3 to r10, on i386 eax or edx.
#[must_use]
pub fn register_pair(
    ir: &vlk_ir::ir::FunctionIr,
    param: &vlk_types::types::Param,
) -> Option<RegisterIndex> {
    let first = vlk_ir::ir::PARAMETER_BASE;
    let registers = match ir.isa {
        Isa::Arm32 => first..first + 4,
        Isa::Mips32 => first + 2..first + 6,
        Isa::RiscV32 | Isa::PowerPc => first..first + 8,
        Isa::I386 => first..first + 3,
        _ => return None,
    };
    let bits = vlk_analysis::conventions::words::passed_as(&param.ty, ir.float_abi);
    let double =
        ir.isa == Isa::Mips32 && bits.precision() == Some(vlk_types::types::Precision::Double);
    if registers.contains(&param.index) && (double || vlk_analysis::conventions::words::wide(&bits))
    {
        Some(param.index - first)
    } else {
        None
    }
}

/// The double register an ARM32 float parameter shares with another float,
/// and the shift of the half it takes.
#[must_use]
pub fn shared_float_register(
    ir: &vlk_ir::ir::FunctionIr,
    param: &vlk_types::types::Param,
) -> Option<(RegisterIndex, u32)> {
    use vlk_arch::arch::arm32::D0;
    let first = vlk_ir::ir::SINGLE_PARAMETER_BASE;
    let single = param
        .index
        .checked_sub(first)
        .filter(|single| *single < 16)?;
    (ir.isa == Isa::Arm32).then_some((D0 + single / 2, 32 * (single % 2)))
}

/// Joins the physical input words of a logical integer parameter that begins
/// in `register`.
#[must_use]
pub fn pair_input(
    convention: vlk_types::types::Convention,
    register: RegisterIndex,
    registers: &[(RegisterIndex, u64)],
    seed: u64,
    high_first: bool,
) -> u64 {
    let word = |index| {
        registers
            .iter()
            .find(|(register, _)| *register == index)
            .map_or_else(
                || hash(seed, 0x1_0000 + u64::from(index)),
                |(_, value)| *value,
            )
            & 0xffff_ffff
    };
    let second = word(convention.register_after(register));
    if high_first {
        second | word(register) << 32
    } else {
        word(register) | second << 32
    }
}

#[must_use]
pub fn return_bits(return_type: &CType) -> Option<u32> {
    match return_type {
        CType::Void | CType::Function { .. } => None,
        CType::Int { bytes, .. } => Some(u32::from(*bytes) * 8),
        CType::Named(_) => Some(return_type.integer().map_or(64, |(bits, _)| bits)),
        CType::Pointer(_) | CType::Array(_) => Some(64),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn named_return_widths_include_fixed_width_integer_types() {
        for (name, bits) in [
            ("int32_t", 32),
            ("uint32_t", 32),
            ("int16_t", 16),
            ("int64_t", 64),
            ("long", 64),
            ("unsigned short", 16),
        ] {
            assert_eq!(return_bits(&CType::Named(name.into())), Some(bits));
        }
    }
}
