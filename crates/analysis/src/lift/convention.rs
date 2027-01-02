mod i386;
pub(crate) use i386::only_stored;

use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_loader::loader::Image;
use vlk_program::program::Program;
use vlk_types::types::{AbiLocation, Passing, RegisterClass, Registers, ValueAbi};

pub fn convention_of(program: &Program, addr: u64) -> vlk_types::types::Convention {
    let image = program.image();
    if image.isa == Isa::I386 {
        return i386::properties(program, addr).0;
    }
    if !image.go_code(addr) {
        return named_convention(program, addr)
            .unwrap_or_else(|| vlk_types::types::Convention::of(image.isa, image.format, false));
    }
    if matches!(image.isa, Isa::X86_64 | Isa::AArch64)
        && program
            .facts()
            .go_assembly
            .get_or_init(|| assembly_callees(image))
            .contains(&addr)
    {
        return if image.isa == Isa::AArch64 {
            vlk_types::types::Convention::GoAbi0Arm64
        } else {
            vlk_types::types::Convention::GoAbi0
        };
    }
    let barriers = program.facts().go_write_barriers.get_or_init(|| {
        let functions = image.functions.keys().copied();
        functions
            .filter(|&addr| write_barrier_arguments(image, addr).is_some())
            .collect()
    });
    if barriers.contains(&addr) {
        return if image.isa == Isa::AArch64 {
            vlk_types::types::Convention::GoWriteBarrierArm64
        } else {
            vlk_types::types::Convention::GoWriteBarrier
        };
    }
    vlk_types::types::Convention::of(image.isa, image.format, true)
}

/// The convention the function at `addr` is declared to follow, where that is not the
/// platform's.
pub fn named_convention(program: &Program, addr: u64) -> Option<vlk_types::types::Convention> {
    let image = program.image();
    let named = || {
        let named = &program.facts().named_conventions;
        let named = named.get_or_init(|| vlk_loader::loader::dwarf::named_conventions(image));
        named.get(&addr).copied()
    };
    match image.isa {
        Isa::I386 => i386::decorated_convention(image.functions.get(&addr)?).or_else(named),
        Isa::X86_64 => named(),
        _ => None,
    }
}

/// The registers the function at `addr` takes its arguments in, if it is a write barrier
/// of Go. Up to Go 1.20 it writes a pointer: they are the address and the pointer, which
/// the end of the name may place. Since then it returns a buffer to record pointers in,
/// and one function, which the others set the size for, takes that size.
pub(crate) fn write_barrier_arguments(
    image: &Image,
    addr: u64,
) -> Option<&'static [RegisterIndex]> {
    let name = image.functions.get(&addr)?.name.as_deref()?;
    let end = name.strip_prefix("runtime.gcWriteBarrier");
    let registers: &'static [RegisterIndex] = match (image.isa, end) {
        (Isa::X86_64, None) if name == "gcWriteBarrier" => &[11],
        (Isa::AArch64, None) if name == "gcWriteBarrier" => &[25],
        (Isa::X86_64, Some("")) => &[7, 0],
        (Isa::X86_64, Some("CX")) => &[7, 1],
        (Isa::X86_64, Some("DX")) => &[7, 2],
        (Isa::X86_64, Some("BX")) => &[7, 3],
        (Isa::X86_64, Some("BP")) => &[7, 5],
        (Isa::X86_64, Some("SI")) => &[7, 6],
        (Isa::X86_64, Some("R8")) => &[7, 8],
        (Isa::X86_64, Some("R9")) => &[7, 9],
        (Isa::AArch64, Some("")) => &[2, 3],
        (Isa::X86_64 | Isa::AArch64, Some(_)) => &[],
        _ => return None,
    };
    image.go_code(addr).then_some(registers)
}

/// The register the function at `addr` returns a buffer in, if it is a write barrier of Go
/// that does.
pub(crate) fn write_barrier_buffer(image: &Image, addr: u64) -> Option<RegisterIndex> {
    let takes = write_barrier_arguments(image, addr)?;
    let convention = if image.isa == Isa::AArch64 {
        vlk_types::types::Convention::GoWriteBarrierArm64
    } else {
        vlk_types::types::Convention::GoWriteBarrier
    };
    (takes.len() < 2).then(|| convention.results()[0])
}

/// The convention of the language of the function at `addr`, which it
/// calls a callee it does not know with: Go's register ABI from Go code,
/// the platform's from code of any other language.
pub fn language_convention(image: &Image, addr: u64) -> vlk_types::types::Convention {
    vlk_types::types::Convention::of(image.isa, image.format, image.go_code(addr))
}

/// The convention of the calls the function at `addr` makes through pointers: that of
/// its own language, but the platform's where a Go function rounds its stack pointer to
/// 16 bytes, which C asks for and Go does not.
pub fn pointer_convention(image: &Image, addr: u64) -> vlk_types::types::Convention {
    const ROUND_STACK: [u8; 4] = [0x48, 0x83, 0xe4, 0xf0]; // and rsp, -16
    let go = image.go_code(addr);
    let code = || {
        let function = image.functions.get(&addr)?;
        image.read_vaddr(addr, function.size?)
    };
    let rounds = || {
        let bytes = code().filter(|bytes| bytes.windows(4).any(|window| window == ROUND_STACK));
        bytes.is_some_and(|bytes| {
            iced_x86::Decoder::with_ip(64, bytes, addr, iced_x86::DecoderOptions::NONE)
                .into_iter()
                .any(|instruction| {
                    let at = (instruction.ip() - addr) as usize;
                    bytes[at..].starts_with(&ROUND_STACK)
                })
        })
    };
    let go = go
        && !match image.isa {
            Isa::X86_64 => rounds(),
            Isa::AArch64 => code().is_some_and(rounds_stack_arm64),
            _ => false,
        };
    vlk_types::types::Convention::of(image.isa, image.format, go)
}

/// Whether `code` moves a value rounded down to 16 bytes to the stack pointer.
fn rounds_stack_arm64(code: &[u8]) -> bool {
    let words: Vec<u32> = code
        .as_chunks::<4>()
        .0
        .iter()
        .map(|word| u32::from_le_bytes(*word))
        .collect();
    let rounded = |word: u32| (word & 0xffff_fc00 == 0x927c_ec00).then_some(word & 31); // and xd, xn, -16
    words.iter().any(|word| rounded(*word) == Some(31))
        || words.windows(2).any(|pair| {
            rounded(pair[0]).is_some_and(|register| pair[1] == 0x9100_001f | register << 5) // mov sp, xd
        })
}

pub fn callee_cleanup(program: &Program, addr: u64) -> Option<u16> {
    if program.image().isa == Isa::I386 {
        i386::properties(program, addr).1
    } else {
        Some(0)
    }
}

/// The targets of the direct calls `xorps xmm15, xmm15` follows: Go
/// zeroes xmm15 again after calling into the assembly ABI, which uses it.
/// On `AArch64`, the functions under it that reach their caller's frame.
fn assembly_callees(image: &Image) -> rustc_hash::FxHashSet<u64> {
    if image.isa == Isa::AArch64 {
        return arm64_assembly_callees(image);
    }
    let mut callees = rustc_hash::FxHashSet::default();
    // ABI0-to-register wrappers initialize the fixed registers before
    // their call, rather than restoring them after an assembly call.
    for function in image.functions.values() {
        let Some(size) = function.size else {
            continue;
        };
        let Some(bytes) = image.read_vaddr(function.addr, size.min(128)) else {
            continue;
        };
        let mut decoder =
            iced_x86::Decoder::with_ip(64, bytes, function.addr, iced_x86::DecoderOptions::NONE);
        while decoder.can_decode() {
            let at = decoder.position();
            let instruction = decoder.decode();
            if instruction.is_invalid() {
                break;
            }
            if bytes.get(at..at.saturating_add(18)).is_some_and(|window| {
                window[..14]
                    == [
                        0x45, 0x0f, 0x57, 0xff, // xorps xmm15, xmm15
                        0x64, 0x4c, 0x8b, 0x34, 0x25, 0xf8, 0xff, 0xff,
                        0xff, // mov r14, fs:[-8]
                        0xe8,
                    ]
            }) {
                callees.insert(function.addr);
                break;
            }
            if matches!(
                instruction.flow_control(),
                iced_x86::FlowControl::Return
                    | iced_x86::FlowControl::UnconditionalBranch
                    | iced_x86::FlowControl::IndirectBranch
            ) {
                break;
            }
        }
    }
    for section in image.sections.iter().filter(|section| section.executable) {
        let Some(bytes) = image.bytes_from(section.vaddr, section.size) else {
            continue;
        };
        for at in 0..bytes.len().saturating_sub(8) {
            if bytes[at] != 0xe8 || bytes[at + 5..at + 9] != [0x45, 0x0f, 0x57, 0xff] {
                continue;
            }
            let displacement =
                i32::from_le_bytes(bytes[at + 1..at + 5].try_into().expect("four bytes"));
            callees
                .insert((section.vaddr + at as u64 + 5).wrapping_add(displacement as i64 as u64));
        }
    }
    callees
}

/// The functions of Go's assembly ABI that access past the entry stack pointer, where they
/// take arguments and results. Other functions written in assembly, such as `memmove`,
/// take Go's register ABI or nothing.
fn arm64_assembly_callees(image: &Image) -> rustc_hash::FxHashSet<u64> {
    let Some(assembly) = vlk_loader::loader::go::assembly_functions(image) else {
        return rustc_hash::FxHashSet::default();
    };
    let named = |addr: u64| image.functions.get(&addr)?.name.as_deref();
    // Two functions of one name are one function under both ABIs: a compiled one that
    // calls another compiled one takes the assembly ABI for it.
    let wraps = |addr: u64, code: &[u8]| {
        named(addr).is_some_and(|name| {
            branches_arm64(code, addr).any(|target| {
                target != addr && named(target) == Some(name) && !assembly.contains(&target)
            })
        })
    };
    image
        .functions
        .values()
        .filter(|function| image.go_code(function.addr))
        .filter(|function| {
            function
                .size
                .and_then(|size| image.read_vaddr(function.addr, size))
                .is_some_and(|code| {
                    (assembly.contains(&function.addr) || wraps(function.addr, code))
                        && reaches_callers_frame(code)
                })
        })
        .map(|function| function.addr)
        .collect()
}

/// The targets of the direct calls and jumps in `code`, which starts at `addr`.
fn branches_arm64(code: &[u8], addr: u64) -> impl Iterator<Item = u64> {
    let words = code.as_chunks::<4>().0.iter();
    words.enumerate().filter_map(move |(at, word)| {
        let word = u32::from_le_bytes(*word);
        let displacement = i64::from((word << 6).cast_signed() >> 4);
        (word & 0x7c00_0000 == 0x1400_0000)
            .then(|| (addr + 4 * at as u64).wrapping_add_signed(displacement))
    })
}

/// Whether `code` accesses memory past the stack pointer it is entered with and the slot of
/// the return address there.
fn reaches_callers_frame(code: &[u8]) -> bool {
    use yaxpeax_arch::Decoder;
    use yaxpeax_arm::armv8::a64::{InstDecoder, Opcode, Operand};
    let decoder = InstDecoder::default();
    // How far the code moved the stack pointer down, counting
    // each move down and none back up: code after a return may
    // still run in the frame the return left.
    let mut frame: i64 = 0;
    for word in code.as_chunks::<4>().0 {
        let mut reader = yaxpeax_arch::U8Reader::new(word);
        let Ok(instruction) = decoder.decode(&mut reader) else {
            continue;
        };
        let operands = &instruction.operands;
        if instruction.opcode == Opcode::SUB
            && matches!(operands[0], Operand::RegisterOrSP(_, 31))
            && matches!(operands[1], Operand::RegisterOrSP(_, 31))
        {
            match operands[2] {
                Operand::Immediate(value) => frame += i64::from(value),
                Operand::ImmShift(value, shift) => {
                    frame += i64::from(value) << shift;
                }
                _ => {}
            }
            continue;
        }
        for operand in operands {
            match *operand {
                Operand::RegPreIndex(31, offset, true) if offset < 0 => {
                    frame -= i64::from(offset);
                }
                Operand::RegPreIndex(31, offset, false) if i64::from(offset) >= frame + 8 => {
                    return true;
                }
                _ => {}
            }
        }
    }
    false
}

/// The registers in which the declaration of the function at `addr` places a single float
/// that leaves their upper half open.
pub(crate) fn declared_singles(program: &Program, addr: u64) -> Registers {
    let image = program.image();
    if vlk_arch::arch::register_pairs(image.isa) || image.isa.powerpc() {
        return Registers::default();
    }
    let places = vlk_loader::loader::dwarf::function_types(image, addr).and_then(|types| {
        let abi = image.abi(crate::lift::convention_of(program, addr));
        crate::conventions::declared::places(&types, abi).ok()
    });
    let single = |value: ValueAbi| match value.passing {
        Passing::Direct(pieces) => match pieces.as_slice() {
            [piece] if piece.class == Some(RegisterClass::Simd) && piece.bytes == 4 => {
                match piece.location {
                    AbiLocation::Register(register) => Some(register),
                    AbiLocation::Stack(_) => None,
                }
            }
            _ => None,
        },
        Passing::Indirect { .. } => None,
    };
    let values = places.into_iter().flat_map(|places| places.arguments);
    values.filter_map(single).collect()
}

#[cfg(test)]
mod tests;
