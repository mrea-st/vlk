//! How many bits of the significand x87 arithmetic keeps in a program, which its
//! system and its runtime set before any function runs.

use super::Image;
use iced_x86::{Code, Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic};
use rustc_hash::FxHashSet;
use vlk_base::target::{Format, Isa};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X87Precision {
    /// All 64.
    Extended,
    /// The 53 of a double, with the exponents of the 80-bit format.
    Double,
}

/// The precision field of the control word as the Microsoft runtime names it.
const PRECISION_MASK: u32 = 0x30000;
const DOUBLE_PRECISION: u32 = 0x10000;

/// The precision in effect when a function of `image` starts, where the image
/// tells it; `program` when it is one, and no library or object.
pub(super) fn on_entry(image: &Image, program: bool) -> Option<X87Precision> {
    match (image.isa, image.format) {
        (Isa::X86_64, Format::Elf) | (Isa::I386 | Isa::X86_64, Format::MachO) => {
            Some(X87Precision::Extended)
        }
        (Isa::I386, Format::Elf) => elf(
            image.bytes.get(7).copied(),
            image.sections.iter().map(|section| section.name.as_str()),
        ),
        (Isa::I386 | Isa::X86_64, Format::Pe) if program => windows(image),
        _ => None,
    }
}

/// Linux starts a process with all bits and FreeBSD with those of a double. The
/// others say who they are in a note, and differ between versions.
fn elf<'a>(
    os_abi: Option<u8>,
    mut sections: impl Iterator<Item = &'a str>,
) -> Option<X87Precision> {
    let other = |name: &str| {
        [".note.netbsd", ".note.openbsd", ".note.dragonfly"]
            .iter()
            .any(|note| name.starts_with(note))
    };
    match os_abi? {
        9 => Some(X87Precision::Double),
        0 | 3 if !sections.any(other) => Some(X87Precision::Extended),
        _ => None,
    }
}

/// The start code of one runtime resets the unit, which sets all bits; that of the
/// other asks for a double's.
fn windows(image: &Image) -> Option<X87Precision> {
    match (resets(image), asked(image)) {
        (true, Asked::Nothing) => Some(X87Precision::Extended),
        (false, Asked::Double) => Some(X87Precision::Double),
        _ => None,
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Asked {
    Nothing,
    Double,
    Other,
}

/// What the code passes for the precision field, the mask pushed before the value.
fn asked(image: &Image) -> Asked {
    let mask = [&[0x68][..], &PRECISION_MASK.to_le_bytes()].concat();
    let mut asked = Asked::Nothing;
    for section in image.sections.iter().filter(|section| section.executable) {
        let Some(code) = image.read_vaddr(section.vaddr, section.file_size.min(section.size))
        else {
            continue;
        };
        for at in memchr::memmem::find_iter(code, &mask) {
            let mut decoder = Decoder::with_ip(bits(image), &code[at..], 0, DecoderOptions::NONE);
            let mut next = || decoder.decode();
            next();
            let value = next();
            if !matches!(value.code(), Code::Pushd_imm32 | Code::Pushd_imm8) {
                continue;
            }
            let call = |_| {
                matches!(
                    next().flow_control(),
                    FlowControl::Call | FlowControl::IndirectCall
                )
            };
            if !(0..3).any(call) {
                continue;
            }
            if value.immediate(0) as u32 & PRECISION_MASK != DOUBLE_PRECISION {
                return Asked::Other;
            }
            asked = Asked::Double;
        }
    }
    asked
}

fn bits(image: &Image) -> u32 {
    if image.isa == Isa::I386 { 32 } else { 64 }
}

/// Whether the entry, or the function it hands over to, resets the unit itself or
/// calls a function that does only that. What the program's own functions do is not
/// asked: code runs before them.
fn resets(image: &Image) -> bool {
    let Some(entry) = image.entry else {
        return false;
    };
    let start = instructions(image, entry);
    let mut next = vec![entry];
    next.extend(called(&start));
    next.iter().any(|address| {
        let code = instructions(image, *address);
        code.iter().any(is_reset)
            || called(&code).iter().any(|callee| {
                let code = instructions(image, *callee);
                code.iter().any(is_reset)
                    && code.iter().all(|instruction| {
                        is_reset(instruction)
                            || matches!(
                                instruction.mnemonic(),
                                Mnemonic::Push
                                    | Mnemonic::Pop
                                    | Mnemonic::Mov
                                    | Mnemonic::Leave
                                    | Mnemonic::Nop
                                    | Mnemonic::Ret
                            )
                    })
            })
    })
}

fn is_reset(instruction: &Instruction) -> bool {
    instruction.mnemonic() == Mnemonic::Fninit
}

fn called(code: &[Instruction]) -> Vec<u64> {
    code.iter()
        .filter(|instruction| {
            instruction.flow_control() == FlowControl::Call && instruction.is_call_near()
        })
        .map(Instruction::near_branch_target)
        .collect()
}

/// The instructions reached from `start` without going through a call.
fn instructions(image: &Image, start: u64) -> Vec<Instruction> {
    const MOST: usize = 4096;
    let mut found = Vec::new();
    let mut seen = FxHashSet::default();
    let mut waiting = vec![start];
    while let Some(mut at) = waiting.pop() {
        while found.len() < MOST && seen.insert(at) {
            let Some(bytes) = (1..=15)
                .rev()
                .find_map(|length| image.read_vaddr(at, length))
            else {
                break;
            };
            let instruction =
                Decoder::with_ip(bits(image), bytes, at, DecoderOptions::NONE).decode();
            if instruction.is_invalid() {
                break;
            }
            found.push(instruction);
            match instruction.flow_control() {
                FlowControl::UnconditionalBranch => {
                    waiting.push(instruction.near_branch_target());
                    break;
                }
                FlowControl::ConditionalBranch => waiting.push(instruction.near_branch_target()),
                FlowControl::Return
                | FlowControl::IndirectBranch
                | FlowControl::Exception
                | FlowControl::Interrupt => break,
                _ => {}
            }
            at = instruction.next_ip();
        }
    }
    found
}

#[cfg(test)]
mod tests;
