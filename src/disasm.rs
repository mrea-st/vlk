use rustc_hash::{FxHashMap, FxHashSet};

use iced_x86::{Decoder, DecoderOptions, FlowControl, Instruction, OpKind, Register};
use serde::Serialize;
use yaxpeax_arch::{Decoder as _, ReaderBuilder};
use yaxpeax_arm::armv8::a64;

use crate::error::LiftError;
use crate::lift::{RawInstruction, Reference, ReferenceKind};
use crate::loader::Image;
use crate::loader::discover::Reference as Reached;
use crate::target::Isa;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Extent {
    FirstExit,
    Whole,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DisassemblyLine {
    #[serde(serialize_with = "crate::addr::serialize")]
    pub addr: u64,
    pub instruction: String,
    pub comment: Option<String>,
    /// What the instruction names, or what a pointer that it loads does.
    #[serde(skip)]
    pub names: Option<u64>,
}

pub fn listing(
    image: &Image,
    addr: u64,
    len: u64,
    max_lines: usize,
    decoded_strings: &[crate::eval::emulation::DecodedString],
) -> Result<Vec<DisassemblyLine>, LiftError> {
    let addr = image.code_address(addr);
    let Some(bytes) = image.read_vaddr(addr, len) else {
        return Err(LiftError::Unreadable);
    };
    let decoded = decode(image, bytes, addr, max_lines, Extent::Whole)?;
    let literals = literal_strings(image, &decoded);
    Ok(decoded
        .into_iter()
        .map(|instruction| {
            let comment = comment(image, &instruction, &literals, decoded_strings)
                .map(|comment| vlk_base::text::visible(&comment).into_owned());
            DisassemblyLine {
                addr: instruction.addr,
                names: instruction.reference.map(|it| named(image, it).0),
                instruction: instruction.text,
                comment,
            }
        })
        .collect())
}

fn literal_strings(image: &Image, instructions: &[RawInstruction]) -> FxHashMap<u64, String> {
    let mut addresses = FxHashSet::default();
    for instruction in instructions {
        let Some(reference) = instruction.reference else {
            continue;
        };
        let string_candidate = match reference.kind {
            ReferenceKind::Branch => image.format == crate::target::Format::Raw,
            ReferenceKind::Memory | ReferenceKind::LiteralPool | ReferenceKind::Address => true,
            ReferenceKind::IndirectControlFlow => false,
        };
        if string_candidate {
            addresses.insert(reference.address);
        }
        if matches!(reference.kind, ReferenceKind::LiteralPool)
            && let Some(crate::loader::Pointer::Address(address)) =
                image.read_pointer(reference.address)
        {
            addresses.insert(address);
        }
    }
    let mut literals = FxHashMap::default();
    for address in addresses {
        if let Some(text) = crate::xrefs::string_at(image, address) {
            literals.insert(address, text);
        }
    }
    literals
}

pub fn format_lines(lines: &[DisassemblyLine]) -> Vec<String> {
    let prefixes: Vec<String> = lines
        .iter()
        .map(|line| format!("0x{:<12x} {}", line.addr, line.instruction))
        .collect();
    let column = prefixes.iter().map(String::len).max().unwrap_or(0);
    lines
        .iter()
        .zip(prefixes)
        .map(|(line, prefix)| match &line.comment {
            Some(comment) => format!("{prefix:<column$} ; {comment}"),
            None => prefix,
        })
        .collect()
}

/// The opening instructions up to the first exit; empty when the bytes cannot be read.
pub fn preview(image: &Image, addr: u64, len: u64, max_lines: usize) -> Vec<String> {
    let addr = image.code_address(addr);
    let Some(bytes) = image.read_vaddr(addr, len) else {
        return Vec::new();
    };
    match decode(image, bytes, addr, max_lines, Extent::FirstExit) {
        Ok(decoded) => raw_lines(&decoded),
        Err(_) => Vec::new(),
    }
}

fn decode(
    image: &Image,
    bytes: &[u8],
    addr: u64,
    max_lines: usize,
    extent: Extent,
) -> Result<Vec<RawInstruction>, LiftError> {
    match image.isa {
        Isa::I386 => Ok(x86(bytes, addr, max_lines, extent, 32)),
        Isa::X86_64 => Ok(x86(bytes, addr, max_lines, extent, 64)),
        Isa::AArch64 => Ok(aarch64(bytes, addr, max_lines, extent)),
        Isa::Arm32 if image.byte_order() == Some(object::Endianness::Little) || image.arm_be8 => {
            Ok(crate::lift::arm32_disassembly(
                image,
                bytes,
                addr,
                max_lines,
                extent == Extent::FirstExit,
            ))
        }
        Isa::RiscV32 | Isa::RiscV64 => Ok(riscv64(image, bytes, addr, max_lines, extent)),
        Isa::Mips32 | Isa::Mips64 => Ok(mips32(
            bytes,
            addr,
            max_lines,
            extent,
            crate::lift::mips32::decode::Variant::of(image),
        )),
        Isa::PowerPc | Isa::PowerPc64 => Ok(powerpc(image, bytes, addr, max_lines, extent)),
        Isa::Wasm32 => wasm(image, addr, bytes.len() as u64, max_lines, extent),
        Isa::Arm32 | Isa::Unsupported => Err(LiftError::UnsupportedIsa),
    }
}

/// The address `reference` names, or the pointer there does where it is one of a literal pool,
/// and whether the instruction branches to it.
fn named(image: &Image, reference: Reference) -> (u64, bool) {
    let Reference { address, kind } = reference;
    let address = match (kind, image.read_pointer(address)) {
        (ReferenceKind::LiteralPool, Some(crate::loader::Pointer::Address(target))) => target,
        _ => address,
    };
    (address, matches!(kind, ReferenceKind::Branch))
}

/// Gives `found` what each instruction of `function` reaches by itself.
pub(crate) fn references(
    image: &Image,
    function: &crate::loader::Function,
    found: &mut dyn FnMut(Reached),
) {
    let start = image.code_address(function.addr);
    let size = crate::analysis::size_of(image, function);
    let Some(code) = image.read_vaddr(start, size) else {
        return;
    };
    let mut reached = |reference: Option<Reference>| match reference.map(|it| named(image, it)) {
        Some((address, true)) => found(Reached::Branch(address)),
        Some((address, false)) => found(Reached::Data(address)),
        None => {}
    };
    match image.isa {
        Isa::I386 | Isa::X86_64 => {
            let bitness = if image.isa == Isa::I386 { 32 } else { 64 };
            for instruction in Decoder::with_ip(bitness, code, start, DecoderOptions::NONE) {
                reached(x86_reference(&instruction, bitness));
            }
        }
        Isa::AArch64 => {
            if let Some(scan) = crate::lift::scan(image.isa) {
                scan.references(code, start, found);
            }
        }
        Isa::Wasm32 => {
            if let Some(module) = &image.wasm {
                crate::lift::wasm::references(module, code, found);
            }
        }
        _ => {
            let decoded = decode(image, code, start, usize::MAX, Extent::Whole);
            for instruction in decoded.unwrap_or_default() {
                reached(instruction.reference);
            }
        }
    }
}

/// The line of code that does not decode.
fn undecodable(addr: u64, end: u64, text: String) -> RawInstruction {
    RawInstruction {
        addr,
        end,
        text,
        reference: None,
    }
}

fn raw_lines(lines: &[RawInstruction]) -> Vec<String> {
    lines
        .iter()
        .map(|line| format!("0x{:<12x} {}", line.addr, line.text))
        .collect()
}

fn x86(
    bytes: &[u8],
    addr: u64,
    max_lines: usize,
    extent: Extent,
    bitness: u32,
) -> Vec<RawInstruction> {
    let mut decoder = Decoder::with_ip(bitness, bytes, addr, DecoderOptions::NONE);
    let mut instruction = Instruction::default();
    let mut lines = Vec::new();
    while lines.len() < max_lines && decoder.can_decode() {
        decoder.decode_out(&mut instruction);
        let Ok(length) = u64::try_from(instruction.len()) else {
            break;
        };
        let Some(end) = instruction.ip().checked_add(length) else {
            break;
        };
        let reference = x86_reference(&instruction, bitness);
        lines.push(RawInstruction {
            addr: instruction.ip(),
            end,
            text: instruction.to_string(),
            reference,
        });
        let exits = matches!(
            instruction.flow_control(),
            FlowControl::Return
                | FlowControl::UnconditionalBranch
                | FlowControl::Exception
                | FlowControl::Interrupt
        );
        if extent == Extent::FirstExit && exits {
            break;
        }
    }
    lines
}

fn x86_reference(instruction: &Instruction, bitness: u32) -> Option<Reference> {
    let branch = (0..instruction.op_count()).any(|operand| {
        matches!(
            instruction.op_kind(operand),
            OpKind::NearBranch16 | OpKind::NearBranch32 | OpKind::NearBranch64
        )
    });
    if branch {
        return Some(Reference {
            address: instruction.near_branch_target(),
            kind: ReferenceKind::Branch,
        });
    }
    if (0..instruction.op_count()).any(|operand| instruction.op_kind(operand) == OpKind::Memory) {
        if matches!(instruction.memory_segment(), Register::FS | Register::GS) {
            return x86_immediate_reference(instruction, bitness);
        }
        let address = if instruction.is_ip_rel_memory_operand() {
            instruction.ip_rel_memory_address()
        } else if instruction.memory_base() == Register::None
            && instruction.memory_index() == Register::None
        {
            instruction.memory_displacement64()
        } else {
            return x86_immediate_reference(instruction, bitness);
        };
        let indirect_control = matches!(
            instruction.flow_control(),
            FlowControl::IndirectCall | FlowControl::IndirectBranch
        );
        return Some(Reference {
            address,
            kind: if indirect_control {
                ReferenceKind::IndirectControlFlow
            } else if instruction.mnemonic() == iced_x86::Mnemonic::Lea {
                ReferenceKind::Address
            } else {
                ReferenceKind::Memory
            },
        });
    }
    x86_immediate_reference(instruction, bitness)
}

fn x86_immediate_reference(instruction: &Instruction, bitness: u32) -> Option<Reference> {
    if bitness != 32 {
        return None;
    }
    for operand in 0..instruction.op_count() {
        let kind = instruction.op_kind(operand);
        if matches!(
            kind,
            OpKind::Immediate8
                | OpKind::Immediate8to16
                | OpKind::Immediate8to32
                | OpKind::Immediate8to64
                | OpKind::Immediate16
                | OpKind::Immediate32
                | OpKind::Immediate64
                | OpKind::Immediate32to64
        ) {
            return Some(Reference {
                address: instruction.immediate(operand),
                kind: ReferenceKind::Address,
            });
        }
    }
    None
}

/// The decoder gives the extensions `uxtw` and `uxtx` as `lsl`, which the
/// architecture writes only where the extension keeps the operation's width
/// and the stack pointer takes part, and names the copy of one lane to all
/// `mov`, which it calls `dup`.
fn aarch64_text(word: &[u8], mut instruction: a64::Instruction) -> String {
    let word = word
        .iter()
        .rev()
        .fold(0, |word, byte| word << 8 | u32::from(*byte));
    let extended_register = word & 0x1f20_0000 == 0x0b20_0000;
    if extended_register
        && let a64::Operand::RegShift(style @ a64::ShiftStyle::LSL, ..) =
            &mut instruction.operands[2]
    {
        let wide_operation = word >> 31 == 1;
        let sets_flags = word >> 29 & 1 == 1;
        let wide_index = word >> 13 & 7 == 3;
        let stack_pointer = word >> 5 & 31 == 31 || (!sets_flags && word & 31 == 31);
        if wide_operation != wide_index || !stack_pointer {
            *style = if wide_index {
                a64::ShiftStyle::UXTX
            } else {
                a64::ShiftStyle::UXTW
            };
        }
    }
    let text = instruction.to_string();
    if instruction.opcode == a64::Opcode::DUP
        && matches!(
            instruction.operands[0],
            a64::Operand::SIMDRegisterElements(..)
        )
        && let Some(operands) = text.strip_prefix("mov ")
    {
        return format!("dup {operands}");
    }
    text
}

fn aarch64(bytes: &[u8], addr: u64, max_lines: usize, extent: Extent) -> Vec<RawInstruction> {
    let decoder = a64::InstDecoder::default();
    let mut lines = Vec::new();
    let mut page_register = None;
    for index in 0..(bytes.len() / 4).min(max_lines) {
        let Some(offset) = (index as u64).checked_mul(4) else {
            break;
        };
        let Some(pc) = addr.checked_add(offset) else {
            break;
        };
        let Some(end) = pc.checked_add(4) else {
            break;
        };
        let word = &bytes[index * 4..index * 4 + 4];
        match decoder.decode(&mut ReaderBuilder::<u64, u8>::read_at(word, 0)) {
            Ok(mut instruction) => {
                crate::lift::aarch64::written_register(word, &mut instruction);
                let reference = aarch64_reference(&instruction, pc, &mut page_register);
                lines.push(RawInstruction {
                    addr: pc,
                    end,
                    text: aarch64_text(word, instruction),
                    reference,
                });
                if extent == Extent::FirstExit
                    && matches!(
                        instruction.opcode,
                        a64::Opcode::RET
                            | a64::Opcode::RETAA
                            | a64::Opcode::RETAB
                            | a64::Opcode::ERET
                            | a64::Opcode::ERETAA
                            | a64::Opcode::ERETAB
                    )
                {
                    break;
                }
            }
            Err(error) => {
                page_register = None;
                lines.push(undecodable(pc, end, format!("(undecodable: {error})")));
            }
        }
    }
    lines
}

fn riscv64(
    image: &Image,
    bytes: &[u8],
    addr: u64,
    max_lines: usize,
    extent: Extent,
) -> Vec<RawInstruction> {
    use crate::lift::riscv64::decode::{Alu, Op, Xlen, decode};
    let xlen = Xlen::of(image.isa);
    let mut lines = Vec::new();
    let mut offset = 0;
    // The register an `auipc` or `lui` left the upper part of an address
    // in, for the instruction after it to complete.
    let mut upper: Option<(u8, u64)> = None;
    while offset < bytes.len() && lines.len() < max_lines {
        let Some(pc) = addr.checked_add(offset as u64) else {
            break;
        };
        let Some(instruction) = decode(&bytes[offset..], xlen) else {
            // The two lowest bits of an instruction give its length.
            let length = if bytes[offset] & 3 == 3 { 4 } else { 2 };
            let Some(end) = pc.checked_add(length as u64) else {
                break;
            };
            lines.push(undecodable(pc, end, "(undecodable)".to_owned()));
            upper = None;
            offset += length;
            continue;
        };
        let Some(end) = pc.checked_add(u64::from(instruction.length)) else {
            break;
        };
        let base = |register: u8| match upper {
            Some((held, value)) if held == register => Some(value),
            _ if register == 3 => image.global_pointer,
            _ => None,
        };
        let offset_from = |register: u8| {
            base(register).map(|value| xlen.wrap(value.wrapping_add(instruction.imm as u64)))
        };
        let mut next_upper = None;
        let reference = match instruction.op {
            Op::Jal | Op::Branch(_) => Some(Reference {
                address: xlen.wrap(pc.wrapping_add(instruction.imm as u64)),
                kind: ReferenceKind::Branch,
            }),
            Op::Auipc => {
                next_upper = Some((
                    instruction.rd,
                    xlen.wrap(pc.wrapping_add(instruction.imm as u64)),
                ));
                None
            }
            Op::Lui => {
                next_upper = Some((instruction.rd, xlen.wrap(instruction.imm as u64)));
                None
            }
            Op::Immediate {
                op: Alu::Add,
                word: false,
            } => offset_from(instruction.rs1).map(|address| Reference {
                address,
                kind: ReferenceKind::Address,
            }),
            Op::Load { .. } | Op::Store(_) | Op::FloatLoad(_) | Op::FloatStore(_) => {
                offset_from(instruction.rs1).map(|address| Reference {
                    address,
                    kind: ReferenceKind::Memory,
                })
            }
            Op::Jalr => match upper {
                Some((held, value)) if held == instruction.rs1 => Some(Reference {
                    address: xlen.wrap(value.wrapping_add(instruction.imm as u64)),
                    kind: ReferenceKind::Branch,
                }),
                _ => None,
            },
            _ => None,
        };
        upper = next_upper;
        let returns = matches!(instruction.op, Op::Jalr)
            && instruction.rd == 0
            && instruction.rs1 == 1
            && instruction.imm == 0;
        lines.push(RawInstruction {
            addr: pc,
            end,
            text: crate::lift::riscv64::text::text(&instruction, pc),
            reference,
        });
        if extent == Extent::FirstExit && returns {
            break;
        }
        offset += usize::from(instruction.length);
    }
    lines
}

fn mips32(
    bytes: &[u8],
    addr: u64,
    max_lines: usize,
    extent: Extent,
    variant: crate::lift::mips32::decode::Variant,
) -> Vec<RawInstruction> {
    use crate::lift::mips32::decode::{Alu, Op, decode};
    let wide = variant.wide;
    // MIPS64 code sign-extends what `lui` loads.
    let addresses = if wide { u64::MAX } else { 0xffff_ffff };
    let mut lines = Vec::new();
    // The register a `lui` left the upper half of an address in, for the
    // instruction after it to complete.
    let mut upper: Option<(u8, u64)> = None;
    let mut stop_after_slot = false;
    for (index, word) in bytes.as_chunks::<4>().0.iter().enumerate() {
        if lines.len() >= max_lines {
            break;
        }
        let Some(pc) = addr.checked_add(index as u64 * 4) else {
            break;
        };
        let Some(end) = pc.checked_add(4) else {
            break;
        };
        let Some(instruction) = decode(word, variant) else {
            lines.push(undecodable(pc, end, "(undecodable)".to_owned()));
            if stop_after_slot {
                break;
            }
            upper = None;
            continue;
        };
        let held = upper.take();
        let completed = |register: u8| match held {
            Some((upper, value)) if upper == register => {
                Some(value.wrapping_add(instruction.imm as u64) & addresses)
            }
            _ => None,
        };
        let reference = match instruction.op {
            Op::Branch { .. }
            | Op::FloatBranch { .. }
            | Op::FloatBitBranch { .. }
            | Op::Jump { .. }
            | Op::CompactBranch { .. }
            | Op::CompactJump { .. } => {
                crate::lift::mips32::text::target(&instruction, pc).map(|address| Reference {
                    address,
                    kind: ReferenceKind::Branch,
                })
            }
            Op::Lui => {
                let value = if wide {
                    instruction.imm as u32 as i32 as i64 as u64
                } else {
                    instruction.imm as u64
                };
                upper = Some((instruction.rt, value));
                None
            }
            Op::Immediate(Alu::Add | Alu::Or) | Op::DoubleImmediate => completed(instruction.rs)
                .map(|address| Reference {
                    address,
                    kind: ReferenceKind::Address,
                }),
            Op::Load { .. } | Op::Store { .. } => {
                completed(instruction.rs).map(|address| Reference {
                    address,
                    kind: ReferenceKind::Memory,
                })
            }
            _ => None,
        };
        let returns =
            matches!(instruction.op, Op::JumpRegister { link: false }) && instruction.rs == 31;
        // A compact return has no delay slot.
        let compact_return = matches!(instruction.op, Op::JumpIndexed { link: false })
            && instruction.rt == 31
            && instruction.imm == 0;
        lines.push(RawInstruction {
            addr: pc,
            end,
            text: crate::lift::mips32::text::text(&instruction, pc),
            reference,
        });
        // The instruction after a return still runs.
        if stop_after_slot || (extent == Extent::FirstExit && compact_return) {
            break;
        }
        stop_after_slot = extent == Extent::FirstExit && returns;
    }
    lines
}

/// WebAssembly code decodes only from the start of its function, which
/// declares the locals: the lines of the function holding `addr`, from there
/// on.
fn wasm(
    image: &Image,
    addr: u64,
    len: u64,
    max_lines: usize,
    extent: Extent,
) -> Result<Vec<RawInstruction>, LiftError> {
    let Some(module) = image.wasm.as_deref() else {
        return Err(LiftError::UnsupportedIsa);
    };
    let Some((start, function)) = image.functions.range(..=addr).next_back() else {
        return Err(LiftError::Unreadable);
    };
    let Some(bytes) = function
        .size
        .and_then(|size| image.read_vaddr(*start, size))
    else {
        return Err(LiftError::Unreadable);
    };
    let (decoded, stop) = crate::lift::wasm::listing(module, bytes, *start);
    let end = addr.saturating_add(len);
    let mut lines = Vec::new();
    for line in decoded {
        if line.pc < addr || line.text.is_empty() {
            continue;
        }
        if line.pc >= end || lines.len() >= max_lines {
            break;
        }
        lines.push(RawInstruction {
            addr: line.pc,
            end: line.next,
            text: line.text,
            reference: line.called.map(|address| Reference {
                address,
                kind: ReferenceKind::Branch,
            }),
        });
        if extent == Extent::FirstExit && line.exits {
            return Ok(lines);
        }
    }
    if let Some(stop) = stop
        && lines.len() < max_lines
    {
        lines.push(RawInstruction {
            addr: lines.last().map_or(addr, |line| line.end),
            end,
            text: format!("({stop})"),
            reference: None,
        });
    }
    Ok(lines)
}

fn powerpc(
    image: &crate::loader::Image,
    bytes: &[u8],
    addr: u64,
    max_lines: usize,
    extent: Extent,
) -> Vec<RawInstruction> {
    use crate::lift::powerpc::decode::{Op, decode};
    let variant = crate::lift::powerpc::Variant::of(image);
    let wide = variant.wide;
    let ones = if wide { u64::MAX } else { 0xffff_ffff };
    let mut lines = Vec::new();
    // The register a `lis`, or in 64-bit code an `addis` to the TOC
    // pointer, left the upper half of an address in, for the instruction
    // after it to complete.
    let mut upper: Option<(u8, u64)> = None;
    for (index, word) in bytes.as_chunks::<4>().0.iter().enumerate() {
        if lines.len() >= max_lines {
            break;
        }
        let Some(pc) = addr.checked_add(index as u64 * 4) else {
            break;
        };
        let Some(end) = pc.checked_add(4) else {
            break;
        };
        let Some(instruction) = decode(crate::lift::word(*word, variant.big), wide) else {
            lines.push(undecodable(pc, end, "(undecodable)".to_owned()));
            upper = None;
            continue;
        };
        let held = upper.take();
        let completed = |register: u8, low: u64| match held {
            Some((upper, value)) if upper == register && register != 0 => {
                Some(value.wrapping_add(low) & ones)
            }
            _ => None,
        };
        let signed = instruction.signed_immediate() as u64;
        let reference = match instruction.op {
            Op::Branch | Op::BranchConditional => {
                instruction.target(pc, wide).map(|address| Reference {
                    address,
                    kind: ReferenceKind::Branch,
                })
            }
            Op::AddImmediate { shifted: true } if instruction.ra() == 0 => {
                upper = Some((instruction.rt(), instruction.unsigned_immediate() << 16));
                None
            }
            Op::AddImmediate { shifted: true }
                if wide
                    && instruction.ra() == 2
                    && let Some(toc) = image.global_pointer =>
            {
                let high = (instruction.signed_immediate() << 16) as u64;
                upper = Some((instruction.rt(), toc.wrapping_add(high)));
                None
            }
            Op::AddImmediate { shifted: false } => {
                completed(instruction.ra(), signed).map(|address| Reference {
                    address,
                    kind: ReferenceKind::Address,
                })
            }
            Op::LogicalImmediate {
                op: crate::lift::powerpc::decode::Logic::Or,
                shifted: false,
            } => completed(instruction.rt(), instruction.unsigned_immediate()).map(|address| {
                Reference {
                    address,
                    kind: ReferenceKind::Address,
                }
            }),
            Op::Load { indexed: false, .. }
            | Op::Store { indexed: false, .. }
            | Op::FloatLoad { indexed: false, .. }
            | Op::FloatStore { indexed: false, .. } => {
                completed(instruction.ra(), signed).map(|address| Reference {
                    address,
                    kind: ReferenceKind::Memory,
                })
            }
            _ => None,
        };
        let returns = instruction.op == Op::BranchToLink
            && instruction.rt() & 0x14 == 0x14
            && !instruction.record();
        let jumps = instruction.op == Op::Branch && !instruction.record();
        lines.push(RawInstruction {
            addr: pc,
            end,
            text: crate::lift::powerpc::text::text(&instruction, pc, wide),
            reference,
        });
        if extent == Extent::FirstExit && (returns || jumps) {
            break;
        }
    }
    lines
}

fn aarch64_reference(
    instruction: &a64::Instruction,
    pc: u64,
    page_register: &mut Option<(u16, u64)>,
) -> Option<Reference> {
    use a64::{Opcode, Operand};

    let [first, second, third, _] = instruction.operands;
    let branch = matches!(
        instruction.opcode,
        Opcode::B
            | Opcode::BL
            | Opcode::Bcc(_)
            | Opcode::BCcc(_)
            | Opcode::CBZ
            | Opcode::CBNZ
            | Opcode::TBZ
            | Opcode::TBNZ
            | Opcode::RETAASPPC
            | Opcode::RETABSPPC
    );
    if branch {
        page_register.take();
        let target = instruction
            .operands
            .iter()
            .find_map(|operand| match operand {
                Operand::PCOffset(offset) => pc.checked_add_signed(*offset),
                _ => None,
            })?;
        return Some(Reference {
            address: target,
            kind: ReferenceKind::Branch,
        });
    }

    if instruction.opcode == Opcode::ADR {
        page_register.take();
        if let Operand::PCOffset(offset) = second {
            return pc.checked_add_signed(offset).map(|address| Reference {
                address,
                kind: ReferenceKind::Address,
            });
        }
        return None;
    }
    if instruction.opcode == Opcode::ADRP {
        let address = match second {
            Operand::PCOffset(offset) => (pc & !0xfff).checked_add_signed(offset),
            _ => None,
        };
        let register = aarch64_register(first);
        *page_register = register.zip(address);
        return None;
    }
    if matches!(
        instruction.opcode,
        Opcode::LDR | Opcode::LDRSW | Opcode::PRFM
    ) && let Operand::PCOffset(offset) = second
    {
        page_register.take();
        return pc.checked_add_signed(offset).map(|address| Reference {
            address,
            kind: ReferenceKind::LiteralPool,
        });
    }

    if let Some((register, page)) = page_register.take() {
        if matches!(instruction.opcode, Opcode::ADD | Opcode::ADDS)
            && aarch64_register(second) == Some(register)
            && let Some(offset) = aarch64_immediate(third)
            && let Some(address) = page.checked_add(offset)
        {
            return Some(Reference {
                address,
                kind: ReferenceKind::Address,
            });
        }
        if let Some(address) = aarch64_memory_address(instruction, register, page) {
            return Some(Reference {
                address,
                kind: ReferenceKind::Memory,
            });
        }
    }
    None
}

fn aarch64_register(operand: a64::Operand) -> Option<u16> {
    match operand {
        a64::Operand::Register(_, register) | a64::Operand::RegisterOrSP(_, register)
            if register < 31 =>
        {
            Some(register)
        }
        _ => None,
    }
}

fn aarch64_immediate(operand: a64::Operand) -> Option<u64> {
    match operand {
        a64::Operand::ImmShift(value, shift) => Some(u64::from(value) << shift),
        a64::Operand::Immediate(value) => Some(u64::from(value)),
        a64::Operand::Imm16(value) => Some(u64::from(value)),
        _ => None,
    }
}

fn aarch64_memory_address(instruction: &a64::Instruction, register: u16, page: u64) -> Option<u64> {
    for operand in instruction.operands {
        match operand {
            a64::Operand::RegPreIndex(base, offset, _) if base == register => {
                return page.checked_add_signed(i64::from(offset));
            }
            a64::Operand::RegPostIndex(base, _) if base == register => return Some(page),
            _ => {}
        }
    }
    None
}

fn comment(
    image: &Image,
    instruction: &RawInstruction,
    literals: &FxHashMap<u64, String>,
    decoded_strings: &[crate::eval::emulation::DecodedString],
) -> Option<String> {
    let relocation = image
        .relocation_symbols
        .range(instruction.addr..instruction.end)
        .next()
        .map(|(_, name)| name);
    if image.relocatable {
        relocation?;
        return relocation.cloned();
    }
    // What a function decodes in place is read decoded.
    let text = |address: u64| {
        let decoded = decoded_strings
            .iter()
            .find(|string| string.addr == address)
            .map(|string| &string.text);
        decoded
            .or_else(|| literals.get(&address))
            .map(|text| quoted(text))
    };
    if let Some(reference) = instruction.reference {
        // The bytes of a number may read as characters of other scripts.
        let number = matches!(
            reference.kind,
            ReferenceKind::Memory | ReferenceKind::LiteralPool
        );
        if let Some(text) = text(reference.address)
            .filter(|text| !number || text.trim_matches('"').contains(|c: char| c.is_ascii()))
        {
            return Some(text);
        }
        match reference.kind {
            ReferenceKind::Branch => {
                if let Some(name) = image.imports.get(&reference.address) {
                    return Some(name.clone());
                }
                if let Some(name) = function_name(image, reference.address) {
                    return Some(name);
                }
            }
            ReferenceKind::IndirectControlFlow => {
                if let Some(name) = image.imports.get(&reference.address) {
                    return Some(name.clone());
                }
            }
            ReferenceKind::Memory => {
                if let Some(name) = image.imports.get(&reference.address) {
                    return Some(name.clone());
                }
                if let Some(name) = image.data_symbols.get(&reference.address) {
                    return Some(name.clone());
                }
            }
            ReferenceKind::LiteralPool => {
                if let Some(pointer) = image.read_pointer(reference.address) {
                    match pointer {
                        crate::loader::Pointer::Import { name, .. } => {
                            return Some(name.to_owned());
                        }
                        crate::loader::Pointer::Address(address) => {
                            if let Some(text) = text(address) {
                                return Some(text);
                            }
                            if let Some(name) = image.data_symbols.get(&address) {
                                return Some(name.clone());
                            }
                            if let Some(name) = function_name(image, address) {
                                return Some(name);
                            }
                        }
                    }
                }
                if let Some(name) = image.data_symbols.get(&reference.address) {
                    return Some(name.clone());
                }
            }
            ReferenceKind::Address => {
                if let Some(name) = image.imports.get(&reference.address) {
                    return Some(name.clone());
                }
                if let Some(name) = image.data_symbols.get(&reference.address) {
                    return Some(name.clone());
                }
                if let Some(name) = function_name(image, reference.address) {
                    return Some(name);
                }
            }
        }
    }
    None
}

fn function_name(image: &Image, address: u64) -> Option<String> {
    let address = image.code_address(address);
    let function = image.function_containing(address)?;
    let name = function.name.as_deref()?;
    Some(match address - function.addr {
        0 => name.to_owned(),
        offset => format!("{name}+0x{offset:x}"),
    })
}

fn quoted(text: &str) -> String {
    const WIDTH: usize = 48;
    let mut quoted = String::from("\"");
    let mut characters = text.chars();
    for character in characters.by_ref().take(WIDTH) {
        match character {
            '"' => quoted.push_str("\\\""),
            '\\' => quoted.push_str("\\\\"),
            character if character.is_control() => {
                quoted.push_str(&vlk_base::text::visible(&character.to_string()));
            }
            character => quoted.push(character),
        }
    }
    if characters.next().is_some() {
        quoted.push('…');
    }
    quoted.push('"');
    quoted
}

#[cfg(test)]
mod tests;
