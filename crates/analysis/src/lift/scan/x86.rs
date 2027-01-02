use iced_x86::{
    Decoder, DecoderOptions, FlowControl, InstructionInfoFactory, Mnemonic, OpAccess, OpKind,
    Register,
};
use std::collections::BTreeMap;
use vlk_loader::loader::discover::{Reference, Step, Transfer};
use vlk_loader::loader::{Function, Image};

pub(super) fn step(bytes: &[u8], address: u64, bitness: u32) -> Option<Step> {
    let instruction = Decoder::with_ip(bitness, bytes, address, DecoderOptions::NONE).decode();
    if instruction.is_invalid() {
        return None;
    }
    let target = instruction.near_branch_target();
    let transfer = match instruction.flow_control() {
        FlowControl::Call => Transfer::Call(target),
        FlowControl::ConditionalBranch => Transfer::Branch(target),
        FlowControl::UnconditionalBranch => Transfer::Jump(target),
        FlowControl::IndirectBranch => Transfer::IndirectJump,
        FlowControl::Return => Transfer::Return,
        FlowControl::Exception => Transfer::Fault,
        _ if matches!(instruction.mnemonic(), Mnemonic::Int3 | Mnemonic::Hlt) => Transfer::Stop,
        _ => Transfer::Next,
    };
    Some(Step {
        next: instruction.next_ip(),
        transfer,
    })
}

/// True when `target` decodes to padding, where an unresolved jump lands.
fn is_padding(bytes: &[u8], base: u64, target: u64, bitness: u32) -> bool {
    use iced_x86::{Decoder, DecoderOptions, Mnemonic};
    let rest = target
        .checked_sub(base)
        .and_then(|offset| bytes.get(usize::try_from(offset).ok()?..));
    let Some(rest) = rest else {
        return false;
    };
    let mut decoder = Decoder::with_ip(bitness, rest, target, DecoderOptions::NONE);
    if !decoder.can_decode() {
        return false;
    }
    matches!(decoder.decode().mnemonic(), Mnemonic::Nop | Mnemonic::Int3)
}

/// The instructions of `bytes` from `base` on, one after another, where one begins at each
/// function that `known` has: bytes before it that are no code may decode past it.
fn instructions(
    bytes: &[u8],
    base: u64,
    bitness: u32,
    known: &BTreeMap<u64, Function>,
) -> impl Iterator<Item = iced_x86::Instruction> {
    let mut decoder = Decoder::with_ip(bitness, bytes, base, DecoderOptions::NONE);
    let end = base.saturating_add(bytes.len() as u64);
    let mut starts = known.range(base..end).map(|(start, _)| *start).peekable();
    std::iter::from_fn(move || {
        while decoder.can_decode() {
            while starts.next_if(|start| *start <= decoder.ip()).is_some() {}
            let instruction = decoder.decode();
            let Some(start) = starts.next_if(|start| *start < instruction.next_ip()) else {
                return Some(instruction);
            };
            decoder.set_position((start - base) as usize).ok()?;
            decoder.set_ip(start);
        }
        None
    })
}

/// Function starts in a stripped x86 image: the first non-padding
/// instruction after a return or tail jump, unless a branch targets it.
/// An indirect jump ends a function unless it dispatches a jump table.
pub(super) fn function_starts(
    bytes: &[u8],
    base: u64,
    bitness: u32,
    known: &BTreeMap<u64, Function>,
) -> Vec<u64> {
    // Every conditional branch target, wherever the branch: a later loop
    // may jump back into code an earlier return seemed to end.
    let mut targets = rustc_hash::FxHashSet::default();
    // Call targets are function starts, so a jump to one is a tail call.
    let mut called = rustc_hash::FxHashSet::default();
    for instruction in instructions(bytes, base, bitness, known) {
        match instruction.flow_control() {
            FlowControl::ConditionalBranch => {
                targets.insert(instruction.near_branch_target());
            }
            FlowControl::Call => {
                called.insert(instruction.near_branch_target());
            }
            _ => {}
        }
    }
    let mut starts = Vec::new();
    let mut closed = false;
    let mut previous: Option<iced_x86::Instruction> = None;
    for instruction in instructions(bytes, base, bitness, known) {
        let ip = instruction.ip();
        let continued = targets.contains(&ip) && !called.contains(&ip);
        if closed && !continued && ip != base && !is_padding(bytes, base, ip, bitness) {
            starts.push(ip);
            closed = false;
        } else if closed && continued && !is_padding(bytes, base, ip, bitness) {
            // A branch target of the previous function: it continues here.
            closed = false;
        }
        match instruction.flow_control() {
            FlowControl::UnconditionalBranch => {
                let target = instruction.near_branch_target();
                if !is_padding(bytes, base, target, bitness) {
                    targets.insert(target);
                }
                // A jump to itself or to padding is unresolved; one leaving
                // the section or to a called function is a tail call. All
                // end the function.
                if target == ip
                    || !(base..base.saturating_add(bytes.len() as u64)).contains(&target)
                    || is_padding(bytes, base, target, bitness)
                    || called.contains(&target)
                {
                    closed = true;
                }
            }
            // A jump through a table, or to a register just computed as a
            // table's base plus an entry, dispatches cases that follow.
            FlowControl::IndirectBranch => {
                let through_table = instruction.op0_kind() == iced_x86::OpKind::Memory
                    && instruction.memory_index() != iced_x86::Register::None;
                let computed = instruction.op0_kind() == iced_x86::OpKind::Register
                    && previous.is_some_and(|previous| {
                        previous.mnemonic() == iced_x86::Mnemonic::Add
                            && previous.op0_kind() == iced_x86::OpKind::Register
                            && previous.op0_register() == instruction.op0_register()
                    });
                // Padding after it ends the function all the same: the
                // table held functions, as for a call through a table.
                closed = !(through_table || computed)
                    || is_padding(bytes, base, instruction.next_ip(), bitness);
            }
            FlowControl::Return => closed = true,
            // `hlt` goes on after an interrupt that `sti` lets in.
            _ if instruction.mnemonic() == Mnemonic::Hlt
                && previous.is_some_and(|previous| previous.mnemonic() == Mnemonic::Sti) => {}
            // A trap or halt ends a function, as after a call that does not
            // return.
            _ if matches!(
                instruction.mnemonic(),
                iced_x86::Mnemonic::Int3 | iced_x86::Mnemonic::Ud2 | iced_x86::Mnemonic::Hlt
            ) =>
            {
                closed = true
            }
            _ => {}
        }
        previous = Some(instruction);
    }
    starts
}

/// The targets of direct branches and the places that rip-relative operands name.
pub(super) fn references(code: &[u8], start: u64, bitness: u32, found: &mut dyn FnMut(Reference)) {
    for instruction in Decoder::with_ip(bitness, code, start, DecoderOptions::NONE) {
        if instruction.is_invalid() {
            continue;
        }
        if matches!(
            instruction.op0_kind(),
            OpKind::NearBranch64 | OpKind::NearBranch32
        ) {
            found(Reference::Branch(instruction.near_branch_target()));
        } else if instruction.is_ip_rel_memory_operand()
            && instruction.memory_base() == Register::RIP
        {
            found(Reference::Data(instruction.ip_rel_memory_address()));
        }
    }
}

/// Where x86-64 code sets rbp to a distance from rsp, and that distance.
pub(super) fn frame_register(prologue: &[u8]) -> Option<(u64, i64)> {
    let mut factory = InstructionInfoFactory::new();
    let mut found = None;
    for instruction in Decoder::new(64, prologue, DecoderOptions::NONE) {
        let sets = instruction.op0_kind() == OpKind::Register
            && instruction.op0_register() == Register::RBP;
        match instruction.mnemonic() {
            Mnemonic::Mov if sets && instruction.op1_register() == Register::RSP => {
                found = Some((instruction.ip(), 0));
            }
            Mnemonic::Lea
                if sets
                    && instruction.memory_base() == Register::RSP
                    && instruction.memory_index() == Register::None =>
            {
                let above = instruction.memory_displacement64() as i64;
                found = Some((instruction.ip(), above));
            }
            _ => {
                let written = factory
                    .info(&instruction)
                    .used_registers()
                    .iter()
                    .any(|used| {
                        used.register().full_register() == Register::RBP
                            && !matches!(used.access(), OpAccess::Read | OpAccess::CondRead)
                    });
                if written {
                    found = None;
                }
            }
        }
    }
    found
}

/// The address x86-64 startup code passes to `__libc_start_main` as `main`.
pub(super) fn startup_main_64(image: &Image) -> Option<u64> {
    let mut decoder = entry_decoder(image, 64)?;
    let mut info = InstructionInfoFactory::new();
    let mut argument = None;
    let mut startup_arguments = 0u8;
    while decoder.can_decode() {
        let instruction = decoder.decode();
        if instruction.is_invalid() {
            break;
        }
        if matches!(
            instruction.flow_control(),
            FlowControl::Call | FlowControl::IndirectCall
        ) {
            return argument.filter(|_| startup_arguments == 0b1_1111);
        }
        if instruction.flow_control() != FlowControl::Next {
            break;
        }
        for used in info.info(&instruction).used_registers() {
            if used.register().full_register() == Register::RDI
                && matches!(
                    used.access(),
                    OpAccess::Write
                        | OpAccess::CondWrite
                        | OpAccess::ReadWrite
                        | OpAccess::ReadCondWrite
                )
            {
                argument = None;
            }
        }
        if instruction.op0_kind() != OpKind::Register {
            continue;
        }
        if instruction.mnemonic() == Mnemonic::Lea
            && instruction.op0_register() == Register::RDI
            && instruction.is_ip_rel_memory_operand()
        {
            argument = Some(instruction.ip_rel_memory_address());
        } else if instruction.mnemonic() == Mnemonic::Mov
            && matches!(instruction.op0_register(), Register::RDI | Register::EDI)
            && matches!(
                instruction.op1_kind(),
                OpKind::Immediate64 | OpKind::Immediate32to64 | OpKind::Immediate32
            )
        {
            argument = Some(instruction.immediate(1));
        }
        if instruction.mnemonic() == Mnemonic::Mov
            && instruction.op0_kind() == OpKind::Register
            && instruction.op1_kind() == OpKind::Register
        {
            match (instruction.op0_register(), instruction.op1_register()) {
                (Register::R9, Register::RDX) => startup_arguments |= 1,
                (Register::RDX, Register::RSP) => startup_arguments |= 4,
                _ => {}
            }
        } else if instruction.mnemonic() == Mnemonic::Pop
            && instruction.op0_kind() == OpKind::Register
            && instruction.op0_register() == Register::RSI
        {
            startup_arguments |= 2;
        } else if instruction.mnemonic() == Mnemonic::Xor
            && instruction.op0_kind() == OpKind::Register
            && instruction.op1_kind() == OpKind::Register
            && instruction.op0_register() == instruction.op1_register()
        {
            match instruction.op0_register() {
                Register::ECX | Register::RCX => startup_arguments |= 8,
                Register::R8D | Register::R8 => startup_arguments |= 16,
                _ => {}
            }
        }
    }
    None
}

/// The address i386 startup code pushes for `__libc_start_main` as `main`.
pub(super) fn startup_main_32(image: &Image) -> Option<u64> {
    let mut decoder = entry_decoder(image, 32)?;
    let mut info = InstructionInfoFactory::new();
    let mut argument = None;
    let mut startup_arguments = 0u8;
    let mut startup_pushes = 0u8;
    while decoder.can_decode() {
        let instruction = decoder.decode();
        if instruction.is_invalid() {
            return None;
        }
        if instruction.flow_control() == FlowControl::Call {
            if startup_arguments == 3 && startup_pushes >= 6 {
                return argument;
            }
            return None;
        }
        if instruction.flow_control() != FlowControl::Next {
            return None;
        }
        let used = info.info(&instruction);
        if instruction.mnemonic() == Mnemonic::Push {
            startup_pushes = startup_pushes.saturating_add(1);
            argument = match instruction.op0_kind() {
                OpKind::Immediate32 | OpKind::Immediate8to32 => {
                    Some(instruction.immediate(0) as u32 as u64)
                }
                _ => None,
            };
        } else if used.used_registers().iter().any(|register| {
            register.register().full_register() == Register::RSP
                && matches!(
                    register.access(),
                    OpAccess::Write
                        | OpAccess::CondWrite
                        | OpAccess::ReadWrite
                        | OpAccess::ReadCondWrite
                )
        }) || used.used_memory().iter().any(|memory| {
            matches!(
                memory.access(),
                OpAccess::Write
                    | OpAccess::CondWrite
                    | OpAccess::ReadWrite
                    | OpAccess::ReadCondWrite
            )
        }) {
            argument = None;
        }
        if instruction.mnemonic() != Mnemonic::Push {
            startup_pushes = 0;
        }
        if instruction.mnemonic() == Mnemonic::Pop
            && instruction.op0_kind() == OpKind::Register
            && instruction.op0_register() == Register::ESI
        {
            startup_arguments |= 1;
        } else if instruction.mnemonic() == Mnemonic::Mov
            && instruction.op0_kind() == OpKind::Register
            && instruction.op0_register() == Register::ECX
            && instruction.op1_kind() == OpKind::Register
            && instruction.op1_register() == Register::ESP
        {
            startup_arguments |= 2;
        }
    }
    None
}

fn entry_decoder(image: &Image, bitness: u32) -> Option<Decoder<'_>> {
    let entry = image.entry?;
    if !image.is_code(entry) {
        return None;
    }
    let bytes = image.bytes_from(entry, u64::MAX)?;
    Some(Decoder::with_ip(
        bitness,
        bytes,
        entry,
        DecoderOptions::NONE,
    ))
}
