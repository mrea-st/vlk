//! Where the stack pointer and the frame register are once the prologue of a function has
//! run: for x64 and ARM64 code as the unwind information of its file tells, for 32-bit x86
//! code, which has none, as its first instructions do.

use iced_x86::{
    Decoder, DecoderOptions, InstructionInfoFactory, Mnemonic, OpAccess, OpKind, Register,
};
use object::{Object, ObjectSection, ObjectSymbol, SectionIndex};
use rustc_hash::FxHashMap;

use crate::loader::discover::read_word;
use crate::loader::seh::{self, UnwindInfo};

/// The frame a prologue sets up, counted from the stack pointer on entry.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub(super) struct Frame {
    pub(super) sp: i64,
    /// The frame register, where the unwind information tells of one.
    bp: Option<i64>,
    /// The bytes of code in the prologue.
    pub(super) prologue: u8,
    /// Where the stack pointer is from each of these offsets into the code on.
    steps: Vec<(u8, i64)>,
}

impl Frame {
    /// The frame of a function without unwind information, from the size its debug
    /// information gives.
    pub(super) fn of_size(size: u32) -> Self {
        Self {
            sp: -i64::from(size),
            ..Self::default()
        }
    }

    /// `record` starts with an `UNWIND_INFO`.
    pub(super) fn read(record: &[u8]) -> Option<Self> {
        let info = UnwindInfo::read(record).filter(|info| !info.chained())?;
        let mut codes = info.codes;
        let mut operations = Vec::new();
        while let Some(&[at, code]) = codes.first() {
            let word = |slot: usize| Some(i64::from(u16::from_le_bytes(*codes.get(slot)?)));
            let (operation, operand) = (code & 15, code >> 4);
            let (slots, bytes) = match (operation, operand) {
                (0, _) => (1, 8),
                (1, 0) => (2, word(1)? * 8),
                (1, 1) => (3, word(1)? | word(2)? << 16),
                (2, _) => (1, i64::from(operand) * 8 + 8),
                (3, _) => (1, 0),
                (4 | 8, _) => (2, 0),
                (5 | 9, _) => (3, 0),
                // Where an epilogue starts, which version 1 does not record.
                (6, _) if info.version == 2 => (1, 0),
                _ => return None,
            };
            if operation != 6 {
                operations.push((at, bytes, operation == 3));
            }
            codes = codes.get(slots..)?;
        }
        let mut frame = Self {
            prologue: info.prologue,
            ..Self::default()
        };
        // The last operation of the prologue is recorded first.
        for (at, bytes, sets_register) in operations.into_iter().rev() {
            frame.sp -= bytes;
            frame.steps.push((at, frame.sp));
            if sets_register && info.register == 5 {
                frame.bp = Some(frame.sp + i64::from(info.distance) * 16);
            }
        }
        Some(frame)
    }

    /// The frame of ARM64 code from the second word of its entry in the exception table,
    /// which is packed or gives the place of a record that `record` reads.
    pub(super) fn read_arm64<'data>(
        unwind: u32,
        record: impl FnOnce(u32) -> Option<&'data [u8]>,
    ) -> Option<Self> {
        let mut frame = Self::default();
        match unwind & 3 {
            0 => {
                let record = record(unwind)?;
                let codes = record.get(seh::arm64_codes(record)?)?;
                // The last operation of the prologue is recorded first.
                for operation in arm64_operations(codes)?.into_iter().rev() {
                    match operation {
                        Operation::Allocate(bytes) => frame.sp -= bytes,
                        Operation::SetFrame(above) => frame.bp = Some(frame.sp + above),
                    }
                }
            }
            1 => {
                frame.sp = -i64::from(unwind >> 23) * 16;
                // The frame register is set in a chain of frames.
                frame.bp = (unwind >> 21 & 3 >= 2).then_some(frame.sp);
            }
            _ => return None,
        }
        Some(frame)
    }

    /// RBP after the prologue of `code`. It can point into the frame without being the
    /// frame register, whose distance from the stack pointer has to be a multiple of 16
    /// up to 240; the instruction that sets it then tells where.
    pub(super) fn base_pointer(&self, code: &[u8]) -> Option<i64> {
        if self.bp.is_some() {
            return self.bp;
        }
        let code = code.get(..usize::from(self.prologue))?;
        let mut decoder = Decoder::new(64, code, DecoderOptions::NONE);
        let mut factory = InstructionInfoFactory::new();
        let mut bp = None;
        while decoder.can_decode() {
            let instruction = decoder.decode();
            let step = self
                .steps
                .iter()
                .rfind(|(at, _)| u64::from(*at) <= instruction.ip());
            let sp = step.map_or(0, |(_, sp)| *sp);
            let sets = instruction.op0_kind() == OpKind::Register
                && instruction.op0_register() == Register::RBP;
            match instruction.mnemonic() {
                Mnemonic::Mov if sets && instruction.op1_register() == Register::RSP => {
                    bp = Some(sp);
                }
                Mnemonic::Lea
                    if sets
                        && instruction.memory_base() == Register::RSP
                        && instruction.memory_index() == Register::None =>
                {
                    bp = sp.checked_add(instruction.memory_displacement64() as i64);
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
                        bp = None;
                    }
                }
            }
        }
        bp
    }
}

/// EBP in the body of a 32-bit function that starts with `code`, counted from the stack
/// pointer on entry.
pub(super) fn ebp(code: &[u8]) -> Option<i64> {
    let mut sp = 0;
    for instruction in Decoder::new(32, code, DecoderOptions::NONE) {
        match instruction.mnemonic() {
            Mnemonic::Push if instruction.op0_kind() == OpKind::Register => sp -= 4,
            Mnemonic::Mov if instruction.op1_kind() == OpKind::Register => {
                match (instruction.op0_register(), instruction.op1_register()) {
                    (Register::EBP, Register::ESP) => return Some(sp),
                    // Room for a jump that replaces the function.
                    (Register::EDI, Register::EDI) => {}
                    _ => return None,
                }
            }
            _ => return None,
        }
    }
    None
}

/// What an operation in the prologue of ARM64 code does to the frame.
enum Operation {
    Allocate(i64),
    /// Sets the frame register this far above the stack pointer.
    SetFrame(i64),
}

/// The operations that `codes` record. None for a code that is reserved or allocates a
/// number of bytes that only the processor knows.
fn arm64_operations(mut codes: &[u8]) -> Option<Vec<Operation>> {
    let mut operations = Vec::new();
    loop {
        let &first = codes.first()?;
        let second = || Some(i64::from(*codes.get(1)?));
        let first_bits = |mask: u8| i64::from(first & mask);
        let (length, operation) = match first {
            0..=0x1f => (1, Some(Operation::Allocate(first_bits(31) * 16))),
            0x20..=0x3f => (1, Some(Operation::Allocate(first_bits(31) * 8))),
            0x40..=0x7f => (1, None),
            0x80..=0xbf => (1, Some(Operation::Allocate(first_bits(63) * 8 + 8))),
            0xc0..=0xc7 => {
                let bytes = (first_bits(7) << 8 | second()?) * 16;
                (2, Some(Operation::Allocate(bytes)))
            }
            // Pairs and single registers, stored where the stack pointer moves to.
            0xcc..=0xcf | 0xda | 0xdb => (2, Some(Operation::Allocate((second()? & 63) * 8 + 8))),
            0xd4 | 0xd5 | 0xde => (2, Some(Operation::Allocate((second()? & 31) * 8 + 8))),
            0xc8..=0xcb | 0xd0..=0xd3 | 0xd6..=0xd9 | 0xdc | 0xdd => (2, None),
            0xe0 => {
                let &[_, high, middle, low] = codes.first_chunk::<4>()?;
                let units = u32::from_be_bytes([0, high, middle, low]);
                (4, Some(Operation::Allocate(i64::from(units) * 16)))
            }
            0xe1 => (1, Some(Operation::SetFrame(0))),
            0xe2 => (2, Some(Operation::SetFrame(second()? * 8))),
            // Nothing, the next pair of registers, and a signed return address.
            0xe3 | 0xe6 | 0xfc => (1, None),
            0xe4 => return Some(operations),
            _ => return None,
        };
        operations.extend(operation);
        codes = codes.get(length..)?;
    }
}

/// The frame of each function an entry of the exception table starts at, none for one
/// whose record cannot be read.
pub(super) fn frames(
    file: &object::File<'_>,
    bases: &FxHashMap<SectionIndex, u64>,
) -> FxHashMap<u64, Option<Frame>> {
    let mut frames = FxHashMap::default();
    let arm64 = match file.architecture() {
        object::Architecture::X86_64 => false,
        object::Architecture::Aarch64 => true,
        _ => return frames,
    };
    if let object::File::Pe64(pe) = file {
        let table = seh::directory(file).and_then(|table| pe.data().get(table));
        let record = |address| pe.section_table().pe_data_at(pe.data(), address);
        if arm64 {
            for entry in table.unwrap_or_default().as_chunks::<8>().0 {
                let word = |at| read_word(entry, at).unwrap_or_default();
                let start = pe.relative_address_base().saturating_add(word(0).into());
                frames
                    .entry(start)
                    .or_insert_with(|| Frame::read_arm64(word(4), record));
            }
            return frames;
        }
        for [start, _, record_at] in seh::entries(table.unwrap_or_default()) {
            let start = pe.relative_address_base().saturating_add(u64::from(start));
            frames
                .entry(start)
                .or_insert_with(|| Frame::read(record(record_at)?));
        }
        return frames;
    }
    for table in file.sections() {
        let (Ok(".pdata"), Ok(entries)) = (table.name(), table.data()) else {
            continue;
        };
        // An object file leaves each address to a relocation.
        let targets: FxHashMap<u64, (SectionIndex, u64)> = table
            .relocations()
            .filter_map(|(at, relocation)| {
                let object::RelocationTarget::Symbol(symbol) = relocation.target() else {
                    return None;
                };
                let symbol = file.symbol_by_index(symbol).ok()?;
                let added = read_word(entries, usize::try_from(at).ok()?)?;
                let offset = symbol.address().checked_add(u64::from(added))?;
                Some((at, (symbol.section_index()?, offset)))
            })
            .collect();
        let (stride, place) = if arm64 { (8, 4) } else { (12, 8) };
        for entry in (0..entries.len() as u64).step_by(stride) {
            let Some((code, start)) = targets.get(&entry) else {
                continue;
            };
            let Some(start) = bases.get(code).and_then(|base| base.checked_add(*start)) else {
                continue;
            };
            let record = targets.get(&(entry + place)).and_then(|(section, record)| {
                let data = file.section_by_index(*section).ok()?.data().ok()?;
                data.get(usize::try_from(*record).ok()?..)
            });
            frames.entry(start).or_insert_with(|| {
                if !arm64 {
                    return Frame::read(record?);
                }
                // Packed data need no relocation.
                let unwind = read_word(entries, usize::try_from(entry + place).ok()?)?;
                let unwind = if record.is_some() { 0 } else { unwind };
                Frame::read_arm64(unwind, |_| record)
            });
        }
    }
    frames
}
