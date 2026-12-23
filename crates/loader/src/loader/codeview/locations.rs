//! Where the stack pointer and RBP are once the prologue of an x64 function has
//! run, as the unwind information of its file tells.

use iced_x86::{
    Decoder, DecoderOptions, InstructionInfoFactory, Mnemonic, OpAccess, OpKind, Register,
};
use object::{Object, ObjectSection, ObjectSymbol, SectionIndex};
use rustc_hash::FxHashMap;

use crate::loader::discover::read_word;

/// The frame a prologue sets up, counted from the stack pointer on entry.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub(super) struct Frame {
    pub(super) sp: i64,
    /// RBP, where it is the frame register.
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
        let &[header, prologue, count, register, ref codes @ ..] = record else {
            return None;
        };
        let (version, chained) = (header & 7, header >> 5 & 1 != 0);
        if !matches!(version, 1 | 2) || chained {
            return None;
        }
        let mut codes = codes.get(..usize::from(count) * 2)?.as_chunks::<2>().0;
        let mut operations = Vec::new();
        while let Some(&[at, code]) = codes.first() {
            let word = |slot: usize| Some(i64::from(u16::from_le_bytes(*codes.get(slot)?)));
            let (operation, info) = (code & 15, code >> 4);
            let (slots, bytes) = match (operation, info) {
                (0, _) => (1, 8),
                (1, 0) => (2, word(1)? * 8),
                (1, 1) => (3, word(1)? | word(2)? << 16),
                (2, _) => (1, i64::from(info) * 8 + 8),
                (3, _) => (1, 0),
                (4 | 8, _) => (2, 0),
                (5 | 9, _) => (3, 0),
                // Where an epilogue starts, which version 1 does not record.
                (6, _) if version == 2 => (1, 0),
                _ => return None,
            };
            if operation != 6 {
                operations.push((at, bytes, operation == 3));
            }
            codes = codes.get(slots..)?;
        }
        let mut frame = Self {
            prologue,
            ..Self::default()
        };
        // The last operation of the prologue is recorded first.
        for (at, bytes, sets_register) in operations.into_iter().rev() {
            frame.sp -= bytes;
            frame.steps.push((at, frame.sp));
            if sets_register && register & 15 == 5 {
                frame.bp = Some(frame.sp + i64::from(register >> 4) * 16);
            }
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

/// The frame of each function an entry of the exception table starts at, none for one
/// whose record cannot be read.
pub(super) fn frames(
    file: &object::File<'_>,
    bases: &FxHashMap<SectionIndex, u64>,
) -> FxHashMap<u64, Option<Frame>> {
    let mut frames = FxHashMap::default();
    if let object::File::Pe64(file) = file {
        let sections = file.section_table();
        let table = file
            .data_directory(object::pe::IMAGE_DIRECTORY_ENTRY_EXCEPTION)
            .and_then(|directory| directory.data(file.data(), &sections).ok());
        for entry in table.unwrap_or_default().as_chunks::<12>().0 {
            let (Some(start), Some(record)) = (read_word(entry, 0), read_word(entry, 8)) else {
                continue;
            };
            let record = sections.pe_data_at(file.data(), record);
            let start = file
                .relative_address_base()
                .saturating_add(u64::from(start));
            frames.entry(start).or_insert_with(|| Frame::read(record?));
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
        for entry in (0..entries.len() as u64).step_by(12) {
            let (Some((code, start)), Some((section, record))) =
                (targets.get(&entry), targets.get(&(entry + 8)))
            else {
                continue;
            };
            let Some(start) = bases.get(code).and_then(|base| base.checked_add(*start)) else {
                continue;
            };
            let section = file.section_by_index(*section).ok();
            let data = section.and_then(|section| section.data().ok());
            frames
                .entry(start)
                .or_insert_with(|| Frame::read(data?.get(usize::try_from(*record).ok()?..)?));
        }
    }
    frames
}
