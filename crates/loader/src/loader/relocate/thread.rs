//! The thread-local variables of an object: the block a linker lays them out in, and what
//! the relocations of each access model put into the code.

use std::borrow::Cow;

use object::read::File as ObjFile;
use object::{
    Architecture, BinaryFormat, Object, ObjectSection, ObjectSymbol, ObjectSymbolTable,
    RelocationFlags, RelocationTarget, SectionIndex, SectionKind, SymbolIndex,
};
use rustc_hash::FxHashMap;

use super::got::{Entry, Got};
use super::{Bases, Externals, Fields, field, write_field};

/// The name the linker gives the start of the block.
pub(super) const BLOCK_START: &str = "_TLS_MODULE_BASE_";

/// The block each thread has a copy of: the sections with initial values, those without and
/// the common symbols, by where each starts in it.
#[derive(Default)]
pub(super) struct Block {
    sections: FxHashMap<SectionIndex, u64>,
    commons: FxHashMap<SymbolIndex, u64>,
    size: u64,
    align: u64,
}

pub(super) fn layout(file: &ObjFile) -> Block {
    let mut block = Block {
        align: 1,
        ..Block::default()
    };
    if file.kind() != object::ObjectKind::Relocatable {
        return block;
    }
    let coff = file.format() == BinaryFormat::Coff;
    let (mut initialized, mut zero) = (Vec::new(), Vec::new());
    for section in file.sections() {
        let part = (section.index(), section.size(), section.align());
        match section.kind() {
            _ if coff => {
                let name = section.name().unwrap_or_default();
                if name == ".tls" || name.starts_with(".tls$") {
                    initialized.push((name.to_owned(), part));
                }
            }
            SectionKind::Tls => initialized.push((String::new(), part)),
            SectionKind::UninitializedTls => zero.push(part),
            _ => {}
        }
    }
    // The linker orders the parts of a COFF section by what follows the dollar sign.
    initialized.sort_by(|(name, _), (other, _)| name.cmp(other));
    let commons: Vec<_> = file
        .symbols()
        .filter(|symbol| super::common(file, symbol) && symbol.kind() == object::SymbolKind::Tls)
        .map(|symbol| {
            let align = super::common_alignment(file, &symbol);
            (symbol.index(), symbol.size(), align)
        })
        .collect();
    // Those without initial values make one section, aligned as its strictest part.
    let align = zero.iter().map(|(.., align)| *align);
    let align = align.chain(commons.iter().map(|(.., align)| *align)).max();
    let place_all = || {
        for (_, (index, size, align)) in initialized {
            let place = block.add(size, align)?;
            block.sections.insert(index, place);
        }
        block.add(0, align.unwrap_or(1))?;
        for (index, size, align) in zero {
            let place = block.add(size, align)?;
            block.sections.insert(index, place);
        }
        for (index, size, align) in commons {
            let place = block.add(size, align)?;
            block.commons.insert(index, place);
        }
        Some(())
    };
    if place_all().is_none() {
        return Block::default();
    }
    block
}

impl Block {
    fn add(&mut self, size: u64, align: u64) -> Option<u64> {
        let align = align.max(1);
        let place = self.size.checked_next_multiple_of(align)?;
        self.size = place.checked_add(size)?;
        self.align = self.align.max(align);
        Some(place)
    }

    /// How far into the block the symbol is; none for one of another module, whose block it
    /// is in, and for one that is not thread-local.
    fn offset(&self, file: &ObjFile, index: SymbolIndex) -> Option<u64> {
        if let Some(place) = self.commons.get(&index) {
            return Some(*place);
        }
        let symbol = file.symbol_by_index(index).ok()?;
        if symbol.is_undefined() && symbol.name() == Ok(BLOCK_START) {
            return Some(0);
        }
        let section = symbol.section_index()?;
        let start = self.sections.get(&section)?;
        let base = file.section_by_index(section).ok()?.address();
        Some(start.wrapping_add(symbol.address().wrapping_sub(base)))
    }

    /// How far the block of the program itself starts from what the thread pointer holds.
    fn after_pointer(&self, architecture: Architecture) -> Option<u64> {
        // The block follows the words the thread library keeps where the pointer goes.
        let after = |words: u64| words.checked_next_multiple_of(self.align);
        match architecture {
            Architecture::X86_64 | Architecture::I386 => Some(
                self.size
                    .checked_next_multiple_of(self.align)?
                    .wrapping_neg(),
            ),
            Architecture::Aarch64 => after(16),
            Architecture::Arm => after(8),
            Architecture::Riscv32 | Architecture::Riscv64 => Some(0),
            Architecture::PowerPc
            | Architecture::PowerPc64
            | Architecture::Mips
            | Architecture::Mips64 => Some(0x7000u64.wrapping_neg()),
            _ => None,
        }
    }
}

/// How far before the address `__tls_get_addr` returns for a block the block starts.
fn before_block(architecture: Architecture) -> u64 {
    match architecture {
        Architecture::PowerPc
        | Architecture::PowerPc64
        | Architecture::Mips
        | Architecture::Mips64 => 0x8000,
        Architecture::Riscv32 | Architecture::Riscv64 => 0x800,
        _ => 0,
    }
}

/// What the distance of a thread-local variable a relocation takes is from.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Taken {
    /// What the thread pointer holds.
    Pointer,
    /// What `__tls_get_addr` returns for its block.
    Block,
    /// The start of the section all blocks are parts of.
    Section,
}

/// The distance `taken` of the symbol, where the object tells it.
pub(super) fn distance(
    file: &ObjFile,
    bases: &Bases,
    index: SymbolIndex,
    taken: Taken,
) -> Option<u64> {
    let offset = bases.thread.offset(file, index)?;
    Some(match taken {
        Taken::Pointer => offset.wrapping_add(bases.thread.after_pointer(file.architecture())?),
        Taken::Block => offset.wrapping_sub(before_block(file.architecture())),
        Taken::Section => offset,
    })
}

/// The words of a table entry for a thread-local variable: none for one that only loading
/// the program tells.
pub(super) fn words(file: &ObjFile, bases: &Bases, entry: Entry) -> Vec<Option<u64>> {
    match entry {
        Entry::Offset(index) => vec![distance(file, bases, index, Taken::Pointer)],
        Entry::Variable(index) => vec![None, distance(file, bases, index, Taken::Block)],
        Entry::Block => vec![None, Some(0)],
        Entry::Address(_) | Entry::Descriptor(_) => vec![None, None],
    }
}

/// The access models that reach a variable through the table.
#[derive(Clone, Copy)]
enum Through {
    InitialExec,
    GeneralDynamic,
    LocalDynamic,
    Descriptor,
}

#[derive(Clone, Copy)]
enum Value {
    Distance(Taken),
    Entry(Through),
    /// The distance of the entry from the address the code has of the table.
    EntryFromTable(Through),
}

/// The field a relocation fills.
#[derive(Clone, Copy)]
enum Form {
    /// So many bytes.
    Word(usize),
    /// Four bytes with the distance from the place.
    FromPlace,
    /// As a relocation of this type does that is of an address.
    As(object::elf::RelocationType),
    /// The same, for a value that has to fit into 16 bits.
    Short(object::elf::RelocationType),
}

/// A thread-local relocation.
pub(super) struct Model {
    value: Value,
    form: Form,
}

/// The model of `relocation` where it is thread-local; those of MIPS instructions are not
/// among them.
pub(super) fn model(
    architecture: Architecture,
    relocation: &object::Relocation,
    instruction: impl FnOnce() -> Option<u32>,
) -> Option<Model> {
    let (value, form) = match relocation.flags() {
        RelocationFlags::Elf { r_type } => match architecture {
            Architecture::X86_64 => x86_64(r_type),
            Architecture::I386 => i386(r_type),
            Architecture::Aarch64 => aarch64(r_type),
            Architecture::Arm => arm(r_type),
            Architecture::Riscv32 | Architecture::Riscv64 => riscv(r_type),
            Architecture::PowerPc => powerpc(r_type),
            Architecture::PowerPc64 => powerpc64(r_type),
            Architecture::Mips | Architecture::Mips64 => mips_data(r_type),
            _ => None,
        },
        RelocationFlags::Coff { typ } => coff(architecture, typ, instruction),
        _ => None,
    }?;
    Some(Model { value, form })
}

const FROM_POINTER: Value = Value::Distance(Taken::Pointer);
const FROM_BLOCK: Value = Value::Distance(Taken::Block);

fn x86_64(r_type: object::elf::RelocationType) -> Option<(Value, Form)> {
    use object::elf;
    Some(match r_type {
        elf::R_X86_64_TPOFF32 => (FROM_POINTER, Form::Word(4)),
        elf::R_X86_64_TPOFF64 => (FROM_POINTER, Form::Word(8)),
        elf::R_X86_64_DTPOFF32 => (FROM_BLOCK, Form::Word(4)),
        elf::R_X86_64_DTPOFF64 => (FROM_BLOCK, Form::Word(8)),
        elf::R_X86_64_GOTTPOFF
        | elf::R_X86_64_CODE_4_GOTTPOFF
        | elf::R_X86_64_CODE_5_GOTTPOFF
        | elf::R_X86_64_CODE_6_GOTTPOFF => (Value::Entry(Through::InitialExec), Form::FromPlace),
        elf::R_X86_64_TLSGD => (Value::Entry(Through::GeneralDynamic), Form::FromPlace),
        elf::R_X86_64_TLSLD => (Value::Entry(Through::LocalDynamic), Form::FromPlace),
        elf::R_X86_64_GOTPC32_TLSDESC
        | elf::R_X86_64_CODE_4_GOTPC32_TLSDESC
        | elf::R_X86_64_CODE_5_GOTPC32_TLSDESC
        | elf::R_X86_64_CODE_6_GOTPC32_TLSDESC => {
            (Value::Entry(Through::Descriptor), Form::FromPlace)
        }
        _ => return None,
    })
}

fn i386(r_type: object::elf::RelocationType) -> Option<(Value, Form)> {
    use object::elf;
    let value = match r_type {
        elf::R_386_TLS_LE => FROM_POINTER,
        elf::R_386_TLS_LDO_32 => FROM_BLOCK,
        elf::R_386_TLS_IE => Value::Entry(Through::InitialExec),
        elf::R_386_TLS_GOTIE => Value::EntryFromTable(Through::InitialExec),
        elf::R_386_TLS_GD => Value::EntryFromTable(Through::GeneralDynamic),
        elf::R_386_TLS_LDM => Value::EntryFromTable(Through::LocalDynamic),
        elf::R_386_TLS_GOTDESC => Value::EntryFromTable(Through::Descriptor),
        _ => return None,
    };
    Some((value, Form::Word(4)))
}

fn arm(r_type: object::elf::RelocationType) -> Option<(Value, Form)> {
    use object::elf;
    Some(match r_type {
        elf::R_ARM_TLS_LE32 => (FROM_POINTER, Form::Word(4)),
        elf::R_ARM_TLS_LDO32 => (FROM_BLOCK, Form::Word(4)),
        elf::R_ARM_TLS_IE32 => (Value::Entry(Through::InitialExec), Form::FromPlace),
        elf::R_ARM_TLS_GD32 => (Value::Entry(Through::GeneralDynamic), Form::FromPlace),
        elf::R_ARM_TLS_LDM32 => (Value::Entry(Through::LocalDynamic), Form::FromPlace),
        _ => return None,
    })
}

fn aarch64(r_type: object::elf::RelocationType) -> Option<(Value, Form)> {
    use object::elf;
    const INITIAL: Value = Value::Entry(Through::InitialExec);
    const GENERAL: Value = Value::Entry(Through::GeneralDynamic);
    const LOCAL: Value = Value::Entry(Through::LocalDynamic);
    const DESCRIPTOR: Value = Value::Entry(Through::Descriptor);
    let (value, form) = match r_type {
        elf::R_AARCH64_TLSLE_MOVW_TPREL_G2 => (FROM_POINTER, elf::R_AARCH64_MOVW_SABS_G2),
        elf::R_AARCH64_TLSLE_MOVW_TPREL_G1 => (FROM_POINTER, elf::R_AARCH64_MOVW_SABS_G1),
        elf::R_AARCH64_TLSLE_MOVW_TPREL_G1_NC => (FROM_POINTER, elf::R_AARCH64_MOVW_UABS_G1_NC),
        elf::R_AARCH64_TLSLE_MOVW_TPREL_G0 => (FROM_POINTER, elf::R_AARCH64_MOVW_SABS_G0),
        elf::R_AARCH64_TLSLE_MOVW_TPREL_G0_NC => (FROM_POINTER, elf::R_AARCH64_MOVW_UABS_G0_NC),
        elf::R_AARCH64_TLSLE_ADD_TPREL_HI12 => (FROM_POINTER, r_type),
        elf::R_AARCH64_TLSLE_ADD_TPREL_LO12 | elf::R_AARCH64_TLSLE_ADD_TPREL_LO12_NC => {
            (FROM_POINTER, elf::R_AARCH64_ADD_ABS_LO12_NC)
        }
        elf::R_AARCH64_TLSLE_LDST8_TPREL_LO12 | elf::R_AARCH64_TLSLE_LDST8_TPREL_LO12_NC => {
            (FROM_POINTER, elf::R_AARCH64_LDST8_ABS_LO12_NC)
        }
        elf::R_AARCH64_TLSLE_LDST16_TPREL_LO12 | elf::R_AARCH64_TLSLE_LDST16_TPREL_LO12_NC => {
            (FROM_POINTER, elf::R_AARCH64_LDST16_ABS_LO12_NC)
        }
        elf::R_AARCH64_TLSLE_LDST32_TPREL_LO12 | elf::R_AARCH64_TLSLE_LDST32_TPREL_LO12_NC => {
            (FROM_POINTER, elf::R_AARCH64_LDST32_ABS_LO12_NC)
        }
        elf::R_AARCH64_TLSLE_LDST64_TPREL_LO12 | elf::R_AARCH64_TLSLE_LDST64_TPREL_LO12_NC => {
            (FROM_POINTER, elf::R_AARCH64_LDST64_ABS_LO12_NC)
        }
        elf::R_AARCH64_TLSLE_LDST128_TPREL_LO12 | elf::R_AARCH64_TLSLE_LDST128_TPREL_LO12_NC => {
            (FROM_POINTER, elf::R_AARCH64_LDST128_ABS_LO12_NC)
        }
        elf::R_AARCH64_TLSLD_MOVW_DTPREL_G2 => (FROM_BLOCK, elf::R_AARCH64_MOVW_SABS_G2),
        elf::R_AARCH64_TLSLD_MOVW_DTPREL_G1 => (FROM_BLOCK, elf::R_AARCH64_MOVW_SABS_G1),
        elf::R_AARCH64_TLSLD_MOVW_DTPREL_G1_NC => (FROM_BLOCK, elf::R_AARCH64_MOVW_UABS_G1_NC),
        elf::R_AARCH64_TLSLD_MOVW_DTPREL_G0 => (FROM_BLOCK, elf::R_AARCH64_MOVW_SABS_G0),
        elf::R_AARCH64_TLSLD_MOVW_DTPREL_G0_NC => (FROM_BLOCK, elf::R_AARCH64_MOVW_UABS_G0_NC),
        elf::R_AARCH64_TLSLD_ADD_DTPREL_HI12 => (FROM_BLOCK, elf::R_AARCH64_TLSLE_ADD_TPREL_HI12),
        elf::R_AARCH64_TLSLD_ADD_DTPREL_LO12 | elf::R_AARCH64_TLSLD_ADD_DTPREL_LO12_NC => {
            (FROM_BLOCK, elf::R_AARCH64_ADD_ABS_LO12_NC)
        }
        elf::R_AARCH64_TLSLD_LDST8_DTPREL_LO12 | elf::R_AARCH64_TLSLD_LDST8_DTPREL_LO12_NC => {
            (FROM_BLOCK, elf::R_AARCH64_LDST8_ABS_LO12_NC)
        }
        elf::R_AARCH64_TLSLD_LDST16_DTPREL_LO12 | elf::R_AARCH64_TLSLD_LDST16_DTPREL_LO12_NC => {
            (FROM_BLOCK, elf::R_AARCH64_LDST16_ABS_LO12_NC)
        }
        elf::R_AARCH64_TLSLD_LDST32_DTPREL_LO12 | elf::R_AARCH64_TLSLD_LDST32_DTPREL_LO12_NC => {
            (FROM_BLOCK, elf::R_AARCH64_LDST32_ABS_LO12_NC)
        }
        elf::R_AARCH64_TLSLD_LDST64_DTPREL_LO12 | elf::R_AARCH64_TLSLD_LDST64_DTPREL_LO12_NC => {
            (FROM_BLOCK, elf::R_AARCH64_LDST64_ABS_LO12_NC)
        }
        elf::R_AARCH64_TLSLD_LDST128_DTPREL_LO12 | elf::R_AARCH64_TLSLD_LDST128_DTPREL_LO12_NC => {
            (FROM_BLOCK, elf::R_AARCH64_LDST128_ABS_LO12_NC)
        }
        elf::R_AARCH64_TLSIE_MOVW_GOTTPREL_G1 => (INITIAL, elf::R_AARCH64_MOVW_PREL_G1),
        elf::R_AARCH64_TLSIE_MOVW_GOTTPREL_G0_NC => (INITIAL, elf::R_AARCH64_MOVW_PREL_G0_NC),
        elf::R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21 => (INITIAL, elf::R_AARCH64_ADR_PREL_PG_HI21),
        elf::R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC => (INITIAL, elf::R_AARCH64_LDST64_ABS_LO12_NC),
        elf::R_AARCH64_TLSIE_LD_GOTTPREL_PREL19 => (INITIAL, elf::R_AARCH64_LD_PREL_LO19),
        elf::R_AARCH64_TLSGD_ADR_PREL21 => (GENERAL, elf::R_AARCH64_ADR_PREL_LO21),
        elf::R_AARCH64_TLSGD_ADR_PAGE21 => (GENERAL, elf::R_AARCH64_ADR_PREL_PG_HI21),
        elf::R_AARCH64_TLSGD_ADD_LO12_NC => (GENERAL, elf::R_AARCH64_ADD_ABS_LO12_NC),
        elf::R_AARCH64_TLSGD_MOVW_G1 => (GENERAL, elf::R_AARCH64_MOVW_PREL_G1),
        elf::R_AARCH64_TLSGD_MOVW_G0_NC => (GENERAL, elf::R_AARCH64_MOVW_PREL_G0_NC),
        elf::R_AARCH64_TLSLD_ADR_PREL21 => (LOCAL, elf::R_AARCH64_ADR_PREL_LO21),
        elf::R_AARCH64_TLSLD_ADR_PAGE21 => (LOCAL, elf::R_AARCH64_ADR_PREL_PG_HI21),
        elf::R_AARCH64_TLSLD_ADD_LO12_NC => (LOCAL, elf::R_AARCH64_ADD_ABS_LO12_NC),
        elf::R_AARCH64_TLSLD_MOVW_G1 => (LOCAL, elf::R_AARCH64_MOVW_PREL_G1),
        elf::R_AARCH64_TLSLD_MOVW_G0_NC => (LOCAL, elf::R_AARCH64_MOVW_PREL_G0_NC),
        elf::R_AARCH64_TLSLD_LD_PREL19 => (LOCAL, elf::R_AARCH64_LD_PREL_LO19),
        elf::R_AARCH64_TLSDESC_LD_PREL19 => (DESCRIPTOR, elf::R_AARCH64_LD_PREL_LO19),
        elf::R_AARCH64_TLSDESC_ADR_PREL21 => (DESCRIPTOR, elf::R_AARCH64_ADR_PREL_LO21),
        elf::R_AARCH64_TLSDESC_ADR_PAGE21 => (DESCRIPTOR, elf::R_AARCH64_ADR_PREL_PG_HI21),
        elf::R_AARCH64_TLSDESC_LD64_LO12 => (DESCRIPTOR, elf::R_AARCH64_LDST64_ABS_LO12_NC),
        elf::R_AARCH64_TLSDESC_ADD_LO12 => (DESCRIPTOR, elf::R_AARCH64_ADD_ABS_LO12_NC),
        _ => return None,
    };
    Some((value, Form::As(form)))
}

fn riscv(r_type: object::elf::RelocationType) -> Option<(Value, Form)> {
    use object::elf;
    Some(match r_type {
        elf::R_RISCV_TPREL_HI20 => (FROM_POINTER, Form::As(elf::R_RISCV_HI20)),
        elf::R_RISCV_TPREL_LO12_I => (FROM_POINTER, Form::As(elf::R_RISCV_LO12_I)),
        elf::R_RISCV_TPREL_LO12_S => (FROM_POINTER, Form::As(elf::R_RISCV_LO12_S)),
        elf::R_RISCV_TLS_DTPREL32 => (FROM_BLOCK, Form::Word(4)),
        elf::R_RISCV_TLS_DTPREL64 => (FROM_BLOCK, Form::Word(8)),
        elf::R_RISCV_TLS_GOT_HI20 => (
            Value::Entry(Through::InitialExec),
            Form::As(elf::R_RISCV_PCREL_HI20),
        ),
        elf::R_RISCV_TLS_GD_HI20 => (
            Value::Entry(Through::GeneralDynamic),
            Form::As(elf::R_RISCV_PCREL_HI20),
        ),
        elf::R_RISCV_TLSDESC_HI20 => (
            Value::Entry(Through::Descriptor),
            Form::As(elf::R_RISCV_PCREL_HI20),
        ),
        _ => return None,
    })
}

fn powerpc(r_type: object::elf::RelocationType) -> Option<(Value, Form)> {
    use object::elf;
    const INITIAL: Value = Value::EntryFromTable(Through::InitialExec);
    const GENERAL: Value = Value::EntryFromTable(Through::GeneralDynamic);
    const LOCAL: Value = Value::EntryFromTable(Through::LocalDynamic);
    const LOW: Form = Form::As(elf::R_PPC_ADDR16_LO);
    const HIGH: Form = Form::As(elf::R_PPC_ADDR16_HI);
    const ADJUSTED: Form = Form::As(elf::R_PPC_ADDR16_HA);
    const SHORT: Form = Form::Short(elf::R_PPC_ADDR16_LO);
    Some(match r_type {
        elf::R_PPC_TPREL16 => (FROM_POINTER, SHORT),
        elf::R_PPC_TPREL16_LO => (FROM_POINTER, LOW),
        elf::R_PPC_TPREL16_HI => (FROM_POINTER, HIGH),
        elf::R_PPC_TPREL16_HA => (FROM_POINTER, ADJUSTED),
        elf::R_PPC_TPREL32 => (FROM_POINTER, Form::Word(4)),
        elf::R_PPC_DTPREL16 => (FROM_BLOCK, SHORT),
        elf::R_PPC_DTPREL16_LO => (FROM_BLOCK, LOW),
        elf::R_PPC_DTPREL16_HI => (FROM_BLOCK, HIGH),
        elf::R_PPC_DTPREL16_HA => (FROM_BLOCK, ADJUSTED),
        elf::R_PPC_DTPREL32 => (FROM_BLOCK, Form::Word(4)),
        elf::R_PPC_GOT_TPREL16 => (INITIAL, SHORT),
        elf::R_PPC_GOT_TPREL16_LO => (INITIAL, LOW),
        elf::R_PPC_GOT_TPREL16_HI => (INITIAL, HIGH),
        elf::R_PPC_GOT_TPREL16_HA => (INITIAL, ADJUSTED),
        elf::R_PPC_GOT_TLSGD16 => (GENERAL, SHORT),
        elf::R_PPC_GOT_TLSGD16_LO => (GENERAL, LOW),
        elf::R_PPC_GOT_TLSGD16_HI => (GENERAL, HIGH),
        elf::R_PPC_GOT_TLSGD16_HA => (GENERAL, ADJUSTED),
        elf::R_PPC_GOT_TLSLD16 => (LOCAL, SHORT),
        elf::R_PPC_GOT_TLSLD16_LO => (LOCAL, LOW),
        elf::R_PPC_GOT_TLSLD16_HI => (LOCAL, HIGH),
        elf::R_PPC_GOT_TLSLD16_HA => (LOCAL, ADJUSTED),
        _ => return None,
    })
}

fn powerpc64(r_type: object::elf::RelocationType) -> Option<(Value, Form)> {
    use object::elf;
    const INITIAL: Value = Value::EntryFromTable(Through::InitialExec);
    const GENERAL: Value = Value::EntryFromTable(Through::GeneralDynamic);
    const LOCAL: Value = Value::EntryFromTable(Through::LocalDynamic);
    const LOW: Form = Form::As(elf::R_PPC64_ADDR16_LO);
    const LOW_DS: Form = Form::As(elf::R_PPC64_ADDR16_LO_DS);
    const HIGH: Form = Form::As(elf::R_PPC64_ADDR16_HI);
    const ADJUSTED: Form = Form::As(elf::R_PPC64_ADDR16_HA);
    const SHORT: Form = Form::Short(elf::R_PPC64_ADDR16_LO);
    const SHORT_DS: Form = Form::Short(elf::R_PPC64_ADDR16_LO_DS);
    Some(match r_type {
        elf::R_PPC64_TPREL16 => (FROM_POINTER, SHORT),
        elf::R_PPC64_TPREL16_DS => (FROM_POINTER, SHORT_DS),
        elf::R_PPC64_TPREL16_LO => (FROM_POINTER, LOW),
        elf::R_PPC64_TPREL16_LO_DS => (FROM_POINTER, LOW_DS),
        elf::R_PPC64_TPREL16_HI | elf::R_PPC64_TPREL16_HIGH => (FROM_POINTER, HIGH),
        elf::R_PPC64_TPREL16_HA | elf::R_PPC64_TPREL16_HIGHA => (FROM_POINTER, ADJUSTED),
        elf::R_PPC64_TPREL64 => (FROM_POINTER, Form::Word(8)),
        elf::R_PPC64_DTPREL16 => (FROM_BLOCK, SHORT),
        elf::R_PPC64_DTPREL16_DS => (FROM_BLOCK, SHORT_DS),
        elf::R_PPC64_DTPREL16_LO => (FROM_BLOCK, LOW),
        elf::R_PPC64_DTPREL16_LO_DS => (FROM_BLOCK, LOW_DS),
        elf::R_PPC64_DTPREL16_HI | elf::R_PPC64_DTPREL16_HIGH => (FROM_BLOCK, HIGH),
        elf::R_PPC64_DTPREL16_HA | elf::R_PPC64_DTPREL16_HIGHA => (FROM_BLOCK, ADJUSTED),
        elf::R_PPC64_DTPREL64 => (FROM_BLOCK, Form::Word(8)),
        elf::R_PPC64_GOT_TPREL16_DS => (INITIAL, SHORT_DS),
        elf::R_PPC64_GOT_TPREL16_LO_DS => (INITIAL, LOW_DS),
        elf::R_PPC64_GOT_TPREL16_HI => (INITIAL, HIGH),
        elf::R_PPC64_GOT_TPREL16_HA => (INITIAL, ADJUSTED),
        elf::R_PPC64_GOT_TLSGD16 => (GENERAL, SHORT),
        elf::R_PPC64_GOT_TLSGD16_LO => (GENERAL, LOW),
        elf::R_PPC64_GOT_TLSGD16_HI => (GENERAL, HIGH),
        elf::R_PPC64_GOT_TLSGD16_HA => (GENERAL, ADJUSTED),
        elf::R_PPC64_GOT_TLSLD16 => (LOCAL, SHORT),
        elf::R_PPC64_GOT_TLSLD16_LO => (LOCAL, LOW),
        elf::R_PPC64_GOT_TLSLD16_HI => (LOCAL, HIGH),
        elf::R_PPC64_GOT_TLSLD16_HA => (LOCAL, ADJUSTED),
        _ => return None,
    })
}

fn mips_data(r_type: object::elf::RelocationType) -> Option<(Value, Form)> {
    use object::elf;
    Some(match r_type {
        elf::R_MIPS_TLS_DTPREL32 => (FROM_BLOCK, Form::Word(4)),
        elf::R_MIPS_TLS_DTPREL64 => (FROM_BLOCK, Form::Word(8)),
        elf::R_MIPS_TLS_TPREL32 => (FROM_POINTER, Form::Word(4)),
        elf::R_MIPS_TLS_TPREL64 => (FROM_POINTER, Form::Word(8)),
        _ => return None,
    })
}

fn coff(
    architecture: Architecture,
    r_type: object::pe::RelocationType,
    instruction: impl FnOnce() -> Option<u32>,
) -> Option<(Value, Form)> {
    use object::{elf, pe};
    let form = match (architecture, r_type) {
        (Architecture::X86_64, pe::IMAGE_REL_AMD64_SECREL)
        | (Architecture::I386, pe::IMAGE_REL_I386_SECREL)
        | (Architecture::Arm, pe::IMAGE_REL_ARM_SECREL)
        | (Architecture::Aarch64, pe::IMAGE_REL_ARM64_SECREL) => Form::Word(4),
        (Architecture::Aarch64, pe::IMAGE_REL_ARM64_SECREL_HIGH12A) => {
            Form::As(elf::R_AARCH64_TLSLE_ADD_TPREL_HI12)
        }
        (Architecture::Aarch64, pe::IMAGE_REL_ARM64_SECREL_LOW12A) => {
            Form::As(elf::R_AARCH64_ADD_ABS_LO12_NC)
        }
        (Architecture::Aarch64, pe::IMAGE_REL_ARM64_SECREL_LOW12L) => {
            Form::As(super::page_offset_type(instruction()?)?)
        }
        _ => return None,
    };
    Some((Value::Distance(Taken::Section), form))
}

/// What a relocation puts into a MIPS instruction: a half of a distance, or how far from the
/// global pointer an entry is.
pub(super) enum Mips {
    Distance { taken: Taken, low: bool },
    Entry(Entry),
}

pub(super) fn mips(r_type: object::elf::RelocationType, index: SymbolIndex) -> Option<Mips> {
    use object::elf;
    let half = |taken, low| Mips::Distance { taken, low };
    Some(match r_type {
        elf::R_MIPS_TLS_TPREL_HI16 => half(Taken::Pointer, false),
        elf::R_MIPS_TLS_TPREL_LO16 => half(Taken::Pointer, true),
        elf::R_MIPS_TLS_DTPREL_HI16 => half(Taken::Block, false),
        elf::R_MIPS_TLS_DTPREL_LO16 => half(Taken::Block, true),
        elf::R_MIPS_TLS_GOTTPREL => Mips::Entry(Entry::Offset(index)),
        elf::R_MIPS_TLS_GD => Mips::Entry(Entry::Variable(index)),
        elf::R_MIPS_TLS_LDM => Mips::Entry(Entry::Block),
        _ => return None,
    })
}

/// Whether `relocation` is thread-local, so that its symbol has no address.
pub(super) fn concerns(architecture: Architecture, relocation: &object::Relocation) -> bool {
    let instruction = matches!(architecture, Architecture::Mips | Architecture::Mips64)
        && matches!(relocation.flags(), RelocationFlags::Elf { r_type }
            if mips(r_type, SymbolIndex(0)).is_some());
    // The type of the page offset does not matter here.
    instruction || model(architecture, relocation, || Some(0x1100_0000)).is_some()
}

impl Model {
    /// The table entry the relocation is of, if any.
    pub(super) fn entry(&self, relocation: &object::Relocation) -> Option<Entry> {
        let (Value::Entry(through) | Value::EntryFromTable(through)) = self.value else {
            return None;
        };
        if matches!(through, Through::LocalDynamic) {
            return Some(Entry::Block);
        }
        let RelocationTarget::Symbol(index) = relocation.target() else {
            return None;
        };
        Some(match through {
            Through::InitialExec => Entry::Offset(index),
            Through::Descriptor => Entry::Descriptor(index),
            _ => Entry::Variable(index),
        })
    }

    /// Applies `relocation`, and returns the address the field then holds, or none for a
    /// distance; leaves the field where the value is not known.
    pub(super) fn apply(
        &self,
        file: &ObjFile,
        (bases, got, toc): (&Bases, &Got, Option<u64>),
        bytes: &mut [u8],
        (place, pc): (usize, u64),
        relocation: &object::Relocation,
    ) -> Option<Option<u64>> {
        use object::elf;
        let architecture = file.architecture();
        let big = !file.is_little_endian();
        let entry = || got.slots.get(&self.entry(relocation)?).copied();
        let value = match self.value {
            Value::Distance(taken) => {
                let RelocationTarget::Symbol(index) = relocation.target() else {
                    return None;
                };
                distance(file, bases, index, taken)?
            }
            Value::Entry(_) => entry()?,
            Value::EntryFromTable(_) => entry()?.wrapping_sub(toc.unwrap_or(got.address)),
        };
        let held = match self.form {
            Form::Word(size) if relocation.has_implicit_addend() => {
                let unused = 64 - 8 * size as u32;
                (field(bytes, place, size, !big)? << unused) as i64 >> unused
            }
            Form::FromPlace if relocation.has_implicit_addend() => {
                i64::from(field(bytes, place, 4, !big)? as i32)
            }
            Form::As(r_type) if relocation.has_implicit_addend() => {
                super::instruction_addend(super::read_u32(bytes, place)?, r_type)
            }
            _ => 0,
        };
        let value = value.wrapping_add_signed(relocation.addend().wrapping_add(held));
        match self.form {
            Form::Word(size) => write_field(bytes, place, size, big, value)?,
            Form::FromPlace => write_field(bytes, place, 4, big, value.wrapping_sub(pc))?,
            Form::Short(_) if i16::try_from(value as i64).is_err() => return None,
            Form::As(r_type) | Form::Short(r_type) => match architecture {
                Architecture::Aarch64 => super::patch_aarch64(bytes, place, pc, value, r_type)?,
                Architecture::PowerPc => super::patch_powerpc(bytes, place, pc, value, r_type)?,
                Architecture::PowerPc64 => {
                    super::patch_powerpc64(bytes, Fields { place, pc, big }, value, 0, r_type)?;
                }
                _ => {
                    super::patch_riscv(bytes, place, pc, value, r_type, &FxHashMap::default())?;
                }
            },
        }
        let address = matches!(self.value, Value::Entry(_))
            && !matches!(
                self.form,
                Form::FromPlace | Form::As(elf::R_AARCH64_LD_PREL_LO19)
            );
        Some(address.then_some(value))
    }
}

/// Whether the loader fills a descriptor for the dynamic relocation.
pub(in crate::loader) fn fills_descriptor(
    architecture: Architecture,
    relocation: &object::Relocation,
) -> bool {
    use object::elf;
    let descriptor = match architecture {
        Architecture::X86_64 => elf::R_X86_64_TLSDESC,
        Architecture::I386 => elf::R_386_TLS_DESC,
        Architecture::Aarch64 => elf::R_AARCH64_TLSDESC,
        Architecture::Arm => elf::R_ARM_TLS_DESC,
        Architecture::Riscv32 | Architecture::Riscv64 => elf::R_RISCV_TLSDESC,
        _ => return false,
    };
    relocation.flags() == RelocationFlags::Elf { r_type: descriptor }
}

/// The descriptors the loader fills, and those of other modules that a Mach-O object
/// reaches, each with the name of a variable of another module where nothing else gives it.
pub(in crate::loader) fn descriptors(
    file: &ObjFile,
    externals: &Externals,
) -> Vec<(u64, Option<String>)> {
    use object::macho;
    let symbols = file.dynamic_symbol_table();
    let filled = file
        .dynamic_relocations()
        .into_iter()
        .flatten()
        .filter(|(_, relocation)| fills_descriptor(file.architecture(), relocation))
        .map(|(address, relocation)| {
            let name = match (relocation.target(), &symbols) {
                (RelocationTarget::Symbol(index), Some(symbols)) => symbols
                    .symbol_by_index(index)
                    .ok()
                    .filter(|symbol| super::undefined(file, symbol))
                    .and_then(|symbol| Some(symbol.name().ok()?.to_owned())),
                _ => None,
            };
            (address, name)
        });
    let variable = |relocation: &object::Relocation| match relocation.flags() {
        RelocationFlags::MachO { r_type, .. } => match file.architecture() {
            Architecture::Aarch64 => r_type == macho::ARM64_RELOC_TLVP_LOAD_PAGE21,
            Architecture::X86_64 => r_type == macho::X86_64_RELOC_TLV,
            _ => false,
        },
        _ => false,
    };
    let outside = file
        .sections()
        .filter(|_| !externals.places.is_empty())
        .flat_map(|section| section.relocations())
        .filter(|(_, relocation)| variable(relocation))
        .filter_map(|(_, relocation)| match relocation.target() {
            RelocationTarget::Symbol(index) => Some((*externals.places.get(&index)?, None)),
            _ => None,
        });
    filled.chain(outside).collect()
}

/// Puts into the descriptors of a Mach-O object's variables what a linker does: the place of
/// each in the block, where the object has the address of its initial value. Returns the
/// words the loader fills with a function, each with the function's name.
pub(in crate::loader) fn fill_descriptors(
    file: &ObjFile,
    bases: &Bases,
    bytes: &mut Cow<'_, [u8]>,
) -> Vec<(u64, String)> {
    let mut functions = Vec::new();
    if file.kind() != object::ObjectKind::Relocatable {
        return functions;
    }
    let width: usize = if file.is_64() { 8 } else { 4 };
    let little = file.is_little_endian();
    let sections = file.sections();
    for section in sections.filter(|section| section.kind() == SectionKind::TlsVariables) {
        let Some((start, size)) = section.file_range() else {
            continue;
        };
        let descriptor = 3 * width as u64;
        for (offset, relocation) in section.relocations() {
            if offset.is_multiple_of(descriptor)
                && let RelocationTarget::Symbol(index) = relocation.target()
                && let Ok(symbol) = file.symbol_by_index(index)
                && symbol.is_undefined()
                && let Ok(name) = symbol.name()
            {
                let address = section.address().wrapping_add(offset);
                functions.push((address, name.to_owned()));
            }
        }
        let places = (start..start.saturating_add(size)).step_by(width).skip(2);
        for place in places.step_by(3) {
            let Ok(place) = usize::try_from(place) else {
                break;
            };
            let Some(address) = field(bytes, place, width, little) else {
                break;
            };
            let offset = file.sections().find_map(|section| {
                let start = bases.thread.sections.get(&section.index())?;
                let within = address.checked_sub(section.address())?;
                (within < section.size()).then(|| start.wrapping_add(within))
            });
            if let Some(offset) = offset {
                write_field(bytes.to_mut(), place, width, !little, offset);
            }
        }
    }
    functions
}
