use rustc_hash::FxHashMap;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use super::ArmMode;
use super::image_reads::{field, unsigned};
use object::read::coff::{CoffFile, CoffHeader, Symbol as _};
use object::read::{
    File as ObjFile, Object, ObjectSection, ObjectSegment, ObjectSymbol, ObjectSymbolTable,
};
use object::{
    RelocationFlags, RelocationKind, RelocationTarget, SectionIndex, SectionKind, SymbolIndex,
    SymbolSection,
};

/// The ELF type of `relocation`, or for a Mach-O or COFF `AArch64` relocation of
/// an instruction the ELF type that does the same to it, so that one model
/// applies them all.
pub(super) fn elf_type(
    architecture: object::Architecture,
    relocation: &object::Relocation,
    instruction: impl FnOnce() -> Option<u32>,
) -> Option<object::elf::RelocationType> {
    match relocation.flags() {
        RelocationFlags::Elf { r_type } => Some(r_type),
        RelocationFlags::MachO { r_type, .. } => match architecture {
            object::Architecture::Aarch64 => macho_aarch64_type(r_type, instruction),
            object::Architecture::X86_64 => match r_type {
                object::macho::X86_64_RELOC_GOT_LOAD | object::macho::X86_64_RELOC_TLV => {
                    Some(object::elf::R_X86_64_REX_GOTPCRELX)
                }
                object::macho::X86_64_RELOC_GOT => Some(object::elf::R_X86_64_GOTPCREL),
                _ => None,
            },
            object::Architecture::Arm => macho_arm_type(r_type),
            _ => None,
        },
        RelocationFlags::Coff { typ } if architecture == object::Architecture::Arm => {
            coff_arm_type(typ)
        }
        RelocationFlags::Coff { typ } if architecture == object::Architecture::Aarch64 => {
            coff_aarch64_type(typ, instruction)
        }
        _ => None,
    }
}

/// Whether the field `relocation` patches holds an addend to the one the
/// relocation gives: it does in the REL formats and in Mach-O, but for a
/// Mach-O `AArch64` instruction, whose addend is a relocation of its own.
pub(super) fn field_holds_addend(
    architecture: object::Architecture,
    relocation: &object::Relocation,
) -> bool {
    use object::macho;
    let instruction = architecture == object::Architecture::Aarch64
        && match relocation.flags() {
            RelocationFlags::MachO { r_type, .. } => !matches!(
                r_type,
                macho::ARM64_RELOC_UNSIGNED | macho::ARM64_RELOC_POINTER_TO_GOT
            ),
            RelocationFlags::Coff { .. } => {
                elf_type(architecture, relocation, || Some(0x1100_0000)).is_some()
            }
            _ => false,
        };
    relocation.has_implicit_addend() && !instruction
}

/// The ELF type that does what the Mach-O `AArch64` relocation `r_type` does
/// to an instruction. A page offset leaves its scale to the instruction it is
/// in, whose word `instruction` gives: the size of the access of a load or
/// store, none for an add.
fn macho_aarch64_type(
    r_type: object::macho::RelocationType,
    instruction: impl FnOnce() -> Option<u32>,
) -> Option<object::elf::RelocationType> {
    use object::{elf, macho};
    Some(match r_type {
        macho::ARM64_RELOC_BRANCH26 => elf::R_AARCH64_CALL26,
        macho::ARM64_RELOC_PAGE21 => elf::R_AARCH64_ADR_PREL_PG_HI21,
        // The descriptor of a thread-local variable is data like any other.
        macho::ARM64_RELOC_GOT_LOAD_PAGE21 | macho::ARM64_RELOC_TLVP_LOAD_PAGE21 => {
            elf::R_AARCH64_ADR_GOT_PAGE
        }
        macho::ARM64_RELOC_GOT_LOAD_PAGEOFF12 | macho::ARM64_RELOC_TLVP_LOAD_PAGEOFF12 => {
            elf::R_AARCH64_LD64_GOT_LO12_NC
        }
        macho::ARM64_RELOC_PAGEOFF12 => page_offset_type(instruction()?)?,
        _ => return None,
    })
}

/// As `macho_aarch64_type`, for the COFF relocation `r_type`.
fn coff_aarch64_type(
    r_type: object::pe::RelocationType,
    instruction: impl FnOnce() -> Option<u32>,
) -> Option<object::elf::RelocationType> {
    use object::{elf, pe};
    Some(match r_type {
        pe::IMAGE_REL_ARM64_BRANCH26 => elf::R_AARCH64_CALL26,
        pe::IMAGE_REL_ARM64_BRANCH19 => elf::R_AARCH64_CONDBR19,
        pe::IMAGE_REL_ARM64_BRANCH14 => elf::R_AARCH64_TSTBR14,
        pe::IMAGE_REL_ARM64_PAGEBASE_REL21 => elf::R_AARCH64_ADR_PREL_PG_HI21,
        pe::IMAGE_REL_ARM64_REL21 => elf::R_AARCH64_ADR_PREL_LO21,
        pe::IMAGE_REL_ARM64_PAGEOFFSET_12A => elf::R_AARCH64_ADD_ABS_LO12_NC,
        pe::IMAGE_REL_ARM64_PAGEOFFSET_12L => page_offset_type(instruction()?)?,
        _ => return None,
    })
}

/// The ELF type of a Mach-O ARM branch, whose symbol alone tells the mode of the code there.
fn macho_arm_type(r_type: object::macho::RelocationType) -> Option<object::elf::RelocationType> {
    match r_type {
        object::macho::ARM_RELOC_BR24 => Some(object::elf::R_ARM_CALL),
        object::macho::ARM_THUMB_RELOC_BR22 => Some(object::elf::R_ARM_THM_PC22),
        _ => None,
    }
}

fn coff_arm_type(r_type: object::pe::RelocationType) -> Option<object::elf::RelocationType> {
    match r_type {
        object::pe::IMAGE_REL_ARM_BRANCH20T => Some(object::elf::R_ARM_THM_JUMP19),
        object::pe::IMAGE_REL_ARM_BRANCH24T => Some(object::elf::R_ARM_THM_JUMP24),
        object::pe::IMAGE_REL_ARM_BLX23T => Some(object::elf::R_ARM_THM_PC22),
        _ => None,
    }
}

/// The type of a page offset in `word`: an add (immediate), or a load or store
/// with an unsigned offset, whose size is in bits 31:30, a vector's 128 bits
/// also in bit 23.
fn page_offset_type(word: u32) -> Option<object::elf::RelocationType> {
    use object::elf;
    if word & 0x1f00_0000 == 0x1100_0000 {
        return Some(elf::R_AARCH64_ADD_ABS_LO12_NC);
    }
    if word & 0x3b00_0000 != 0x3900_0000 {
        return None;
    }
    let vector = word & (1 << 26) != 0 && word & (1 << 23) != 0;
    Some(match (word >> 30, vector) {
        (_, true) => elf::R_AARCH64_LDST128_ABS_LO12_NC,
        (0, _) => elf::R_AARCH64_LDST8_ABS_LO12_NC,
        (1, _) => elf::R_AARCH64_LDST16_ABS_LO12_NC,
        (2, _) => elf::R_AARCH64_LDST32_ABS_LO12_NC,
        _ => elf::R_AARCH64_LDST64_ABS_LO12_NC,
    })
}

/// The addend a COFF `AArch64` instruction holds in the field a relocation of
/// `r_type` patches.
fn instruction_addend(word: u32, r_type: object::elf::RelocationType) -> i64 {
    use object::elf;
    let signed = |field: u32, width: u32| i64::from((field << (32 - width)) as i32 >> (32 - width));
    match r_type {
        elf::R_AARCH64_CALL26 => signed(word & 0x3ff_ffff, 26) << 2,
        elf::R_AARCH64_CONDBR19 => signed(word >> 5 & 0x7_ffff, 19) << 2,
        elf::R_AARCH64_TSTBR14 => signed(word >> 5 & 0x3fff, 14) << 2,
        // In bytes, also for a page.
        elf::R_AARCH64_ADR_PREL_LO21 | elf::R_AARCH64_ADR_PREL_PG_HI21 => {
            signed((word >> 5 & 0x7_ffff) << 2 | word >> 29 & 3, 21)
        }
        elf::R_AARCH64_ADD_ABS_LO12_NC | elf::R_AARCH64_LDST8_ABS_LO12_NC => {
            i64::from(word >> 10 & 0xfff)
        }
        elf::R_AARCH64_TLSLE_ADD_TPREL_HI12 => i64::from(word >> 10 & 0xfff) << 12,
        elf::R_AARCH64_LDST16_ABS_LO12_NC => i64::from(word >> 10 & 0xfff) << 1,
        elf::R_AARCH64_LDST32_ABS_LO12_NC => i64::from(word >> 10 & 0xfff) << 2,
        elf::R_AARCH64_LDST64_ABS_LO12_NC => i64::from(word >> 10 & 0xfff) << 3,
        elf::R_AARCH64_LDST128_ABS_LO12_NC => i64::from(word >> 10 & 0xfff) << 4,
        _ => 0,
    }
}

/// Whether `symbol` is of an indirect function: at its address is a function that picks it
/// when the program is loaded.
pub(super) fn indirect<'data>(symbol: &impl ObjectSymbol<'data>) -> bool {
    matches!(symbol.flags(), object::SymbolFlags::Elf { st_info, .. }
        if st_info.st_type() == object::elf::STT_GNU_IFUNC)
}

/// Whether only loading the program tells where what `symbol` names is: in another module,
/// or where the resolver of an indirect function says.
pub(super) fn placed_at_load<'data>(
    file: &ObjFile<'data>,
    symbol: &impl ObjectSymbol<'data>,
) -> bool {
    undefined(file, symbol) || indirect(symbol)
}

/// Whether `file` leaves what `symbol` names to another module. The default of a weak
/// external that may be missing from the program is the absolute address zero.
pub(super) fn undefined<'data>(file: &ObjFile<'data>, symbol: &impl ObjectSymbol<'data>) -> bool {
    match weak_default(file, symbol) {
        Some(default) => !matches!(
            default.section(),
            SymbolSection::Section(_) | SymbolSection::Common
        ),
        None => {
            symbol.is_undefined()
                || special_section(file, symbol) == Some(object::elf::SHN_MIPS_SUNDEFINED)
        }
    }
}

/// The index an ELF symbol of MIPS or x86-64 has in place of a section's where only its
/// machine gives that a meaning.
fn special_section<'data>(
    file: &ObjFile<'data>,
    symbol: &impl ObjectSymbol<'data>,
) -> Option<object::elf::SymbolSection> {
    use object::Architecture;
    use object::elf::{SHN_HIPROC, SHN_LOPROC, SymbolSection};
    use object::read::elf::{ElfFile, FileHeader, Sym};
    fn index<Elf: FileHeader>(elf: &ElfFile<'_, Elf>, index: SymbolIndex) -> Option<SymbolSection> {
        let symbol = elf.elf_symbol_table().symbol(index).ok()?;
        Some(symbol.st_shndx(elf.endian()))
    }
    if !matches!(
        file.architecture(),
        Architecture::Mips | Architecture::Mips64 | Architecture::X86_64
    ) || symbol.section() != object::SymbolSection::Unknown
    {
        return None;
    }
    let section = match file {
        ObjFile::Elf32(elf) => index(elf, symbol.index()),
        ObjFile::Elf64(elf) => index(elf, symbol.index()),
        _ => None,
    }?;
    (SHN_LOPROC..=SHN_HIPROC)
        .contains(&section.0)
        .then_some(section)
}

/// Whether the linker reserves the room of `symbol`: in the common section, or in the one
/// of MIPS for small or of x86-64 for large symbols.
fn common<'data>(file: &ObjFile<'data>, symbol: &impl ObjectSymbol<'data>) -> bool {
    const SHN_X86_64_LCOMMON: object::elf::SymbolSection = object::elf::SymbolSection(0xff02);
    let special = if file.architecture() == object::Architecture::X86_64 {
        SHN_X86_64_LCOMMON
    } else {
        object::elf::SHN_MIPS_SCOMMON
    };
    symbol.is_common() || special_section(file, symbol) == Some(special)
}

/// Fills the pointers of a Mach-O object to symbols it defines, as a linker does. Returns
/// where they are.
pub(super) fn fill_pointers(
    file: &ObjFile,
    bases: &Bases,
    pointers: Vec<(u64, SymbolIndex)>,
    bytes: &mut Cow<'_, [u8]>,
    addresses: &mut BTreeMap<u64, u64>,
) -> Vec<Range<u64>> {
    let width = if file.is_64() { 8 } else { 4 };
    let mut filled = Vec::new();
    for (at, index) in pointers {
        let Ok(symbol) = file.symbol_by_index(index) else {
            continue;
        };
        if placed_at_load(file, &symbol) {
            continue;
        }
        let place = file.sections().find_map(|section| {
            let within = at.checked_sub(section.address())?;
            let (start, size) = section.file_range()?;
            (within < size).then(|| usize::try_from(start.checked_add(within)?).ok())?
        });
        let value = symbol_address(file, &symbol, bases) | u64::from(thumb(file, &symbol));
        let written = place.and_then(|place| {
            write_field(
                bytes.to_mut(),
                place,
                width,
                !file.is_little_endian(),
                value,
            )
        });
        if written.is_some() {
            addresses.insert(at, value);
            filled.push(at..at + width as u64);
        }
    }
    filled
}

/// The symbol that the COFF weak external `symbol` stands for where no other module defines
/// its name: the one its auxiliary record gives, which may be a weak external again.
pub(super) fn weak_default<'data, 'file>(
    file: &'file ObjFile<'data>,
    symbol: &impl ObjectSymbol<'data>,
) -> Option<object::Symbol<'data, 'file>> {
    fn default<'data, Coff: CoffHeader>(
        file: &CoffFile<'data, &'data [u8], Coff>,
        index: SymbolIndex,
    ) -> Option<SymbolIndex> {
        let symbols = file.coff_symbol_table();
        let external = symbols.symbol(index).ok()?.has_aux_weak_external();
        let record = external.then(|| symbols.aux_weak_external(index))?;
        Some(record.ok()?.default_symbol())
    }
    if !matches!(file, ObjFile::Coff(_) | ObjFile::CoffBig(_)) || !symbol.is_weak() {
        return None;
    }
    let mut index = symbol.index();
    // Records that name one another in a circle define nothing.
    for _ in 0..16 {
        let next = match file {
            ObjFile::Coff(file) => default(file, index),
            ObjFile::CoffBig(file) => default(file, index),
            _ => None,
        };
        let Some(next) = next else {
            break;
        };
        index = next;
    }
    file.symbol_by_index(index).ok()
}

/// Whether `symbol` is of a function `file` defines. Of a COFF weak external and its
/// default, a compiler gives only one the type of a function.
pub(super) fn defines_function<'data>(
    file: &ObjFile<'data>,
    symbol: &impl ObjectSymbol<'data>,
) -> bool {
    let text = |kind| kind == object::SymbolKind::Text;
    !undefined(file, symbol)
        && (text(symbol.kind())
            || weak_default(file, symbol).is_some_and(|default| text(default.kind())))
}

/// Marks the code at a function's start that sets up the TOC pointer.
const R_PPC64_ENTRY: u32 = 118;

/// Whether a relocation asks for nothing to be written: one that marks code a
/// linker may change or that keeps a dependency.
fn asks_nothing(architecture: object::Architecture, relocation: &object::Relocation) -> bool {
    use object::{Architecture, elf};
    match relocation.flags() {
        RelocationFlags::Elf { r_type } => {
            r_type.0 == 0
                || match architecture {
                    Architecture::X86_64 => r_type == elf::R_X86_64_TLSDESC_CALL,
                    Architecture::I386 => r_type == elf::R_386_TLS_DESC_CALL,
                    Architecture::Aarch64 => r_type == elf::R_AARCH64_TLSDESC_CALL,
                    Architecture::Arm => r_type == elf::R_ARM_V4BX,
                    Architecture::Riscv32 | Architecture::Riscv64 => matches!(
                        r_type,
                        elf::R_RISCV_RELAX
                            | elf::R_RISCV_ALIGN
                            | elf::R_RISCV_TPREL_ADD
                            | elf::R_RISCV_TLSDESC_CALL
                    ),
                    Architecture::PowerPc => {
                        matches!(r_type, elf::R_PPC_TLS | elf::R_PPC_TLSGD | elf::R_PPC_TLSLD)
                    }
                    Architecture::PowerPc64 => matches!(
                        r_type,
                        elf::R_PPC64_TLS
                            | elf::R_PPC64_TLSGD
                            | elf::R_PPC64_TLSLD
                            | elf::R_PPC64_TOCSAVE
                            | elf::RelocationType(R_PPC64_ENTRY)
                    ),
                    Architecture::Mips | Architecture::Mips64 => r_type == elf::R_MIPS_JALR,
                    _ => false,
                }
        }
        // The absolute type of each machine's COFF relocations.
        RelocationFlags::Coff { typ } => typ.0 == 0,
        _ => false,
    }
}

/// What a message says of a relocation that was not applied.
pub(super) fn described(file: &ObjFile, relocation: &object::Relocation) -> String {
    let r_type = match relocation.flags() {
        RelocationFlags::Elf { r_type } => r_type.0,
        RelocationFlags::MachO { r_type, .. } => u32::from(r_type.0),
        RelocationFlags::Coff { typ } => u32::from(typ.0),
        _ => 0,
    };
    let name = match relocation.target() {
        RelocationTarget::Symbol(index) => file
            .symbol_by_index(index)
            .ok()
            .and_then(|symbol| Some(symbol.name().ok()?.to_owned())),
        _ => None,
    };
    description(r_type, name.as_deref())
}

fn description(r_type: u32, name: Option<&str>) -> String {
    match name.filter(|name| !name.is_empty()) {
        Some(name) => format!("type {r_type} against {name}"),
        None => format!("type {r_type}"),
    }
}

/// Whether `relocation` is of a distance from the field it patches.
pub(super) fn from_place(
    architecture: object::Architecture,
    relocation: &object::Relocation,
) -> bool {
    matches!(
        relocation.kind(),
        RelocationKind::Relative | RelocationKind::PltRelative
    ) || architecture == object::Architecture::I386
        && matches!(
            relocation.flags(),
            RelocationFlags::MachO {
                r_type: object::macho::GENERIC_RELOC_VANILLA,
                r_pcrel: true,
                r_length: 2,
            }
        )
}

/// Whether an address of `symbol` has the low bit that marks Thumb code, where the symbol's
/// value does not have it.
pub(super) fn thumb<'data>(file: &ObjFile<'data>, symbol: &impl ObjectSymbol<'data>) -> bool {
    if file.architecture() != object::Architecture::Arm {
        return false;
    }
    match symbol.flags() {
        object::SymbolFlags::MachO { n_desc, .. } => {
            n_desc.intersects(object::macho::N_ARM_THUMB_DEF)
        }
        _ => {
            file.format() == object::BinaryFormat::Coff
                && weak_default(file, symbol)
                    .map_or_else(|| symbol.section_index(), |default| default.section_index())
                    .and_then(|index| file.section_by_index(index).ok())
                    .is_some_and(|section| section.kind() == SectionKind::Text)
        }
    }
}

/// How far from its symbol the branch goes that the relocation at `place` in `bytes`, and at
/// `pc` in memory, is of: none for a type that is not of a branch.
pub(super) fn branch_addend(
    file: &ObjFile,
    relocation: &object::Relocation,
    bytes: &[u8],
    place: usize,
    pc: u64,
) -> Option<i64> {
    use object::elf;
    let architecture = file.architecture();
    let given = relocation.addend();
    let r_type = elf_type(architecture, relocation, || None);
    let macho32 = file.format() == object::BinaryFormat::MachO && !file.is_64();
    // The instructions of these go where they say from an address of zero for the symbol.
    let from = if macho32 { pc as i64 } else { 0 };
    match architecture {
        // The addend counts from the field, and the branch from the end of the field.
        object::Architecture::I386 | object::Architecture::X86_64 => {
            let held = if relocation.has_implicit_addend() {
                i64::from(read_u32(bytes, place)? as i32)
            } else {
                0
            };
            let from = if macho32 { from.wrapping_add(4) } else { 0 };
            Some(given.wrapping_add(held).wrapping_add(4).wrapping_add(from))
        }
        object::Architecture::Aarch64 => match (relocation.flags(), r_type) {
            (RelocationFlags::Coff { .. }, Some(r_type)) => {
                Some(instruction_addend(read_u32(bytes, place)?, r_type))
            }
            _ => Some(given),
        },
        object::Architecture::Arm => {
            let field: [u8; 4] = bytes.get(place..place.checked_add(4)?)?.try_into().ok()?;
            let (held, ahead) = arm_branch(field, !file.is_little_endian(), r_type?)?;
            // The addend of an ELF branch makes up for what the program counter is ahead.
            let ahead = if file.format() == object::BinaryFormat::Coff {
                0
            } else {
                ahead
            };
            let held = if relocation.has_implicit_addend() {
                held
            } else {
                given
            };
            Some(held.wrapping_add(ahead).wrapping_add(from))
        }
        // The addend tells which table the code uses.
        object::Architecture::PowerPc if r_type == Some(elf::R_PPC_PLTREL24) => Some(0),
        _ => Some(given),
    }
}

/// The distance the ARM or Thumb branch `field` holds, and how far ahead of the instruction
/// it counts from.
fn arm_branch(
    field: [u8; 4],
    big: bool,
    r_type: object::elf::RelocationType,
) -> Option<(i64, i64)> {
    use object::elf;
    let signed = |value: u32, width: u32| i64::from((value << (32 - width)) as i32 >> (32 - width));
    let halfword = |at: usize| {
        let half = [field[at], field[at + 1]];
        u32::from(if big {
            u16::from_be_bytes(half)
        } else {
            u16::from_le_bytes(half)
        })
    };
    let (first, second) = (halfword(0), halfword(2));
    let bit = |word: u32, at: u32| word >> at & 1;
    let distance = match r_type {
        elf::R_ARM_PC24
        | elf::R_ARM_PLT32
        | elf::R_ARM_CALL
        | elf::R_ARM_JUMP24
        | elf::R_ARM_XPC25 => {
            let word = if big {
                u32::from_be_bytes(field)
            } else {
                u32::from_le_bytes(field)
            };
            // Bit 24 of a BLX is the halfword.
            let halfword = if word >> 28 == 0xf {
                bit(word, 24) << 1
            } else {
                0
            };
            return Some((signed(word << 2 | halfword, 26), 8));
        }
        elf::R_ARM_THM_PC22 | elf::R_ARM_THM_JUMP24 | elf::R_ARM_THM_XPC22 => {
            let sign = bit(first, 10);
            let (high, low) = (bit(second, 13) ^ sign ^ 1, bit(second, 11) ^ sign ^ 1);
            let value =
                sign << 24 | high << 23 | low << 22 | (first & 0x3ff) << 12 | (second & 0x7ff) << 1;
            signed(value, 25)
        }
        elf::R_ARM_THM_JUMP19 => {
            let value = bit(first, 10) << 20
                | bit(second, 11) << 19
                | bit(second, 13) << 18
                | (first & 0x3f) << 12
                | (second & 0x7ff) << 1;
            signed(value, 21)
        }
        elf::R_ARM_THM_PC11 => signed((first & 0x7ff) << 1, 12),
        elf::R_ARM_THM_PC9 => signed((first & 0xff) << 1, 9),
        _ => return None,
    };
    Some((distance, 4))
}

/// The address of the x86 call or jump whose 32-bit field the relocation at
/// `offset` in `section` fills, or `None` when another instruction holds the
/// field. The relocation points one byte after the opcode.
pub(super) fn x86_branch_address(
    section: &object::Section<'_, '_>,
    base: u64,
    offset: u64,
    bytes: &[u8],
) -> Option<u64> {
    let (start, _) = section.file_range()?;
    let field = usize::try_from(start.checked_add(offset)?).ok()?;
    // A conditional jump has two bytes of opcode.
    let before = match bytes.get(..field)? {
        [.., 0x0f, 0x80..=0x8f] => 2,
        // The padded call of the general dynamic model, after the address of the entry.
        [.., 0x8d, 0x3d, _, _, _, _, 0x66, 0x66, 0x48, 0xe8] => 4,
        [.., 0xe8 | 0xe9] => 1,
        _ => return None,
    };
    Some(base.wrapping_add(offset.checked_sub(before)?))
}

/// Where a relocatable object is laid out in memory.
#[derive(Default)]
pub struct Bases {
    pub sections: FxHashMap<SectionIndex, u64>,
    /// The common symbols, by where each starts, and the bytes they take together.
    commons: FxHashMap<SymbolIndex, u64>,
    common: Range<u64>,
    thread: thread::Block,
}

impl Bases {
    /// The memory of the common symbols, which no section of the file holds.
    pub fn common(&self) -> Option<Range<u64>> {
        (!self.common.is_empty()).then(|| self.common.clone())
    }
}

/// Base addresses for the sections of an ELF or COFF relocatable object,
/// whose sections all start at zero: the allocated sections follow one another
/// in file order, each at its alignment. A Mach-O object's sections keep the
/// addresses it gives them, as other files' do. The common symbols come after.
pub(super) fn layout(file: &ObjFile) -> Bases {
    let mut bases = Bases {
        sections: section_bases(file),
        thread: thread::layout(file),
        ..Bases::default()
    };
    place_commons(file, &mut bases);
    bases
}

/// Places the common symbols of a relocatable object, for which it reserves no room, past
/// its sections as a linker does.
fn place_commons(file: &ObjFile, bases: &mut Bases) {
    if file.kind() != object::ObjectKind::Relocatable {
        return;
    }
    let commons: Vec<_> = file
        .symbols()
        .filter(|symbol| common(file, symbol) && symbol.kind() != object::SymbolKind::Tls)
        .map(|symbol| {
            (
                symbol.index(),
                symbol.size(),
                common_alignment(file, &symbol),
            )
        })
        .collect();
    let Some(align) = commons.iter().map(|(.., align)| *align).max() else {
        return;
    };
    let Some(start) = end_of_sections(file, bases, 1)
        .unwrap_or(0)
        .checked_next_multiple_of(align)
    else {
        return;
    };
    let mut end = start;
    for (index, size, align) in commons {
        let place = end.checked_next_multiple_of(align);
        let Some((place, after)) = place.and_then(|at| Some((at, at.checked_add(size)?))) else {
            break;
        };
        bases.commons.insert(index, place);
        end = after;
    }
    bases.common = start..end;
}

/// The alignment of a common symbol. ELF gives it as the symbol's value and Mach-O as a
/// power of two in its description. COFF has none: a linker takes the size, up to 32 bytes.
fn common_alignment<'data>(file: &ObjFile<'data>, symbol: &impl ObjectSymbol<'data>) -> u64 {
    use object::read::elf::{ElfFile, FileHeader, Sym};
    fn value<Elf: FileHeader>(elf: &ElfFile<'_, Elf>, index: SymbolIndex) -> Option<u64> {
        let symbol = elf.elf_symbol_table().symbol(index).ok()?;
        Some(symbol.st_value(elf.endian()).into())
    }
    let align = match (file, symbol.flags()) {
        (ObjFile::Elf32(elf), _) => value(elf, symbol.index()),
        (ObjFile::Elf64(elf), _) => value(elf, symbol.index()),
        (_, object::SymbolFlags::MachO { n_desc, .. }) => Some(1 << (n_desc.0 >> 8 & 0xf)),
        _ => Some(symbol.size().min(32).next_power_of_two()),
    };
    align.unwrap_or(1).max(1)
}

fn section_bases(file: &ObjFile) -> FxHashMap<SectionIndex, u64> {
    let mut bases = FxHashMap::default();
    if file.kind() != object::ObjectKind::Relocatable {
        return bases;
    }
    if file.format() == object::BinaryFormat::MachO {
        for section in file.sections() {
            if allocated(&section) {
                bases.insert(section.index(), section.address());
            }
        }
        return bases;
    }
    if !matches!(
        file.format(),
        object::BinaryFormat::Elf | object::BinaryFormat::Coff
    ) {
        return bases;
    }
    // MIPS and PowerPC code reaches what it names through a table of
    // addresses, which it loads: those are told from small constants, and
    // from the address nothing is at, when the object does not start at zero.
    let mut cursor: u64 = if matches!(
        file.architecture(),
        object::Architecture::Mips
            | object::Architecture::Mips64
            | object::Architecture::PowerPc
            | object::Architecture::PowerPc64
    ) {
        0x1_0000
    } else {
        0
    };
    for section in file.sections() {
        if !allocated(&section) {
            continue;
        }
        // Sizes no address space holds leave the sections after unplaced.
        let align = section.align().max(1);
        let Some(base) = cursor.div_ceil(align).checked_mul(align) else {
            break;
        };
        let Some(end) = base.checked_add(section.size()) else {
            break;
        };
        bases.insert(section.index(), base);
        cursor = end;
    }
    bases
}

/// Whether the section occupies memory: an ELF section says so with its
/// flags, which also covers kinds such as unwind tables.
pub(super) fn allocated<'data>(section: &impl ObjectSection<'data>) -> bool {
    if let object::SectionFlags::Elf { sh_flags, .. } = section.flags() {
        return sh_flags.contains(object::elf::SHF_ALLOC);
    }
    matches!(
        section.kind(),
        SectionKind::Text
            | SectionKind::Data
            | SectionKind::ReadOnlyData
            | SectionKind::ReadOnlyDataWithRel
            | SectionKind::ReadOnlyString
            | SectionKind::UninitializedData
            | SectionKind::Tls
            | SectionKind::UninitializedTls
            | SectionKind::TlsVariables
    )
}

/// Where `symbol` is once its section is at its base: as far into the
/// section as it is in the file.
pub(super) fn symbol_address<'data>(
    file: &ObjFile<'data>,
    symbol: &impl ObjectSymbol<'data>,
    bases: &Bases,
) -> u64 {
    let (index, section, address) = match weak_default(file, symbol) {
        Some(default) => (default.index(), default.section_index(), default.address()),
        None => (symbol.index(), symbol.section_index(), symbol.address()),
    };
    if let Some(place) = bases.commons.get(&index) {
        return *place;
    }
    let Some(index) = section else {
        return address;
    };
    let Some(base) = bases.sections.get(&index) else {
        return address;
    };
    let start = file
        .section_by_index(index)
        .map_or(0, |section| section.address());
    base.wrapping_add(address.wrapping_sub(start))
}

/// The symbols an object refers to and leaves to another module, other than
/// by a branch, each placed past `start` as a linker places what another
/// module defines; the places are `size` bytes apart, the last of which stay free.
pub(super) struct Externals {
    pub places: FxHashMap<SymbolIndex, u64>,
    pub named: Vec<(u64, String)>,
    pub size: u64,
    pub start: u64,
}

impl Externals {
    /// The bytes that belong to each place. A loop that counts from one adds to an address
    /// before that of its array, which is not one of the data before it.
    pub fn extent(&self) -> u64 {
        self.size - self.size / 16
    }

    /// Where the places end.
    pub fn end(&self) -> u64 {
        self.start
            .saturating_add(self.named.len() as u64 * self.size)
    }
}

/// Symbols a linker defines itself, which stand for no object of another
/// module.
fn linker_defined(name: &str) -> bool {
    matches!(
        name,
        "_gp_disp"
            | "__gnu_local_gp"
            | "_gp"
            | ".TOC."
            | "_GLOBAL_OFFSET_TABLE_"
            | "__global_pointer$"
            | thread::BLOCK_START
    )
}

pub(super) fn externals(
    file: &ObjFile,
    bases: &Bases,
    start: u64,
    room: Option<u64>,
    branch: impl Fn(&object::Section<'_, '_>, u64, &object::Relocation) -> bool,
) -> Externals {
    let mut referred: Vec<SymbolIndex> = Vec::new();
    for section in file.sections() {
        if !bases.sections.contains_key(&section.index()) {
            continue;
        }
        for (offset, relocation) in section.relocations() {
            let RelocationTarget::Symbol(index) = relocation.target() else {
                continue;
            };
            let Ok(symbol) = file.symbol_by_index(index) else {
                continue;
            };
            if !placed_at_load(file, &symbol)
                || symbol
                    .name()
                    .is_ok_and(|name| name.is_empty() || linker_defined(name))
                || thread::concerns(file.architecture(), &relocation)
                || branch(&section, offset, &relocation)
            {
                continue;
            }
            referred.push(index);
        }
    }
    referred.sort_unstable_by_key(|index| index.0);
    referred.dedup();
    // Within a window a 16-bit displacement reaches, the places share it.
    let size = match room {
        Some(room) => (room / (referred.len() as u64).max(1)).min(0x1000) & !0xf,
        None => 0x1000,
    };
    let mut externals = Externals {
        places: FxHashMap::default(),
        named: Vec::new(),
        size,
        start,
    };
    if size == 0 {
        return externals;
    }
    for (position, index) in referred.into_iter().enumerate() {
        let Some(place) = start.checked_add(position as u64 * size) else {
            break;
        };
        externals.places.insert(index, place);
        if let Ok(symbol) = file.symbol_by_index(index)
            && let Ok(name) = symbol.name()
        {
            externals.named.push((place, name.to_owned()));
        }
    }
    externals
}

/// Where each RISC-V instruction that holds the high part of a pc-relative
/// address points, by the instruction's address. A relocation for the low
/// part names that instruction, not the target.
fn riscv_high_parts(
    file: &ObjFile,
    bases: &Bases,
    externals: &Externals,
    got: &got::Got,
) -> FxHashMap<u64, u64> {
    let mut high_parts = FxHashMap::default();
    for section in file.sections() {
        let Some(base) = bases.sections.get(&section.index()) else {
            continue;
        };
        for (offset, relocation) in section.relocations() {
            if let Some(entry) = got::riscv_entry(got, &relocation) {
                high_parts.insert(base.wrapping_add(offset), entry);
                continue;
            }
            if !matches!(
                relocation.flags(),
                RelocationFlags::Elf {
                    r_type: object::elf::R_RISCV_PCREL_HI20
                }
            ) {
                continue;
            }
            let RelocationTarget::Symbol(index) = relocation.target() else {
                continue;
            };
            let Ok(symbol) = file.symbol_by_index(index) else {
                continue;
            };
            let address = if placed_at_load(file, &symbol) {
                let Some(place) = externals.places.get(&index) else {
                    continue;
                };
                *place
            } else {
                symbol_address(file, &symbol, bases)
            };
            let value = address.wrapping_add_signed(relocation.addend());
            high_parts.insert(base.wrapping_add(offset), value);
        }
    }
    high_parts
}

/// What applying the relocations of an object tells, by the address of the field each
/// relocation patches.
#[derive(Default)]
pub(super) struct Applied {
    /// The addresses put into code, but for those of branches.
    pub addresses: BTreeMap<u64, u64>,
    /// The relocations against a symbol without a place, or of a kind this does not
    /// model, but for branches: the field holds what the object has there.
    pub unresolved: BTreeMap<u64, String>,
}

pub(super) fn apply(
    file: &ObjFile,
    bases: &Bases,
    externals: &Externals,
    got: &got::Got,
    branch: impl Fn(&object::Section<'_, '_>, u64, &object::Relocation) -> bool,
    bytes: &mut Cow<'_, [u8]>,
) -> Applied {
    let mut out = Applied::default();
    // Debug information is not loaded: it and the offsets into it start at
    // zero.
    let debug = |index: SectionIndex| {
        !bases.sections.is_empty()
            && file
                .section_by_index(index)
                .and_then(|section| section.name())
                .is_ok_and(|name| name.starts_with(".debug"))
    };
    let riscv = matches!(
        file.architecture(),
        object::Architecture::Riscv32 | object::Architecture::Riscv64
    );
    let high_parts = if riscv {
        riscv_high_parts(file, bases, externals, got)
    } else {
        FxHashMap::default()
    };
    let toc = toc_base(file, bases);
    let arm_words = file.is_little_endian() || arm_be32(file);
    for section in file.sections() {
        let base = match bases.sections.get(&section.index()) {
            Some(base) => *base,
            None if debug(section.index()) => 0,
            None => continue,
        };
        let Some((file_offset, _)) = section.file_range() else {
            continue;
        };
        let at = (base, file_offset);
        if macho32::apply(file, &section, at, bases, externals, bytes, &mut out) {
            continue;
        }
        for (offset, relocation) in section.relocations() {
            if asks_nothing(file.architecture(), &relocation) {
                continue;
            }
            let pc = base.wrapping_add(offset);
            let mut put = |address: u64| {
                if !bases.sections.is_empty()
                    && section.kind() == SectionKind::Text
                    && !branch(&section, offset, &relocation)
                {
                    out.addresses.insert(pc, address);
                }
            };
            let applied = 'applied: {
                let place = usize::try_from(file_offset.saturating_add(offset)).ok();
                let instruction = || read_u32(bytes, place?);
                if let Some(model) = thread::model(file.architecture(), &relocation, instruction)
                    && let Some(place) = place
                {
                    let tables = (bases, got, toc);
                    let address =
                        model.apply(file, tables, bytes.to_mut(), (place, pc), &relocation);
                    if let Some(address) = address.flatten() {
                        put(address);
                    }
                    break 'applied address.is_some();
                }
                if got::reaches_through(file.architecture(), &relocation)
                    && let Ok(place) = usize::try_from(file_offset.saturating_add(offset))
                {
                    let at = got::Place { place, pc };
                    let applied = got::patch(
                        file,
                        bases,
                        externals,
                        got,
                        bytes.to_mut(),
                        &at,
                        &relocation,
                    );
                    if let Some(address) =
                        got::reached_from_table(file, got, bytes, place, &relocation)
                    {
                        put(address);
                    }
                    break 'applied applied;
                }
                let target = match relocation.target() {
                    RelocationTarget::Symbol(index) => match file.symbol_by_index(index) {
                        Ok(symbol) if !placed_at_load(file, &symbol) => {
                            symbol_address(file, &symbol, bases)
                                .wrapping_add(local_entry(&symbol, &relocation))
                                | u64::from(thumb(file, &symbol))
                        }
                        Ok(symbol)
                            if symbol.name() == Ok(".TOC.")
                                && let Some(toc) = toc =>
                        {
                            toc
                        }
                        Ok(symbol) if got::names_table(file, &symbol) => got.address,
                        _ => match externals.places.get(&index) {
                            Some(place) if !branch(&section, offset, &relocation) => *place,
                            _ => break 'applied false,
                        },
                    },
                    // A Mach-O place holds the address in the section as the
                    // object places it, which the layout keeps.
                    RelocationTarget::Section(_)
                        if file.format() == object::BinaryFormat::MachO =>
                    {
                        if file.architecture() == object::Architecture::X86_64
                            && relocation.kind() == RelocationKind::Relative
                            && relocation.size() == 32
                            && let Ok(place) = usize::try_from(file_offset.saturating_add(offset))
                            && let Some(distance) = read_u32(bytes, place)
                        {
                            let end = pc.wrapping_add(4);
                            put(end.wrapping_add_signed(i64::from(distance as i32)));
                        }
                        break 'applied true;
                    }
                    RelocationTarget::Section(index) => match bases.sections.get(&index) {
                        Some(base) => *base,
                        None if debug(index) => 0,
                        None => break 'applied false,
                    },
                    RelocationTarget::Absolute => 0,
                    _ => break 'applied false,
                };
                // A Mach-O pair takes the address of one symbol from another's.
                let target = match relocation.subtractor() {
                    None => target,
                    Some(index) => match file.symbol_by_index(index) {
                        Ok(symbol) if !placed_at_load(file, &symbol) => {
                            target.wrapping_sub(symbol_address(file, &symbol, bases))
                        }
                        _ => break 'applied false,
                    },
                };
                let Some(place) = usize::try_from(file_offset.saturating_add(offset)).ok() else {
                    break 'applied false;
                };
                if riscv {
                    let RelocationFlags::Elf { r_type } = relocation.flags() else {
                        break 'applied false;
                    };
                    let value = target.wrapping_add_signed(relocation.addend());
                    let applied =
                        patch_riscv(bytes.to_mut(), place, pc, value, r_type, &high_parts)
                            .is_some();
                    if applied {
                        // The relocation of a pc-relative low part names the
                        // instruction with the high part.
                        put(high_parts.get(&value).copied().unwrap_or(value));
                    }
                    break 'applied applied;
                }
                if let RelocationFlags::Coff {
                    typ: object::pe::IMAGE_REL_ARM_MOV32T,
                } = relocation.flags()
                    && file.architecture() == object::Architecture::Arm
                {
                    let value = patch_move_pair(bytes.to_mut(), place, target);
                    if let Some(value) = value {
                        put(value);
                    }
                    break 'applied value.is_some();
                }
                if file.architecture() == object::Architecture::Arm
                    && arm_words
                    && let RelocationFlags::Elf { r_type } = relocation.flags()
                    && let Some(value) = patch_arm(
                        bytes.to_mut(),
                        place,
                        pc,
                        target,
                        r_type,
                        !file.is_little_endian(),
                    )
                {
                    match r_type {
                        object::elf::R_ARM_REL32
                        | object::elf::R_ARM_TARGET2
                        | object::elf::R_ARM_PREL31 => {}
                        _ => put(value),
                    }
                    break 'applied true;
                }
                if let (object::Architecture::PowerPc, RelocationFlags::Elf { r_type }) =
                    (file.architecture(), relocation.flags())
                {
                    let value = target.wrapping_add_signed(relocation.addend());
                    let applied = patch_powerpc(bytes.to_mut(), place, pc, value, r_type).is_some();
                    if applied
                        && matches!(
                            r_type,
                            object::elf::R_PPC_ADDR16
                                | object::elf::R_PPC_ADDR16_LO
                                | object::elf::R_PPC_ADDR16_HI
                                | object::elf::R_PPC_ADDR16_HA
                                | object::elf::R_PPC_ADDR32
                        )
                    {
                        put(value);
                    }
                    break 'applied applied;
                }
                if let (object::Architecture::PowerPc64, RelocationFlags::Elf { r_type }) =
                    (file.architecture(), relocation.flags())
                {
                    let value = target.wrapping_add_signed(relocation.addend());
                    let fields = Fields {
                        place,
                        pc,
                        big: !file.is_little_endian(),
                    };
                    let applied =
                        patch_powerpc64(bytes.to_mut(), fields, value, toc.unwrap_or(0), r_type)
                            .is_some();
                    if applied
                        && matches!(
                            r_type,
                            object::elf::R_PPC64_ADDR16_LO
                                | object::elf::R_PPC64_ADDR16_LO_DS
                                | object::elf::R_PPC64_ADDR16_HI
                                | object::elf::R_PPC64_ADDR16_HA
                                | object::elf::R_PPC64_ADDR64
                        )
                    {
                        put(value);
                    }
                    break 'applied applied;
                }
                // The patch reads and writes its field least significant byte
                // first: a big-endian file's field is turned round for it.
                let field = usize::from(relocation.size() / 8);
                let turn = |bytes: &mut [u8]| {
                    if !file.is_little_endian()
                        && let Some(field) = place
                            .checked_add(field)
                            .and_then(|end| bytes.get_mut(place..end))
                    {
                        field.reverse();
                    }
                };
                turn(bytes.to_mut());
                let value = patch(
                    file.architecture(),
                    bytes.to_mut(),
                    place,
                    pc,
                    target,
                    &relocation,
                );
                turn(bytes.to_mut());
                let Some(value) = value else {
                    break 'applied false;
                };
                let x86 = matches!(
                    file.architecture(),
                    object::Architecture::I386 | object::Architecture::X86_64
                );
                match relocation.kind() {
                    // Counted from the end of the instruction, whose last four bytes the
                    // field is where the instruction takes an address.
                    RelocationKind::Relative if x86 => put(value.wrapping_add(4)),
                    RelocationKind::Relative => {}
                    _ => put(value),
                }
                true
            };
            if !applied
                && bases.sections.contains_key(&section.index())
                && !branch(&section, offset, &relocation)
            {
                out.unresolved.insert(pc, described(file, &relocation));
            }
        }
    }
    out
}

pub(super) fn end_of_sections(file: &ObjFile, bases: &Bases, alignment: u64) -> Option<u64> {
    file.sections()
        .filter_map(|section| {
            bases
                .sections
                .get(&section.index())
                .and_then(|base| base.checked_add(section.size()))
        })
        .chain(bases.common().map(|common| common.end))
        .max()
        .and_then(|end| end.checked_next_multiple_of(alignment))
}

/// The release 6 PC-relative relocations: a branch or call's 21- or
/// 26-bit word offset, a load's 19-bit word or 18-bit doubleword offset.
pub(super) const R_MIPS_PC21_S2: object::elf::RelocationType = object::elf::RelocationType(60);
pub(super) const R_MIPS_PC26_S2: object::elf::RelocationType = object::elf::RelocationType(61);
pub(super) const R_MIPS_PC18_S3: object::elf::RelocationType = object::elf::RelocationType(62);
pub(super) const R_MIPS_PC19_S2: object::elf::RelocationType = object::elf::RelocationType(63);
pub(super) const R_MIPS_PCHI16: object::elf::RelocationType = object::elf::RelocationType(64);
pub(super) const R_MIPS_PCLO16: object::elf::RelocationType = object::elf::RelocationType(65);

/// Whether a relocation is of a branch or call that counts from the instruction after it.
pub(super) fn mips_branch(r_type: object::elf::RelocationType) -> bool {
    matches!(
        r_type,
        object::elf::R_MIPS_PC16 | R_MIPS_PC21_S2 | R_MIPS_PC26_S2
    )
}

/// The addend of a branch to its symbol itself.
pub(super) const MIPS_BRANCH_ADDEND: i64 = -4;

/// The field width and scale of a PC-relative relocation.
pub(super) fn pc_relative(r_type: object::elf::RelocationType) -> Option<(u32, u32)> {
    match r_type {
        object::elf::R_MIPS_PC16 => Some((16, 2)),
        R_MIPS_PC21_S2 => Some((21, 2)),
        R_MIPS_PC26_S2 => Some((26, 2)),
        R_MIPS_PC18_S3 => Some((18, 3)),
        R_MIPS_PC19_S2 => Some((19, 2)),
        _ => None,
    }
}

/// `word` with its low `bits` bits set to the distance from `pc` to
/// `value`, scaled; a doubleword load counts from its aligned address.
pub(super) fn with_pc_offset(word: u32, (bits, scale): (u32, u32), pc: u64, value: u64) -> u32 {
    let mask = (1u32 << bits) - 1;
    let from = if scale == 3 { pc & !7 } else { pc };
    word & !mask | (value.wrapping_sub(from) >> scale) as u32 & mask
}

/// What relocating a MIPS object adds to it: the global offset table a
/// linker would build, through which position-independent code reaches
/// what it names.
pub(super) struct MipsTable {
    pub address: u64,
    pub bytes: Vec<u8>,
    /// What gp holds: the table's start, from where it reaches the table
    /// after it and the small data before it, which a linker would place
    /// after the table instead.
    pub global_pointer: u64,
    pub imports: Vec<(u64, String)>,
    /// The direct calls and jumps to symbols the object does not define:
    /// where each is, and the entry that stands for its symbol.
    pub outside_calls: Vec<(u64, u64)>,
    pub open: got::Open,
}

/// The entries of a table being built, each found again by what it holds.
struct Entries {
    address: u64,
    width: u64,
    held: Vec<u64>,
    values: FxHashMap<u64, u64>,
    symbols: FxHashMap<object::SymbolIndex, u64>,
    threads: FxHashMap<got::Entry, u64>,
    imports: Vec<(u64, String)>,
    open: got::Open,
}

impl Entries {
    fn new(address: u64, width: u64) -> Self {
        Self {
            address,
            width,
            held: Vec::new(),
            values: FxHashMap::default(),
            symbols: FxHashMap::default(),
            threads: FxHashMap::default(),
            imports: Vec::new(),
            open: got::Open::default(),
        }
    }

    fn next(&self) -> u64 {
        self.address
            .wrapping_add(self.held.len() as u64 * self.width)
    }

    /// The address of the entry that holds `value`.
    fn value(&mut self, value: u64) -> u64 {
        let next = self.next();
        *self.values.entry(value).or_insert_with(|| {
            self.held.push(value);
            next
        })
    }

    /// That of the entry for `symbol`, which holds its address where the object defines
    /// it, and otherwise stands for an import.
    fn symbol(&mut self, symbol: &object::Symbol<'_, '_>, defined: Option<u64>) -> u64 {
        let next = self.next();
        *self.symbols.entry(symbol.index()).or_insert_with(|| {
            self.held.push(defined.unwrap_or(0));
            if defined.is_none()
                && let Ok(name) = symbol.name()
            {
                self.imports.push((next, name.to_owned()));
            }
            next
        })
    }

    /// That of the entry for a thread-local variable.
    fn thread(&mut self, file: &ObjFile, bases: &Bases, entry: got::Entry) -> u64 {
        let next = self.next();
        *self.threads.entry(entry).or_insert_with(|| {
            let words = thread::words(file, bases, entry);
            self.open.note(file, entry, next, &words, self.width);
            self.held
                .extend(words.into_iter().map(|word| word.unwrap_or(0)));
            next
        })
    }

    fn finish(self, big: bool, global_pointer: u64, outside_calls: Vec<(u64, u64)>) -> MipsTable {
        let width = self.width as usize;
        let mut bytes = Vec::new();
        for value in self.held {
            push_word(&mut bytes, value, width, big);
        }
        MipsTable {
            address: self.address,
            bytes,
            global_pointer,
            imports: self.imports,
            outside_calls,
            open: self.open,
        }
    }
}

/// Whether a relocation is of the low half of a distance, or of the high one, and what it
/// is of a thread-local variable where it is not from the instruction.
fn mips_distance(
    r_type: object::elf::RelocationType,
    index: SymbolIndex,
) -> Option<(bool, Option<thread::Taken>)> {
    match r_type {
        R_MIPS_PCHI16 => Some((false, None)),
        R_MIPS_PCLO16 => Some((true, None)),
        _ => match thread::mips(r_type, index)? {
            thread::Mips::Distance { taken, low } => Some((low, Some(taken))),
            thread::Mips::Entry(_) => None,
        },
    }
}

/// The addends are in the instructions; the high half of an address takes the low
/// half's addend with it, from the relocation that follows.
pub(super) fn apply_mips(
    file: &ObjFile,
    bases: &Bases,
    externals: &Externals,
    addresses: &mut BTreeMap<u64, u64>,
    unresolved: &mut BTreeMap<u64, String>,
    bytes: &mut Cow<'_, [u8]>,
) -> Option<MipsTable> {
    use object::elf::{
        R_MIPS_26, R_MIPS_CALL16, R_MIPS_GOT16, R_MIPS_GPREL16, R_MIPS_GPREL32, R_MIPS_HI16,
        R_MIPS_LO16,
    };
    if file.architecture() == object::Architecture::Mips64 && !bases.sections.is_empty() {
        return mips64::apply(file, bases, externals, addresses, unresolved, bytes);
    }
    if file.architecture() != object::Architecture::Mips || bases.sections.is_empty() {
        return None;
    }
    let address = end_of_sections(file, bases, 16)?;
    let global_pointer = address;
    let mut entries = Entries::new(address, 4);
    let mut outside_calls = Vec::new();
    let displacement = |entry: u64| entry.wrapping_sub(global_pointer) as u32;
    let with_low = |word: u32, low: u32| word & 0xffff_0000 | low & 0xffff;
    let big = !file.is_little_endian();
    let read = |bytes: &[u8], place: usize| {
        read_u32(bytes, place).map(|word| if big { word.swap_bytes() } else { word })
    };
    let write = |bytes: &mut [u8], place: usize, word: u32| {
        write_u32(bytes, place, if big { word.swap_bytes() } else { word });
    };
    for section in file.sections() {
        let Some(base) = bases.sections.get(&section.index()).copied() else {
            continue;
        };
        let Some((file_offset, _)) = section.file_range() else {
            continue;
        };
        let code = section.kind() == SectionKind::Text;
        // The high halves that wait for the low half's addend: where each
        // is, its address, whether it is an entry of the table, and what
        // it refers to.
        let mut waiting: Vec<(usize, u64, bool, Option<u64>, bool)> = Vec::new();
        // The same for the high halves of distances, each with whether it is from the
        // instruction or what it is of a thread-local variable.
        let mut distances: Vec<(usize, u64, Option<thread::Taken>, u64)> = Vec::new();
        for (offset, relocation) in section.relocations() {
            let RelocationFlags::Elf { r_type } = relocation.flags() else {
                continue;
            };
            let RelocationTarget::Symbol(index) = relocation.target() else {
                continue;
            };
            let Ok(symbol) = file.symbol_by_index(index) else {
                continue;
            };
            let Some(place) = usize::try_from(file_offset.saturating_add(offset)).ok() else {
                continue;
            };
            let Some(word) = read(bytes, place) else {
                continue;
            };
            let pc = base.wrapping_add(offset);
            let displaced = symbol.name() == Ok("_gp_disp");
            let defined = if symbol.name() == Ok("__gnu_local_gp") {
                Some(global_pointer)
            } else {
                (!placed_at_load(file, &symbol)).then(|| symbol_address(file, &symbol, bases))
            };
            // What the instruction holds the address of itself, rather than
            // through the table, may be another module's.
            let placed = defined.or_else(|| externals.places.get(&index).copied());
            match r_type {
                R_MIPS_HI16 if displaced || placed.is_some() => {
                    waiting.push((place, pc, false, placed, displaced));
                    continue;
                }
                // A local symbol's entry holds the high half of its
                // address, and a low half follows.
                R_MIPS_GOT16 if symbol.is_local() && defined.is_some() => {
                    waiting.push((place, pc, true, defined, false));
                    continue;
                }
                R_MIPS_LO16 if displaced || placed.is_some() => {
                    let low = i64::from(word as u16 as i16);
                    for (place, high_pc, entry, target, displaced) in waiting.drain(..) {
                        let Some(high) = read(bytes, place) else {
                            continue;
                        };
                        let addend = (i64::from(high & 0xffff) << 16).wrapping_add(low);
                        let value = if displaced {
                            global_pointer
                                .wrapping_sub(high_pc)
                                .wrapping_add_signed(addend)
                        } else {
                            target.unwrap_or(0).wrapping_add_signed(addend)
                        };
                        let page = value.wrapping_add(0x8000) & !0xffff;
                        let field = if entry {
                            displacement(entries.value(page))
                        } else {
                            (page >> 16) as u32
                        };
                        write(bytes.to_mut(), place, with_low(high, field));
                        unresolved.remove(&high_pc);
                        if code && !displaced && !entry {
                            addresses.insert(high_pc, value);
                        }
                    }
                    let value = if displaced {
                        global_pointer
                            .wrapping_sub(pc)
                            .wrapping_add(4)
                            .wrapping_add_signed(low)
                    } else {
                        placed.unwrap_or(0).wrapping_add_signed(low)
                    };
                    write(bytes.to_mut(), place, with_low(word, value as u32));
                    if code && !displaced {
                        addresses.insert(pc, value);
                    }
                }
                // The entry of a symbol other modules may define holds
                // its address, or stands for an import.
                R_MIPS_GOT16 | R_MIPS_CALL16 => {
                    let entry = displacement(entries.symbol(&symbol, defined));
                    write(bytes.to_mut(), place, with_low(word, entry));
                }
                _ if let Some(thread::Mips::Entry(entry)) = thread::mips(r_type, index) => {
                    let entry = displacement(entries.thread(file, bases, entry));
                    write(bytes.to_mut(), place, with_low(word, entry));
                }
                _ if let Some((low, taken)) = mips_distance(r_type, index) => {
                    let distance = match taken {
                        None => placed.map(|target| target.wrapping_sub(pc)),
                        Some(taken) => thread::distance(file, bases, index, taken),
                    };
                    let Some(distance) = distance else {
                        continue;
                    };
                    if !low {
                        distances.push((place, pc, taken, distance));
                        continue;
                    }
                    let low = i64::from(word as u16 as i16);
                    for (place, high_pc, _, distance) in
                        distances.extract_if(.., |(_, _, waits, _)| *waits == taken)
                    {
                        let Some(high) = read(bytes, place) else {
                            continue;
                        };
                        let addend = (i64::from(high & 0xffff) << 16).wrapping_add(low);
                        let distance = distance.wrapping_add_signed(addend);
                        let field = (distance.wrapping_add(0x8000) >> 16) as u32;
                        write(bytes.to_mut(), place, with_low(high, field));
                        unresolved.remove(&high_pc);
                    }
                    let distance = distance.wrapping_add_signed(low);
                    write(bytes.to_mut(), place, with_low(word, distance as u32));
                }
                _ if let Some(form @ (bits, scale)) = pc_relative(r_type) => {
                    let shift = 32 - bits;
                    let addend = i64::from(((word << shift) as i32) >> shift) << scale;
                    // A load reads what is placed; a branch reaches code.
                    let branch = mips_branch(r_type);
                    let target = if branch { defined } else { placed };
                    if let Some(target) = target {
                        let value = target.wrapping_add_signed(addend);
                        write(bytes.to_mut(), place, with_pc_offset(word, form, pc, value));
                    } else if branch && addend == MIPS_BRANCH_ADDEND && symbol.name().is_ok() {
                        outside_calls.push((pc, entries.symbol(&symbol, None)));
                    } else {
                        continue;
                    }
                }
                R_MIPS_26 => {
                    if let Some(target) = defined {
                        let value = target.wrapping_add(u64::from(word & 0x03ff_ffff) << 2);
                        let field = (value >> 2) as u32 & 0x03ff_ffff;
                        write(bytes.to_mut(), place, word & 0xfc00_0000 | field);
                    } else if symbol.name().is_ok() {
                        // The instruction cannot hold a symbol another
                        // module defines: an entry stands for it.
                        outside_calls.push((pc, entries.symbol(&symbol, None)));
                    }
                }
                R_MIPS_GPREL16 => {
                    let Some(target) = placed else {
                        continue;
                    };
                    let value = target
                        .wrapping_add_signed(i64::from(word as u16 as i16))
                        .wrapping_sub(global_pointer);
                    write(bytes.to_mut(), place, with_low(word, value as u32));
                }
                R_MIPS_GPREL32 => {
                    let Some(target) = placed else {
                        continue;
                    };
                    let value = target
                        .wrapping_add(u64::from(word))
                        .wrapping_sub(global_pointer);
                    write(bytes.to_mut(), place, value as u32);
                }
                _ => continue,
            }
            unresolved.remove(&pc);
        }
    }
    Some(entries.finish(big, global_pointer, outside_calls))
}

/// What a dynamic loader writes for a relocation.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Pointer {
    /// The addend, from the load address.
    Relative,
    /// The address of a symbol and the addend.
    Absolute,
    /// The address of a symbol. Without an addend of its own the relocation has
    /// none: the place holds what the loader starts from, such as the address of
    /// the code that binds the slot.
    Slot,
}

/// Whether a dynamic relocation fills an entry of the global offset table with the address
/// of a symbol.
pub(super) fn fills_slot(architecture: object::Architecture, r_type: u32) -> bool {
    dynamic_kind(architecture, r_type) == Some(Pointer::Slot)
}

/// Whether a dynamic relocation fills a pointer with the address of its symbol.
pub(super) fn fills_pointer(architecture: object::Architecture, r_type: u32) -> bool {
    matches!(
        dynamic_kind(architecture, r_type),
        Some(Pointer::Slot | Pointer::Absolute)
    )
}

/// Whether a dynamic relocation only adds the load address to an address the place holds.
pub(super) fn moves_address(architecture: object::Architecture, r_type: u32) -> bool {
    dynamic_kind(architecture, r_type) == Some(Pointer::Relative)
}

fn dynamic_kind(architecture: object::Architecture, r_type: u32) -> Option<Pointer> {
    use object::elf;
    // The first two types a MIPS N64 relocation composes, the first in the low byte.
    const MIPS_REL32_64: u32 = (elf::R_MIPS_64.0 << 8) | elf::R_MIPS_REL32.0;
    let r_type = elf::RelocationType(r_type);
    let (relative, absolute, slots) = match architecture {
        object::Architecture::I386 => (
            elf::R_386_RELATIVE,
            elf::R_386_32,
            [elf::R_386_GLOB_DAT, elf::R_386_JMP_SLOT],
        ),
        object::Architecture::X86_64 => (
            elf::R_X86_64_RELATIVE,
            elf::R_X86_64_64,
            [elf::R_X86_64_GLOB_DAT, elf::R_X86_64_JUMP_SLOT],
        ),
        object::Architecture::Aarch64 => (
            elf::R_AARCH64_RELATIVE,
            elf::R_AARCH64_ABS64,
            [elf::R_AARCH64_GLOB_DAT, elf::R_AARCH64_JUMP_SLOT],
        ),
        object::Architecture::Arm => (
            elf::R_ARM_RELATIVE,
            elf::R_ARM_ABS32,
            [elf::R_ARM_GLOB_DAT, elf::R_ARM_JUMP_SLOT],
        ),
        object::Architecture::Riscv32 => (
            elf::R_RISCV_RELATIVE,
            elf::R_RISCV_32,
            [elf::R_RISCV_JUMP_SLOT; 2],
        ),
        object::Architecture::Riscv64 => (
            elf::R_RISCV_RELATIVE,
            elf::R_RISCV_64,
            [elf::R_RISCV_JUMP_SLOT; 2],
        ),
        object::Architecture::PowerPc => (
            elf::R_PPC_RELATIVE,
            elf::R_PPC_ADDR32,
            [elf::R_PPC_GLOB_DAT, elf::R_PPC_JMP_SLOT],
        ),
        object::Architecture::PowerPc64 => (
            elf::R_PPC64_RELATIVE,
            elf::R_PPC64_ADDR64,
            [elf::R_PPC64_GLOB_DAT, elf::R_PPC64_JMP_SLOT],
        ),
        // One without a symbol is relative; its place holds the address already.
        object::Architecture::Mips | object::Architecture::Mips64 => {
            return match r_type {
                elf::R_MIPS_REL32 | elf::RelocationType(MIPS_REL32_64) => Some(Pointer::Absolute),
                elf::R_MIPS_JUMP_SLOT => Some(Pointer::Slot),
                _ => None,
            };
        }
        _ => return None,
    };
    if r_type == relative {
        Some(Pointer::Relative)
    } else if r_type == absolute {
        Some(Pointer::Absolute)
    } else {
        slots.contains(&r_type).then_some(Pointer::Slot)
    }
}

/// Fills the pointers a dynamic loader would, at a load address of zero: a
/// relative relocation's addend, and the address of a symbol the image
/// defines itself. Pointers to symbols of other modules stay as they are, and
/// so do the compact relative relocations, whose places hold their addresses.
/// Returns the places whose value is not known: those of other modules, of
/// thread-local storage, and what a resolver function chooses. The last kind is
/// also in files that are linked statically and have no dynamic symbols.
pub(super) fn apply_dynamic(file: &ObjFile, bytes: &mut Cow<'_, [u8]>) -> BTreeSet<u64> {
    let mut unknown = BTreeSet::new();
    let Some(relocations) = file.dynamic_relocations() else {
        return unknown;
    };
    // Dynamic relocations number the dynamic symbols, not the full table's.
    let symbols = file.dynamic_symbol_table();
    let mut segments: Vec<(u64, u64, u64)> = file
        .segments()
        .map(|segment| {
            let (offset, size) = segment.file_range();
            (segment.address(), size, offset)
        })
        .collect();
    segments.sort_unstable();
    let place = |address: u64| {
        let after = segments.partition_point(|(start, ..)| *start <= address);
        let (start, size, offset) = *segments.get(after.checked_sub(1)?)?;
        let within = Some(address - start).filter(|within| *within < size)?;
        usize::try_from(offset.checked_add(within)?).ok()
    };
    let size = if file.is_64() { 8 } else { 4 };
    let big = !file.is_little_endian();
    let mut fill = |address: u64, relocation: &object::Relocation| {
        let RelocationFlags::Elf { r_type } = relocation.flags() else {
            return None;
        };
        let kind = dynamic_kind(file.architecture(), r_type.0)?;
        let place = place(address)?;
        let held = field(bytes, place, size, !big)?;
        let addend = if !relocation.has_implicit_addend() {
            relocation.addend() as u64
        } else if kind == Pointer::Slot {
            0
        } else {
            held
        };
        let value = match relocation.target() {
            _ if kind == Pointer::Relative => addend,
            RelocationTarget::Symbol(index) => {
                let symbol = symbols.as_ref()?.symbol_by_index(index).ok()?;
                if placed_at_load(file, &symbol) || symbol.address() == 0 {
                    return None;
                }
                symbol.address().wrapping_add(addend)
            }
            // Without a symbol, its value is zero.
            RelocationTarget::Absolute => addend,
            _ => return None,
        };
        if value != held {
            write_field(bytes.to_mut(), place, size, big, value)?;
        }
        Some(())
    };
    for (address, relocation) in relocations {
        if fill(address, &relocation).is_none() {
            unknown.insert(address);
        }
    }
    unknown
}

/// Where `section` is, which an object leaves to the layout.
pub(super) fn section_base(bases: &Bases, section: &object::Section<'_, '_>) -> u64 {
    bases
        .sections
        .get(&section.index())
        .copied()
        .unwrap_or(section.address())
}

/// The slots the loader fills with what a function of the file returns, and that function.
pub(super) fn resolvers(file: &ObjFile) -> Vec<(u64, u64)> {
    use object::{Architecture, elf};
    let resolved = match file.architecture() {
        Architecture::I386 => elf::R_386_IRELATIVE,
        Architecture::X86_64 => elf::R_X86_64_IRELATIVE,
        Architecture::Aarch64 => elf::R_AARCH64_IRELATIVE,
        Architecture::Arm => elf::R_ARM_IRELATIVE,
        Architecture::Riscv32 | Architecture::Riscv64 => elf::R_RISCV_IRELATIVE,
        Architecture::PowerPc => elf::R_PPC_IRELATIVE,
        Architecture::PowerPc64 => elf::R_PPC64_IRELATIVE,
        _ => return Vec::new(),
    };
    let size = if file.is_64() { 8 } else { 4 };
    let held = |place: u64| {
        let bytes = file
            .segments()
            .find_map(|segment| segment.data_range(place, size).ok().flatten())?;
        Some(unsigned(bytes, file.is_little_endian()))
    };
    file.dynamic_relocations()
        .into_iter()
        .flatten()
        .filter(|(_, relocation)| {
            matches!(relocation.flags(), RelocationFlags::Elf { r_type } if r_type == resolved)
        })
        .filter_map(|(place, relocation)| {
            let resolver = if relocation.has_implicit_addend() {
                held(place)?
            } else {
                relocation.addend() as u64
            };
            Some((place, resolver))
        })
        .collect()
}

/// Puts `symbol` and its addend into the field at `place`, and returns their sum;
/// leaves the field where the relocation is of a kind this does not model.
fn patch(
    architecture: object::Architecture,
    bytes: &mut [u8],
    place: usize,
    pc: u64,
    symbol: u64,
    relocation: &object::Relocation,
) -> Option<u64> {
    let instruction = read_u32(bytes, place);
    let r_type = elf_type(architecture, relocation, || instruction);
    let size = usize::from(relocation.size() / 8);
    let implicit = if field_holds_addend(architecture, relocation) {
        let unused = 64 - u32::from(relocation.size());
        let held = field(bytes, place, size.min(8), true)?;
        (held.checked_shl(unused).unwrap_or(0) as i64) >> unused.min(63)
    } else if let (RelocationFlags::Coff { .. }, Some(r_type)) = (relocation.flags(), r_type) {
        instruction_addend(instruction?, r_type)
    } else {
        0
    };
    let value = symbol.wrapping_add_signed(relocation.addend().wrapping_add(implicit));
    if let Some(r_type) = r_type
        && let Some(()) = patch_aarch64(bytes, place, pc, value, r_type)
    {
        return Some(value);
    }
    let generic = matches!(
        relocation.encoding(),
        object::RelocationEncoding::Generic
            | object::RelocationEncoding::X86Signed
            | object::RelocationEncoding::X86Branch
            | object::RelocationEncoding::X86RipRelative
    );
    let field = match relocation.kind() {
        RelocationKind::Absolute => value,
        // An object is laid out as an image at address zero.
        RelocationKind::ImageOffset => value,
        RelocationKind::Relative | RelocationKind::PltRelative => value.wrapping_sub(pc),
        _ => return None,
    };
    if !generic || !matches!(relocation.size(), 8 | 16 | 32 | 64) {
        return None;
    }
    write_field(bytes, place, size, false, field)?;
    Some(value)
}

fn patch_aarch64(
    bytes: &mut [u8],
    place: usize,
    pc: u64,
    value: u64,
    r_type: object::elf::RelocationType,
) -> Option<()> {
    use object::elf;
    let instruction = read_u32(bytes, place)?;
    let low12 = (value & 0xfff) as u32;
    let relative = value.wrapping_sub(pc);
    let page = |distance: u32| {
        instruction & !((0x3 << 29) | (0x7ffff << 5))
            | ((distance & 0x3) << 29)
            | (((distance >> 2) & 0x7ffff) << 5)
    };
    // A distance in words, in `width` bits from `at`.
    let words = |width: u32, at: u32| {
        let field = (1 << width) - 1;
        instruction & !(field << at) | ((relative >> 2) as u32 & field) << at
    };
    let offset = |scale: u32| instruction & !(0xfff << 10) | ((low12 >> scale) << 10);
    let half = |value: u64, group: u32| {
        instruction & !(0xffff << 5) | (((value >> (16 * group)) & 0xffff) as u32 * 32)
    };
    // Bit 30 makes the move one of the value, or without it of its inverse.
    let signed_half = |value: u64, group: u32| {
        if value as i64 >= 0 {
            half(value, group) | 1 << 30
        } else {
            half(!value, group) & !(1 << 30)
        }
    };
    let patched = match r_type {
        elf::R_AARCH64_ADR_PREL_PG_HI21 | elf::R_AARCH64_ADR_PREL_PG_HI21_NC => {
            page(((value & !0xfff).wrapping_sub(pc & !0xfff) as i64 >> 12) as u32)
        }
        elf::R_AARCH64_ADR_PREL_LO21 => page(relative as u32),
        elf::R_AARCH64_ADD_ABS_LO12_NC | elf::R_AARCH64_LDST8_ABS_LO12_NC => offset(0),
        // Of a distance, which has no page to go with it.
        elf::R_AARCH64_TLSLE_ADD_TPREL_HI12 => {
            instruction & !(0xfff << 10) | ((value >> 12) as u32 & 0xfff) << 10
        }
        elf::R_AARCH64_LDST16_ABS_LO12_NC => offset(1),
        elf::R_AARCH64_LDST32_ABS_LO12_NC => offset(2),
        elf::R_AARCH64_LDST64_ABS_LO12_NC => offset(3),
        elf::R_AARCH64_LDST128_ABS_LO12_NC => offset(4),
        elf::R_AARCH64_CALL26 | elf::R_AARCH64_JUMP26 => words(26, 0),
        elf::R_AARCH64_CONDBR19 | elf::R_AARCH64_LD_PREL_LO19 => words(19, 5),
        elf::R_AARCH64_TSTBR14 => words(14, 5),
        elf::R_AARCH64_MOVW_UABS_G0 | elf::R_AARCH64_MOVW_UABS_G0_NC => half(value, 0),
        elf::R_AARCH64_MOVW_UABS_G1 | elf::R_AARCH64_MOVW_UABS_G1_NC => half(value, 1),
        elf::R_AARCH64_MOVW_UABS_G2 | elf::R_AARCH64_MOVW_UABS_G2_NC => half(value, 2),
        elf::R_AARCH64_MOVW_UABS_G3 => half(value, 3),
        elf::R_AARCH64_MOVW_SABS_G0 => signed_half(value, 0),
        elf::R_AARCH64_MOVW_SABS_G1 => signed_half(value, 1),
        elf::R_AARCH64_MOVW_SABS_G2 => signed_half(value, 2),
        elf::R_AARCH64_MOVW_PREL_G0 => signed_half(relative, 0),
        elf::R_AARCH64_MOVW_PREL_G0_NC => half(relative, 0),
        elf::R_AARCH64_MOVW_PREL_G1 => signed_half(relative, 1),
        elf::R_AARCH64_MOVW_PREL_G1_NC => half(relative, 1),
        elf::R_AARCH64_MOVW_PREL_G2 => signed_half(relative, 2),
        elf::R_AARCH64_MOVW_PREL_G2_NC => half(relative, 2),
        elf::R_AARCH64_MOVW_PREL_G3 => half(relative, 3),
        _ => return None,
    };
    write_u32(bytes, place, patched);
    Some(())
}

/// The RISC-V relocations, including the sums and differences debug information is
/// written with. `None` for one of a kind this does not model, which leaves its place as
/// it is.
fn patch_riscv(
    bytes: &mut [u8],
    place: usize,
    pc: u64,
    value: u64,
    r_type: object::elf::RelocationType,
    high_parts: &FxHashMap<u64, u64>,
) -> Option<()> {
    use object::elf;
    let relative = value.wrapping_sub(pc);
    let immediate =
        |instruction: u32, value: u64| instruction & 0x000f_ffff | (value as u32 & 0xfff) << 20;
    let store = |instruction: u32, value: u64| {
        let value = value as u32;
        instruction & 0x01ff_f07f | (value >> 5 & 0x7f) << 25 | (value & 0x1f) << 7
    };
    let word = |bytes: &mut [u8], patched: &dyn Fn(u32) -> u32| {
        if let Some(instruction) = read_u32(bytes, place) {
            write_u32(bytes, place, patched(instruction));
        }
    };
    let half = |bytes: &mut [u8], patched: &dyn Fn(u16) -> u16| {
        if let Some(slice) = bytes.get_mut(place..place.saturating_add(2))
            && let Ok(pair) = <[u8; 2]>::try_from(&*slice)
        {
            slice.copy_from_slice(&patched(u16::from_le_bytes(pair)).to_le_bytes());
        }
    };
    let stored = |bytes: &mut [u8], size: usize, change: &dyn Fn(u64) -> u64| {
        let Some(slice) = bytes.get_mut(place..place.saturating_add(size)) else {
            return;
        };
        let changed = change(unsigned(slice, true)).to_le_bytes();
        slice.copy_from_slice(&changed[..size]);
    };
    let bit = |value: u64, from: u32, to: u32| ((value >> from & 1) as u32) << to;
    let bits = |value: u64, from: u32, width: u32, to: u32| {
        ((value >> from) as u32 & ((1 << width) - 1)) << to
    };
    match r_type {
        elf::R_RISCV_BRANCH => word(bytes, &|instruction| {
            instruction & 0x01ff_f07f
                | bit(relative, 12, 31)
                | bits(relative, 5, 6, 25)
                | bits(relative, 1, 4, 8)
                | bit(relative, 11, 7)
        }),
        elf::R_RISCV_JAL => word(bytes, &|instruction| {
            instruction & 0xfff
                | bit(relative, 20, 31)
                | bits(relative, 1, 10, 21)
                | bit(relative, 11, 20)
                | bits(relative, 12, 8, 12)
        }),
        elf::R_RISCV_CALL | elf::R_RISCV_CALL_PLT => {
            word(bytes, &|instruction| riscv_upper(instruction, relative));
            if let Some(next) = read_u32(bytes, place.saturating_add(4)) {
                write_u32(bytes, place.saturating_add(4), immediate(next, relative));
            }
        }
        elf::R_RISCV_PCREL_HI20 => word(bytes, &|instruction| riscv_upper(instruction, relative)),
        elf::R_RISCV_PCREL_LO12_I
        | elf::R_RISCV_PCREL_LO12_S
        | elf::R_RISCV_TLSDESC_LOAD_LO12
        | elf::R_RISCV_TLSDESC_ADD_LO12 => {
            // `value` is the address of the instruction with the high part.
            let target = high_parts.get(&value)?;
            let low = target.wrapping_sub(value);
            if r_type == elf::R_RISCV_PCREL_LO12_S {
                word(bytes, &|instruction| store(instruction, low));
            } else {
                word(bytes, &|instruction| immediate(instruction, low));
            }
        }
        elf::R_RISCV_HI20 => word(bytes, &|instruction| riscv_upper(instruction, value)),
        elf::R_RISCV_LO12_I => word(bytes, &|instruction| immediate(instruction, value)),
        elf::R_RISCV_LO12_S => word(bytes, &|instruction| store(instruction, value)),
        elf::R_RISCV_RVC_BRANCH => half(bytes, &|instruction| {
            let field = bit(relative, 8, 12)
                | bits(relative, 3, 2, 10)
                | bits(relative, 6, 2, 5)
                | bits(relative, 1, 2, 3)
                | bit(relative, 5, 2);
            instruction & 0xe383 | field as u16
        }),
        elf::R_RISCV_RVC_JUMP => half(bytes, &|instruction| {
            let field = bit(relative, 11, 12)
                | bit(relative, 4, 11)
                | bits(relative, 8, 2, 9)
                | bit(relative, 10, 8)
                | bit(relative, 6, 7)
                | bit(relative, 7, 6)
                | bits(relative, 1, 3, 3)
                | bit(relative, 5, 2);
            instruction & 0xe003 | field as u16
        }),
        elf::R_RISCV_64 => stored(bytes, 8, &|_| value),
        elf::R_RISCV_32 | elf::R_RISCV_SET32 => stored(bytes, 4, &|_| value),
        elf::R_RISCV_32_PCREL => stored(bytes, 4, &|_| relative),
        elf::R_RISCV_SET16 => stored(bytes, 2, &|_| value),
        elf::R_RISCV_SET8 => stored(bytes, 1, &|_| value),
        elf::R_RISCV_SET6 => stored(bytes, 1, &|held| held & 0xc0 | value & 0x3f),
        elf::R_RISCV_SUB6 => stored(bytes, 1, &|held| {
            held & 0xc0 | (held & 0x3f).wrapping_sub(value) & 0x3f
        }),
        elf::R_RISCV_ADD8 => stored(bytes, 1, &|held| held.wrapping_add(value)),
        elf::R_RISCV_ADD16 => stored(bytes, 2, &|held| held.wrapping_add(value)),
        elf::R_RISCV_ADD32 => stored(bytes, 4, &|held| held.wrapping_add(value)),
        elf::R_RISCV_ADD64 => stored(bytes, 8, &|held| held.wrapping_add(value)),
        elf::R_RISCV_SUB8 => stored(bytes, 1, &|held| held.wrapping_sub(value)),
        elf::R_RISCV_SUB16 => stored(bytes, 2, &|held| held.wrapping_sub(value)),
        elf::R_RISCV_SUB32 => stored(bytes, 4, &|held| held.wrapping_sub(value)),
        elf::R_RISCV_SUB64 => stored(bytes, 8, &|held| held.wrapping_sub(value)),
        // A number in base 128, which keeps the length it has.
        elf::R_RISCV_SET_ULEB128 | elf::R_RISCV_SUB_ULEB128 => {
            let field = bytes.get_mut(place..)?;
            let end = field.iter().position(|byte| byte & 0x80 == 0)?;
            let field = &mut field[..=end];
            let held = field
                .iter()
                .rev()
                .fold(0u64, |held, byte| held << 7 | u64::from(byte & 0x7f));
            let mut changed = if r_type == elf::R_RISCV_SET_ULEB128 {
                value
            } else {
                held.wrapping_sub(value)
            };
            for byte in field {
                *byte = *byte & 0x80 | (changed & 0x7f) as u8;
                changed >>= 7;
            }
        }
        _ => return None,
    }
    Some(())
}

/// Whether `file` is big-endian ARM code whose instructions are big-endian too
/// (`BE32`), with the mapping symbols that tell its instructions from its data.
pub(super) fn arm_be32(file: &ObjFile) -> bool {
    file.architecture() == object::Architecture::Arm
        && !file.is_little_endian()
        && matches!(file.flags(), object::FileFlags::Elf { e_flags, .. }
            if !e_flags.contains(object::elf::EF_ARM_BE8))
        && file.symbols().any(|symbol| mapping_mode(&symbol).is_some())
}

/// What a mapping symbol says follows it.
pub(super) fn mapping_mode(symbol: &object::Symbol<'_, '_>) -> Option<ArmMode> {
    match symbol.name().ok()?.split('.').next()? {
        "$a" => Some(ArmMode::Arm),
        "$t" => Some(ArmMode::Thumb),
        "$d" => Some(ArmMode::Data),
        _ => None,
    }
}

/// Turns the instructions of `BE32` code little-endian, as a linker does for
/// `BE8`: each ARM word and each Thumb halfword from a mapping symbol of its
/// mode to the next, data left as it is.
pub(super) fn arm_be32_to_be8(file: &ObjFile, bytes: &mut Cow<'_, [u8]>) {
    let mut modes: FxHashMap<SectionIndex, Vec<(u64, ArmMode)>> = FxHashMap::default();
    for symbol in file.symbols() {
        if let (Some(section), Some(mode)) = (symbol.section_index(), mapping_mode(&symbol)) {
            modes
                .entry(section)
                .or_default()
                .push((symbol.address(), mode));
        }
    }
    for section in file.sections() {
        if section.kind() != object::SectionKind::Text {
            continue;
        }
        let Some((start, size)) = section.file_range() else {
            continue;
        };
        let mut marks: Vec<(u64, ArmMode)> = modes
            .remove(&section.index())
            .unwrap_or_default()
            .into_iter()
            .filter_map(|(address, mode)| Some((address.checked_sub(section.address())?, mode)))
            .collect();
        marks.sort_by_key(|&(offset, _)| offset);
        for (position, &(from, mode)) in marks.iter().enumerate() {
            let unit = match mode {
                ArmMode::Arm => 4,
                ArmMode::Thumb => 2,
                ArmMode::Data => continue,
            };
            let to = marks
                .get(position + 1)
                .map_or(size, |&(next, _)| next)
                .min(size);
            let place = |offset: u64| usize::try_from(start.checked_add(offset)?).ok();
            let (Some(from), Some(to)) = (place(from), place(to)) else {
                continue;
            };
            let Some(code) = bytes.to_mut().get_mut(from..to) else {
                continue;
            };
            for chunk in code.chunks_exact_mut(unit) {
                chunk.reverse();
            }
        }
    }
}

/// Patches a word holding the distance from itself to the symbol, in all
/// its bits or in the low 31 of an exception index entry, or the 16-bit
/// immediate of a 32-bit ARM or Thumb MOVW or MOVT with half of the
/// symbol's address; the field holds the addend, signed. Returns the symbol's
/// address plus the addend, or None for a relocation left to `patch`.
fn patch_arm(
    bytes: &mut [u8],
    place: usize,
    pc: u64,
    symbol: u64,
    r_type: object::elf::RelocationType,
    big: bool,
) -> Option<u64> {
    use object::elf;
    // An exception table refers to a type by its distance, which a linker may take through
    // a table of addresses.
    if matches!(r_type, elf::R_ARM_REL32 | elf::R_ARM_TARGET2) {
        let Some(addend) = read_u32(bytes, place) else {
            return Some(symbol);
        };
        let value = symbol.wrapping_add_signed(i64::from(turned(addend, big) as i32));
        write_u32(bytes, place, turned(value.wrapping_sub(pc) as u32, big));
        return Some(value);
    }
    // The low 31 bits hold the distance, the top bit is kept.
    if r_type == elf::R_ARM_PREL31 {
        let Some(word) = read_u32(bytes, place) else {
            return Some(symbol);
        };
        let word = turned(word, big);
        let value = symbol.wrapping_add_signed(i64::from(((word << 1) as i32) >> 1));
        let distance = value.wrapping_sub(pc) as u32;
        let patched = word & 0x8000_0000 | distance & 0x7fff_ffff;
        write_u32(bytes, place, turned(patched, big));
        return Some(value);
    }
    let (thumb, high) = match r_type {
        elf::R_ARM_MOVW_ABS_NC => (false, false),
        elf::R_ARM_MOVT_ABS => (false, true),
        elf::R_ARM_THM_MOVW_ABS_NC => (true, false),
        elf::R_ARM_THM_MOVT_ABS => (true, true),
        _ => return None,
    };
    let Some(word) = read_u32(bytes, place) else {
        return Some(symbol);
    };
    let value = symbol.wrapping_add_signed(i64::from(half_of(word, thumb) as u16 as i16));
    let half = if high { value >> 16 } else { value } as u32 & 0xffff;
    write_u32(bytes, place, with_half(word, thumb, half));
    Some(value)
}

/// The 16-bit immediate of a MOVW or MOVT. A Thumb instruction is two halfwords, the first
/// in the low half of `word`.
fn half_of(word: u32, thumb: bool) -> u32 {
    if thumb {
        let (first, second) = (word & 0xffff, word >> 16);
        (first & 0xf) << 12 | (first >> 10 & 1) << 11 | (second >> 12 & 7) << 8 | second & 0xff
    } else {
        (word >> 16 & 0xf) << 12 | word & 0xfff
    }
}

fn with_half(word: u32, thumb: bool, half: u32) -> u32 {
    if thumb {
        let first = half >> 12 & 0xf | (half >> 11 & 1) << 10;
        let second = (half >> 8 & 7) << 12 | half & 0xff;
        word & !0x70ff_040f | first | second << 16
    } else {
        word & !0xf_0fff | (half >> 12 & 0xf) << 16 | half & 0xfff
    }
}

/// Adds `symbol` to the address a Thumb MOVW and the MOVT after it hold.
fn patch_move_pair(bytes: &mut [u8], place: usize, symbol: u64) -> Option<u64> {
    let next = place.checked_add(4)?;
    let (low, high) = (read_u32(bytes, place)?, read_u32(bytes, next)?);
    let value = (half_of(high, true) << 16 | half_of(low, true)).wrapping_add(symbol as u32);
    write_u32(bytes, place, with_half(low, true, value & 0xffff));
    write_u32(bytes, next, with_half(high, true, value >> 16));
    Some(value.into())
}

fn turned(value: u32, big: bool) -> u32 {
    if big { value.swap_bytes() } else { value }
}

/// Patches a big-endian 32-bit PowerPC field: a word, a half of an address,
/// or a branch's displacement.
fn patch_powerpc(
    bytes: &mut [u8],
    place: usize,
    pc: u64,
    value: u64,
    r_type: object::elf::RelocationType,
) -> Option<()> {
    use object::elf;
    let relative = value.wrapping_sub(pc) as u32;
    // A half of an address fills the 16-bit field the relocation is at.
    let half = match r_type {
        elf::R_PPC_ADDR16_LO => Some(value as u16),
        elf::R_PPC_ADDR16_HI => Some((value >> 16) as u16),
        elf::R_PPC_ADDR16_HA => Some((value.wrapping_add(0x8000) >> 16) as u16),
        elf::R_PPC_ADDR16 => Some(value as u16),
        elf::R_PPC_REL16 | elf::R_PPC_REL16_LO => Some(relative as u16),
        elf::R_PPC_REL16_HI => Some((relative >> 16) as u16),
        elf::R_PPC_REL16_HA => Some((relative.wrapping_add(0x8000) >> 16) as u16),
        _ => None,
    };
    if let Some(half) = half {
        return write_field(bytes, place, 2, true, u64::from(half));
    }
    let word = read_u32(bytes, place)?.swap_bytes();
    let patched = match r_type {
        elf::R_PPC_ADDR32 => value as u32,
        elf::R_PPC_REL32 => relative,
        elf::R_PPC_REL24 | elf::R_PPC_PLTREL24 | elf::R_PPC_LOCAL24PC => {
            word & !0x03ff_fffc | relative & 0x03ff_fffc
        }
        elf::R_PPC_ADDR24 => word & !0x03ff_fffc | value as u32 & 0x03ff_fffc,
        elf::R_PPC_REL14 | elf::R_PPC_REL14_BRTAKEN | elf::R_PPC_REL14_BRNTAKEN => {
            word & !0xfffc | relative & 0xfffc
        }
        _ => return None,
    };
    write_u32(bytes, place, patched.swap_bytes());
    Some(())
}

/// The TOC pointer a linker gives a 64-bit PowerPC object it links: 0x8000
/// past the start of its `.got`, or else of its `.toc`, or else of where
/// its sections are laid out.
pub(super) fn toc_base(file: &ObjFile, bases: &Bases) -> Option<u64> {
    if file.architecture() != object::Architecture::PowerPc64 || bases.sections.is_empty() {
        return None;
    }
    let placed = |name: &str| {
        file.section_by_name(name)
            .and_then(|section| bases.sections.get(&section.index()).copied())
    };
    let start = placed(".got")
        .or_else(|| placed(".toc"))
        .or_else(|| bases.sections.values().min().copied())?;
    start.checked_add(0x8000)
}

/// How far past a function's address a branch and link to it lands: the
/// local entry of a 64-bit PowerPC function, which its symbol gives, skips
/// the code that sets up the TOC pointer.
fn local_entry<'data>(symbol: &impl ObjectSymbol<'data>, relocation: &object::Relocation) -> u64 {
    let object::SymbolFlags::Elf { st_other, .. } = symbol.flags() else {
        return 0;
    };
    if relocation.flags()
        != (RelocationFlags::Elf {
            r_type: object::elf::R_PPC64_REL24,
        })
    {
        return 0;
    }
    match st_other.ppc64_local() {
        local @ 2..=6 => 1 << local,
        _ => 0,
    }
}

/// Where a relocated field lies: its place in the bytes, its address and
/// the byte order of its instruction or data.
#[derive(Clone, Copy)]
struct Fields {
    place: usize,
    pc: u64,
    big: bool,
}

fn patch_powerpc64(
    bytes: &mut [u8],
    fields: Fields,
    value: u64,
    toc: u64,
    r_type: object::elf::RelocationType,
) -> Option<()> {
    use object::elf;
    let Fields { place, pc, big } = fields;
    let turn32 = |word: u32| if big { word.swap_bytes() } else { word };
    let relative = value.wrapping_sub(pc);
    let doubleword = match r_type {
        elf::R_PPC64_ADDR64 => Some(value),
        elf::R_PPC64_REL64 => Some(relative),
        _ => None,
    };
    if let Some(doubleword) = doubleword {
        return write_field(bytes, place, 8, big, doubleword);
    }
    // A half of an address fills the 16-bit field the relocation is at,
    // keeping the low two bits of a DS form's field.
    let from_toc = value.wrapping_sub(toc);
    let high = |field: u64| field >> 16;
    let adjusted = |field: u64| field.wrapping_add(0x8000) >> 16;
    let half = match r_type {
        elf::R_PPC64_ADDR16_LO => Some((value, false)),
        elf::R_PPC64_ADDR16_LO_DS => Some((value, true)),
        elf::R_PPC64_ADDR16_HI => Some((high(value), false)),
        elf::R_PPC64_ADDR16_HA => Some((adjusted(value), false)),
        elf::R_PPC64_REL16_LO => Some((relative, false)),
        elf::R_PPC64_REL16_HI => Some((high(relative), false)),
        elf::R_PPC64_REL16_HA => Some((adjusted(relative), false)),
        elf::R_PPC64_TOC16 | elf::R_PPC64_TOC16_LO => Some((from_toc, false)),
        elf::R_PPC64_TOC16_DS | elf::R_PPC64_TOC16_LO_DS => Some((from_toc, true)),
        elf::R_PPC64_TOC16_HI => Some((high(from_toc), false)),
        elf::R_PPC64_TOC16_HA => Some((adjusted(from_toc), false)),
        _ => None,
    };
    if let Some((half, ds)) = half {
        let half = if ds {
            field(bytes, place, 2, !big)? & 0x3 | half & 0xfffc
        } else {
            half
        };
        return write_field(bytes, place, 2, big, half);
    }
    let word = turn32(read_u32(bytes, place)?);
    let patched = match r_type {
        elf::R_PPC64_ADDR32 => value as u32,
        elf::R_PPC64_REL32 => relative as u32,
        elf::R_PPC64_REL24 => word & !0x03ff_fffc | relative as u32 & 0x03ff_fffc,
        elf::R_PPC64_REL14 | elf::R_PPC64_REL14_BRTAKEN | elf::R_PPC64_REL14_BRNTAKEN => {
            word & !0xfffc | relative as u32 & 0xfffc
        }
        _ => return None,
    };
    write_u32(bytes, place, turn32(patched));
    Some(())
}

fn write_field(bytes: &mut [u8], place: usize, size: usize, big: bool, value: u64) -> Option<()> {
    let field = bytes.get_mut(place..place.checked_add(size)?)?;
    if big {
        field.copy_from_slice(&value.to_be_bytes()[8 - size..]);
    } else {
        field.copy_from_slice(&value.to_le_bytes()[..size]);
    }
    Some(())
}

/// A RISC-V `lui` or `auipc` with the upper part of `value`, to which the instruction after
/// it adds the signed lower one.
fn riscv_upper(instruction: u32, value: u64) -> u32 {
    instruction & 0xfff | value.wrapping_add(0x800) as u32 & 0xffff_f000
}

fn push_word(bytes: &mut Vec<u8>, value: u64, width: usize, big: bool) {
    let place = bytes.len();
    bytes.resize(place + width, 0);
    write_field(bytes, place, width, big, value);
}

/// The little-endian word at `place`.
fn read_u32(bytes: &[u8], place: usize) -> Option<u32> {
    field(bytes, place, 4, true).map(|word| word as u32)
}

fn write_u32(bytes: &mut [u8], place: usize, value: u32) {
    if let Some(field) = place
        .checked_add(4)
        .and_then(|end| bytes.get_mut(place..end))
    {
        field.copy_from_slice(&value.to_le_bytes());
    }
}

fn write_u64(bytes: &mut [u8], place: usize, value: u64) {
    if let Some(field) = place
        .checked_add(8)
        .and_then(|end| bytes.get_mut(place..end))
    {
        field.copy_from_slice(&value.to_le_bytes());
    }
}

pub(super) mod got;
mod macho32;
mod mips64;
pub(super) mod thread;

#[cfg(test)]
mod tests;

#[cfg(kani)]
mod proofs {
    #[kani::proof]
    #[kani::unwind(20)]
    fn relocation_words() {
        let mut bytes: [u8; 16] = kani::any();
        let original = bytes;
        let len: usize = kani::any();
        kani::assume(len <= bytes.len());
        let place: usize = kani::any();
        let value: u64 = kani::any();
        super::write_u64(&mut bytes[..len], place, value);
        if place <= len && len - place >= 8 {
            assert_eq!(super::field(&bytes[..len], place, 8, true), Some(value));
            for index in 0..bytes.len() {
                if index < place || index >= place + 8 {
                    assert_eq!(bytes[index], original[index]);
                }
            }
        } else {
            assert_eq!(super::field(&bytes[..len], place, 8, true), None);
            assert_eq!(bytes, original);
        }
        let value: u32 = kani::any();
        let original = bytes;
        super::write_u32(&mut bytes[..len], place, value);
        if place <= len && len - place >= 4 {
            assert_eq!(super::read_u32(&bytes[..len], place), Some(value));
            for index in 0..bytes.len() {
                if index < place || index >= place + 4 {
                    assert_eq!(bytes[index], original[index]);
                }
            }
        } else {
            assert_eq!(super::read_u32(&bytes[..len], place), None);
            assert_eq!(bytes, original);
        }
        kani::cover!(
            len == 16 && place == 12,
            "the last complete 32-bit word is written"
        );
        kani::cover!(
            place == usize::MAX,
            "an overflowing write offset is rejected"
        );
    }

    #[kani::proof]
    #[kani::unwind(10)]
    fn aarch64_relocation() {
        let instruction: u32 = kani::any();
        let pc: u64 = kani::any();
        let value: u64 = kani::any();
        let kind: u32 = kani::any();
        let mut bytes = instruction.to_le_bytes();
        let _ = super::patch_aarch64(&mut bytes, 0, pc, value, object::elf::RelocationType(kind));
        if kind == object::elf::R_AARCH64_CALL26.0 {
            let patched = u32::from_le_bytes(bytes);
            assert_eq!(patched & !0x03ff_ffff, instruction & !0x03ff_ffff);
            assert_eq!(
                patched & 0x03ff_ffff,
                (value.wrapping_sub(pc) >> 2) as u32 & 0x03ff_ffff
            );
            kani::cover!(value < pc, "a backward call is encoded");
            kani::cover!(
                value.wrapping_sub(pc) & 3 != 0,
                "an unaligned call target is checked"
            );
        }
    }
}
