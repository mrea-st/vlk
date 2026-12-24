//! Function extents from the unwind tables. The state a frame description
//! starts in tells a function entry, where only the return address is saved,
//! from a fragment split off a function, such as its cold part.

pub(crate) mod ehabi;
pub(crate) mod lsda;
mod macho;
mod pe;
pub use lsda::Region;

use gimli::{
    BaseAddresses, CfaRule, CieOrFde, DebugFrame, EhFrame, FrameDescriptionEntry, Register,
    RunTimeEndian, UnwindContext, UnwindSection,
};

use crate::loader::Image;
use vlk_base::target::Isa;

/// One frame description: the code it covers and whether that code starts
/// a function, or continues one inside its frame.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Frame {
    pub start: u64,
    pub size: u64,
    pub kind: FrameKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameKind {
    /// Only the return address is saved: a function starts here.
    Entry,
    /// The frame is already set up: code split off a function.
    Fragment,
    /// A frame address computed by an expression, as for linkage stubs.
    Other,
}

pub(super) struct Architecture {
    pub(super) stack: Register,
    return_address: Register,
    pub(super) entry_offset: i64,
}

impl Architecture {
    /// Whether the frame address `cfa` leaves the stack pointer where it is on entry.
    fn at_entry(&self, cfa: (Register, i64)) -> bool {
        cfa == (self.stack, self.entry_offset)
    }
}

pub(super) fn architecture(isa: Isa) -> Option<Architecture> {
    let (stack, return_address, entry_offset) = match isa {
        Isa::I386 => (Register(4), Register(8), 4),
        Isa::X86_64 => (Register(7), Register(16), 8),
        Isa::AArch64 => (Register(31), Register(30), 0),
        Isa::RiscV32 | Isa::RiscV64 => (Register(2), Register(1), 0),
        Isa::Mips32 | Isa::Mips64 => (Register(29), Register(31), 0),
        Isa::PowerPc | Isa::PowerPc64 => (Register(1), Register(65), 0),
        Isa::Arm32 => (Register(13), Register(14), 0),
        Isa::Wasm32 | Isa::Unsupported => return None,
    };
    Some(Architecture {
        stack,
        return_address,
        entry_offset,
    })
}

/// The register of the debug information that `register` of the `.eh_frame` section names:
/// that of a 32-bit x86 Mach-O file has the numbers of esp and ebp the other way round.
fn eh_frame_register(image: &Image, register: Register) -> Register {
    let swapped = image.isa == Isa::I386 && image.format == vlk_base::target::Format::MachO;
    match register {
        Register(4) if swapped => Register(5),
        Register(5) if swapped => Register(4),
        _ => register,
    }
}

type Slice<'data> = gimli::EndianSlice<'data, RunTimeEndian>;

fn eh_frame_and_bases(image: &Image) -> Option<(EhFrame<Slice<'_>>, BaseAddresses)> {
    let section = image
        .sections
        .iter()
        .find(|section| matches!(section.name.as_str(), ".eh_frame" | "__eh_frame"))?;
    let bytes = image.section_data(&section.name)?;
    let mut eh_frame = EhFrame::new(bytes, super::dwarf::order(image));
    eh_frame.set_address_size(vlk_arch::arch::pointer_bytes(image.isa));
    let bases = BaseAddresses::default().set_eh_frame(section.vaddr);
    Some((eh_frame, bases))
}

/// The frame descriptions of a table, as far as it can be read. Each runs the program of
/// the common entry it names again, whose bytes `left` pays for.
fn descriptions<'table, 'data: 'table, S: UnwindSection<Slice<'data>>>(
    section: &'table S,
    bases: &'table BaseAddresses,
    left: &'table mut lsda::Rows,
) -> impl Iterator<Item = FrameDescriptionEntry<Slice<'data>>> {
    let mut entries = section.entries(bases);
    let mut common = rustc_hash::FxHashMap::default();
    std::iter::from_fn(move || {
        loop {
            let CieOrFde::Fde(partial) = entries.next().ok()?? else {
                continue;
            };
            let parsed = partial.parse(|section, bases, offset| {
                common
                    .entry(gimli::UnwindOffset::into(offset))
                    .or_insert_with(|| section.cie_from_offset(bases, offset))
                    .clone()
            });
            if let Ok(fde) = parsed {
                left.take(fde.cie().entry_len())?;
                return Some(fde);
            }
        }
    })
}

pub fn frames(image: &Image) -> Vec<Frame> {
    if image.format == vlk_base::target::Format::Pe {
        return pe::frames(image);
    }
    let Some((eh_frame, bases)) = eh_frame_and_bases(image) else {
        return Vec::new();
    };
    let Some(Architecture {
        stack,
        return_address,
        entry_offset,
    }) = architecture(image.isa)
    else {
        return Vec::new();
    };
    let mut context = Box::new(UnwindContext::new());
    let mut frames = Vec::new();
    for fde in descriptions(&eh_frame, &bases, &mut lsda::Rows::of(image)) {
        if fde.len() == 0 {
            continue;
        }
        let kind = match fde.rows(&eh_frame, &bases, &mut context) {
            Ok(mut rows) => match rows.next_row() {
                Ok(Some(row)) => match row.cfa() {
                    CfaRule::RegisterAndOffset { register, offset }
                        if eh_frame_register(image, *register) == stack
                            && *offset == entry_offset
                            && row.registers().all(|(register, _)| {
                                *register == return_address || register.0 > 32
                            }) =>
                    {
                        FrameKind::Entry
                    }
                    CfaRule::RegisterAndOffset { .. } => FrameKind::Fragment,
                    CfaRule::Expression(_) => FrameKind::Other,
                },
                _ => FrameKind::Other,
            },
            Err(_) => FrameKind::Other,
        };
        frames.push(Frame {
            start: fde.initial_address(),
            size: fde.len(),
            kind,
        });
    }
    frames.sort_by_key(|frame| frame.start);
    frames.dedup_by_key(|frame| frame.start);
    frames
}

/// A stretch of code over which the unwind table holds the stack at one
/// height relative to the function's entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct StackRow {
    pub start: u64,
    pub end: u64,
    /// The stack pointer is where it was on entry: only the return address
    /// is on the stack, as at the first instruction.
    pub at_entry: bool,
    pub cfa: (Register, i64),
    /// The bytes of arguments pushed for a call here, which unwinding takes
    /// off the stack before it enters a landing pad.
    pub args_size: u64,
}

/// Every row of every frame description, by address: those the program is unwound by, and
/// those of the debug information for code the former leave out. A frame address kept in
/// another register than the stack pointer means a frame is set up.
pub(crate) fn stack_rows(image: &Image) -> Vec<StackRow> {
    let Some(architecture) = architecture(image.isa) else {
        return Vec::new();
    };
    let mut rows = eh_frame_and_bases(image).map_or_else(Vec::new, |(eh_frame, bases)| {
        let mut left = lsda::Rows::of(image);
        let mut rows = section_rows(&eh_frame, &bases, &architecture, &mut left);
        for row in &mut rows {
            row.cfa.0 = eh_frame_register(image, row.cfa.0);
            row.at_entry = architecture.at_entry(row.cfa);
        }
        rows
    });
    let debug = super::dwarf::section(image, gimli::SectionId::DebugFrame);
    let mut debug_frame = DebugFrame::new(debug, super::dwarf::order(image));
    debug_frame.set_address_size(vlk_arch::arch::pointer_bytes(image.isa));
    // The section may be compressed in the file.
    let mut left = lsda::Rows::new((image.bytes.len() + 2 * debug.len()).max(1 << 16));
    let bases = BaseAddresses::default();
    let mut others = section_rows(&debug_frame, &bases, &architecture, &mut left);
    others.retain(|row| {
        let next = rows.partition_point(|known| known.start < row.end);
        next == 0 || rows[next - 1].end <= row.start
    });
    rows.append(&mut others);
    rows.sort_by_key(|row| row.start);
    rows
}

fn section_rows<'data, S: UnwindSection<Slice<'data>>>(
    section: &S,
    bases: &BaseAddresses,
    architecture: &Architecture,
    left: &mut lsda::Rows,
) -> Vec<StackRow> {
    let mut context = Box::new(UnwindContext::new());
    let mut rows = Vec::new();
    for fde in descriptions(section, bases, left) {
        let Ok(mut unwind_rows) = fde.rows(section, bases, &mut context) else {
            continue;
        };
        while let Ok(Some(row)) = unwind_rows.next_row() {
            let CfaRule::RegisterAndOffset { register, offset } = row.cfa() else {
                continue;
            };
            let cfa = (*register, *offset);
            rows.push(StackRow {
                start: row.start_address(),
                end: row.end_address(),
                at_entry: architecture.at_entry(cfa),
                cfa,
                args_size: row.saved_args_size(),
            });
        }
    }
    rows.sort_by_key(|row| row.start);
    rows
}

pub(crate) fn exception_regions(image: &Image, rows: &mut lsda::Rows) -> Vec<Region> {
    let mut regions = macho::regions(image, rows);
    regions.extend(ehabi::regions(image, rows));
    if let Some((eh_frame, bases)) = eh_frame_and_bases(image) {
        let mut left = lsda::Rows::of(image);
        for fde in descriptions(&eh_frame, &bases, &mut left) {
            let Some(gimli::Pointer::Direct(lsda)) = fde.lsda() else {
                continue;
            };
            regions.extend(lsda::read(image, lsda, fde.initial_address(), rows));
        }
        rows.exceeded |= left.exceeded;
    }
    regions.sort_by_key(|region| {
        (
            region.function,
            region.start,
            region.end,
            region.landing_pad,
        )
    });
    regions.dedup_by_key(|region| {
        (
            region.function,
            region.start,
            region.end,
            region.landing_pad,
        )
    });
    regions
}

#[cfg(test)]
mod tests {
    #[test]
    fn the_table_has_the_stack_as_on_entry_only_outside_the_frame() {
        use gimli::Register;
        use vlk_base::target::Isa;

        for (isa, expected) in [
            (Isa::I386, (4, 8, 4)),
            (Isa::X86_64, (7, 16, 8)),
            (Isa::AArch64, (31, 30, 0)),
            (Isa::Arm32, (13, 14, 0)),
        ] {
            let facts = super::architecture(isa).expect("supported unwind architecture");
            assert_eq!(
                (facts.stack, facts.return_address, facts.entry_offset),
                (Register(expected.0), Register(expected.1), expected.2)
            );
        }
        assert!(super::architecture(Isa::Unsupported).is_none());
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/fixtures/cold_gcc");
        let image = crate::loader::load_file(&path).expect("loads");
        // lookup: pushes three registers and reserves 0x50 bytes, and pops
        // them all before its return at 0x12fc.
        assert_eq!(image.stack_at_entry(0x1290), Some(true));
        assert_eq!(image.stack_at_entry(0x12dd), Some(false));
        assert_eq!(image.stack_at_entry(0x12fa), Some(false));
        assert_eq!(image.stack_at_entry(0x12fc), Some(true));
        assert_eq!(image.stack_at_entry(0), None);
    }

    #[test]
    fn the_table_of_a_32_bit_mach_o_file_has_esp_and_ebp_the_other_way_round() {
        // Return address in eip, and the frame address `register` + 4 on entry; the
        // frame description covers 16 bytes at 0x1000.
        let image = |register: u8, format| {
            let word = u32::to_le_bytes;
            let cie = [
                &word(0)[..],
                &[1, 0, 1, 0x7c, 8, 0x0c, register, 4, 0x88, 1, 0, 0],
            ]
            .concat();
            let mut table = [&word(cie.len() as u32)[..], &cie].concat();
            let fde = [word(table.len() as u32 + 4), word(0x1000), word(16)].concat();
            table.extend(word(fde.len() as u32));
            table.extend(fde);
            table.extend(word(0));
            let bytes = [&[0; 16][..], &table].concat();
            let mut image = crate::loader::Image::from_code(super::Isa::I386, 0x1000, bytes);
            image.byte_order = Some(object::Endianness::Little);
            image.format = format;
            image.sections.push(crate::loader::Section {
                name: "__eh_frame".to_owned(),
                vaddr: 0x2000,
                size: table.len() as u64,
                file_offset: Some(16),
                file_size: table.len() as u64,
                executable: false,
                loaded: true,
                read_only: true,
            });
            image
        };
        use super::FrameKind::{Entry, Fragment};
        use vlk_base::target::Format::{Elf, MachO};
        for (register, format, kind) in [
            (5, MachO, Entry),
            (4, MachO, Fragment),
            (4, Elf, Entry),
            (5, Elf, Fragment),
        ] {
            let image = image(register, format);
            let frames = super::frames(&image);
            assert_eq!(frames.len(), 1);
            assert_eq!(frames[0].kind, kind, "{register} {format:?}");
            let rows = super::stack_rows(&image);
            assert_eq!(rows[0].at_entry, kind == Entry, "{register} {format:?}");
        }
    }

    /// A 32-bit MIPS image of `order` whose code at 0x1000 one frame
    /// description in its `.eh_frame` covers, written in `table_order`.
    fn mips_image(
        order: object::Endianness,
        table_order: object::Endianness,
    ) -> crate::loader::Image {
        let word = |value: u32| match table_order {
            object::Endianness::Little => value.to_le_bytes(),
            object::Endianness::Big => value.to_be_bytes(),
        };
        // Version 1, no augmentation, code alignment 1, data alignment -4,
        // return address in $ra, and the frame address $sp on entry.
        let cie_body = [&word(0)[..], &[1, 0, 1, 0x7c, 31, 0x0c, 29, 0, 0, 0, 0, 0]].concat();
        let mut table = [&word(cie_body.len() as u32)[..], &cie_body].concat();
        let fde_at = table.len() as u32;
        let fde_body = [word(fde_at + 4), word(0x1000), word(16)].concat();
        table.extend(word(fde_body.len() as u32));
        table.extend(fde_body);
        table.extend(word(0));
        let mut bytes = vec![0; 16];
        bytes.extend(&table);
        let mut image =
            crate::loader::Image::from_code(vlk_base::target::Isa::Mips32, 0x1000, bytes);
        image.byte_order = Some(order);
        image.sections.push(crate::loader::Section {
            name: ".eh_frame".to_owned(),
            vaddr: 0x2000,
            size: table.len() as u64,
            file_offset: Some(16),
            file_size: table.len() as u64,
            executable: false,
            loaded: true,
            read_only: true,
        });
        image
    }

    #[test]
    fn the_unwind_table_is_read_in_the_byte_order_of_the_image() {
        use object::Endianness::{Big, Little};

        for order in [Little, Big] {
            let image = mips_image(order, order);
            assert_eq!(
                super::frames(&image),
                [super::Frame {
                    start: 0x1000,
                    size: 16,
                    kind: super::FrameKind::Entry,
                }],
                "{order:?}"
            );
            // The words of the exception tables the frame descriptions
            // point to are read in the same order.
            assert_eq!(
                crate::loader::image_reads::word(&image, 0x1010, 4),
                Some(16),
                "{order:?}"
            );
            let other = if order == Big { Little } else { Big };
            assert!(
                super::frames(&mips_image(order, other)).is_empty(),
                "{order:?}"
            );
        }
    }

    #[test]
    fn descriptions_run_a_common_entry_no_more_often_than_the_file_allows() {
        // A common entry of 2000 bytes, nearly all of which do nothing.
        let mut table = 2000u32.to_le_bytes().to_vec();
        table.extend([0, 0, 0, 0, 1, 0, 1, 0x78, 16, 0x0c, 7, 8]);
        table.resize(2004, 0);
        for index in 0..100u64 {
            let at = table.len() as u32;
            table.extend(20u32.to_le_bytes());
            table.extend((at + 4).to_le_bytes());
            table.extend((0x1000 + index).to_le_bytes());
            table.extend(1u64.to_le_bytes());
        }
        table.extend(0u32.to_le_bytes());
        let mut bytes = vec![0; 128];
        bytes.extend(&table);
        let mut image =
            crate::loader::Image::from_code(vlk_base::target::Isa::X86_64, 0x1000, bytes);
        image.sections.push(crate::loader::Section {
            name: ".eh_frame".to_owned(),
            vaddr: 0x8000,
            size: table.len() as u64,
            file_offset: Some(128),
            file_size: table.len() as u64,
            executable: false,
            loaded: true,
            read_only: true,
        });
        assert_eq!(super::frames(&image).len(), (1 << 16) / 2000);
        let mut rows = super::lsda::Rows::of(&image);
        super::exception_regions(&image, &mut rows);
        assert!(rows.exceeded);
    }

    #[test]
    fn calls_push_the_arguments_the_table_records_for_them() {
        // Version 1, no augmentation, code alignment 1, data alignment -8, return
        // address in r16, and the frame address rsp + 8 on entry.
        let cie_body = [&0u32.to_le_bytes()[..], &[1, 0, 1, 0x78, 16, 0x0c, 7, 8]].concat();
        let mut table = [&(cie_body.len() as u32).to_le_bytes()[..], &cie_body].concat();
        let fde_at = table.len() as u32;
        // Sixteen bytes of arguments pushed from 0x1004, none again from 0x1008.
        let fde_body = [
            &(fde_at + 4).to_le_bytes()[..],
            &0x1000u64.to_le_bytes(),
            &0x20u64.to_le_bytes(),
            &[0x44, 0x2e, 16, 0x44, 0x2e, 0, 0, 0],
        ]
        .concat();
        table.extend((fde_body.len() as u32).to_le_bytes());
        table.extend(fde_body);
        table.extend(0u32.to_le_bytes());
        let mut bytes = vec![0; 16];
        bytes.extend(&table);
        let mut image =
            crate::loader::Image::from_code(vlk_base::target::Isa::X86_64, 0x1000, bytes);
        image.sections.push(crate::loader::Section {
            name: ".eh_frame".to_owned(),
            vaddr: 0x2000,
            size: table.len() as u64,
            file_offset: Some(16),
            file_size: table.len() as u64,
            executable: false,
            loaded: true,
            read_only: true,
        });
        for (pc, pushed) in [
            (0x1000, 0),
            (0x1004, 16),
            (0x1007, 16),
            (0x1008, 0),
            (0x1020, 0),
        ] {
            assert_eq!(image.arguments_pushed_at(pc), pushed, "{pc:#x}");
        }
    }
}
