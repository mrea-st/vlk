//! Writes the memory of an unpacked Linux program as an ELF file: one load
//! segment for each mapped region, at the addresses it had while it ran.
//! The values in memory are relocated already, so the file is `ET_EXEC` even
//! when the input is position independent.

use std::collections::BTreeSet;

use object::Endianness;
use object::elf;
use object::write::elf::{FileHeader, ProgramHeader, SectionHeader, Sym, Writer};

use vlk_base::error::{Error, Result};
use vlk_base::target::Isa;
use vlk_loader::loader::{Image, Section};

use super::{MAX_MEMORY_LIMIT, PAGE_SIZE, apply_changes};

fn failed<T>(message: impl Into<String>) -> Result<T> {
    Err(Error::Emulation(message.into()))
}

pub(super) fn machine(isa: Isa) -> Result<elf::Machine> {
    match isa {
        Isa::X86_64 => Ok(elf::EM_X86_64),
        Isa::I386 => Ok(elf::EM_386),
        Isa::AArch64 => Ok(elf::EM_AARCH64),
        _ => failed(format!("unsupported ELF architecture: {isa}")),
    }
}

/// A region of memory and where the file holds it.
struct Segment {
    name: String,
    address: u64,
    size: u64,
    offset: u64,
    writable: bool,
    executable: bool,
}

pub(super) fn rebuild(
    image: &Image,
    changes: &[crate::emulation::MemoryChange],
    entry: u64,
    extra_segments: &[Section],
    limit: usize,
) -> Result<Vec<u8>> {
    let machine = machine(image.isa)?;
    let is_64 = image.isa != Isa::I386;
    let regions = mapped_regions(image, extra_segments, limit)?;
    let mut output = Vec::new();
    let mut writer = Writer::new(Endianness::Little, is_64, &mut output);

    let first = &regions[0];
    let headers_page = first
        .vaddr
        .checked_sub(first.vaddr % PAGE_SIZE + PAGE_SIZE)
        .map(|address| Segment {
            name: ".headers".to_owned(),
            address,
            size: PAGE_SIZE,
            offset: 0,
            writable: false,
            executable: false,
        });
    let count = regions.len() + usize::from(headers_page.is_some());
    writer.reserve_file_header();
    writer.reserve_program_headers(count as u32);
    let headers_end = writer.reserved_len();
    if headers_end > headers_page.as_ref().map_or(first.size, |page| page.size) {
        return failed("first mapped region is too small for the ELF program headers");
    }
    let (segments, contents) = place(image, headers_page, &regions, changes, limit)?;
    writer.reserve_until(contents.len() as u64);

    let symbols = symbols(image);
    let names: Vec<_> = segments
        .iter()
        .map(|segment| writer.add_section_name(segment.name.as_bytes()))
        .collect();
    for _ in &segments {
        writer.reserve_section_index();
    }
    writer.reserve_null_symbol_index();
    let strings: Vec<_> = symbols
        .iter()
        .map(|(_, _, _, name)| {
            writer.reserve_symbol_index(None);
            writer.add_string(name.as_bytes())
        })
        .collect();
    writer.reserve_symtab_section_index();
    writer.reserve_strtab_section_index();
    writer.reserve_shstrtab_section_index();
    writer.reserve_symtab();
    writer.reserve_strtab().map_err(unwritable)?;
    writer.reserve_shstrtab().map_err(unwritable)?;
    writer.reserve_section_headers();
    if writer.reserved_len() > (limit as u64).saturating_add(PAGE_SIZE) {
        return failed("ELF output exceeds the unpacking memory limit");
    }

    writer
        .write_file_header(&FileHeader {
            os_abi: elf::ELFOSABI_NONE,
            abi_version: 0,
            e_type: elf::ET_EXEC,
            e_machine: machine,
            e_entry: entry,
            e_flags: elf::FileFlags(0),
        })
        .map_err(unwritable)?;
    writer.write_align_program_headers();
    for segment in &segments {
        let mut flags = elf::PF_R;
        if segment.writable {
            flags |= elf::PF_W;
        }
        if segment.executable {
            flags |= elf::PF_X;
        }
        writer.write_program_header(&ProgramHeader {
            p_type: elf::PT_LOAD,
            p_flags: flags,
            p_offset: segment.offset,
            p_vaddr: segment.address,
            p_paddr: segment.address,
            p_filesz: segment.size,
            p_memsz: segment.size,
            p_align: PAGE_SIZE,
        });
    }
    writer.write(&contents[headers_end as usize..]);

    writer.write_null_symbol();
    for ((address, size, kind, _), name) in symbols.iter().zip(strings) {
        writer.write_symbol(&Sym {
            section: None,
            st_name: writer.string_offset(Some(name)),
            st_info: elf::SymbolInfo::new(elf::STB_GLOBAL, *kind),
            st_other: elf::SymbolOther(0),
            st_shndx: elf::SHN_ABS,
            st_value: *address,
            st_size: *size,
        });
    }
    writer.write_strtab();
    writer.write_shstrtab();
    writer.write_null_section_header();
    for (segment, name) in segments.iter().zip(names) {
        let mut flags = elf::SHF_ALLOC;
        if segment.writable {
            flags |= elf::SHF_WRITE;
        }
        if segment.executable {
            flags |= elf::SHF_EXECINSTR;
        }
        writer.write_section_header(&SectionHeader {
            sh_name: writer.section_name_offset(Some(name)),
            sh_type: elf::SHT_PROGBITS,
            sh_flags: flags,
            sh_addr: segment.address,
            sh_offset: segment.offset,
            sh_size: segment.size,
            sh_addralign: PAGE_SIZE,
            ..SectionHeader::default()
        });
    }
    writer.write_symtab_section_header(1);
    writer.write_strtab_section_header();
    writer.write_shstrtab_section_header();
    Ok(output)
}

fn unwritable(error: object::write::Error) -> Error {
    Error::Emulation(format!("cannot write the ELF file: {error}"))
}

/// The nonempty mapped regions of the image and the extra ones, by
/// address, when they fit the memory limit.
fn mapped_regions(image: &Image, extra_segments: &[Section], limit: usize) -> Result<Vec<Section>> {
    let mut regions: Vec<Section> = image
        .load_segments
        .iter()
        .filter(|section| section.loaded && section.size != 0)
        .cloned()
        .collect();
    if regions.is_empty() {
        return failed("ELF image has no nonempty mapped load regions");
    }
    regions.extend_from_slice(extra_segments);
    regions.sort_by_key(|section| section.vaddr);
    // One more header is written for the page of the headers.
    if regions.len() >= usize::from(elf::PN_XNUM) - 1 {
        return failed("ELF has too many mapped regions");
    }
    let total = regions
        .iter()
        .try_fold(0u64, |total, section| total.checked_add(section.size));
    if total.is_none_or(|total| total > limit.min(MAX_MEMORY_LIMIT) as u64) {
        return failed(format!(
            "mapped image exceeds the {limit}-byte unpacking memory limit"
        ));
    }
    Ok(regions)
}

/// Lays the regions out from the start of the file with the bytes memory held
/// at the end of the run. An offset and its address have the same place in a
/// page, as mapping the file needs.
fn place(
    image: &Image,
    headers_page: Option<Segment>,
    regions: &[Section],
    changes: &[crate::emulation::MemoryChange],
    limit: usize,
) -> Result<(Vec<Segment>, Vec<u8>)> {
    let mut contents = vec![0u8; headers_page.as_ref().map_or(0, |page| page.size as usize)];
    let mut segments = Vec::from_iter(headers_page);
    let mut placed = Vec::with_capacity(regions.len());
    for (index, region) in regions.iter().enumerate() {
        let offset = contents.len().next_multiple_of(PAGE_SIZE as usize)
            + (region.vaddr % PAGE_SIZE) as usize;
        if offset as u64 + region.size > (limit as u64).saturating_add(PAGE_SIZE) {
            return failed("ELF output exceeds the unpacking memory limit");
        }
        contents.resize(offset + region.size as usize, 0);
        if let Some(file_offset) = region.file_offset {
            let Some(bytes) = image.read(file_offset, region.file_size.min(region.size)) else {
                return failed(format!(
                    "mapped region at 0x{:x} has unavailable input bytes",
                    region.vaddr
                ));
            };
            contents[offset..offset + bytes.len()].copy_from_slice(bytes);
        }
        placed.push((region.vaddr, region.size, offset));
        let kind = match (region.executable, region.read_only) {
            (true, _) => "text",
            (false, false) => "data",
            (false, true) => "rodata",
        };
        segments.push(Segment {
            name: format!(".{kind}{index}"),
            address: region.vaddr,
            size: region.size,
            offset: offset as u64,
            writable: !region.read_only,
            executable: region.executable,
        });
    }
    apply_changes(&mut contents, &placed, changes);
    Ok((segments, contents))
}

/// Address, size, type and name of each function and object of the image.
fn symbols(image: &Image) -> BTreeSet<(u64, u64, elf::SymbolType, &str)> {
    let functions = image.functions.values().flat_map(|function| {
        let names = function.name.iter().chain(&function.aliases);
        names.map(|name| {
            let size = function.size.unwrap_or(0);
            (function.addr, size, elf::STT_FUNC, name.as_str())
        })
    });
    let objects = image
        .data_symbols
        .iter()
        .map(|(address, name)| (*address, 0, elf::STT_OBJECT, name.as_str()));
    functions
        .chain(objects)
        .filter(|(_, _, _, name)| !name.is_empty() && !name.contains('\0'))
        .collect()
}
