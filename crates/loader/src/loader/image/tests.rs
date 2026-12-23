use super::super::Unread;
use super::compressed_sections;
use object::elf;
use object::write::{Object, StandardSection};
use std::io::Write as _;

/// An ELF object whose `.debug_info` holds `data` as zlib.
fn compressed_debug_info(data: &[u8]) -> Vec<u8> {
    let mut encoder = flate2::write::ZlibEncoder::new(Vec::new(), flate2::Compression::best());
    encoder.write_all(data).expect("compress into a Vec");
    let stream = encoder.finish().expect("finish zlib stream");
    let size = data.len() as u64;
    compressed(&[(".debug_info", elf::ELFCOMPRESS_ZLIB.0, size, &stream)])
}

/// An ELF object with sections stored compressed: the name, the format, the size claimed
/// and the stored bytes of each.
fn compressed(sections: &[(&str, u32, u64, &[u8])]) -> Vec<u8> {
    let mut object = Object::new(
        object::BinaryFormat::Elf,
        object::Architecture::X86_64,
        object::Endianness::Little,
    );
    let text = object.section_id(StandardSection::Text);
    object.append_section_data(text, &[0xc3], 1);
    for (name, format, size, stream) in sections {
        let mut contents = Vec::new();
        contents.extend(format.to_le_bytes());
        contents.extend(0u32.to_le_bytes());
        contents.extend(size.to_le_bytes());
        contents.extend(1u64.to_le_bytes());
        contents.extend(*stream);
        let name = name.as_bytes().to_vec();
        let id = object.add_section(Vec::new(), name, object::SectionKind::Debug);
        object.section_mut(id).flags = object::SectionFlags::Elf {
            sh_type: elf::SHT_PROGBITS,
            sh_flags: elf::SHF_COMPRESSED,
        };
        object.append_section_data(id, &contents, 1);
    }
    object.write().expect("write the ELF object")
}

#[test]
fn compressed_sections_read_as_their_uncompressed_bytes() {
    let data: Vec<u8> = (0..4096u32).map(|i| (i * 7 % 251) as u8).collect();
    let file = compressed_debug_info(&data);
    let mut unread = Unread::default();
    let sections = compressed_sections(&object::File::parse(&*file).unwrap(), &mut unread);
    assert_eq!(sections[".debug_info"].data(&file), Some(&data[..]));
    assert!(unread.is_empty());
}

#[test]
fn compressed_sections_have_a_limit_together() {
    let zstd = elf::ELFCOMPRESS_ZSTD.0;
    let stored = vec![0; 1 << 17];
    let file = compressed(&[
        (".debug_info", zstd, 3 << 30, &stored),
        (".debug_line", zstd, 2 << 30, &stored),
        (".debug_str", zstd, 1 << 20, &stored),
        (".debug_loc", zstd, 1 << 20, &[0; 4]),
    ]);
    let mut unread = Unread::default();
    let sections = compressed_sections(&object::File::parse(&*file).unwrap(), &mut unread);
    let mut names: Vec<_> = sections.keys().map(String::as_str).collect();
    names.sort_unstable();
    assert_eq!(names, [".debug_info", ".debug_str"]);
    let parts: Vec<_> = unread
        .parts()
        .map(|(part, count, _)| (part, count))
        .collect();
    assert_eq!(parts, [("compressed sections", 2)]);
}

#[test]
fn a_function_without_a_size_reaches_to_the_next_one_or_the_end_of_its_section() {
    use super::super::{Image, NameSource, upsert};
    let mut image = Image::from_code(vlk_base::target::Isa::X86_64, 0x1000, vec![0xc3; 0x400]);
    for (address, size) in [
        (0x1000, Some(0x10)),
        (0x1020, None),
        (0x1200, Some(0)),
        (0x5000, None),
    ] {
        upsert(
            &mut image.functions,
            address,
            None,
            size,
            NameSource::Symtab,
        );
    }
    for (address, expected) in [
        (0xfff, None),
        (0x100f, Some(0x1000)),
        (0x1010, None),
        (0x11ff, Some(0x1020)),
        (0x13ff, Some(0x1200)),
        (0x1400, None),
        (0x5000, Some(0x5000)),
        (0x5001, None),
    ] {
        let found = image.function_containing(address);
        assert_eq!(
            found.map(|function| function.addr),
            expected,
            "{address:#x}"
        );
    }
}
