use super::compressed_sections;
use object::elf;
use object::write::{Object, StandardSection};
use std::io::Write as _;

/// An ELF object whose `.debug_info` holds `data` as zlib.
fn compressed_debug_info(data: &[u8]) -> Vec<u8> {
    let mut encoder = flate2::write::ZlibEncoder::new(Vec::new(), flate2::Compression::best());
    encoder.write_all(data).expect("compress into a Vec");
    let mut contents = Vec::new();
    contents.extend_from_slice(&elf::ELFCOMPRESS_ZLIB.0.to_le_bytes());
    contents.extend_from_slice(&0u32.to_le_bytes());
    contents.extend_from_slice(&(data.len() as u64).to_le_bytes());
    contents.extend_from_slice(&1u64.to_le_bytes());
    contents.extend_from_slice(&encoder.finish().expect("finish zlib stream"));
    let mut object = Object::new(
        object::BinaryFormat::Elf,
        object::Architecture::X86_64,
        object::Endianness::Little,
    );
    let text = object.section_id(StandardSection::Text);
    object.append_section_data(text, &[0xc3], 1);
    let id = object.add_section(
        Vec::new(),
        b".debug_info".to_vec(),
        object::SectionKind::Debug,
    );
    object.section_mut(id).flags = object::SectionFlags::Elf {
        sh_type: elf::SHT_PROGBITS,
        sh_flags: elf::SHF_COMPRESSED,
    };
    object.append_section_data(id, &contents, 1);
    object.write().expect("write the ELF object")
}

#[test]
fn compressed_sections_read_as_their_uncompressed_bytes() {
    let data: Vec<u8> = (0..4096u32).map(|i| (i * 7 % 251) as u8).collect();
    let file = compressed_debug_info(&data);
    let sections = compressed_sections(&file);
    assert_eq!(sections[".debug_info"].data(&file), Some(&data[..]));
}
