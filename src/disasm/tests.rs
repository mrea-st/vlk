use rustc_hash::FxHashMap;

use crate::loader::Image;
use crate::target::Isa;

use super::{RawInstruction, Reference, ReferenceKind, comment, listing, quoted};

#[test]
fn resolves_i386_absolute_memory() {
    let mut i386 = Image::from_code(Isa::I386, 0x1000, vec![0xa1, 0x00, 0x20, 0x00, 0x00]);
    i386.data_symbols.insert(0x2000, "g_counter".to_owned());
    let lines = listing(&i386, 0x1000, 5, 1, &[]).expect("i386 listing");
    assert_eq!(lines[0].comment.as_deref(), Some("g_counter"));
}

#[test]
fn resolves_aarch64_adrp_add_pair() {
    let code: Vec<u8> = [0x90000000u32, 0x9100c000, 0xd65f03c0]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    let mut image = Image::from_code(Isa::AArch64, 0x1000, code);
    image.data_symbols.insert(0x1030, "g_counter".to_owned());
    let lines = listing(&image, 0x1000, 12, 3, &[]).expect("AArch64 listing");
    assert_eq!(lines[1].comment.as_deref(), Some("g_counter"));
}

#[test]
fn relocatable_operands_need_a_named_relocation() {
    let mut image = Image::from_code(Isa::X86_64, 0x1000, vec![0xe8, 0, 0, 0, 0]);
    image.relocatable = true;
    let lines = listing(&image, 0x1000, 5, 1, &[]).expect("relocatable listing");
    assert_eq!(lines[0].comment, None);

    image
        .relocation_symbols
        .insert(0x1001, "external_call".to_owned());
    let lines = listing(&image, 0x1000, 5, 1, &[]).expect("relocated listing");
    assert_eq!(lines[0].comment.as_deref(), Some("external_call"));

    let instruction = RawInstruction {
        addr: 0x1000,
        end: 0x1005,
        text: "call 0x1005".to_owned(),
        reference: Some(Reference {
            address: 0x1005,
            kind: ReferenceKind::Branch,
        }),
    };
    let literals = FxHashMap::from_iter([(0x1005, "placeholder".to_owned())]);
    assert_eq!(
        comment(&image, &instruction, &literals, &[]).as_deref(),
        Some("external_call")
    );
}

#[test]
fn string_comments_precede_symbols_and_are_escaped_and_truncated() {
    let image = Image::from_code(
        Isa::X86_64,
        0x1000,
        vec![0x48, 0x8d, 0x3d, 0xf9, 0x0f, 0x00, 0x00],
    );
    let instruction = RawInstruction {
        addr: 0x1000,
        end: 0x1007,
        text: "lea rdi, [rip + 0xff9]".to_owned(),
        reference: Some(Reference {
            address: 0x2000,
            kind: ReferenceKind::Memory,
        }),
    };
    let mut image = image;
    image.data_symbols.insert(0x2000, "g_name".to_owned());
    let literals = FxHashMap::from_iter([(0x2000, "a\"bc".to_owned())]);
    assert_eq!(
        comment(&image, &instruction, &literals, &[]).as_deref(),
        Some("\"a\\\"bc\"")
    );
    let number = FxHashMap::from_iter([(0x2000, "馚香香㾹".to_owned())]);
    assert_eq!(
        comment(&image, &instruction, &number, &[]).as_deref(),
        Some("g_name")
    );
    assert_eq!(quoted(&"x".repeat(50)), format!("\"{}…\"", "x".repeat(48)));
    let wide = FxHashMap::from_iter([(0x2000, "wide😀".to_owned())]);
    assert_eq!(
        comment(&image, &instruction, &wide, &[]).as_deref(),
        Some("\"wide😀\"")
    );
}

#[test]
fn uses_a_previously_decoded_string_at_the_referenced_address() {
    let image = Image::from_code(
        Isa::X86_64,
        0x1000,
        vec![0x48, 0x8d, 0x3d, 0xf9, 0x0f, 0x00, 0x00],
    );
    let decoded = crate::eval::emulation::DecodedString {
        addr: 0x2000,
        function: 0x1000,
        site: 0x1000,
        decoder: 0x1000,
        decoder_name: None,
        key: None,
        stack: false,
        encoding: "utf8",
        text: "decoded-name".to_owned(),
        evidence: Vec::new(),
        target: None,
    };
    let lines = listing(&image, 0x1000, 7, 1, &[decoded]).expect("listing with a decoded string");
    assert_eq!(lines[0].comment.as_deref(), Some("\"decoded-name\""));
}

#[test]
fn a_listing_goes_on_after_code_that_does_not_decode() {
    // Reserved words, each between two instructions that do nothing.
    let cases: [(Isa, &[u8], &[u8]); 5] = [
        (
            Isa::AArch64,
            &[0x1f, 0x20, 0x03, 0xd5],
            &[0xff, 0xff, 0xff, 0xff],
        ),
        (Isa::RiscV64, &[0x13, 0, 0, 0], &[0x7f, 0, 0, 0]),
        (Isa::RiscV64, &[0x01, 0], &[0, 0]),
        (Isa::Mips32, &[0, 0, 0, 0], &[0x28, 0, 0, 0]),
        (Isa::PowerPc, &[0x60, 0, 0, 0], &[0, 0, 0, 1]),
    ];
    for (isa, nop, reserved) in cases {
        let code = [nop, reserved, nop].concat();
        let image = Image::from_code(isa, 0x1000, code.clone());
        let lines = listing(&image, 0x1000, code.len() as u64, usize::MAX, &[]).unwrap();
        let addresses: Vec<u64> = lines.iter().map(|line| line.addr).collect();
        let second = 0x1000 + nop.len() as u64;
        assert_eq!(
            addresses,
            [0x1000, second, second + reserved.len() as u64],
            "{isa}: {lines:?}"
        );
        assert!(
            lines[1].instruction.starts_with("(undecodable"),
            "{isa}: {lines:?}"
        );
        assert_eq!(lines[0].instruction, lines[2].instruction, "{isa}");
    }
}

#[test]
fn an_arm_preview_ends_at_the_first_exit() {
    for (code, lines) in [
        // bx lr; the literal after it is no code.
        (vec![0xe3a0_0001u32, 0xe12f_ff1e, 0x0000_2000], 2),
        // bxeq lr; pop {pc}
        (vec![0x012f_ff1e, 0xe49d_f004, 0xe1a0_0000], 2),
        (vec![0xe92d_4000, 0xe8bd_8000, 0xe1a0_0000], 2),
        // b .
        (vec![0xeaff_fffe, 0xe1a0_0000], 1),
        // bl; nop
        (vec![0xebff_fffe, 0xe1a0_0000], 2),
    ] {
        let bytes: Vec<u8> = code.iter().flat_map(|word| word.to_le_bytes()).collect();
        let length = bytes.len() as u64;
        let image = Image::from_code(Isa::Arm32, 0x1000, bytes);
        let preview = super::preview(&image, 0x1000, length, usize::MAX);
        assert_eq!(preview.len(), lines, "{preview:#?}");
    }
}
