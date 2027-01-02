use super::{aarch64, scan, x86};
use vlk_base::target::{Format, Isa};
use vlk_loader::loader::discover::{self, Decode, Reference, Scan};
use vlk_loader::loader::{Image, NameSource};

fn decoder(isa: Isa) -> &'static dyn Decode {
    scan(isa).and_then(Scan::decoder).expect("decoder")
}

fn direct_calls(image: &mut Image) {
    discover::direct_calls(image, decoder(image.isa));
}

fn refine_sizes(image: &mut Image) {
    discover::refine_sizes(image, decoder(image.isa));
}

fn drop_scanned_starts(image: &mut Image, starts: &rustc_hash::FxHashSet<u64>) -> bool {
    image.drop_scanned_starts(starts, scan(image.isa))
}

#[test]
fn call_discovery_follows_section_mappings() {
    use vlk_base::target::Isa;
    use vlk_loader::loader::{Image, NameSource};

    for isa in [Isa::I386, Isa::X86_64] {
        for overlapping in [false, true] {
            let mut code = vec![0xcc; 37];
            code[..5].copy_from_slice(&[0xb8, 1, 0, 0, 0]);
            code[5..10].copy_from_slice(&[0xe8, if overlapping { 0x12 } else { 6 }, 0, 0, 0]);
            code[10..15].copy_from_slice(&[0xe8, 9, 0, 0, 0]);
            for offset in [15, 16, 24, 28] {
                code[offset] = 0xc3;
            }
            code[32..37].copy_from_slice(&[0xe8, 6, 0, 0, 0]);
            let mut image = Image::from_code(isa, 0x1000, code);
            let first = &mut image.sections[0];
            first.size = if overlapping { 32 } else { 5 };
            first.file_size = first.size;
            let mut second = first.clone();
            second.vaddr = 0x1005;
            second.size = if overlapping { 5 } else { 27 };
            second.file_size = second.size;
            second.file_offset = Some(if overlapping { 32 } else { 5 });
            image.sections.push(second);
            vlk_loader::loader::upsert(
                &mut image.functions,
                0x1000,
                Some("caller".to_owned()),
                Some(32),
                NameSource::Symtab,
            );
            direct_calls(&mut image);
            let addresses: Vec<u64> = image.functions.keys().copied().collect();
            assert_eq!(
                addresses,
                vec![0x1000, 0x1010, 0x1018],
                "{isa:?}, overlapping={overlapping}"
            );
        }
    }
}

#[test]
fn call_discovery_reads_available_instructions_in_truncated_sections() {
    use vlk_base::target::Isa;
    use vlk_loader::loader::{Image, NameSource};

    for isa in [Isa::I386, Isa::X86_64] {
        let mut code = vec![0xcc; 32];
        code[..5].copy_from_slice(&[0xb8, 1, 0, 0, 0]);
        code[5..10].copy_from_slice(&[0xe8, 6, 0, 0, 0]);
        code[10] = 0xc3;
        code[16] = 0xc3;
        let mut image = Image::from_code(isa, 0x1000, code);
        image.sections[0].file_size = 64;
        vlk_loader::loader::upsert(
            &mut image.functions,
            0x1000,
            Some("caller".to_owned()),
            Some(32),
            NameSource::Symtab,
        );
        direct_calls(&mut image);
        let addresses: Vec<u64> = image.functions.keys().copied().collect();
        assert_eq!(addresses, vec![0x1000, 0x1010], "{isa:?}");
    }
}

#[test]
fn size_estimation_preserves_shared_entries_after_scanned_starts_are_removed() {
    use vlk_base::target::Isa;
    use vlk_loader::loader::{Image, NameSource};
    let mut code = vec![0x90; 32];
    code[31] = 0xc3;
    let mut image = Image::from_code(Isa::X86_64, 0, code);
    vlk_loader::loader::upsert(&mut image.functions, 0, None, Some(32), NameSource::Symtab);
    image.functions.get_mut(&0).unwrap().size_estimated = true;
    let extents = discover::Extents::new(image.functions.values());
    discover::add_entry(&mut image, &extents, 8);
    discover::add_entry(&mut image, &extents, 16);
    vlk_loader::loader::upsert(&mut image.functions, 24, None, None, NameSource::Prologue);
    assert!(drop_scanned_starts(
        &mut image,
        &rustc_hash::FxHashSet::from_iter([24])
    ));
    assert_eq!(image.functions[&0].size, Some(32));
    assert_eq!(image.functions[&8].size, Some(24));
    assert_eq!(image.functions[&16].size, Some(16));
}

#[test]
fn called_branch_targets_are_entries_but_uncalled_labels_are_not() {
    use vlk_base::target::Isa;
    use vlk_loader::loader::Image;

    for isa in [Isa::X86_64, Isa::I386] {
        // jmp 7; call 7; ret. Both entries reach 7 before calls are added.
        let mut image = Image::from_code(isa, 0, vec![0xeb, 5, 0xe8, 0, 0, 0, 0, 0xc3]);
        vlk_loader::loader::upsert(&mut image.functions, 0, None, None, NameSource::Entry);
        vlk_loader::loader::upsert(&mut image.functions, 2, None, None, NameSource::Entry);
        // A call to its next instruction is a PC materialization idiom.
        direct_calls(&mut image);
        assert!(!image.functions.contains_key(&7));

        let mut image = Image::from_code(isa, 0, vec![0xeb, 6, 0xe8, 1, 0, 0, 0, 0xc3, 0xc3]);
        vlk_loader::loader::upsert(&mut image.functions, 0, None, None, NameSource::Entry);
        vlk_loader::loader::upsert(&mut image.functions, 2, None, None, NameSource::Entry);
        direct_calls(&mut image);
        assert!(image.functions.contains_key(&8));
        assert!(!image.functions.contains_key(&7));
    }
}

fn words(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}

#[test]
fn raw_code_sweeps_find_the_functions_after_ends_and_none_inside() {
    enum Sweep {
        X86(u32),
        Aarch64,
    }
    for (name, sweep, code, expected) in [
        (
            // add rax, rcx; jmp rax; (case) ret; int3
            "a jump table case after the dispatch",
            Sweep::X86(64),
            vec![0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xcc],
            vec![],
        ),
        (
            // call 0; int3; (next function) ret
            "a function after a call that does not return",
            Sweep::X86(64),
            vec![0xe8, 0xfb, 0xff, 0xff, 0xff, 0xcc, 0xc3],
            vec![6],
        ),
        (
            // hlt; (next function) ret
            "a function after a halt",
            Sweep::X86(64),
            vec![0xf4, 0xc3],
            vec![1],
        ),
        (
            // jmp 3; int3; (3) ret; (4) call 3; ret
            "a called function a tail jump also targets",
            Sweep::X86(64),
            vec![0xeb, 0x01, 0xcc, 0xc3, 0xe8, 0xfa, 0xff, 0xff, 0xff, 0xc3],
            vec![3, 4],
        ),
        (
            // ret; inc eax (32-bit) or a REX prefix (64-bit); nop; ret
            "0x40 as an increment in 32-bit code",
            Sweep::X86(32),
            vec![0xc3, 0x40, 0x90, 0xc3],
            vec![1],
        ),
        (
            "0x40 as a prefix in 64-bit code",
            Sweep::X86(64),
            vec![0xc3, 0x40, 0x90, 0xc3],
            vec![3],
        ),
        (
            // mov x2, x0; br x2; (next function) ret
            "a function after an indirect tail call",
            Sweep::Aarch64,
            words(&[0xaa00_03e2, 0xd61f_0040, 0xd65f_03c0]),
            vec![8],
        ),
        (
            // ret; (0x4, reached only by the cbz below) mov x0, #0; cbz x0, -4
            "code a later cbz targets continues the function",
            Sweep::Aarch64,
            words(&[0xd65f_03c0, 0xd280_0000, 0xb4ff_ffe0]),
            vec![],
        ),
    ] {
        let starts = match sweep {
            Sweep::X86(bits) => x86::function_starts(&code, 0, bits, &Default::default()),
            Sweep::Aarch64 => aarch64::function_starts(&code, 0, &Default::default()),
        };
        assert_eq!(starts, expected, "{name}");
    }
}

/// Bytes before a known function that are no code decode past its start.
#[test]
fn the_search_for_functions_keeps_to_the_known_ones() {
    use vlk_loader::loader::{NameSource, upsert};
    #[rustfmt::skip]
    let code = [
        0xc3, 0xff,             // (data)
        0x60,                   // pushad
        0xbe, 0xc3, 0, 0, 0,    // mov esi, 0xc3
        0xc3,                   // ret
        0x40, 0xc3,             // inc eax; ret
    ];
    let mut known = Default::default();
    assert_eq!(x86::function_starts(&code, 0, 32, &known), [1, 4, 5]);
    upsert(&mut known, 2, None, None, NameSource::Entry);
    assert_eq!(x86::function_starts(&code, 0, 32, &known), [2, 9]);
}

#[test]
fn freestanding_entry_does_not_prove_main() {
    let mut code = vec![
        0xe8, 59, 0, 0, 0, 0xb8, 60, 0, 0, 0, 0xbf, 0, 0, 0, 0, 0x0f, 0x05,
    ];
    code.resize(65, 0xc3);
    let mut image = Image::from_code(Isa::X86_64, 0, code);
    image.format = Format::Elf;
    image.entry = Some(0);
    assert_eq!(scan(image.isa).expect("scan").startup_main(&image), None);
}

#[test]
fn terminators_keep_adjacent_call_entries_separate() {
    use vlk_base::target::Isa;
    use vlk_loader::loader::{Image, NameSource};

    for terminal in [0xc3, 0xf4, 0xcc] {
        let mut image = Image::from_code(
            Isa::X86_64,
            0,
            vec![0xb8, 7, 0, 0, 0, terminal, 0xb8, 9, 0, 0, 0, 0xc3],
        );
        vlk_loader::loader::upsert(&mut image.functions, 0, None, Some(12), NameSource::Call);
        vlk_loader::loader::upsert(&mut image.functions, 6, None, Some(6), NameSource::Call);
        for function in image.functions.values_mut() {
            function.size_estimated = true;
        }
        refine_sizes(&mut image);
        assert_eq!(image.functions[&0].size, Some(6));
        assert_eq!(image.functions[&6].size, Some(6));
    }
}

#[test]
fn mips_code_opens_with_any_word_but_the_zero_padding() {
    let mips = scan(Isa::Mips32).expect("scan");
    // nop, the padding between functions.
    assert!(!mips.opens(&[0; 4]));
    // addiu $sp, $sp, -112 in little-endian order, which begins with 0x90.
    assert!(mips.opens(&0x27bd_ff90u32.to_le_bytes()));
    // move $v0, $a0 in big-endian order, which begins with 0x00.
    assert!(mips.opens(&0x0080_1025u32.to_be_bytes()));
    // A word whose first byte is that of x86 padding.
    assert!(mips.opens(&0x2402_00ccu32.to_le_bytes()));
    assert!(!mips.opens(&[0x27, 0xbd]));
}

#[test]
fn aarch64_functions_begin_with_the_instruction_that_guards_them() {
    const PACIASP: u32 = 0xd503_233f;
    const PACIBSP: u32 = 0xd503_237f;
    const BTI_C: u32 = 0xd503_245f;
    const BTI_J: u32 = 0xd503_249f;
    const NOP: u32 = 0xd503_201f;
    const RET: u32 = 0xd65f_03c0;
    // The branch at 0x14 goes to 0x10, after the first instruction of its
    // function.
    let code = words(&[
        PACIASP,
        RET,
        NOP,
        PACIBSP,
        0x5280_0000,
        0xb4ff_ffe0,
        RET,
        BTI_C,
        RET,
    ]);
    assert_eq!(
        aarch64::function_starts(&code, 0, &Default::default()),
        [0xc, 0x1c]
    );
    let scan = scan(Isa::AArch64).expect("scan");
    for (word, opens) in [
        (PACIASP, true),
        (PACIBSP, true),
        (BTI_C, true),
        (BTI_J, false),
        (NOP, false),
        (0, false),
    ] {
        assert_eq!(scan.opens(&word.to_le_bytes()), opens, "{word:#x}");
    }
}

#[test]
fn a_prologue_tells_where_it_sets_the_frame_register() {
    let scan = super::scan(Isa::X86_64).unwrap();
    // push rbp; lea rbp, [rsp - 0x27]; sub rsp, 0x90
    let code = [
        0x55, 0x48, 0x8d, 0x6c, 0x24, 0xd9, 0x48, 0x81, 0xec, 0x90, 0, 0, 0,
    ];
    assert_eq!(scan.frame_register(&code), Some((1, -0x27)));
    // push rbp; mov rbp, rsp; xor ebp, ebp; sub rsp, 0x20
    let code = [0x55, 0x48, 0x89, 0xe5, 0x31, 0xed, 0x48, 0x83, 0xec, 0x20];
    assert_eq!(scan.frame_register(&code[..4]), Some((1, 0)));
    assert_eq!(scan.frame_register(&code), None);
}

#[test]
fn a_page_and_an_offset_address_data() {
    let pc = 0x1_8000_4000;
    let mut pages = [None; 32];
    // adrp x8, +0x10000
    assert_eq!(aarch64::addressed(0x9000_0088, pc, &mut pages), None);
    assert_eq!(pages[8], Some(0x1_8001_4000));
    // ldr x0, [x8, #0x18]
    assert_eq!(
        aarch64::addressed(0xf940_0d00, pc + 4, &mut pages),
        Some(0x1_8001_4018)
    );
    // ldr w1, [x8, #0x18]
    assert_eq!(
        aarch64::addressed(0xb940_1901, pc + 8, &mut pages),
        Some(0x1_8001_4018)
    );
    // ldr q2, [x8, #0x20]
    assert_eq!(
        aarch64::addressed(0x3dc0_0902, pc + 12, &mut pages),
        Some(0x1_8001_4020)
    );
    // add x8, x8, #0x30, which leaves x8 holding no page
    assert_eq!(
        aarch64::addressed(0x9100_c108, pc + 16, &mut pages),
        Some(0x1_8001_4030)
    );
    assert_eq!(pages[8], None);
    assert_eq!(aarch64::addressed(0xf940_0d00, pc + 20, &mut pages), None);
}

#[test]
fn x86_64_code_reaches_its_branch_targets_and_rip_relative_places() {
    let start = 0x7ff8_0000_1000;
    let code = [
        // call +0x100
        &[0xe8, 0x00, 0x01, 0x00, 0x00][..],
        // mov rax, [rip + 0x2000]
        &[0x48, 0x8b, 0x05, 0x00, 0x20, 0x00, 0x00],
        // lea rdi, [rip - 0x10]
        &[0x48, 0x8d, 0x3d, 0xf0, 0xff, 0xff, 0xff],
        // mov rax, [rbx + 8]
        &[0x48, 0x8b, 0x43, 0x08],
        // jmp -2
        &[0xeb, 0xfe],
    ]
    .concat();
    let mut found = Vec::new();
    let scan = scan(Isa::X86_64).unwrap();
    scan.references(&code, start, &mut |reference| found.push(reference));
    assert_eq!(
        found,
        [
            Reference::Branch(start + 5 + 0x100),
            Reference::Data(start + 12 + 0x2000),
            Reference::Data(start + 19 - 0x10),
            Reference::Branch(start + 23),
        ]
    );
}

#[test]
fn a_pair_and_a_written_back_base_leave_no_page() {
    let pc = 0x1_8000_4000;
    let page = Some(0x1_8001_4000);
    let mut pages = [None; 32];
    pages[8] = page;
    pages[9] = page;
    // ldp x10, x9, [x8, #0x10]
    assert_eq!(aarch64::addressed(0xa941_250a, pc, &mut pages), None);
    assert_eq!((pages[8], pages[9]), (page, None));
    // ldr x0, [x8], #8
    assert_eq!(aarch64::addressed(0xf840_8500, pc, &mut pages), None);
    assert_eq!(pages[8], None);
}
