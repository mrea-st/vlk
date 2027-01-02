use super::*;
use crate::loader::Function;
use crate::target::Isa;
use object::Endianness;
use rustc_hash::FxHashMap;

fn image(code: Vec<u8>) -> Image {
    let size = code.len() as u64;
    let mut image = Image::from_code(Isa::X86_64, 0x1000, code);
    image.functions.insert(
        0x1000,
        Function {
            addr: 0x1000,
            size: Some(size),
            size_estimated: false,
            name: Some("entry".into()),
            aliases: Vec::new(),
            library: None,
            sources: vec![crate::loader::NameSource::Symtab],
        },
    );
    image
}

/// `code` as one function.
fn code(isa: Isa, code: Vec<u8>) -> Image {
    let mut entry = image(code.clone()).functions[&0x1000].clone();
    entry.size = Some(code.len() as u64);
    let mut image = Image::from_code(isa, 0x1000, code);
    image.functions.insert(0x1000, entry);
    image
}

/// The instructions that use `value`.
fn uses(image: Image, value: u64) -> Vec<u64> {
    let index = Index::build(&crate::program::Program::new(image), None).unwrap();
    assert!(index.failures.is_empty(), "{:?}", index.failures);
    let uses = index
        .constants
        .iter()
        .filter(|constant| constant.value == value);
    uses.map(|constant| constant.instruction).collect()
}

#[test]
fn strings_decode_all_encodings_and_odd_alignment() {
    let mut bytes = b"hello\0caf\xc3\xa9\0\0".to_vec();
    let start = bytes.len();
    bytes.extend("wide\u{1f600}".encode_utf16().flat_map(u16::to_le_bytes));
    bytes.extend([0, 0]);
    let mut result = Vec::new();
    extract(&bytes, 0x100, ".data", Endianness::Little, &mut result);
    for (text, encoding) in [
        ("hello", Encoding::Ascii),
        ("café", Encoding::Utf8),
        ("wide😀", Encoding::Utf16le),
    ] {
        let literal = result
            .iter()
            .find(|s| s.text == text && s.encoding == encoding)
            .unwrap();
        if encoding == Encoding::Utf16le {
            assert_eq!(literal.addr, 0x100 + start as u64);
        }
    }
    let mut overflow = Vec::new();
    extract(
        b"\0hello\0",
        u64::MAX,
        ".data",
        Endianness::Little,
        &mut overflow,
    );
    assert!(overflow.is_empty());
}

#[test]
fn wide_strings_have_the_byte_order_of_the_binary() {
    let bytes: Vec<u8> = "wide text\0"
        .encode_utf16()
        .flat_map(u16::to_be_bytes)
        .collect();
    let mut result = Vec::new();
    extract(&bytes, 0x100, ".rodata", Endianness::Big, &mut result);
    let found = result
        .iter()
        .find(|literal| literal.text == "wide text")
        .unwrap();
    assert_eq!((found.addr, found.encoding), (0x100, Encoding::Utf16be));
}

#[test]
fn packed_narrow_strings_are_not_read_as_wide_text() {
    let mut result = Vec::new();
    extract(
        b"opening\0closing\0",
        0x40,
        ".rodata",
        Endianness::Little,
        &mut result,
    );
    let at_start: Vec<_> = result
        .iter()
        .filter(|literal| literal.addr == 0x40)
        .map(|literal| (literal.text.as_str(), literal.encoding))
        .collect();
    assert_eq!(at_start, [("opening", Encoding::Ascii)]);
    // Wide text whose first bytes are printable but not ended by a NUL there.
    let mut bytes: Vec<u8> = "数据库表"
        .encode_utf16()
        .flat_map(u16::to_le_bytes)
        .collect();
    bytes.extend([0, 0]);
    let mut wide = Vec::new();
    extract(&bytes, 0, ".rodata", Endianness::Little, &mut wide);
    assert!(
        wide.iter().any(|literal| literal.addr == 0
            && literal.text == "数据库表"
            && literal.encoding == Encoding::Utf16le),
        "{wide:?}"
    );
}

#[test]
fn short_narrow_strings_are_not_read_as_wide_text() {
    let packed = b"%s\n\0Warning: %s\n\0no\0\0yes\0";
    let at = |bytes: &[u8]| strings::at_bytes(bytes, 0x100, 0x100, ".data", Endianness::Little);
    assert_eq!(at(packed), None);
    let mut found = Vec::new();
    extract(packed, 0x100, ".data", Endianness::Little, &mut found);
    let texts: Vec<_> = found.iter().map(|literal| literal.text.as_str()).collect();
    assert_eq!(texts, ["Warning: %s\n"]);
    let wide = "\u{4e2d}abc";
    let bytes: Vec<u8> = wide
        .encode_utf16()
        .chain([0])
        .flat_map(u16::to_le_bytes)
        .collect();
    assert_eq!(at(&bytes).as_deref(), Some(wide));
}

#[test]
fn targeted_string_reads_require_the_exact_start_and_handle_utf16() {
    assert_eq!(
        strings::at_bytes(
            b"\0hello\0world\0",
            0x100,
            0x101,
            ".data",
            Endianness::Little
        )
        .as_deref(),
        Some("hello")
    );
    assert_eq!(
        strings::at_bytes(b"\0hello\0", 0x100, 0x102, ".data", Endianness::Little),
        None
    );

    let mut utf16 = vec![0, 0];
    utf16.extend("wide😀".encode_utf16().flat_map(u16::to_le_bytes));
    utf16.extend([0, 0]);
    assert_eq!(
        strings::at_bytes(&utf16, 0x200, 0x202, ".data", Endianness::Little).as_deref(),
        Some("wide😀")
    );
}

#[test]
fn strings_end_where_the_file_stops_backing_their_section() {
    let mut code = vec![0xc3; 8];
    code.extend(b"first text\0other text\0");
    let mut image = image(code);
    image.sections[0].size = 8;
    image.sections[0].file_size = 8;
    // One section reaches over what follows it in the file, one past its end.
    for size in [22, 0x100] {
        image.sections.push(crate::loader::Section {
            name: ".data".into(),
            vaddr: 0x2000 + size * 0x100,
            size,
            file_offset: Some(8),
            file_size: 11,
            executable: false,
            loaded: true,
            read_only: false,
        });
        let start = 0x2000 + size * 0x100;
        let found: Vec<_> = strings::strings(&image, &[])
            .into_iter()
            .filter(|literal| literal.addr >= start)
            .map(|literal| (literal.addr, literal.text))
            .collect();
        assert_eq!(found, [(start, "first text".to_owned())], "{size:#x}");
        assert_eq!(
            strings::at(&image, start).as_deref(),
            Some("first text"),
            "{size:#x}"
        );
        assert_eq!(strings::at(&image, start + 11), None, "{size:#x}");
    }
}

#[test]
fn loads_are_not_repeated_when_their_results_are_used() {
    // mov rax,[0x1000]; add rax,1; ret
    let program = crate::program::Program::new(image(vec![
        0x48, 0xa1, 0x00, 0x10, 0, 0, 0, 0, 0, 0, 0x48, 0x83, 0xc0, 1, 0xc3, 0x90, 0x90,
    ]));
    let index = Index::build(&program, None).unwrap();
    assert_eq!(
        index.xrefs.iter().filter(|x| x.kind == Kind::Read).count(),
        1
    );
}

#[test]
fn immediate_search_does_not_match_data_or_branch_displacements() {
    let image = image(vec![
        0xb8, 0x78, 0x56, 0x34, 0x12, 0xe8, 0x78, 0x56, 0x34, 0x12, 0xc3,
    ]);
    assert_eq!(uses(image, 0x12345678), [0x1000]);
}

#[test]
fn direct_recursion_is_an_edge_but_not_an_infinite_walk() {
    let program = crate::program::Program::new(image(vec![0xe8, 0xfb, 0xff, 0xff, 0xff, 0xc3]));
    let index = Index::build(&program, None).unwrap();
    assert_eq!(index.graph(0x1000, false, usize::MAX), [0x1000]);
    assert_eq!(index.graph(0x1000, true, 1), [0x1000]);
    assert!(index.graph(0x1000, true, 0).is_empty());
}

#[test]
fn data_reads_writes_and_string_addresses_keep_their_access_kind() {
    let mut code = vec![
        0x48, 0xa1, 0x00, 0x11, 0, 0, 0, 0, 0, 0, // mov rax,[0x1100]
        0x48, 0xa3, 0x08, 0x11, 0, 0, 0, 0, 0, 0, // mov [0x1108],rax
        0x48, 0x8d, 0x0d, 0xf5, 0, 0, 0, // lea rcx,[0x1110]
        0xc3,
    ];
    let size = code.len();
    code.resize(0x110, 0);
    code.extend(b"known string\0");
    let mut program = crate::program::Program::new(image(code));
    program.image_mut().functions.get_mut(&0x1000).unwrap().size = Some(size as u64);
    program.image_mut().sections[0].size = 0x100;
    program.image_mut().sections.push(crate::loader::Section {
        name: ".data".into(),
        vaddr: 0x1100,
        size: 0x1d,
        file_offset: Some(0x100),
        file_size: 0x1d,
        executable: false,
        loaded: true,
        read_only: false,
    });
    let index = Index::build(&program, None).unwrap();
    assert!(index.to(0x1100).iter().any(|xref| xref.kind == Kind::Read));
    assert!(index.to(0x1108).iter().any(|xref| xref.kind == Kind::Write));
    let literal = index
        .strings()
        .iter()
        .find(|s| s.text == "known string")
        .unwrap();
    assert!(
        index
            .references(literal)
            .any(|xref| xref.kind == Kind::Address && xref.target == 0x1110)
    );
}

#[test]
fn narrow_register_reads_and_writes_do_not_reuse_a_full_address() {
    let values = FxHashMap::from_iter([(0, Expr::number(0x12345678))]);
    assert_eq!(
        crate::lift::known_registers::resolve(&Expr::reg(0, 8), &values),
        Expr::number(0x78)
    );
    // mov eax,0x1100; mov ah,0x12; mov byte ptr[rax],1; ret
    let mut code = vec![0xb8, 0x00, 0x11, 0, 0, 0xb4, 0x12, 0xc6, 0x00, 1, 0xc3];
    code.resize(0x300, 0);
    let program = crate::program::Program::new(image(code));
    let index = Index::build(&program, None).unwrap();
    assert!(!index.to(0x1100).iter().any(|xref| xref.kind == Kind::Write));
}

#[test]
fn malformed_function_does_not_hide_valid_functions() {
    let mut program = crate::program::Program::new(image(vec![0xc3, 0xc3]));
    let mut invalid = program.image().functions[&0x1000].clone();
    invalid.addr = 0x1001;
    invalid.size = Some(u64::MAX);
    program.image_mut().functions.insert(invalid.addr, invalid);
    let index = Index::build(&program, None).unwrap();
    assert_eq!(index.failures.len(), 1);
    assert_eq!(index.failures[0].function, 0x1001);
}

#[test]
fn stub_calls_also_reference_the_named_import() {
    let mut code = vec![0xe8, 0x0b, 0, 0, 0, 0xc3];
    code.resize(0x10, 0x90);
    code.extend([0xff, 0x25, 0xea, 0, 0, 0]);
    code.resize(0x108, 0);
    let mut program = crate::program::Program::new(image(code));
    program.image_mut().functions.get_mut(&0x1000).unwrap().size = Some(6);
    let mut stub = program.image().functions[&0x1000].clone();
    stub.addr = 0x1010;
    stub.name = Some("api".into());
    stub.sources = vec![crate::loader::NameSource::Plt];
    program.image_mut().functions.insert(stub.addr, stub);
    program.image_mut().imports.insert(0x1100, "api".into());
    let index = Index::build(&program, None).unwrap();
    assert!(
        index
            .from(0x1000)
            .iter()
            .any(|x| x.target == 0x1010 && x.kind == Kind::Call)
    );
    assert!(
        index
            .from(0x1000)
            .iter()
            .any(|x| x.target == 0x1100 && x.kind == Kind::ResolvedCall)
    );
    assert!(index.graph(0x1100, true, 1).contains(&0x1000));
}

#[test]
fn i386_constants_use_32_bit_operand_and_address_defaults() {
    // inc eax; mov eax,0x12345678; add eax,-1; mov ax,0xabcd;
    // mov eax,[0x12345678]; jmp +0x12; ret
    let bytes = vec![
        0x40, 0xb8, 0x78, 0x56, 0x34, 0x12, 0x83, 0xc0, 0xff, 0x66, 0xb8, 0xcd, 0xab, 0xa1, 0x78,
        0x56, 0x34, 0x12, 0xeb, 0x12, 0xc3,
    ];
    for (value, address) in [
        (0x12345678, 0x1001),
        (0xffff_ffff, 0x1006),
        (0xabcd, 0x1009),
    ] {
        assert!(uses(code(Isa::I386, bytes.clone()), value).contains(&address));
    }
    // The sum of the second and third keeps to its register: 0x12345677.
    assert_eq!(uses(code(Isa::I386, bytes.clone()), 0x1234_5677), [0x1006]);
    for value in [u64::MAX, 0x1_1234_5677, 0x12, 0x1026] {
        assert_eq!(
            uses(code(Isa::I386, bytes.clone()), value),
            Vec::<u64>::new(),
            "{value:#x}"
        );
    }
}

#[test]
fn aarch64_constants_include_the_encoded_shift_and_are_put_together() {
    // mov x0,#0x12340000; add x0,x0,#5; mov w1,#0x79b9; movk w1,#0x9e37,lsl #16; ret
    let bytes: Vec<u8> = [
        0xd2a24680u32,
        0x91001400,
        0x528f3721,
        0x72b3c6e1,
        0xd65f03c0,
    ]
    .into_iter()
    .flat_map(u32::to_le_bytes)
    .collect();
    for (value, addresses) in [
        (0x12340000, vec![0x1000]),
        (5, vec![0x1004]),
        (0x1234, vec![]),
        (0x9e3779b9, vec![0x100c]),
    ] {
        assert_eq!(uses(code(Isa::AArch64, bytes.clone()), value), addresses);
    }
}

#[test]
fn address_constants_must_agree_on_all_predecessors() {
    use crate::ir::{Block, Cond, RegRef};
    let image = image(vec![0xc3]);
    let assign = |value| {
        Stmt::assign(
            RegRef {
                index: 0,
                width: 64,
            },
            Expr::number(value),
        )
    };
    let mut blocks = vec![
        Block {
            start: 0x10,
            stmts: vec![
                assign(0x1100),
                Stmt::brif(Cond::Eq, Expr::reg(1, 64), Expr::number(0), 0x30),
            ],
        },
        Block {
            start: 0x20,
            stmts: vec![Stmt::branch(0x30)],
        },
        Block {
            start: 0x30,
            stmts: vec![Stmt::ret(Expr::reg(0, 64))],
        },
    ];
    let entries = crate::lift::known_registers::constants(&blocks, &image);
    assert_eq!(entries[2].get(&0), Some(&Expr::number(0x1100)));
    blocks[1].stmts.insert(0, assign(0x1200));
    let entries = crate::lift::known_registers::constants(&blocks, &image);
    assert!(!entries[2].contains_key(&0));
}

#[test]
fn tail_calls_do_not_propagate_addresses_to_the_next_block() {
    use crate::ir::{Block, RegRef};
    use crate::types::Convention;
    let image = image(vec![0xc3]);
    let blocks = vec![
        Block {
            start: 0x1000,
            stmts: vec![
                Stmt::assign(
                    RegRef {
                        index: 3,
                        width: 64,
                    },
                    Expr::number(0x1100),
                ),
                Stmt {
                    at: None,
                    kind: StmtKind::Call(Box::new(Call {
                        target: Some(0x2000),
                        ..Call::new(CallKind::Tail, Convention::SysV)
                    })),
                },
                Stmt::ret(Expr::reg(crate::arch::RETURN, 64)),
            ],
        },
        Block {
            start: 0x1010,
            stmts: vec![Stmt::ret(Expr::reg(3, 64))],
        },
    ];
    assert!(crate::lift::known_registers::constants(&blocks, &image)[1].is_empty());
}

#[test]
fn arm32_constants_follow_modes() {
    use crate::loader::ArmMode;

    // mov r0,#0xff000000; movw r0,#0x1234; movt r0,#0x5678; bx lr
    let arm = vec![
        0xff, 0x04, 0xa0, 0xe3, 0x34, 0x02, 0x01, 0xe3, 0x78, 0x06, 0x45, 0xe3, 0x1e, 0xff, 0x2f,
        0xe1,
    ];
    // movs r0,#42; mov.w r0,#0xff00ff00; movw r0,#0x1234; movt r0,#0x5678; bx lr
    let thumb = vec![
        0x2a, 0x20, 0x4f, 0xf0, 0xff, 0x20, 0x41, 0xf2, 0x34, 0x20, 0xc5, 0xf2, 0x78, 0x60, 0x70,
        0x47,
    ];
    let thumb_code = || {
        let mut image = code(Isa::Arm32, thumb.clone());
        image.arm_modes.insert(0x1000, ArmMode::Thumb);
        image
    };
    for (value, address) in [(0xff000000, 0x1000), (0x1234, 0x1004), (0x56781234, 0x1008)] {
        assert_eq!(uses(code(Isa::Arm32, arm.clone()), value), [address]);
    }
    for (value, address) in [
        (42, 0x1000),
        (0xff00ff00, 0x1002),
        (0x1234, 0x1006),
        (0x56781234, 0x100a),
    ] {
        assert_eq!(uses(thumb_code(), value), [address]);
    }
}

#[test]
fn references_to_a_thumb_function_name_its_address() {
    use crate::loader::ArmMode;

    // movw r0,#0x1011; movt r0,#0; str r0,[r1]; blx r0; bx lr; nop
    let mut bytes = vec![
        0x41, 0xf2, 0x11, 0x00, 0xc0, 0xf2, 0x00, 0x00, 0x08, 0x60, 0x80, 0x47, 0x70, 0x47, 0x00,
        0xbf,
    ];
    // bx lr
    bytes.extend([0x70, 0x47]);
    let mut image = code(Isa::Arm32, bytes);
    image.arm_modes.insert(0x1000, ArmMode::Thumb);
    let mut callee = image.functions[&0x1000].clone();
    callee.addr = 0x1010;
    callee.size = Some(2);
    callee.name = Some("callee".into());
    image.functions.insert(0x1010, callee);
    image.functions.get_mut(&0x1000).unwrap().size = Some(16);
    let index = Index::build(&crate::program::Program::new(image), None).unwrap();
    assert!(index.failures.is_empty(), "{:?}", index.failures);
    assert!(index.to(0x1011).is_empty(), "{:?}", index.to(0x1011));
    let found = index.to(0x1010);
    for kind in [Kind::Address, Kind::ResolvedCall] {
        assert!(
            found
                .iter()
                .any(|xref| xref.kind == kind && xref.name.as_deref() == Some("callee")),
            "{kind:?}: {found:?}"
        );
    }
}

#[test]
fn instructions_tell_the_users_of_functions_imports_and_texts() {
    let mut bytes = vec![0xe8, 0x1b, 0, 0, 0]; // call 0x1020
    bytes.extend([0x48, 0x8d, 0x3d, 0x34, 0, 0, 0]); // lea rdi, [0x1040]
    bytes.extend([0xff, 0x15, 0x36, 0, 0, 0]); // call [0x1048]
    bytes.extend([0xe8, 0x09, 0, 0, 0, 0xc3]); // call 0x1020; ret
    bytes.resize(0x40, 0xc3);
    bytes.extend(b"hello\0\0\0\0\0\0\0\0\0\0\0");
    let mut image = image(bytes);
    let mut code = image.sections.iter().next().unwrap().clone();
    let mut data = code.clone();
    (code.size, code.file_size) = (0x40, 0x40);
    (data.vaddr, data.file_offset) = (0x1040, code.file_offset.map(|at| at + 0x40));
    (data.size, data.file_size, data.executable) = (0x10, 0x10, false);
    image.sections = vec![code, data].into();
    image.imports.insert(0x1048, "puts".into());
    image.import_libraries.insert(0x1048, "libc.so.6".into());
    image.functions.get_mut(&0x1000).unwrap().size = Some(0x18);
    let mut helper = image.functions[&0x1000].clone();
    (helper.addr, helper.size) = (0x1020, Some(1));
    image.functions.insert(0x1020, helper);

    let users = users::Users::build(&image);
    assert_eq!(users.of(0x1020), [(0x1000, 2)]);
    assert_eq!(users.of(0x1000), []);
    let [text] = users.texts.as_slice() else {
        panic!("{:?}", users.texts);
    };
    assert_eq!((text.address, text.text.as_str()), (0x1040, "hello"));
    assert_eq!(users.of(0x1040), [(0x1000, 1)]);
    let [import] = users.imports.as_slice() else {
        panic!("{:?}", users.imports);
    };
    let library = import.library.as_deref();
    assert_eq!((import.address, library), (0x1048, Some("libc.so.6")));
    assert_eq!(users.of(0x1048), [(0x1000, 1)]);
}

#[test]
fn literals_without_a_terminator_end_where_the_code_and_the_data_say() {
    const DATA: u64 = 0x1100;
    let texts = b"first textsecond oneand the thirdthe last of all";
    let mut code = vec![
        0x48, 0xc7, 0xc7, 0x0a, 0x11, 0, 0, // mov rdi,0x110a
        0xc3,
    ];
    code.resize((DATA - 0x1000) as usize, 0);
    code.extend(texts);
    code.resize(0x140, 0);
    // A pointer with a length.
    let pairs = code.len() as u64 + 0x1000;
    code.extend(0x1114u64.to_le_bytes());
    code.extend(13u64.to_le_bytes());
    let image = |language| {
        let mut image = image(code.clone());
        image.functions.get_mut(&0x1000).unwrap().size = Some(8);
        image.sections[0].size = 0x100;
        image.sections.push(crate::loader::Section {
            name: ".rodata".into(),
            vaddr: DATA,
            size: pairs + 16 - DATA,
            file_offset: Some(0x100),
            file_size: pairs + 16 - DATA,
            executable: false,
            loaded: true,
            read_only: true,
        });
        image.set_language(language);
        image
    };
    let found = |language| {
        let index = Index::build(&crate::program::Program::new(image(language)), None).unwrap();
        let texts = index.strings().iter().filter(|text| text.addr < 0x1140);
        texts
            .map(|literal| (literal.addr, literal.text.clone()))
            .collect::<Vec<_>>()
    };
    let parts = [
        (0x1100, "first text"),
        (0x110a, "second one"),
        (0x1114, "and the third"),
        (0x1121, "the last of all"),
    ];
    assert_eq!(
        found(crate::loader::language::Language::Rust),
        parts.map(|(at, text)| (at, text.to_owned()))
    );
    let whole = String::from_utf8(texts.to_vec()).unwrap();
    assert_eq!(found(crate::loader::language::Language::C), [(DATA, whole)]);
}

#[test]
fn a_number_in_code_that_may_lie_anywhere_is_no_reference() {
    let mut code = vec![
        0xbf, 0x00, 0x11, 0, 0, // mov edi,0x1100
        0xc3,
    ];
    code.resize(0x120, 0);
    for movable in [false, true] {
        let mut image = image(code.clone());
        image.relocated.complete = movable;
        let index = Index::build(&crate::program::Program::new(image), None).unwrap();
        assert_eq!(index.to(0x1100).is_empty(), movable);
    }
}
