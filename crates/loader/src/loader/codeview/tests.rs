use super::records::{leaf, symbol};
use super::*;
use vlk_types::types::Convention;

#[test]
fn debug_fixtures_supply_names_signatures_and_fixed_locals() {
    let root =
        Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../..")).join("tests/fixtures/codeview");
    for extension in ["obj", "dll"] {
        for level in [0, 2] {
            let image = crate::loader::load_file(&root.join(format!("loops.O{level}.{extension}")))
                .expect("fixture");
            assert_eq!(image.codeview.procedures.len(), 4, "{extension} O{level}");
            let function = image
                .functions
                .values()
                .find(|f| f.name.as_deref() == Some("count_bits"))
                .expect("count_bits");
            let types = image
                .codeview
                .function_types(function.addr)
                .expect("signature");
            assert_eq!(
                types.params,
                [(Some("x".into()), Some(vlk_types::types::CType::U32))]
            );
            assert_eq!(types.ret, Some(vlk_types::types::CType::I32));
            if level == 0 {
                assert!(
                    types
                        .locals
                        .iter()
                        .any(|var| var.name == "n" && var.slot == -8 && var.size == 4),
                    "{extension}: {:?}",
                    types.locals
                );
            }
        }
    }
}

#[test]
fn other_processors_have_their_own_pointers_frames_and_conventions() {
    for (target, convention, places) in [
        ("aarch64", Convention::WindowsArm64, [-4, -8]),
        ("i686", Convention::Cdecl, [4, -8]),
    ] {
        for extension in ["obj", "dll"] {
            let image = fixture(&format!("codeview/loops.{target}.{extension}"));
            let types = |name: &str| {
                let function = crate::loader::named(&image, name);
                let types = image.codeview.function_types(function.addr);
                types.expect("a signature")
            };
            let count = types("count_bits");
            assert_eq!(count.params, [(Some("x".into()), Some(CType::U32))]);
            assert_eq!(count.abi.map(|abi| abi.convention), Ok(convention));
            let slots = ["x", "n"].map(|name| {
                let local = count.locals.iter().find(|local| local.name == name);
                local.expect(name).slot
            });
            assert_eq!(slots, places, "{target}.{extension}");
            let pointer = types("sum_until_zero");
            let layout = pointer.param_layouts[0].as_ref().expect("a layout");
            assert_eq!(layout.size, if target == "i686" { 4 } else { 8 });
        }
    }
}

#[test]
fn locals_of_i386_code_without_ebp_are_placed_by_its_frame_data() {
    for extension in ["obj", "dll"] {
        let image = fixture(&format!("codeview/frames.i686.{extension}"));
        let function = crate::loader::named(&image, "plain");
        let types = image.codeview.function_types(function.addr);
        let locals = types.expect("a signature").locals;
        // Four integers at the stack pointer, below 8 bytes of saved registers.
        let place = locals.iter().find(|local| local.name == "box");
        let place = place.map(|local| (local.slot, local.size));
        assert_eq!(place, Some((-24, 16)), "{extension}: {locals:?}");
    }
}

#[test]
fn the_convention_of_a_function_type_is_that_of_its_processor() {
    let mut types = scalar_types();
    let expected = [
        (machine::Machine::X86, 7, Some(Convention::Stdcall)),
        (machine::Machine::X86, 11, Some(Convention::Thiscall)),
        (machine::Machine::X64, 4, Some(Convention::Win64)),
        (machine::Machine::X64, 7, None),
        (machine::Machine::Arm64, 0, Some(Convention::WindowsArm64)),
    ];
    for (machine, number, convention) in expected {
        types.machine = machine;
        types.records.get_mut(&0x1001).expect("the type").1[4] = number;
        let read = types.procedure(0x1001).map(|(.., convention)| convention);
        assert_eq!(read, convention, "{machine:?} {number}");
    }
}

#[test]
fn arm64_frames_are_read_from_packed_data_and_from_records() {
    let frame = |unwind, record: &[u8]| {
        let frame = locations::Frame::read_arm64(unwind, |_| Some(record))?;
        Some((frame.sp, frame.bp))
    };
    // A frame of 0x40 bytes, without and with a chain of frames.
    assert_eq!(frame(4 << 23 | 1, &[]), Some((-0x40, None)));
    assert_eq!(
        frame(4 << 23 | 3 << 21 | 1, &[]),
        Some((-0x40, Some(-0x40)))
    );
    assert_eq!(frame(4 << 23 | 2, &[]), None);
    // One epilogue and two words of codes, for: sub sp, sp, #0x30;
    // stp x29, x30, [sp, #0x20]; add x29, sp, #0x20.
    let header = (2u32 << 27 | 1 << 21 | 8).to_le_bytes();
    let record = |codes: [u8; 8]| [&header[..], &codes].concat();
    let whole = record([0xe2, 4, 0x44, 0x03, 0xe4, 0, 0, 0]);
    assert_eq!(frame(0x2000, &whole), Some((-0x30, Some(-0x10))));
    assert_eq!(frame(0x2000, &whole[..8]), None);
    // stp x29, x30, [sp, #-0x20]!; mov x29, sp; sub sp, sp, #0x1000.
    let grown = record([0xc1, 0, 0xe1, 0x83, 0xe4, 0, 0, 0]);
    assert_eq!(frame(0x2000, &grown), Some((-0x1020, Some(-0x20))));
    // A code that is reserved.
    assert_eq!(frame(0x2000, &record([0xf8, 0, 0, 0, 0xe4, 0, 0, 0])), None);
}

#[test]
fn record_readers_bound_untrusted_lengths() {
    for len in 0..128 {
        let bytes = vec![0xff; len];
        assert!(msf::Msf::open(&bytes).is_none());
        let _ = records::records(&bytes).collect::<Vec<_>>();
        let _ = type_stream(&bytes);
    }
    let mut types = types::Types::default();
    types
        .records
        .insert(0x1000, (leaf::MODIFIER, 0x1000u32.to_le_bytes().to_vec()));
    assert!(types.spelling(0x1000, 16).is_none());
    assert!(types.layout(0x1000, 16).is_none());
}

fn record(kind: u16, bytes: &[u8]) -> Vec<u8> {
    let mut record = ((bytes.len() + 2) as u16).to_le_bytes().to_vec();
    record.extend_from_slice(&kind.to_le_bytes());
    record.extend_from_slice(bytes);
    record
}

fn procedure(kind: u16, address: u32) -> Vec<u8> {
    let mut bytes = vec![0; 12];
    bytes.extend_from_slice(&16u32.to_le_bytes());
    bytes.extend_from_slice(&[0; 8]);
    bytes.extend_from_slice(&0x1001u32.to_le_bytes());
    bytes.extend_from_slice(&address.to_le_bytes());
    bytes.extend_from_slice(&1u16.to_le_bytes());
    bytes.push(0);
    bytes.extend_from_slice(b"calculate\0");
    record(kind, &bytes)
}

fn scalar_types() -> types::Types {
    let mut args = 1u32.to_le_bytes().to_vec();
    args.extend_from_slice(&0x74u32.to_le_bytes());
    let mut procedure = 0x74u32.to_le_bytes().to_vec();
    procedure.extend_from_slice(&[0, 0, 1, 0]);
    procedure.extend_from_slice(&0x1000u32.to_le_bytes());
    types::Types::read(
        &[
            record(leaf::ARGLIST, &args),
            record(leaf::PROCEDURE, &procedure),
        ]
        .concat(),
        0x1000,
    )
}

#[test]
fn malformed_symbols_do_not_hide_valid_procedures_or_reassign_locations() {
    let mut local = 0x74u32.to_le_bytes().to_vec();
    local.extend_from_slice(&0u16.to_le_bytes());
    local.extend_from_slice(b"counter\0");
    let mut range = 334u16.to_le_bytes().to_vec();
    range.extend_from_slice(&0u16.to_le_bytes());
    range.extend_from_slice(&0u32.to_le_bytes());
    range.extend_from_slice(&1u16.to_le_bytes());
    range.extend_from_slice(&16u16.to_le_bytes());
    let records = [
        record(symbol::GPROC32, &[0]),
        procedure(symbol::LPROC32, 0),
        record(symbol::LOCAL, &local),
        record(symbol::LOCAL, &[0]),
        record(symbol::DEFRANGE_REGISTER, &range),
        record(symbol::END, &[]),
        procedure(symbol::GPROC32, 16),
    ]
    .concat();
    let mut data = CodeViewData {
        types: scalar_types(),
        ..Default::default()
    };
    symbols::read(&mut data, &records, &[(0x1000, 32)], false);
    assert_eq!(data.procedures.len(), 2);
    assert!(
        data.procedures[0]
            .signature
            .as_ref()
            .unwrap()
            .registers
            .is_empty()
    );
    assert_eq!(data.procedures[1].addr, 0x1010);
    let mut overflow = CodeViewData::default();
    symbols::read(
        &mut overflow,
        &procedure(symbol::GPROC32, 1),
        &[(u64::MAX, 32)],
        false,
    );
    assert!(overflow.procedures.is_empty());
}

#[test]
fn legacy_frame_locations_and_full_register_ranges_are_read() {
    for kind in [symbol::BPREL32, symbol::REGREL32] {
        let mut variable = (-4i32).to_le_bytes().to_vec();
        variable.extend_from_slice(&0x74u32.to_le_bytes());
        if kind == symbol::REGREL32 {
            variable.extend_from_slice(&334u16.to_le_bytes());
        }
        variable.extend_from_slice(b"counter\0");
        let mut data = CodeViewData {
            types: scalar_types(),
            ..Default::default()
        };
        symbols::read(
            &mut data,
            &[procedure(symbol::LPROC32, 0), record(kind, &variable)].concat(),
            &[(0x1000, 32)],
            false,
        );
        assert_eq!(
            data.procedures[0].variables,
            [("counter".into(), 0x74, machine::Base::Frame, -4)]
        );
    }
    let mut local = 0x74u32.to_le_bytes().to_vec();
    local.extend_from_slice(&0u16.to_le_bytes());
    local.extend_from_slice(b"counter\0");
    let mut range = 20u16.to_le_bytes().to_vec();
    range.extend_from_slice(&0u16.to_le_bytes());
    range.extend_from_slice(&0u32.to_le_bytes());
    range.extend_from_slice(&1u16.to_le_bytes());
    range.extend_from_slice(&16u16.to_le_bytes());
    let mut data = CodeViewData {
        types: scalar_types(),
        ..Default::default()
    };
    symbols::read(
        &mut data,
        &[
            procedure(symbol::GPROC32, 0),
            record(symbol::LOCAL, &local),
            record(symbol::DEFRANGE_REGISTER, &range),
        ]
        .concat(),
        &[(0x1000, 32)],
        false,
    );
    assert_eq!(
        data.procedures[0].signature.as_ref().unwrap().registers,
        [(3, "counter".into())]
    );
}

#[test]
fn damaged_msf_pages_and_type_streams_are_bounded() {
    let bytes = include_bytes!("../../../../../tests/fixtures/codeview/loops.O0.pdb");
    assert!(msf::Msf::open(bytes).is_some());
    for end in (0..bytes.len()).step_by(257) {
        if let Some(msf) = msf::Msf::open(&bytes[..end]) {
            let _ = msf.modules();
            let _ = msf.stream(2);
        }
    }
    for at in [32, 40, 44, 52, 3 * 4096, 3 * 4096 + 4] {
        let mut damaged = bytes.to_vec();
        damaged[at..at + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        if let Some(msf) = msf::Msf::open(&damaged) {
            let _ = msf.modules();
        }
    }
    let mut types = scalar_types();
    types.records.insert(
        0x1002,
        (
            leaf::MODIFIER,
            [0x1002u32.to_le_bytes().as_slice(), &[0, 0]].concat(),
        ),
    );
    assert!(types.spelling(0x1002, 16).is_none());
    assert!(types.layout(0x1002, 16).is_none());
    assert!(types.spelling(0xffff_ffff, 16).is_none());
    assert!(types.procedure(0x1001).is_some());
}

/// An `UNWIND_INFO` of a prologue of `prologue` bytes, its last operation first.
fn unwind_record(prologue: u8, register: u8, codes: &[u8]) -> Vec<u8> {
    [&[1, prologue, codes.len() as u8 / 2, register], codes].concat()
}

#[test]
fn a_frame_is_as_large_as_its_unwind_information_says() {
    // push rbx; mov eax, 0x1010; call __chkstk; sub rsp, rax
    let record = unwind_record(0x0e, 0, &[0x0e, 0x01, 0x02, 0x02, 0x01, 0x30]);
    let frame = locations::Frame::read(&record).expect("a frame");
    assert_eq!(frame.sp, -0x1018);
    // The same allocation with its size in 32 bits.
    let record = unwind_record(0x0e, 0, &[0x0e, 0x11, 0x10, 0x10, 0, 0, 0x01, 0x30]);
    let frame = locations::Frame::read(&record).expect("a frame");
    assert_eq!(frame.sp, -0x1018);
    let mut chained = record.clone();
    chained[0] |= 4 << 3;
    assert_eq!(locations::Frame::read(&chained), None);
    assert_eq!(locations::Frame::read(&record[..record.len() - 1]), None);
}

#[test]
fn rbp_is_found_as_the_frame_register_and_as_a_plain_base() {
    // push rbp; sub rsp, 0x20; lea rbp, [rsp + 0x20]
    let record = unwind_record(0x0a, 0x25, &[0x0a, 0x03, 0x05, 0x32, 0x01, 0x50]);
    let frame = locations::Frame::read(&record).expect("a frame");
    assert_eq!((frame.sp, frame.bp), (-40, Some(-8)));
    // push rbp; lea rbp, [rsp - 0x27]; sub rsp, 0x90
    let record = unwind_record(0x0d, 0, &[0x0d, 0x01, 0x12, 0x00, 0x01, 0x50]);
    let mut frame = locations::Frame::read(&record).expect("a frame");
    assert_eq!((frame.sp, frame.bp), (-152, None));
    frame.set_register(1, -0x27);
    assert_eq!(frame.bp, Some(-47));
}

#[test]
fn arrays_preserve_element_counts_and_reject_fractional_sizes() {
    let mut data = scalar_types();
    let mut array = 0x74u32.to_le_bytes().to_vec();
    array.extend_from_slice(&0x75u32.to_le_bytes());
    array.extend_from_slice(&12u16.to_le_bytes());
    array.push(0);
    data.records.insert(0x1002, (leaf::ARRAY, array.clone()));
    let layout = data.layout(0x1002, 16).expect("array layout");
    assert!(matches!(
        layout.kind,
        vlk_types::types::abi::LayoutKind::Array { count: 3, .. }
    ));
    assert_eq!(
        data.spelling(0x1002, 16),
        Some(vlk_types::types::CType::Array(Box::new(
            vlk_types::types::CType::I32
        )))
    );
    array[8..10].copy_from_slice(&11u16.to_le_bytes());
    data.records.insert(0x1003, (leaf::ARRAY, array));
    assert!(data.layout(0x1003, 16).is_none());
}

/// An array is no type of a parameter or a result, and the vectors a compiler defines are unions.
#[test]
fn a_function_takes_and_returns_the_vector_an_array_stands_for() {
    let array = |bytes: u16| {
        let numbers = [0x41u32.to_le_bytes(), 0x77u32.to_le_bytes()].concat();
        (
            leaf::ARRAY,
            [&numbers[..], &bytes.to_le_bytes(), &[0]].concat(),
        )
    };
    let union = |name: &str| {
        let data = [&[0; 8][..], &16u16.to_le_bytes(), name.as_bytes(), &[0]].concat();
        (leaf::UNION, data)
    };
    let mut types = scalar_types();
    types.records.insert(0x1002, array(16));
    types.records.insert(0x1003, array(24));
    types.records.insert(0x1004, union("__m128d"));
    types.records.insert(0x1005, union("Words"));
    let vector = |index| {
        let (ty, layout) = types.vector(index, 16)?;
        Some((ty.to_string(), layout.size))
    };
    let expected = Some(("vlk_vector128".to_owned(), 16));
    assert_eq!(vector(0x1002), expected);
    assert_eq!(vector(0x1003), None);
    assert_eq!(vector(0x1004), expected);
    assert_eq!(vector(0x1005), None);
    assert!(matches!(
        types.spelling(0x1002, 16),
        Some(vlk_types::types::CType::Array(_))
    ));
}

#[test]
fn missing_mismatched_and_damaged_sidecars_leave_the_image_loadable() {
    let root = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    let scratch = root.join("target/codeview-sidecar");
    std::fs::create_dir_all(&scratch).unwrap();
    let image = scratch.join("loops.O0.dll");
    let pdb = scratch.join("loops.O0.pdb");
    std::fs::copy(root.join("tests/fixtures/codeview/loops.O0.dll"), &image).unwrap();
    let _ = std::fs::remove_file(&pdb);
    assert!(
        crate::loader::load_file(&image)
            .unwrap()
            .codeview
            .procedures
            .is_empty()
    );
    for bytes in [
        include_bytes!("../../../../../tests/fixtures/codeview/structs.O0.pdb").as_slice(),
        b"Microsoft C/C++ MSF 7.00\r\n\x1aDS\0\0\0",
    ] {
        std::fs::write(&pdb, bytes).unwrap();
        let image = crate::loader::load_file(&image).unwrap();
        assert!(image.codeview.procedures.is_empty());
        assert!(image.unread.parts().any(|(part, _, _)| part == "PDB"));
    }
    // Each stream starts a page: the information stream with its version, the debug
    // information with a signature.
    let own = include_bytes!("../../../../../tests/fixtures/codeview/loops.O0.pdb");
    let aged = |start: &[u8], stream: usize| {
        let mut bytes = own.to_vec();
        let directory = msf::Msf::open(own).unwrap().stream(stream).unwrap();
        assert!(directory.starts_with(start));
        let at = bytes.chunks(4096).position(|page| {
            let length = page.len().min(directory.len());
            page[..length] == directory[..length]
        });
        bytes[at.unwrap() * 4096 + 8] += 1;
        std::fs::write(&pdb, bytes).unwrap();
        crate::loader::load_file(&image).unwrap()
    };
    let indexed = aged(&20_000_404u32.to_le_bytes(), 1);
    assert_eq!(indexed.codeview.procedures.len(), 4);
    assert!(indexed.unread.is_empty());
    let other = aged(&u32::MAX.to_le_bytes(), 3);
    assert!(other.codeview.procedures.is_empty());
    assert!(!other.unread.is_empty());
    std::fs::remove_file(pdb).unwrap();
}

#[test]
fn dwarf_callee_declarations_remain_available_for_windows_images() {
    let path = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/metrics/integers.x86_64.O0.debug.elf");
    let mut image = crate::loader::load_file(&path).unwrap();
    let expected = crate::loader::dwarf::calls::call_index(&image)
        .unwrap()
        .addresses;
    assert!(!expected.is_empty());
    for format in [vlk_base::target::Format::Pe, vlk_base::target::Format::Coff] {
        image.format = format;
        assert_eq!(
            crate::loader::dwarf::calls::call_index(&image)
                .unwrap()
                .addresses,
            expected
        );
    }
}

#[test]
fn shared_type_references_cannot_expand_without_a_work_bound() {
    fn number(value: u32) -> Vec<u8> {
        if value < 0x8000 {
            return (value as u16).to_le_bytes().to_vec();
        }
        [0x8004u16.to_le_bytes().as_slice(), &value.to_le_bytes()].concat()
    }
    let mut types = types::Types::default();
    let mut previous = 0x74u32;
    let mut size = 4;
    for level in 0..14 {
        let field_index = 0x2000 + level * 2;
        let structure_index = field_index + 1;
        let mut fields = Vec::new();
        for (name, offset) in [("left", 0), ("right", size)] {
            let mut field = leaf::MEMBER.to_le_bytes().to_vec();
            field.extend_from_slice(&3u16.to_le_bytes());
            field.extend_from_slice(&previous.to_le_bytes());
            field.extend(number(offset));
            field.extend(name.as_bytes());
            field.push(0);
            let padding = (4 - field.len() % 4) % 4;
            field.extend((1..=padding).rev().map(|n| 0xf0 + n as u8));
            fields.extend(field);
        }
        types.records.insert(field_index, (leaf::FIELDLIST, fields));
        size *= 2;
        let mut structure = 2u16.to_le_bytes().to_vec();
        structure.extend_from_slice(&0u16.to_le_bytes());
        structure.extend_from_slice(&field_index.to_le_bytes());
        structure.extend_from_slice(&[0; 8]);
        structure.extend(number(size));
        structure.extend(format!("tree_{level}\0").as_bytes());
        types
            .records
            .insert(structure_index, (leaf::STRUCTURE, structure));
        previous = structure_index;
    }
    assert_eq!(types.layout(0x2007, 16).unwrap().size, 64);
    assert!(types.layout(previous, 16).is_none());
    let mut budget = 64;
    assert!(
        types
            .layout_with_budget(previous, 16, &mut budget)
            .is_none()
    );
    assert_eq!(budget, 0);
}

fn fixture(path: &str) -> Image {
    let root = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    crate::loader::load_file(&root.join("tests/fixtures").join(path)).expect("fixture")
}

#[test]
fn structures_with_unions_enumerations_and_bit_fields_are_defined() {
    for extension in ["obj", "dll"] {
        let image = fixture(&format!("codeview/types.O0.{extension}"));
        let unit = image.codeview.unit_types();
        let members = |name: &str| {
            let definition = unit
                .definitions
                .iter()
                .find(|definition| definition.name == name)
                .unwrap_or_else(|| panic!("{extension}: {name}"));
            assert_eq!(
                definition.compatible_with,
                [Convention::SysV, Convention::Win64],
                "{name}"
            );
            definition.members.join(" ")
        };
        assert_eq!(members("struct bits"), "uint8_t gap_0x0[0x1];");
        assert_eq!(members("union cell"), "int32_t number; float real;");
        assert_eq!(
            members("struct holder"),
            "int32_t level; union cell cell; struct bits bits[2]; uint8_t gap_0xa[0x6]; \
             int32_t (*handler)(int32_t, void *); uint8_t gap_0x18[0x4]; \
             uint8_t gap_0x1c[0x4]; int64_t tail; uint8_t gap_0x28[0x4]; \
             uint8_t gap_0x2c[0x4]; const int8_t **names;"
        );
        let paths = |members: &[vlk_types::types::Member]| -> Vec<(i64, String)> {
            members
                .iter()
                .filter(|member| member.structure == "holder" && member.offset == 4)
                .map(|member| (member.offset, member.name.clone()))
                .collect()
        };
        assert_eq!(paths(&unit.members), [(4, "cell.number".into())]);
        assert_eq!(paths(&unit.embedded_members), [(4, "cell".into())]);
        assert_eq!(paths(&unit.union_members), [(4, "cell.real".into())]);
        let graph = call_unit(&image).graph;
        let level = graph
            .types
            .values()
            .find(|ty| ty.tag == gimli::DW_TAG_enumeration_type.0)
            .expect("the enumeration");
        assert_eq!(
            level.enumerators,
            [
                ("LOW".into(), -3),
                ("HIGH".into(), 7),
                ("WIDE".into(), 100000)
            ]
        );
        assert!(level.complete);
    }
}

/// The records of `class` with its list of `fields`, whose number is `count`.
fn class(fields: &[Vec<u8>], count: u16, properties: u16, size: u16) -> types::Types {
    let mut class = count.to_le_bytes().to_vec();
    class.extend(properties.to_le_bytes());
    class.extend(0x1002u32.to_le_bytes());
    class.extend([0; 8]);
    class.extend(size.to_le_bytes());
    class.extend(b"Shape\0");
    let mut base = vec![0; 16];
    base.extend(8u16.to_le_bytes());
    base.extend(b"Base\0");
    let mut first = field(
        leaf::MEMBER,
        3,
        &[&0x74u32.to_le_bytes()[..], &[0, 0], b"a\0"],
    );
    first.extend(field(
        leaf::MEMBER,
        3,
        &[&0x74u32.to_le_bytes()[..], &[4, 0], b"b\0"],
    ));
    base[..2].copy_from_slice(&2u16.to_le_bytes());
    base[4..8].copy_from_slice(&0x1000u32.to_le_bytes());
    let records = [
        record(leaf::FIELDLIST, &first),
        record(leaf::STRUCTURE, &base),
        record(leaf::FIELDLIST, &fields.concat()),
        record(leaf::CLASS, &class),
    ];
    types::Types::read(&records.concat(), 0x1000)
}

fn field(kind: u16, attributes: u16, parts: &[&[u8]]) -> Vec<u8> {
    let mut field = [&kind.to_le_bytes()[..], &attributes.to_le_bytes()].concat();
    field.extend(parts.concat());
    let padding = field.len().next_multiple_of(4) - field.len();
    field.extend((1..=padding).rev().map(|left| 0xf0 | left as u8));
    field
}

#[test]
fn a_class_with_a_base_and_methods_is_defined_and_not_passed_as_one_of_c() {
    let base = field(leaf::BCLASS, 3, &[&0x1001u32.to_le_bytes(), &[8, 0]]);
    let table = field(leaf::VFUNCTAB, 0, &[&0x623u32.to_le_bytes()]);
    let method = field(leaf::ONEMETHOD, 4 << 2 | 3, &[&[0; 8], b"area\0"]);
    let overloads = field(leaf::METHOD, 2, &[&[0; 4], b"scale\0"]);
    let shared = field(leaf::STMEMBER, 3, &[&0x74u32.to_le_bytes(), b"count\0"]);
    let width = field(
        leaf::MEMBER,
        3,
        &[&0x74u32.to_le_bytes()[..], &[16, 0], b"width\0"],
    );
    let fields = [base, table, method, overloads, shared, width];
    let types = class(&fields, 7, 0, 24);
    let layout = types.layout(0x1003, 16).expect("a layout");
    assert_eq!((layout.size, layout.alignment), (24, Some(8)));
    assert!(!layout.trivial);
    let (definition, _) = &types.definitions()[&0x1003];
    assert_eq!(definition.name, "struct Shape");
    let expected = [
        "uint8_t gap_0x0[0x8];",
        "uint8_t gap_0x8[0x8];",
        "int32_t width;",
    ];
    assert_eq!(definition.members[..3], expected);
    assert!(definition.compatible_with.is_empty());
    // A count that does not agree with the list leaves the class unknown.
    assert!(class(&fields, 6, 0, 24).layout(0x1003, 16).is_none());
}

#[test]
fn a_packed_structure_has_its_members_where_the_record_says() {
    let member = |ty: u32, at: u8, name: &[u8]| {
        field(leaf::MEMBER, 3, &[&ty.to_le_bytes()[..], &[at, 0], name])
    };
    let fields = [member(0x20, 0, b"kind\0"), member(0x74, 1, b"value\0")];
    let types = class(&fields, 2, 1, 5);
    let layout = types.layout(0x1003, 16).expect("a layout");
    assert_eq!((layout.size, layout.alignment), (5, None));
    let (definition, _) = &types.definitions()[&0x1003];
    assert_eq!(definition.members, ["uint8_t kind;", "int32_t value;"]);
    assert_eq!((definition.size, definition.alignment), (5, None));
}

#[test]
fn a_method_takes_its_object_first() {
    let method = |ret: u32, this: u32, adjustment: u32| {
        let list = [1u32, 0x74].map(u32::to_le_bytes).concat();
        let mut method = [ret, 0x1000, this].map(u32::to_le_bytes).concat();
        method.extend([0, 0, 1, 0]);
        method.extend(0x1000u32.to_le_bytes());
        method.extend(adjustment.to_le_bytes());
        let records = [
            record(leaf::ARGLIST, &list),
            record(leaf::MFUNCTION, &method),
        ];
        types::Types::read(&records.concat(), 0x1000).procedure(0x1001)
    };
    let convention = Convention::Win64;
    assert_eq!(
        method(3, 0x603, 0),
        Some((3, vec![0x603, 0x74], false, convention))
    );
    assert_eq!(method(3, 0, 0), Some((3, vec![0x74], false, convention)));
    assert_eq!(method(3, 0x603, 8), None);
}

/// A list of fields may be cut in two, the first part with the index of the second.
#[test]
fn a_list_of_fields_goes_on_in_another_record() {
    let member = |name: &str, at: u16| {
        let mut field = leaf::MEMBER.to_le_bytes().to_vec();
        field.extend(3u16.to_le_bytes());
        field.extend(0x74u32.to_le_bytes());
        field.extend(at.to_le_bytes());
        field.extend(name.as_bytes());
        field.push(0);
        field
    };
    let mut first = member("x", 0);
    // Two bytes to the next multiple of four, then the index.
    first.extend([0xf2, 0xf1]);
    first.extend(leaf::INDEX.to_le_bytes());
    first.extend([0, 0]);
    let list = |next: u32| [first.clone(), next.to_le_bytes().to_vec()].concat();
    let mut structure = 2u16.to_le_bytes().to_vec();
    structure.extend([0, 0]);
    structure.extend(0x1001u32.to_le_bytes());
    structure.extend([0; 8]);
    structure.extend(8u16.to_le_bytes());
    structure.extend(b"pair\0");
    let read = |next: u32| {
        let records = [
            record(leaf::FIELDLIST, &member("y", 4)),
            record(leaf::FIELDLIST, &list(next)),
            record(leaf::STRUCTURE, &structure),
        ];
        types::Types::read(&records.concat(), 0x1000)
    };
    let types = read(0x1000);
    let (definition, _) = &types.definitions()[&0x1002];
    assert_eq!(definition.members, ["int32_t x;", "int32_t y;"]);
    assert!(read(0x1001).definitions().is_empty());
}

#[test]
fn a_pdb_and_dwarf_give_a_structure_the_same_parts() {
    let codeview = fixture("codeview/structs.O0.dll");
    let dwarf = fixture("metrics/structs.win64.O0.debug.dll");
    let codeview = codeview.codeview.unit_types();
    let function = crate::loader::named(&dwarf, "flags_level");
    let types = crate::loader::dwarf::function_types(&dwarf, function.addr).expect("types");
    let dwarf = crate::loader::dwarf::unit_types(&dwarf, &types);
    for name in ["struct rect", "struct record", "struct flags", "union word"] {
        let parts = |unit: &UnitTypes| {
            let found = unit.definitions.iter().find(|found| found.name == name);
            let found = found.unwrap_or_else(|| panic!("{name}"));
            let gaps = found.members.iter().filter(|text| text.contains(" gap_"));
            (
                found.fields.clone(),
                gaps.cloned().collect::<Vec<_>>(),
                found.members.len(),
                found.contains.clone(),
                (found.size, found.alignment, found.compatible_with.clone()),
            )
        };
        assert_eq!(parts(&codeview), parts(&dwarf), "{name}");
    }
}

/// `union { struct { int a, b; }; long long c; };` in a structure, whose members
/// are listed as its own.
#[test]
fn members_that_overlap_are_laid_out_as_the_union_they_were_in() {
    use vlk_types::types::abi::LayoutKind;
    let member = |ty: u32, name: &str, at: u16| {
        let mut field = leaf::MEMBER.to_le_bytes().to_vec();
        field.extend(3u16.to_le_bytes());
        field.extend(ty.to_le_bytes());
        field.extend(at.to_le_bytes());
        field.extend(name.as_bytes());
        field.push(0);
        let padding = field.len().next_multiple_of(4) - field.len();
        field.extend((1..=padding).rev().map(|left| 0xf0 | left as u8));
        field
    };
    let read = |kind: u16, members: &[(u32, &str, u16)], size: u16| {
        let mut structure = (members.len() as u16).to_le_bytes().to_vec();
        structure.extend([0, 0]);
        structure.extend(0x1000u32.to_le_bytes());
        if kind == leaf::STRUCTURE {
            structure.extend([0; 8]);
        }
        structure.extend(size.to_le_bytes());
        structure.extend(b"mixed\0");
        let fields: Vec<u8> = members
            .iter()
            .flat_map(|(ty, name, at)| member(*ty, name, *at))
            .collect();
        types::Types::read(
            &[record(leaf::FIELDLIST, &fields), record(kind, &structure)].concat(),
            0x1000,
        )
    };
    let inner = [(0x74, "a", 0), (0x74, "b", 4), (0x13, "c", 0)];
    let union = read(leaf::UNION, &inner, 8);
    let LayoutKind::Union(fields) = union.layout(0x1001, 16).expect("a layout").kind else {
        panic!("a union");
    };
    assert_eq!(fields.len(), 2);
    let (definition, _) = &union.definitions()[&0x1001];
    assert_eq!(definition.members, ["int64_t c;"]);

    // The bytes of a structure without a name are the union's largest member.
    let narrow = read(leaf::UNION, &[inner[0], inner[1], (0x74, "c", 0)], 8);
    let (definition, _) = &narrow.definitions()[&0x1001];
    assert_eq!(definition.members, ["int32_t c;", "uint8_t gap_0x0[0x8];"]);
    assert_eq!(
        definition.compatible_with,
        [Convention::SysV, Convention::Win64]
    );

    let shifted = inner.map(|(ty, name, at)| (ty, name, at + 8));
    let members = [&[(0x74, "first", 0)][..], &shifted, &[(0x74, "last", 16)]].concat();
    let types = read(leaf::STRUCTURE, &members, 24);
    let LayoutKind::Struct(fields) = types.layout(0x1001, 16).expect("a layout").kind else {
        panic!("a structure");
    };
    assert_eq!(fields.len(), 3);
    assert_eq!(fields[1].bit_offset, 64);
    assert_eq!(fields[1].layout, union.layout(0x1001, 16).unwrap());
    let (definition, _) = &types.definitions()[&0x1001];
    assert_eq!(
        definition.members,
        [
            "int32_t first;",
            "uint8_t gap_0x4[0x4];",
            "uint8_t gap_0x8[0x8];",
            "int32_t last;",
            "uint8_t gap_0x14[0x4];"
        ]
    );
    assert_eq!(
        definition.compatible_with,
        [Convention::SysV, Convention::Win64]
    );
    // A member in the middle of another is of no union that starts there.
    let types = read(leaf::STRUCTURE, &[(0x13, "a", 0), (0x74, "b", 4)], 8);
    assert!(types.layout(0x1001, 16).is_none());
}

#[test]
fn data_symbols_give_names_and_types_to_what_a_stripped_image_holds() {
    use vlk_types::types::CType;
    let image = fixture("codeview/types.O0.dll");
    let unit = image.codeview.unit_types();
    let found: std::collections::BTreeMap<&str, (String, u64)> = unit
        .globals
        .iter()
        .map(|(address, ty, size)| {
            let name = image.data_symbols[address].as_str();
            (name, (ty.to_string(), *size))
        })
        .collect();
    let integer = (CType::I32.to_string(), 4);
    assert_eq!(found["counter"], integer);
    assert_eq!(found["calls"], integer);
    assert_eq!(found["shared"], ("struct holder".into(), 56));
    // A string is data under a name the compiler makes of its text.
    let image = fixture("codeview/l4_memory.O0.dll");
    let names: Vec<&str> = image.data_symbols.values().map(String::as_str).collect();
    assert_eq!(names, ["banner", "g_counter"]);
}

/// A PDB made for others has only the public symbols; the modules' are taken out.
#[test]
fn public_symbols_name_functions_without_a_procedure() {
    let root = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    let scratch = root.join("target/codeview-public");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = root.join("tests/fixtures/codeview");
    let mut pdb = std::fs::read(source.join("loops.O0.pdb")).unwrap();
    for block in pdb.chunks_mut(4096) {
        // The signature of a module's stream and the kind of its first record.
        if block.starts_with(&[4, 0, 0, 0]) && block.get(6..8) == Some(&[0x01, 0x11]) {
            block[0] = 0;
        }
    }
    std::fs::write(scratch.join("loops.O0.pdb"), pdb).unwrap();
    let path = scratch.join("loops.O0.dll");
    std::fs::copy(source.join("loops.O0.dll"), &path).unwrap();
    let image = crate::loader::load_file(&path).unwrap();
    std::fs::remove_dir_all(&scratch).unwrap();
    assert!(image.codeview.procedures.is_empty());
    for name in ["count_bits", "sum_until", "sum_till_neg", "sum_until_zero"] {
        let function = crate::loader::named(&image, name);
        assert!(
            function
                .sources
                .contains(&crate::loader::NameSource::CodeView)
        );
    }
}

#[test]
fn a_modifier_qualifies_the_scalar_it_changes() {
    let modified = |inner: u32, flags: u8| {
        let data = [inner.to_le_bytes().as_slice(), &[flags, 0]].concat();
        (leaf::MODIFIER, data)
    };
    let mut types = super::types::Types::default();
    types.records.insert(0x1000, modified(0x74, 2));
    types.records.insert(0x1001, modified(0x1000, 1));
    let pointer = [0x1000u32.to_le_bytes(), 0x1000cu32.to_le_bytes()].concat();
    types.records.insert(0x1002, (leaf::POINTER, pointer));
    types.records.insert(0x1003, modified(0x1002, 2));
    let spelled = |index| types.spelling(index, 16).unwrap().to_string();
    assert_eq!(spelled(0x1000), "volatile int32_t");
    assert_eq!(spelled(0x1001), "const volatile int32_t");
    assert_eq!(spelled(0x1002), "volatile int32_t *");
    for (index, faithful) in [
        (0x1000, true),
        (0x1001, true),
        (0x1002, true),
        (0x1003, false),
    ] {
        assert_eq!(types.faithful(index, false), faithful, "{index:#x}");
    }
}

#[test]
fn streams_are_read_from_pages_of_each_size() {
    let own = include_bytes!("../../../../../tests/fixtures/codeview/loops.O0.pdb");
    let source = msf::Msf::open(own).unwrap();
    let streams: Vec<Vec<u8>> = (0..).map_while(|index| source.stream(index)).collect();
    for size in [512usize, 8192, 32768] {
        // The header, two maps of free pages, the page that lists the directory's own,
        // and then the streams.
        let mut pages = vec![vec![0; size]; 4];
        let mut place = |bytes: &[u8]| -> Vec<u32> {
            bytes
                .chunks(size)
                .map(|chunk| {
                    let mut page = chunk.to_vec();
                    page.resize(size, 0);
                    pages.push(page);
                    pages.len() as u32 - 1
                })
                .collect()
        };
        let mut directory = vec![streams.len() as u32];
        directory.extend(streams.iter().map(|stream| stream.len() as u32));
        for stream in &streams {
            directory.extend(place(stream));
        }
        let directory: Vec<u8> = directory.into_iter().flat_map(u32::to_le_bytes).collect();
        let listed: Vec<u8> = place(&directory)
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
        pages[3][..listed.len()].copy_from_slice(&listed);
        pages[0][..32].copy_from_slice(&own[..32]);
        let header = [size, 1, pages.len(), directory.len(), 0, 3];
        for (at, value) in header.into_iter().enumerate() {
            pages[0][32 + at * 4..][..4].copy_from_slice(&(value as u32).to_le_bytes());
        }
        let bytes = pages.concat();
        let read = msf::Msf::open(&bytes).unwrap();
        for (index, stream) in streams.iter().enumerate() {
            assert_eq!(read.stream(index).as_ref(), Some(stream), "{size}: {index}");
        }
        assert_eq!(read.modules(), source.modules(), "{size}");
    }
}

#[test]
fn the_count_of_a_variadic_function_may_include_the_entry_for_the_others() {
    let procedure = |count: u16, args: &[u32]| {
        let mut list = (args.len() as u32).to_le_bytes().to_vec();
        list.extend(args.iter().flat_map(|arg| arg.to_le_bytes()));
        let mut procedure = 0x74u32.to_le_bytes().to_vec();
        procedure.extend([0, 0]);
        procedure.extend(count.to_le_bytes());
        procedure.extend(0x1000u32.to_le_bytes());
        let records = [
            record(leaf::ARGLIST, &list),
            record(leaf::PROCEDURE, &procedure),
        ];
        types::Types::read(&records.concat(), 0x1000).procedure(0x1001)
    };
    for count in [1, 2] {
        let read = procedure(count, &[0x670, 0]);
        assert_eq!(
            read,
            Some((0x74, vec![0x670], true, Convention::Win64)),
            "{count}"
        );
    }
    assert_eq!(procedure(0, &[0x670, 0]), None);
    assert_eq!(procedure(3, &[0x670, 0]), None);
    assert_eq!(
        procedure(1, &[0x670]),
        Some((0x74, vec![0x670], false, Convention::Win64))
    );
    assert_eq!(procedure(1, &[0x670, 0x74]), None);
    assert_eq!(procedure(2, &[0, 0x74]), None);
}
