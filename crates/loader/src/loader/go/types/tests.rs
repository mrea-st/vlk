use super::*;

#[test]
fn reads_runtime_types_in_both_go_fixtures() {
    for fixture in ["go_probe", "go_stripped", "go_probe_arm64_1_27"] {
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/fixtures")
            .join(fixture);
        let image = crate::loader::load_file(&path).unwrap();
        let types = read(&image);
        assert!(!types.layouts.is_empty(), "{fixture}");
        // Types named only as a field, an element or a parameter are
        // reached through the descriptors that name them.
        let names: BTreeSet<&str> = types.names.values().map(String::as_str).collect();
        for name in [
            "string",
            "*runtime.g",
            "runtime.stack",
            "[]uint8",
            "error",
            "func()",
        ] {
            assert!(names.contains(name), "{fixture}: {name}");
        }
        assert!(
            types.names.keys().all(|address| address % 8 == 0),
            "{fixture}"
        );
        // Each interface table joins a named interface and a named type.
        let joined: BTreeSet<(&str, &str)> = types
            .tables
            .values()
            .map(|(interface, ty)| (types.names[ty].as_str(), types.names[interface].as_str()))
            .collect();
        let expected = if fixture == "go_probe_arm64_1_27" {
            ("maps.unhashableTypeError", "error")
        } else {
            ("runtime.errorString", "error")
        };
        assert!(joined.contains(&expected), "{fixture}: {joined:?}");
        assert!(
            types.tables.keys().all(|address| address % 8 == 0),
            "{fixture}"
        );
        // A method returning a string returns in two registers, through
        // an interface and called directly; one returning nothing, in none.
        let function = |name: &str| {
            image
                .functions
                .values()
                .find(|function| function.name.as_deref() == Some(name))
                .map(|function| function.addr)
                .expect(name)
        };
        for name in ["runtime.errorString.Error", "runtime.(*errorString).Error"] {
            assert_eq!(
                types.methods.get(&function(name)),
                Some(&Some(2)),
                "{fixture}: {name}"
            );
        }
        assert!(
            types.methods.values().any(|results| *results == Some(0)),
            "{fixture}"
        );
        assert!(
            types
                .methods
                .keys()
                .all(|address| image.functions.contains_key(address)),
            "{fixture}"
        );
    }
}

fn sample() -> Image {
    let mut bytes = vec![0; 2048];
    for (at, value) in [
        (0, 64u64),
        (56, 0x1100),
        (64, 4),
        (72, 4),
        (256, 0x1200),
        (264, 0x1300),
        (272, 0),
        (280, 0x1210),
        (288, 0x1340),
        (296, 16),
        (304, 0x1220),
        (312, 0x1380),
        (320, 40),
        (328, 0x1230),
        (336, 0x13c0),
        (344, 56),
    ] {
        bytes[at..at + 8].copy_from_slice(&value.to_le_bytes());
    }
    bytes[20] = 2;
    bytes[21] = 8;
    bytes[22] = 8;
    bytes[23] = 25;
    bytes[40..44].copy_from_slice(&0x240i32.to_le_bytes());
    for (at, name) in [
        (0x200, "Title"),
        (0x210, "Items"),
        (0x220, "Value"),
        (0x230, "Count"),
        (0x240, "*demo.Record"),
    ] {
        bytes[at + 1] = name.len() as u8;
        bytes[at + 2..at + 2 + name.len()].copy_from_slice(name.as_bytes());
    }
    for (at, kind, size) in [
        (0x300, 24, 16u64),
        (0x340, 23, 24),
        (0x380, 20, 16),
        (0x3c0, 6, 8),
    ] {
        bytes[at..at + 8].copy_from_slice(&size.to_le_bytes());
        bytes[at + 21] = 8;
        bytes[at + 22] = 8;
        bytes[at + 23] = kind;
    }
    Image::from_code(Isa::X86_64, 0x1000, bytes)
}

#[test]
fn structure_names_fields_and_shape_offsets_are_exact() {
    let image = sample();
    let reader = Reader {
        image: &image,
        start: 0x1000,
        end: 0x1800,
        map: None,
    };
    let layout = reader.structure(0x1000).unwrap();
    assert_eq!(layout.definition.name, "struct go_demo_Record_1000");
    assert_eq!(layout.definition.size, 64);
    assert_eq!(
        layout
            .members
            .iter()
            .map(|member| (member.name.as_str(), member.offset))
            .collect::<Vec<_>>(),
        [
            ("Title.ptr", 0),
            ("Title.len", 8),
            ("Items.ptr", 16),
            ("Items.len", 24),
            ("Items.cap", 32),
            ("Value.type", 40),
            ("Value.data", 48),
            ("Count", 56)
        ]
    );
    assert!(reader.structure(u64::MAX - 8).is_none());
    assert!(reader.name(u64::MAX).is_none());
}

#[test]
fn malformed_layouts_are_refused() {
    for (at, bytes) in [
        (272, 1u64.to_le_bytes().to_vec()),
        (296, 0u64.to_le_bytes().to_vec()),
        (64, u64::MAX.to_le_bytes().to_vec()),
        (21, vec![16]),
        (0x241, vec![255; 5]),
        (344, u64::MAX.to_le_bytes().to_vec()),
    ] {
        let mut image = sample();
        image.bytes[at..at + bytes.len()].copy_from_slice(&bytes);
        let reader = Reader {
            image: &image,
            start: 0x1000,
            end: 0x1800,
            map: None,
        };
        assert!(reader.structure(0x1000).is_none(), "offset {at}");
    }
}

#[test]
fn standalone_shapes_require_valid_runtime_types() {
    use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt};
    use vlk_types::types::Param;

    let image = sample();
    let types = Types {
        start: 0x1000,
        end: 0x1800,
        ..Types::default()
    };
    for (addr, name, fields) in [
        (0x1300, "struct go_string", vec!["ptr", "len"]),
        (0x1340, "struct go_slice", vec!["ptr", "len", "cap"]),
        (0x1380, "struct go_iface", vec!["type", "data"]),
    ] {
        let layout = types.layout(&image, addr).unwrap();
        assert_eq!(layout.definition.name, name);
        assert_eq!(
            layout
                .members
                .iter()
                .map(|member| member.name.as_str())
                .collect::<Vec<_>>(),
            fields
        );
        assert!(
            layout
                .members
                .iter()
                .all(|member| member.structure == name[7..])
        );
        for (index, field) in fields.iter().enumerate() {
            let mut ir = FunctionIr::single_block(
                Isa::X86_64,
                vec![Stmt::ret(Expr::Load {
                    addr: Box::new(Expr::bin(
                        BinOp::Add,
                        Expr::reg(7, 64),
                        Expr::number(index as u64 * 8),
                    )),
                    width: 8,
                    signed: false,
                })],
            );
            ir.name = Some("read_value".into());
            ir.ret_type = CType::U64;
            ir.params.push(Param {
                index: 7,
                name: "value".into(),
                ty: CType::pointer_to(CType::Named(name.into())),
            });
            ir.members = layout.members.clone();
            ir.definitions.push(layout.definition.clone());
            let code = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
            assert!(code.contains(&format!("value->{field}")), "{code}");
            let source = format!(
                "#include <stdint.h>\n#include <string.h>\n{code}\nint main(void) {{ {name} value; for (uint64_t i = 0; i < 100; ++i) {{ uint64_t bits = i * UINT64_C(0xfedcba987654321); memcpy((char *)&value + {}, &bits, 8); if (read_value(&value) != bits) return 1; }} return 0; }}\n",
                index * 8
            );
            let scratch = std::env::temp_dir().join(format!(
                "vlk-go-shape-{}-{addr:x}-{index}",
                std::process::id()
            ));
            std::fs::create_dir_all(&scratch).unwrap();
            let input = scratch.join("shape.c");
            std::fs::write(&input, &source).unwrap();
            for level in ["-O0", "-O2"] {
                let executable = scratch.join(level);
                let output = std::process::Command::new("clang")
                    .args(["-fwrapv", "-fno-strict-aliasing", level])
                    .arg(&input)
                    .arg("-o")
                    .arg(&executable)
                    .output()
                    .unwrap();
                assert!(
                    output.status.success(),
                    "{source}\n{}",
                    String::from_utf8_lossy(&output.stderr)
                );
                assert!(
                    std::process::Command::new(executable)
                        .status()
                        .unwrap()
                        .success()
                );
            }
            std::fs::remove_dir_all(scratch).unwrap();
        }
    }
    assert!(types.layout(&image, 0x13c0).is_none());
    assert!(types.layout(&image, u64::MAX).is_none());
}

#[test]
fn printed_shapes_and_record_layout_compile_with_exact_offsets() {
    use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt};
    use vlk_types::types::Param;
    let image = sample();
    let reader = Reader {
        image: &image,
        start: 0x1000,
        end: 0x1800,
        map: None,
    };
    let layout = reader.structure(0x1000).unwrap();
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::ret(Expr::Load {
            addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(56))),
            width: 8,
            signed: false,
        })],
    );
    ir.name = Some("record_count".into());
    ir.ret_type = CType::U64;
    ir.params.push(Param {
        index: 7,
        name: "record".into(),
        ty: CType::pointer_to(CType::Named(layout.definition.name.clone())),
    });
    ir.members = layout.members;
    ir.definitions = shapes();
    ir.definitions.push(layout.definition);
    let symbols = vlk_render::render::Symbols::default();
    let symbols = vlk_render::render::FunctionSymbols::new(&symbols);
    let unit = vlk_render::render::render_with_symbols(&ir, &[], &symbols, &[], None).unwrap();
    let code = unit.code();
    assert!(code.contains("record->Count"), "{code}");
    let definitions = vlk_render::render::joined([&unit, &unit]).declarations;
    assert_eq!(definitions.matches("struct go_string {").count(), 1);
    let source = format!(
        "#include <stdint.h>\n#include <stddef.h>\n{definitions}\n_Static_assert(sizeof(struct go_demo_Record_1000) == 64, \"size\");\n_Static_assert(offsetof(struct go_demo_Record_1000, Items.cap) == 32, \"capacity\");\n_Static_assert(offsetof(struct go_demo_Record_1000, Value.data) == 48, \"data\");\n"
    );
    let scratch = std::env::temp_dir().join(format!("vlk-go-layout-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).unwrap();
    let input = scratch.join("layout.c");
    std::fs::write(&input, &source).unwrap();
    let output = std::process::Command::new("clang")
        .args(["-std=c11", "-fsyntax-only"])
        .arg(&input)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{source}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    std::fs::remove_dir_all(scratch).unwrap();
}

#[test]
fn a_map_descriptor_has_the_size_of_its_release() {
    let root = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    for (release, size) in [
        ("1.19", 88),
        ("1.22", 88),
        ("1.23", 88),
        ("1.24", 112),
        ("1.26", 112),
        ("1.27", 136),
    ] {
        let path = root.join(format!("tests/fixtures/compilers/go_probe.go{release}"));
        let image = crate::loader::load_file(&path).unwrap();
        let version = crate::loader::go::version(&image).unwrap();
        assert!(version.starts_with(&format!("go{release}.")), "{version}");
        assert_eq!(super::map_descriptor(version), Some(size), "{version}");
    }
    let experiment = "go1.25.1 X:noswissmap";
    assert_eq!(super::map_descriptor(experiment), Some(88));
    let development = "devel go1.28-0123abcdef Mon Jan 5";
    assert_eq!(super::map_descriptor(development), Some(136));
    assert_eq!(super::map_descriptor("unknown"), None);
}

/// A map with one method, which returns a string.
#[test]
fn the_methods_of_a_map_type_follow_its_descriptor() {
    let mut bytes = vec![0; 512];
    let mut put = |at: usize, value: &[u8]| bytes[at..at + value.len()].copy_from_slice(value);
    for (at, kind) in [(0, 21), (0x100, 19), (0x180, 24)] {
        put(at, &(if kind == 24 { 16u64 } else { 8 }).to_le_bytes());
        put(at + 21, &[8, 8, kind]);
    }
    put(20, &[1]);
    // One method, 16 bytes past the record, with its type and its function.
    put(112 + 4, &1u16.to_le_bytes());
    put(112 + 8, &16u32.to_le_bytes());
    for (at, value) in [(4, 0x100i32), (8, 0x40), (12, 0x40)] {
        put(128 + at, &value.to_le_bytes());
    }
    put(0x100 + 50, &1u16.to_le_bytes());
    put(0x100 + 56, &0x1180u64.to_le_bytes());
    let image = Image::from_code(Isa::X86_64, 0x1000, bytes);
    let methods = |map| {
        let reader = super::Reader {
            image: &image,
            start: 0x1000,
            end: 0x1200,
            map,
        };
        reader.methods(0x1000, 21, 9)
    };
    assert_eq!(methods(Some(112)), [(0x40, Some(2)); 2]);
    assert!(methods(Some(136)).is_empty());
    assert!(methods(None).is_empty());
}

#[test]
fn a_field_c_cannot_name_leaves_the_others_known() {
    // The first field takes a word of C for its name; the second, that of the first.
    for (at, name, left) in [(0x200, "short", "Items.ptr"), (0x210, "Title", "Title.ptr")] {
        let mut image = sample();
        image.bytes[at + 1] = name.len() as u8;
        image.bytes[at + 2..at + 2 + name.len()].copy_from_slice(name.as_bytes());
        let reader = Reader {
            image: &image,
            start: 0x1000,
            end: 0x1800,
            map: None,
        };
        let layout = reader.structure(0x1000).unwrap();
        assert_eq!(layout.members[0].name, left);
        assert_eq!(layout.members.last().unwrap().name, "Count");
        assert_eq!(layout.members.last().unwrap().offset, 56);
        let gaps = layout.definition.members.iter();
        assert_eq!(gaps.filter(|line| line.contains("go_padding_")).count(), 1);
    }
}

#[test]
fn a_float_is_a_member() {
    let mut image = sample();
    image.bytes[0x3c0 + 23] = 14;
    let reader = Reader {
        image: &image,
        start: 0x1000,
        end: 0x1800,
        map: None,
    };
    let layout = reader.structure(0x1000).unwrap();
    let float = layout.members.last().unwrap();
    assert_eq!((float.name.as_str(), float.offset), ("Count", 56));
    assert_eq!(float.ty, CType::Named("double".into()));
    assert!(!layout.definition.contains.contains(&"double".to_owned()));
}

#[test]
fn an_array_of_numbers_is_a_member() {
    let mut image = sample();
    let mut put =
        |at: usize, bytes: &[u8]| image.bytes[at..at + bytes.len()].copy_from_slice(bytes);
    // The value becomes an array of four integers of 32 bits.
    put(312, &0x1480u64.to_le_bytes());
    put(0x480, &16u64.to_le_bytes());
    put(0x480 + 21, &[4, 4, 17]);
    put(0x480 + 48, &0x1400u64.to_le_bytes());
    put(0x480 + 64, &4u64.to_le_bytes());
    put(0x400, &4u64.to_le_bytes());
    put(0x400 + 21, &[4, 4, 5]);
    let structure = |image: &Image| {
        let reader = Reader {
            image,
            start: 0x1000,
            end: 0x1800,
            map: None,
        };
        reader.structure(0x1000).unwrap()
    };
    let layout = structure(&image);
    assert_eq!(layout.definition.members[2], "int32_t Value[4];");
    let array = layout.members.iter().find(|member| member.name == "Value");
    let array = array.unwrap();
    assert_eq!(array.ty, CType::Array(Box::new(CType::I32)));
    assert_eq!((array.offset, array.width), (40, 16));
    // Its size is not that of its elements.
    image.bytes[0x480 + 64] = 5;
    let gap = &structure(&image).definition.members[2];
    assert_eq!(gap, "uint8_t go_padding_28[16];");
}

#[test]
fn a_structure_held_by_value_gives_its_fields() {
    let mut image = sample();
    let mut put =
        |at: usize, bytes: &[u8]| image.bytes[at..at + bytes.len()].copy_from_slice(bytes);
    // The value becomes a structure of two counts.
    put(312, &0x1500u64.to_le_bytes());
    put(0x500, &16u64.to_le_bytes());
    put(0x500 + 20, &[2, 8, 8, 25]);
    put(0x500 + 40, &0x5f0i32.to_le_bytes());
    for (at, value) in [
        (56, 0x1580u64),
        (64, 2),
        (72, 2),
        (0x80, 0x15e0),
        (0x88, 0x13c0),
        (0x90, 0),
        (0x98, 0x1230),
        (0xa0, 0x13c0),
        (0xa8, 8),
    ] {
        put(0x500 + at, &value.to_le_bytes());
    }
    put(0x5e0, b"\0\x05First");
    put(0x5f0, b"\0\x0a*demo.Pair");
    let reader = Reader {
        image: &image,
        start: 0x1000,
        end: 0x1800,
        map: None,
    };
    let layout = reader.structure(0x1000).unwrap();
    let pair = "struct go_demo_Pair_1500".to_owned();
    assert_eq!(layout.definition.members[2], format!("{pair} Value;"));
    assert!(layout.definition.contains.contains(&pair));
    let [held] = &layout.held[..] else {
        panic!("{:?}", layout.held);
    };
    assert_eq!((&held.name, held.size), (&pair, 16));
    assert_eq!(held.members, ["int64_t First;", "int64_t Count;"]);
    let members = layout.members.iter();
    let members: Vec<_> = members
        .map(|member| (member.name.as_str(), member.offset))
        .skip(5)
        .collect();
    assert_eq!(
        members,
        [("Value.First", 40), ("Value.Count", 48), ("Count", 56)]
    );
}
