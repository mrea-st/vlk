use super::*;

#[test]
fn printed_members_preserve_declared_types_and_access_widths() {
    let address = |offset| Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::Const(offset));
    let load = |offset, width, signed| Expr::Load {
        addr: Box::new(address(offset)),
        width,
        signed,
    };
    let store = |offset, width, value| Stmt::store(address(offset), value, width);
    let mut cases = Vec::new();
    let mut case = |name: &str, mut stmts: Vec<Stmt>, value: Expr| {
        stmts.push(Stmt::ret(value));
        cases.push((name.to_owned(), stmts));
    };
    case("adjacent_fields", Vec::new(), load(0, 8, false));
    for (name, offset, width) in [("partial_byte", 8, 1), ("partial_word", 10, 2)] {
        case(
            name,
            vec![
                store(8, 8, Expr::Const(0x0123_4567_89ab_cdef)),
                store(offset, width, Expr::Const(0xbeef)),
            ],
            load(8, 8, false),
        );
    }
    for (name, offset, signed) in [
        ("unsigned_from_signed", 16, false),
        ("signed_from_signed", 16, true),
        ("signed_from_unsigned", 20, true),
    ] {
        case(
            name,
            vec![store(offset, 4, Expr::Const(0x8123_4567))],
            load(offset, 4, signed),
        );
    }
    case(
        "pointer_integer_bits",
        vec![store(24, 8, Expr::Const(REGION + 0x4000))],
        Expr::bin(BinOp::Xor, load(24, 8, false), Expr::Const(0x55)),
    );
    case(
        "pointer_byte_arithmetic",
        vec![store(24, 8, Expr::Const(REGION + 0x4000))],
        Expr::bin(BinOp::Add, load(24, 8, false), Expr::Const(1)),
    );
    for (name, value) in [
        ("pointer_integer_store", Expr::Const(0x8123_4567)),
        ("pointer_null_store", Expr::Const(0)),
        ("pointer_value_store", Expr::reg(6, 64)),
    ] {
        case(name, vec![store(24, 8, value)], load(24, 8, false));
    }
    case(
        "pointer_partial_store",
        vec![
            store(24, 8, Expr::Const(REGION + 0x4000)),
            store(25, 1, Expr::Const(0x80)),
        ],
        load(24, 8, false),
    );
    case(
        "pointer_partial_read",
        vec![store(24, 8, Expr::Const(REGION + 0x4234))],
        load(24, 4, false),
    );
    case(
        "float_integer_read",
        vec![store(32, 4, Expr::Const(u64::from(1.25_f32.to_bits())))],
        load(32, 4, false),
    );
    case(
        "float_integer_write",
        vec![store(32, 4, Expr::reg(0, 32))],
        load(32, 4, false),
    );
    case(
        "float_add_store",
        vec![
            store(32, 4, Expr::Const(u64::from(1.25_f32.to_bits()))),
            store(
                32,
                4,
                Expr::apply(
                    Operation::FloatAdd(Precision::Single),
                    vec![
                        load(32, 4, false),
                        Expr::Const(u64::from(2.5_f32.to_bits())),
                    ],
                ),
            ),
        ],
        load(32, 4, false),
    );
    for (name, offset, width, precision) in [
        ("wide_float32_bits", 8, 8, Precision::Single),
        ("wide_float64_bits", 8, 8, Precision::Double),
        ("float_narrow_double_bits", 32, 4, Precision::Double),
        ("unknown_float32_bits", 56, 8, Precision::Single),
    ] {
        let (first, second) = match precision {
            Precision::Single => (u64::from(1.25_f32.to_bits()), u64::from(2.5_f32.to_bits())),
            Precision::Double => (1.1_f64.to_bits(), 2.2_f64.to_bits()),
        };
        case(
            name,
            vec![store(
                offset,
                width,
                Expr::apply(
                    Operation::FloatAdd(precision),
                    vec![Expr::Const(first), Expr::Const(second)],
                ),
            )],
            load(offset, width, false),
        );
    }
    case(
        "boolean_raw_byte",
        vec![store(36, 1, Expr::Const(2))],
        load(36, 1, false),
    );
    for (name, offset) in [
        ("array_raw_storage", 40),
        ("aggregate_raw_storage", 48),
        ("unknown_raw_storage", 56),
    ] {
        case(
            name,
            vec![store(offset, 8, Expr::Const(0x8123_4567_89ab_cdef))],
            load(offset, 8, false),
        );
    }
    let fields = vec![
        (0, "lo", CType::U32, 4),
        (4, "hi", CType::U32, 4),
        (8, "wide", CType::U64, 8),
        (16, "signed_value", CType::I32, 4),
        (20, "unsigned_value", CType::U32, 4),
        (24, "pointer", CType::pointer_to(CType::U32), 8),
        (32, "sample", CType::Named("float".to_owned()), 4),
        (36, "flag", CType::Named("bool".to_owned()), 1),
        (40, "array", CType::Array(Box::new(CType::U32)), 8),
        (48, "aggregate", CType::Named("struct pair".to_owned()), 8),
        (56, "unknown", CType::Void, 8),
    ];
    let candidates = cases
        .into_iter()
        .map(|(name, stmts)| {
            let mut ir = synthetic_ir(
                &name,
                vec![
                    Param {
                        index: 7,
                        name: "record".to_owned(),
                        ty: CType::pointer_to(CType::Named("struct record".to_owned())),
                    },
                    Param {
                        index: 6,
                        name: "target".to_owned(),
                        ty: CType::pointer_to(CType::int(1, false)),
                    },
                    Param {
                        index: 0,
                        name: "bits".to_owned(),
                        ty: CType::U32,
                    },
                ],
                CType::U64,
                stmts,
            );
            ir.members = fields
                .iter()
                .map(|(offset, name, ty, width)| Member {
                    structure: "record".to_owned(),
                    offset: *offset,
                    name: (*name).to_owned(),
                    ty: ty.clone(),
                    width: *width,
                })
                .collect();
            ir.accesses = vec![Access {
                register: 7,
                fields: fields
                    .iter()
                    .map(|(offset, _, _, width)| {
                        let width = if *offset == 0 { 8 } else { *width };
                        (*offset as u64, CType::int(width as u8, false))
                    })
                    .collect(),
            }];
            ir.definitions = vec![
                Definition {
                    name: "struct pair".to_owned(),
                    members: vec!["uint32_t lo;".to_owned(), "uint32_t hi;".to_owned()],
                    fields: vec!["lo".to_owned(), "hi".to_owned()],
                    contains: Vec::new(),
                    size: 8,
                    alignment: Some(4),
                    compatible_with: vec![Convention::SysV, Convention::Aapcs64, Convention::Win64],
                },
                Definition {
                    name: "struct record".to_owned(),
                    members: [
                        "uint32_t lo;",
                        "uint32_t hi;",
                        "uint64_t wide;",
                        "int32_t signed_value;",
                        "uint32_t unsigned_value;",
                        "uint32_t *pointer;",
                        "float sample;",
                        "bool flag;",
                        "uint8_t padding[3];",
                        "uint32_t array[2];",
                        "struct pair aggregate;",
                        "uint64_t unknown;",
                    ]
                    .into_iter()
                    .map(str::to_owned)
                    .collect(),
                    fields: fields
                        .iter()
                        .map(|(_, name, _, _)| (*name).to_owned())
                        .collect(),
                    contains: vec!["struct pair".to_owned()],
                    size: 64,
                    alignment: Some(8),
                    compatible_with: vec![Convention::SysV, Convention::Aapcs64, Convention::Win64],
                },
            ];
            let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
            let named_return = match name.as_str() {
                "unsigned_from_signed" | "signed_from_signed" => Some("->signed_value"),
                "signed_from_unsigned" => Some("->unsigned_value"),
                "wide_float32_bits" | "wide_float64_bits" => Some("->wide"),
                "pointer_integer_bits"
                | "pointer_byte_arithmetic"
                | "pointer_integer_store"
                | "pointer_null_store"
                | "pointer_value_store" => Some("->pointer"),
                _ => None,
            };
            if let Some(field) = named_return {
                assert!(
                    code.lines().any(|line| {
                        line.trim_start().starts_with("return ") && line.contains(field)
                    }),
                    "{name}: {code}"
                );
            }
            if name == "float_add_store" {
                assert!(code.contains("->sample"), "{name}: {code}");
            }
            for field in ["array", "aggregate", "unknown", "flag"] {
                assert!(!code.contains(&format!("->{}", field)), "{name}: {code}");
            }
            Candidate {
                marshalling: None,
                label: name,
                segment_bases: Vec::new(),
                states: Vec::new(),
                params: ir.params.iter().map(|param| param.ty.to_string()).collect(),
                inputs: (0..trials::TRIALS)
                    .map(|trial| vec![REGION + 0x2000, REGION + 0x4000, eval::hash(trial, 0)])
                    .collect(),
                void: false,
                member: 0,
                callees: BTreeMap::new(),
                ir,
                code,
            }
        })
        .collect();
    check_candidates("members", candidates, Mode::Memory, &[]);
}

#[test]
fn printed_debug_structure_arrays_preserve_indices_and_widths() {
    let mut candidates = Vec::new();
    for case in 0..16 {
        let name = format!("debug_array_{case}");
        let index = if matches!(case, 2 | 14) {
            Expr::SignExtend {
                value: Box::new(Expr::reg(6, 32)),
                width: 4,
            }
        } else {
            Expr::reg(6, 64)
        };
        let stride = if case == 3 { 12 } else { 8 };
        let product = Expr::bin(BinOp::Mul, index, Expr::Const(stride));
        let product = if case == 2 {
            Expr::SignExtend {
                value: Box::new(Expr::bin(BinOp::And, product, Expr::Const(0xffff_ffff))),
                width: 4,
            }
        } else {
            product
        };
        let addr = Expr::bin(
            BinOp::Add,
            Expr::reg(7, 64),
            Expr::bin(
                BinOp::Add,
                product,
                Expr::Const(if case == 5 { 3 } else { 4 }),
            ),
        );
        let mut ir = synthetic_ir(
            &name,
            vec![
                Param {
                    index: 7,
                    name: "items".into(),
                    ty: CType::pointer_to(CType::Named("struct item".into())),
                },
                Param {
                    index: 6,
                    name: "i".into(),
                    ty: match case {
                        1 => CType::I64,
                        14 => CType::I32,
                        _ => CType::U64,
                    },
                },
            ],
            CType::U64,
            vec![Stmt::ret(Expr::Load {
                addr: Box::new(addr),
                width: if case == 4 { 1 } else { 2 },
                signed: true,
            })],
        );
        ir.definitions = vec![Definition {
            name: "struct item".into(),
            members: vec![
                "int32_t count;".into(),
                "int16_t kind;".into(),
                "uint8_t gap_0x6[0x2];".into(),
            ],
            fields: vec!["count".into(), "kind".into()],
            contains: vec![],
            size: 8,
            alignment: Some(4),
            compatible_with: vec![Convention::SysV],
        }];
        ir.members = vec![
            Member {
                structure: "item".into(),
                offset: 0,
                name: "count".into(),
                ty: CType::I32,
                width: 4,
            },
            Member {
                structure: "item".into(),
                offset: 4,
                name: "kind".into(),
                ty: CType::int(2, true),
                width: 2,
            },
        ];
        match case {
            6 => ir.definitions[0].size = 0,
            7 => ir.definitions[0].alignment = Some(1),
            8 => ir.definitions[0].compatible_with.clear(),
            9 => ir.members[1].offset = 3,
            10 => ir.members[1].width = 1,
            11 => ir.definitions.push(ir.definitions[0].clone()),
            // A bit-field, which the loader declares as bytes without a name.
            12 => {
                ir.definitions[0].members[1] = "uint8_t gap_0x4[0x2];".into();
                ir.definitions[0].fields.pop();
            }
            13 => {
                ir.definitions[0].name = "union choice".into();
                ir.params[0].ty = CType::pointer_to(CType::Named("union choice".into()));
            }
            _ => {}
        }
        let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
        if !(2..14).contains(&case) {
            assert!(code.contains("struct item {"), "{code}");
        }
        assert_eq!(
            code.contains("].kind"),
            !(2..14).contains(&case),
            "{name}: {code}"
        );
        ir.params.push(Param {
            index: 2,
            name: "value".into(),
            ty: CType::U64,
        });
        let StmtKind::Ret {
            value: Expr::Load { addr, .. },
            ..
        } = &ir.blocks[0].stmts[0].kind
        else {
            unreachable!()
        };
        let addr = *addr.clone();
        ir.blocks[0]
            .stmts
            .insert(0, Stmt::store(addr, Expr::reg(2, 64), 2));
        if case == 15 {
            ir.params.push(Param {
                index: 1,
                name: "count".into(),
                ty: CType::I32,
            });
            let count_addr = Expr::bin(
                BinOp::Add,
                Expr::reg(7, 64),
                Expr::bin(BinOp::Mul, Expr::reg(6, 64), Expr::Const(8)),
            );
            ir.blocks[0]
                .stmts
                .insert(0, Stmt::store(count_addr.clone(), Expr::reg(1, 32), 4));
            let Some(Stmt {
                kind: StmtKind::Ret { value, .. },
                ..
            }) = ir.blocks[0].stmts.last_mut()
            else {
                unreachable!()
            };
            *value = Expr::bin(
                BinOp::And,
                Expr::bin(
                    BinOp::Mul,
                    value.clone(),
                    Expr::Load {
                        addr: Box::new(count_addr),
                        width: 4,
                        signed: false,
                    },
                ),
                Expr::Const(0xffff_ffff),
            );
        }
        let mut inputs = Vec::new();
        for index in [0u64, 1, 2, u64::MAX, u64::MAX - 1] {
            let index = if case == 2 {
                index & 0xffff_ffff
            } else {
                index
            };
            for short in [0u64, 0x7fff, 0x8000, 0xffff] {
                if case == 15 {
                    for count in [0x7fff_ffff, 0x8000_0000, 0xffff_ffff] {
                        inputs.push(vec![REGION + 0x8000, index, short, count]);
                    }
                } else {
                    inputs.push(vec![REGION + 0x8000, index, short]);
                }
            }
        }
        if case == 2 {
            inputs.push(vec![REGION + 0x8000, 0x2000_0001, 0x8000]);
        }
        if case < 2 {
            for index in [0x1_0000_0001u64, 0xffff_fffe_ffff_ffff] {
                inputs.push(vec![
                    (REGION + 0x8000).wrapping_sub(index.wrapping_mul(8)),
                    index,
                    0x8000,
                ]);
            }
        }
        if case == 0 {
            let mut address_ir = ir.clone();
            address_ir.name = Some("debug_array_address".into());
            address_ir.blocks[0].stmts = vec![Stmt::ret(Expr::bin(
                BinOp::Add,
                Expr::reg(7, 64),
                Expr::bin(BinOp::Mul, Expr::reg(6, 64), Expr::Const(8)),
            ))];
            let candidate = printed_candidate(address_ir, inputs.clone());
            assert!(
                candidate.code.contains("struct item {"),
                "{}",
                candidate.code
            );
            assert!(candidate.code.contains("items + i"), "{}", candidate.code);
            candidates.push(candidate);
        }
        let mut candidate = printed_candidate(ir, inputs);
        if !(2..14).contains(&case) {
            candidate.code.push_str("\n_Static_assert(sizeof(struct item) == 8, \"size\");\n_Static_assert(offsetof(struct item, kind) == 4, \"offset\");\n");
        }
        candidates.push(candidate);
    }
    check_candidates("debug_arrays", candidates, Mode::Memory, &[]);
}

#[test]
fn single_use_structure_addresses_preserve_printed_memory_reads() {
    let variable = vlk::ir::VARIABLE_BASE;
    let address = Expr::bin(
        BinOp::Add,
        Expr::reg(7, 64),
        Expr::bin(BinOp::Mul, Expr::reg(6, 64), Expr::Const(24)),
    );
    let mut candidates = Vec::new();
    for case in 0..6 {
        let value = match case {
            1 => Expr::Load {
                addr: Box::new(address.clone()),
                width: 8,
                signed: false,
            },
            2 => Expr::bin(BinOp::DivU, address.clone(), Expr::reg(6, 64)),
            _ => address.clone(),
        };
        let read = Expr::Load {
            addr: Box::new(Expr::bin(
                BinOp::Add,
                Expr::reg(variable, 64),
                Expr::Const(8),
            )),
            width: 8,
            signed: false,
        };
        let mut stmts = vec![Stmt::assign(
            vlk::ir::RegRef {
                index: variable,
                width: 64,
            },
            value,
        )];
        if case == 4 {
            stmts.push(Stmt::assign(
                vlk::ir::RegRef {
                    index: 6,
                    width: 64,
                },
                Expr::Const(2),
            ));
        }
        stmts.push(Stmt::ret(if case == 3 {
            Expr::bin(BinOp::Add, read.clone(), read)
        } else {
            read
        }));
        let mut ir = synthetic_ir(
            &format!("record_value_{case}"),
            vec![
                Param {
                    index: 7,
                    name: "items".into(),
                    ty: CType::pointer_to(CType::Named("struct record".into())),
                },
                Param {
                    index: 6,
                    name: "index".into(),
                    ty: CType::U64,
                },
            ],
            CType::U64,
            stmts,
        );
        ir.structures.push(vlk::types::Structure {
            name: "record".into(),
            fields: vec![(0, CType::U64), (8, CType::U64), (16, CType::U64)],
            size: Some(24),
            elements: vec![variable],
        });
        ir.value_types.insert(
            variable,
            CType::pointer_to(CType::Named("struct record".into())),
        );
        if case == 5 {
            let reader = ir.blocks[0].stmts.pop().expect("the return");
            ir.blocks[0].stmts.push(Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: Cond::Eq,
                    lhs: Expr::reg(6, 64),
                    rhs: Expr::Const(0),
                    target: 0x20,
                },
            });
            ir.blocks.extend([
                Block {
                    start: 0x10,
                    stmts: vec![reader],
                },
                Block {
                    start: 0x20,
                    stmts: vec![Stmt::ret(Expr::Const(0))],
                },
            ]);
        }
        let original = ir.clone();
        vlk::passes::read_once::fold_values_read_once(&mut ir);
        let render = |ir: &FunctionIr| {
            vlk::render::render_with_dependencies(ir, &[], &Default::default(), &[]).code
        };
        let code = render(&ir);
        if case == 0 {
            assert!(!common::unnumbered(&code).contains("*v;"), "{code}");
            assert!(code.contains("struct record {"), "{code}");
            assert!(code.contains("items[index].f_8"), "{code}");
        } else {
            assert_eq!(code, render(&original));
        }
        if case == 0 || case >= 3 {
            let mut candidate = printed_candidate(
                ir,
                vec![vec![0x3000_0000_0000, 0], vec![0x3000_0000_0000, 1]],
            );
            candidate.ir = original;
            candidates.push(candidate);
        }
    }
    check_candidates("structure-addresses", candidates, Mode::Memory, &[]);
}

#[test]
fn printed_point_fields_match_original_machine_code() {
    let isa = if cfg!(target_arch = "aarch64") {
        "aarch64"
    } else if cfg!(target_arch = "x86_64") {
        "x86_64"
    } else {
        return;
    };
    let prefix = if cfg!(target_os = "macos") { "_" } else { "" };
    let mut architectures = vec![isa];
    if cfg!(all(target_os = "macos", target_arch = "aarch64"))
        && Command::new("arch")
            .args(["-x86_64", "true"])
            .output()
            .is_ok_and(|output| output.status.success())
    {
        architectures.push("x86_64");
    }
    for isa in architectures {
        for optimization in ["O0", "O2"] {
            let path = common::fixtures_dir()
                .join(format!("metrics/structs.{isa}.{optimization}.debug.elf"));
            let mut binary = Binary::open(&path).unwrap();
            let function = binary.find("point_add").unwrap().clone();
            let mut ir = binary.analysis(function.addr, None).unwrap().ir.clone();
            ir.name = Some("projected_point".into());
            let bytes = binary
                .image()
                .read_vaddr(function.addr, function.size.expect("fixture function size"))
                .unwrap();
            let encoded = bytes
                .iter()
                .map(|byte| byte.to_string())
                .collect::<Vec<_>>()
                .join(",");
            let mut source = String::from("#include <stdint.h>\n#include <stdbool.h>\n");
            source.push_str(&vlk::render::render(&ir, &[], &Default::default(), &[]));
            writeln!(
                source,
                "extern struct point original_point(struct point, struct point);"
            )
            .unwrap();
            writeln!(source, "__asm__(\".text\\n.p2align 2\\n.globl {prefix}original_point\\n{prefix}original_point:\\n.byte {encoded}\\n\");").unwrap();
            source.push_str(
            "int main(void) {\nuint32_t values[] = {0, 1, 0x7fffffff, 0x80000000, 0xffffffff};\n",
        );
            source.push_str("for (unsigned a = 0; a < 5; ++a) for (unsigned b = 0; b < 5; ++b) for (unsigned c = 0; c < 5; ++c) for (unsigned d = 0; d < 5; ++d) {\n");
            let architecture = ["-arch", if isa == "aarch64" { "arm64" } else { "x86_64" }];
            source.push_str("struct point x = {(int32_t)values[a], (int32_t)values[b]}, y = {(int32_t)values[c], (int32_t)values[d]};\nstruct point expected = original_point(x, y), actual = projected_point(x, y);\nif (actual.x != expected.x || actual.y != expected.y) return 1;\n}\nreturn 0;\n}\n");
            common::compiler::run_c_with(
                "point-fields-machine",
                if cfg!(target_os = "macos") {
                    &architecture
                } else {
                    &[]
                },
                &source,
            );
        }
    }
}
