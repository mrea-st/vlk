use super::*;

#[test]
fn printed_global_views_preserve_addresses_and_memory() {
    assert!(
        Command::new(compiler())
            .arg("--version")
            .output()
            .is_ok_and(|output| output.status.success()),
        "{} is required to check global memory accesses",
        compiler().display()
    );
    let address = REGION + 0x1000;
    let load = |addr, width, signed| Expr::Load {
        addr: Box::new(addr),
        width,
        signed,
    };
    let store = |addr, width, value| Stmt::store(addr, value, width);
    let mut cases = vec![
        (
            "unsigned_read".to_owned(),
            Vec::new(),
            vec![Stmt::ret(load(Expr::number(address), 8, false))],
            CType::U64,
        ),
        (
            "shared_symbol".to_owned(),
            Vec::new(),
            vec![
                store(Expr::number(address), 8, Expr::number(0x1234)),
                Stmt::ret(load(Expr::number(address), 8, false)),
            ],
            CType::U64,
        ),
    ];
    for width in [1, 2, 4, 8] {
        cases.push((
            format!("signed_{}", width * 8),
            Vec::new(),
            vec![
                store(
                    Expr::number(address),
                    width,
                    Expr::number((1 << (width * 8 - 1)) | 5),
                ),
                Stmt::ret(load(Expr::number(address), width, true)),
            ],
            CType::U64,
        ));
    }
    for (name, op, read_width, signed, write_width, rhs) in [
        ("sar_unsigned_byte", BinOp::Sar, 1, false, 1, 1),
        ("sar_signed_word", BinOp::Sar, 4, true, 4, 1),
        ("shr_signed_word", BinOp::Shr, 4, true, 4, 1),
        ("widening_add", BinOp::Add, 1, false, 8, 1),
        ("narrowing_shift", BinOp::Shr, 8, false, 1, 8),
    ] {
        cases.push((
            name.to_owned(),
            Vec::new(),
            vec![
                store(
                    Expr::number(address),
                    8,
                    Expr::number(0xfedc_ba98_8765_4385),
                ),
                store(
                    Expr::number(address),
                    write_width,
                    Expr::bin(
                        op,
                        load(Expr::number(address), read_width, signed),
                        Expr::number(rhs),
                    ),
                ),
                Stmt::ret(load(Expr::number(address), 8, false)),
            ],
            CType::U64,
        ));
    }
    for (name, precision, width, store_width, initial, increment) in [
        (
            "float32_bits",
            Precision::Single,
            4,
            4,
            u64::from(1.25_f32.to_bits()),
            u64::from(2.5_f32.to_bits()),
        ),
        (
            "float64_bits",
            Precision::Double,
            8,
            8,
            1.25_f64.to_bits(),
            2.5_f64.to_bits(),
        ),
        (
            "float32_wide_store",
            Precision::Single,
            4,
            8,
            u64::from(1.25_f32.to_bits()),
            u64::from(2.5_f32.to_bits()),
        ),
        (
            "float64_narrow_store",
            Precision::Double,
            8,
            4,
            1.25_f64.to_bits(),
            2.5_f64.to_bits(),
        ),
    ] {
        cases.push((
            name.to_owned(),
            Vec::new(),
            vec![
                store(Expr::number(address), width, Expr::number(initial)),
                store(
                    Expr::number(address),
                    store_width,
                    Expr::apply(
                        Operation::FloatAdd(precision),
                        vec![
                            load(Expr::number(address), width, false),
                            Expr::number(increment),
                        ],
                    ),
                ),
                Stmt::ret(load(Expr::number(address), 8, false)),
            ],
            CType::U64,
        ));
    }
    let parameter = |name: &str| Param {
        index: 7,
        name: name.to_owned(),
        ty: CType::U64,
    };
    let indexed = Expr::bin(
        BinOp::Add,
        Expr::number(address),
        Expr::bin(BinOp::Shl, Expr::reg(7, 64), Expr::number(2)),
    );
    cases.extend([
        (
            "table_read".to_owned(),
            vec![parameter("index")],
            vec![Stmt::ret(load(indexed.clone(), 4, false))],
            CType::U64,
        ),
        (
            "table_write".to_owned(),
            vec![parameter("index")],
            vec![
                store(indexed.clone(), 4, Expr::number(0x8123_4567)),
                Stmt::ret(load(indexed, 4, false)),
            ],
            CType::U64,
        ),
        (
            "overlapping_views".to_owned(),
            Vec::new(),
            vec![
                store(
                    Expr::number(address),
                    8,
                    Expr::number(0x0123_4567_89ab_cdef),
                ),
                store(Expr::number(address), 1, Expr::number(0x80)),
                store(Expr::number(address + 2), 2, Expr::number(0xdead)),
                Stmt::ret(load(Expr::number(address), 8, false)),
            ],
            CType::U64,
        ),
        (
            "parameter_collision".to_owned(),
            vec![parameter("counter")],
            vec![Stmt::ret(Expr::bin(
                BinOp::Xor,
                load(Expr::number(address), 8, false),
                Expr::reg(7, 64),
            ))],
            CType::U64,
        ),
        (
            "integer_address".to_owned(),
            Vec::new(),
            vec![Stmt::ret(Expr::number(address))],
            CType::U64,
        ),
        (
            "pointer_address".to_owned(),
            Vec::new(),
            vec![Stmt::ret(Expr::number(address))],
            CType::Pointer(Box::new(CType::Int {
                bytes: 1,
                signed: false,
            })),
        ),
        (
            "word_pointer_address".to_owned(),
            Vec::new(),
            vec![Stmt::ret(Expr::number(address))],
            CType::Pointer(Box::new(CType::Int {
                bytes: 4,
                signed: false,
            })),
        ),
        (
            "pointer_slot".to_owned(),
            Vec::new(),
            vec![
                store(Expr::number(address), 8, Expr::number(address + 0x100)),
                store(Expr::number(address + 0x100), 1, Expr::number(0xa5)),
                Stmt::ret(load(load(Expr::number(address), 8, false), 1, false)),
            ],
            CType::U64,
        ),
    ]);
    let symbols = vlk::render::Symbols {
        data: [(address, "counter".to_owned())].into_iter().collect(),
        ..Default::default()
    };
    let candidates = cases
        .into_iter()
        .map(|(name, params, stmts, ret_type)| {
            let ir = synthetic_ir(&name, params, ret_type, stmts);
            Candidate {
                marshalling: None,
                label: name,
                segment_bases: Vec::new(),
                states: Vec::new(),
                code: vlk::render::render(&ir, &[], &symbols, &[(REGION, REGION_SIZE)]),
                params: ir.params.iter().map(|param| param.ty.to_string()).collect(),
                inputs: (0..trials::TRIALS)
                    .map(|trial| ir.params.iter().map(|_| trial).collect())
                    .collect(),
                void: false,
                member: 0,
                callees: BTreeMap::new(),
                ir,
            }
        })
        .collect::<Vec<_>>();
    check_candidates("globals", candidates, Mode::Memory, &[]);
}

#[test]
fn printed_address_literals_preserve_all_bits() {
    let mut text = String::from(
        "typedef __UINT64_TYPE__ uint64_t;\ntypedef __UINTPTR_TYPE__ uintptr_t;\n_Static_assert(sizeof(uint64_t) == 8 && sizeof(uintptr_t) == 8, \"64-bit addresses\");\nint main(void) {\n",
    );
    for address in [
        0,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_ffff,
        0x1_0000_0000,
        0x8000_0000_0000_0000,
        u64::MAX - 1,
    ] {
        let ir = synthetic_ir(
            "address_literal",
            Vec::new(),
            CType::U64,
            vec![Stmt::ret(Expr::Load {
                addr: Box::new(Expr::number(address)),
                width: 8,
                signed: false,
            })],
        );
        let printed = vlk::render::render(&ir, &[], &Default::default(), &[(address, 1)]);
        let declaration = printed
            .lines()
            .find(|line| line.starts_with("extern "))
            .unwrap_or_else(|| panic!("{printed}"));
        assert!(
            declaration.contains(&format!("/* address: 0x{address:x} */")),
            "{printed}"
        );
        let name = declaration
            .strip_prefix("extern uint64_t ")
            .unwrap()
            .split(';')
            .next()
            .unwrap();
        let check = bound_globals(&format!(
            "{declaration}\nif ((uint64_t)(uintptr_t)&{name} != 0x{address:x}ULL || &{name} != (uint64_t *)(uintptr_t)0x{address:x}) return 1;"
        ));
        writeln!(text, "{{\n{check}\n}}").unwrap();
    }
    text.push_str("return 0;\n}\n");
    let source = Program {
        text,
        ranges: Vec::new(),
    };
    let scratch = scratch_dir("address-literals");
    for level in LEVELS {
        let program = build(&source, &scratch, level, &["-Wall", "-Wextra", "-Werror"]);
        assert_eq!(run(&program, ""), "");
        let cross = Command::new(compiler())
            .args([
                "-target",
                "aarch64-none-elf",
                "-ffreestanding",
                "-Wall",
                "-Wextra",
                "-Werror",
                level,
                "-c",
            ])
            .arg(scratch.join(format!("check{level}.c")))
            .arg("-o")
            .arg(scratch.join(format!("address{level}.o")))
            .output()
            .expect("a C compiler");
        assert!(
            cross.status.success(),
            "{}",
            String::from_utf8_lossy(&cross.stderr)
        );
    }
    std::fs::remove_dir_all(&scratch).ok();
}
