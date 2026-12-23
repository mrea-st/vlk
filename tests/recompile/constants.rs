use super::*;

#[test]
fn printed_constants_preserve_promotions_and_signed_values() {
    let mut candidates = Vec::new();
    let inputs: Vec<Vec<u64>> = [
        0,
        1,
        255,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_ffff,
        1 << 63,
        u64::MAX,
    ]
    .into_iter()
    .map(|value| vec![value])
    .collect();
    for (bits, ty) in [
        (32, CType::U32),
        (64, CType::U64),
        (32, CType::I32),
        (64, CType::I64),
    ] {
        for constant in [
            1,
            1000,
            100000,
            3_000_000_000,
            10_000_000_000,
            18_000_000_000_000_000_000,
            0x8000_0000,
            0xffff_ffff,
            1 << 63,
            u64::MAX,
        ] {
            for op in [BinOp::Add, BinOp::Mul, BinOp::DivU, BinOp::And] {
                let ir = synthetic_ir(
                    &format!("constant_{bits}_{constant}_{op:?}"),
                    vec![Param {
                        index: 7,
                        name: "x".into(),
                        ty: ty.clone(),
                    }],
                    CType::U64,
                    vec![Stmt::ret(Expr::bin(
                        op,
                        Expr::reg(7, bits),
                        Expr::Const(constant),
                    ))],
                );
                let candidate = printed_candidate(ir, inputs.clone());
                if constant == 1 && op == BinOp::Add {
                    assert!(candidate.code.contains(" + 1"), "{}", candidate.code);
                }
                if constant == 1 && op == BinOp::And {
                    assert!(candidate.code.contains(" & 0x1"), "{}", candidate.code);
                }
                if op == BinOp::Mul {
                    for (value, literal) in [
                        (3_000_000_000, "3000000000U"),
                        (10_000_000_000, "10000000000LL"),
                        (18_000_000_000_000_000_000, "18000000000000000000ULL"),
                    ] {
                        if constant == value {
                            assert!(candidate.code.contains(literal), "{}", candidate.code);
                        }
                    }
                }
                candidates.push(candidate);
            }
            for cond in [Cond::Lt, Cond::Cc, Cond::Eq] {
                let ir = synthetic_ir(
                    &format!("compare_{bits}_{constant}_{cond:?}"),
                    vec![Param {
                        index: 7,
                        name: "x".into(),
                        ty: ty.clone(),
                    }],
                    CType::U64,
                    vec![Stmt::ret(Expr::Select {
                        cond,
                        lhs: Box::new(Expr::reg(7, bits)),
                        rhs: Box::new(Expr::Const(constant)),
                        then: Box::new(Expr::Const(1)),
                        els: Box::new(Expr::Const(0)),
                    })],
                );
                candidates.push(printed_candidate(ir, inputs.clone()));
            }
        }
    }
    for (ty, constant, expected) in [
        (CType::I32, 0xffff_ffff, "return -1;"),
        (CType::I64, u64::MAX, "return -1;"),
        (CType::I64, 1 << 63, "(-9223372036854775807LL - 1)"),
    ] {
        let ir = synthetic_ir(
            "signed_constant",
            vec![],
            ty,
            vec![Stmt::ret(Expr::Const(constant))],
        );
        let candidate = printed_candidate(ir, vec![vec![]]);
        assert!(candidate.code.contains(expected), "{}", candidate.code);
        candidates.push(candidate);
    }
    check_candidates("constant_bases", candidates, Mode::Registers, &[]);
}

#[test]
fn writable_printable_bytes_keep_their_storage() {
    let source = "unsigned char buffer[128] = \"hhhhhhhh\";\n\
         unsigned update(unsigned index) {\n\
             unsigned char *volatile p = buffer; p[index & 7] = 17; return p[index & 7]; }\n";
    let Some(mut binary) = common::compiler::object(
        "writable-printable-bytes",
        &["--target=x86_64-linux-gnu", "-O0", "-fno-pic"],
        source,
    ) else {
        return;
    };
    let address = binary.find("update").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert!(!code.contains("\"hhhhhhhh\""), "{code}");
    syntax::run_printed(
        &code,
        "uint8_t buffer[128] = \"hhhhhhhh\";",
        "if (update(4) != 17 || buffer[4] != 17 || buffer[3] != 'h') return 1;",
    );
}

#[test]
fn printed_narrow_stores_discard_constant_upper_bits() {
    let mut candidates = Vec::new();
    for width in [1, 2, 4] {
        let ir = synthetic_ir(
            &format!("narrow_store_{width}"),
            vec![Param {
                index: 7,
                name: "p".into(),
                ty: CType::U64,
            }],
            CType::U64,
            vec![
                Stmt::store(Expr::reg(7, 64), Expr::Const(0x10000fffe), width),
                Stmt::ret(Expr::Load {
                    addr: Box::new(Expr::reg(7, 64)),
                    width,
                    signed: false,
                }),
            ],
        );
        let candidate = printed_candidate(ir, vec![vec![REGION]]);
        assert!(
            !candidate.code.contains("0x10000fffe"),
            "{}",
            candidate.code
        );
        candidates.push(candidate);
    }
    check_candidates("narrow-store-constants", candidates, Mode::Memory, &[]);
}

#[test]
fn printed_zero_extended_constant_returns_keep_unsigned_values() {
    for (target, body) in [
        ("x86_64-unknown-linux-gnu", "movl $0xfffffffb, %eax\nret"),
        ("aarch64-unknown-linux-gnu", "mov w0, #-5\nret"),
    ] {
        let mut binary = common::compiler::assembled(
            "constant-return-extension",
            target,
            &format!(
                ".text\n.globl return_bits\n.type return_bits,@function\nreturn_bits:\n{body}\n.size return_bits, .-return_bits\n"
            ),
        );
        let address = binary.find("return_bits").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        syntax::run_printed(
            &code,
            "",
            "if ((uint64_t)return_bits() != UINT64_C(0xfffffffb)) return 1;",
        );
    }
}

#[test]
fn printed_partial_writes_drop_unobserved_constant_upper_bits() {
    let mut ir = synthetic_ir(
        "low_partial_value",
        vec![Param {
            index: 7,
            name: "x".into(),
            ty: CType::U64,
        }],
        CType::U64,
        vec![
            Stmt::assign(
                vlk::ir::RegRef {
                    index: 40,
                    width: 64,
                },
                Expr::bin(
                    BinOp::Or,
                    Expr::Const(0x100010000),
                    Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::Const(0xffff)),
                ),
            ),
            Stmt::ret(Expr::SignExtend {
                value: Box::new(Expr::reg(40, 64)),
                width: 1,
            }),
        ],
    );
    let original = ir.clone();
    vlk::ssa::narrow_partial_writes(&mut ir);
    let mut candidate = printed_candidate(
        ir,
        [0, 1, 255, 256, 65535, u64::MAX]
            .into_iter()
            .map(|x| vec![x])
            .collect(),
    );
    assert!(
        !candidate.code.contains("0x100010000"),
        "{}",
        candidate.code
    );
    candidate.ir = original;
    check_candidates(
        "partial-constant-bits",
        vec![candidate],
        Mode::Registers,
        &[],
    );
}
