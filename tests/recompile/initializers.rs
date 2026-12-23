use super::*;
use vlk::ir::{RegRef, VARIABLE_BASE};

#[test]
fn branch_local_initializers_preserve_loads_and_stores() {
    let pointer = Expr::reg(7, 64);
    let mut ir = synthetic_ir(
        "branch_initial_values",
        vec![
            Param {
                index: 7,
                name: "p".into(),
                ty: CType::pointer_to(CType::U32),
            },
            Param {
                index: 6,
                name: "path".into(),
                ty: CType::U64,
            },
        ],
        CType::U64,
        vec![Stmt {
            at: None,
            kind: StmtKind::Brif {
                cond: Cond::Eq,
                lhs: Expr::reg(6, 64),
                rhs: Expr::Const(0),
                target: 20,
            },
        }],
    );
    for (start, register, increment) in [(10, VARIABLE_BASE, 1), (20, VARIABLE_BASE + 1, 2)] {
        ir.blocks.push(Block {
            start,
            stmts: vec![
                Stmt::assign(
                    RegRef {
                        index: register,
                        width: 64,
                    },
                    Expr::Load {
                        addr: Box::new(pointer.clone()),
                        width: 4,
                        signed: false,
                    },
                ),
                Stmt::store(
                    pointer.clone(),
                    Expr::bin(BinOp::Add, Expr::reg(register, 64), Expr::Const(increment)),
                    4,
                ),
                Stmt::ret(Expr::reg(register, 64)),
            ],
        });
    }
    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
    assert!(
        common::unnumbered(&code).contains("        uint32_t v = *p;"),
        "{code}"
    );
    assert!(!common::unnumbered(&code).contains("uint32_t v;"), "{code}");
    syntax::run_printed(
        &code,
        "",
        "uint32_t inputs[] = {0, 1, UINT32_MAX}; for (unsigned path = 0; path < 2; ++path) for (unsigned i = 0; i < 3; ++i) { uint32_t value = inputs[i]; if (branch_initial_values(&value, path) != inputs[i] || value != (uint32_t)(inputs[i] + (path ? 1 : 2))) __builtin_trap(); }",
    );
}

#[test]
fn initializers_after_guards_preserve_control_and_memory_order() {
    let mut ir = synthetic_ir(
        "guarded_initial_value",
        vec![Param {
            index: 7,
            name: "p".into(),
            ty: CType::pointer_to(CType::U32),
        }],
        CType::U64,
        Vec::new(),
    );
    ir.blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: Cond::Eq,
                    lhs: Expr::reg(7, 64),
                    rhs: Expr::Const(0),
                    target: 20,
                },
            }],
        },
        Block {
            start: 10,
            stmts: vec![
                Stmt::assign(
                    RegRef {
                        index: VARIABLE_BASE,
                        width: 64,
                    },
                    Expr::Load {
                        addr: Box::new(Expr::reg(7, 64)),
                        width: 4,
                        signed: false,
                    },
                ),
                Stmt {
                    at: None,
                    kind: StmtKind::Store {
                        addr: Expr::reg(7, 64),
                        width: 4,
                        value: Expr::Const(7),
                    },
                },
                Stmt::ret(Expr::reg(VARIABLE_BASE, 64)),
            ],
        },
        Block {
            start: 20,
            stmts: vec![Stmt::ret(Expr::Const(99))],
        },
    ];
    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
    assert!(
        common::unnumbered(&code).contains("uint32_t v = *p;"),
        "{code}"
    );
    assert!(!common::unnumbered(&code).contains("uint32_t v;"), "{code}");
    syntax::run_printed(
        &code,
        "",
        "if (guarded_initial_value(0) != 99) __builtin_trap(); uint32_t inputs[] = {0, 1, UINT32_MAX}; for (unsigned i = 0; i < 3; ++i) { uint32_t x = inputs[i]; if (guarded_initial_value(&x) != inputs[i] || x != 7) __builtin_trap(); }",
    );
}

#[test]
fn initial_assignments_declare_locals_in_execution_order() {
    let first = Expr::reg(VARIABLE_BASE, 64);
    let second = Expr::reg(VARIABLE_BASE + 1, 64);
    let ir = synthetic_ir(
        "initial_values",
        vec![Param {
            index: 7,
            name: "x".into(),
            ty: CType::U64,
        }],
        CType::U64,
        vec![
            Stmt::assign(
                RegRef {
                    index: VARIABLE_BASE,
                    width: 64,
                },
                Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::Const(1)),
            ),
            Stmt::assign(
                RegRef {
                    index: VARIABLE_BASE + 1,
                    width: 64,
                },
                Expr::bin(BinOp::Mul, first.clone(), Expr::Const(2)),
            ),
            Stmt::ret(Expr::bin(
                BinOp::Xor,
                first,
                Expr::bin(BinOp::Add, second.clone(), second),
            )),
        ],
    );
    let candidate = printed_candidate(ir, [0, 1, u64::MAX].into_iter().map(|x| vec![x]).collect());
    assert!(
        common::unnumbered(&candidate.code).contains("uint64_t v = x + 1;"),
        "{}",
        candidate.code
    );
    assert!(
        common::unnumbered(&candidate.code).contains("uint64_t v = v * 2;"),
        "{}",
        candidate.code
    );
    assert!(
        !common::unnumbered(&candidate.code).contains("uint64_t v;"),
        "{}",
        candidate.code
    );
    check_candidates("initial-values", vec![candidate], Mode::Registers, &[]);
}

#[test]
fn local_initializers_keep_loads_on_each_side_of_a_store() {
    let first = Expr::reg(VARIABLE_BASE, 64);
    let second = Expr::reg(VARIABLE_BASE + 1, 64);
    let load = Expr::Load {
        addr: Box::new(Expr::reg(7, 64)),
        width: 4,
        signed: false,
    };
    let ir = synthetic_ir(
        "memory_initial_values",
        vec![Param {
            index: 7,
            name: "p".into(),
            ty: CType::pointer_to(CType::U32),
        }],
        CType::U64,
        vec![
            Stmt::assign(
                RegRef {
                    index: VARIABLE_BASE,
                    width: 64,
                },
                load.clone(),
            ),
            Stmt::store(
                Expr::reg(7, 64),
                Expr::bin(BinOp::Add, first.clone(), Expr::Const(1)),
                4,
            ),
            Stmt::assign(
                RegRef {
                    index: VARIABLE_BASE + 1,
                    width: 64,
                },
                load,
            ),
            Stmt::ret(Expr::bin(BinOp::Add, first, second)),
        ],
    );
    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
    assert_eq!(
        common::unnumbered(&code).matches("int64_t v = *p;").count(),
        2,
        "{code}"
    );
    syntax::run_printed(
        &code,
        "",
        "uint32_t inputs[] = { 0, 1, UINT32_MAX }; for (unsigned i = 0; i < 3; ++i) { uint32_t value = inputs[i]; uint64_t expected = (uint64_t)value + (uint32_t)(value + 1); if (memory_initial_values(&value) != expected) __builtin_trap(); }",
    );
}

#[test]
fn a_reused_parameter_keeps_its_debug_name_on_the_incoming_value() {
    let mut ir = synthetic_ir(
        "reused_parameter",
        vec![
            Param {
                index: 6,
                name: "dst".into(),
                ty: CType::pointer_to(CType::I64),
            },
            Param {
                index: 7,
                name: "out".into(),
                ty: CType::pointer_to(CType::U64),
            },
        ],
        CType::U64,
        vec![
            Stmt::store(Expr::reg(7, 64), Expr::reg(6, 64), 8),
            Stmt::assign(
                RegRef {
                    index: 6,
                    width: 64,
                },
                Expr::Const(7),
            ),
            Stmt::ret(Expr::reg(6, 64)),
        ],
    );
    ir.debug_registers.push((6, "dst".into()));
    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
    assert!(!code.contains("dst_2") && !code.contains("dst ="), "{code}");
    syntax::run_printed(
        &code,
        "",
        "uint64_t out = 0; int64_t value = 9; if (reused_parameter(&value, &out) != 7 || out != (uintptr_t)&value) __builtin_trap();",
    );
}
