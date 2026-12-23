use super::*;
use vlk::ir::RegRef;

#[test]
fn printed_switch_shared_targets_fallthrough_and_exit() {
    let argument = Convention::SysV.arguments()[0];
    let result = vlk::ir::VARIABLE_BASE;
    let assign = |value| {
        Stmt::assign(
            RegRef {
                index: result,
                width: 64,
            },
            value,
        )
    };
    let jump = |target| Stmt::branch(target);
    let mut candidates = Vec::new();
    for sparse in [false, true] {
        let values = if sparse {
            [1, 17, 99, 200]
        } else {
            [0, 1, 2, 3]
        };
        let mut ir = synthetic_ir(
            if sparse {
                "sparse_switch_fallthrough"
            } else {
                "dense_switch_fallthrough"
            },
            vec![Param {
                index: argument,
                name: "input".into(),
                ty: CType::U64,
            }],
            CType::U64,
            Vec::new(),
        );
        ir.blocks = vec![
            Block {
                start: 0,
                stmts: vec![
                    assign(Expr::Const(5)),
                    Stmt {
                        at: None,
                        kind: StmtKind::Switch {
                            index: Expr::reg(argument, 64),
                            cases: vec![
                                (values[1], 20),
                                (values[0], 10),
                                (values[2], 10),
                                (values[3], 30),
                            ],
                            default: Some(40),
                            open: false,
                        },
                    },
                ],
            },
            Block {
                start: 10,
                stmts: vec![
                    assign(Expr::Const(7)),
                    Stmt {
                        at: None,
                        kind: StmtKind::Brif {
                            cond: Cond::Eq,
                            lhs: Expr::bin(BinOp::And, Expr::reg(argument, 64), Expr::Const(1)),
                            rhs: Expr::Const(0),
                            target: 20,
                        },
                    },
                ],
            },
            Block {
                start: 15,
                stmts: vec![jump(50)],
            },
            Block {
                start: 20,
                stmts: vec![
                    assign(Expr::bin(
                        BinOp::Add,
                        Expr::reg(result, 64),
                        Expr::Const(11),
                    )),
                    jump(50),
                ],
            },
            Block {
                start: 30,
                stmts: vec![assign(Expr::Const(19)), jump(50)],
            },
            Block {
                start: 40,
                stmts: vec![assign(Expr::Const(23)), jump(50)],
            },
            Block {
                start: 50,
                stmts: vec![Stmt::ret(Expr::bin(
                    BinOp::Add,
                    Expr::reg(result, 64),
                    Expr::reg(argument, 64),
                ))],
            },
        ];
        for block in ir
            .blocks
            .iter_mut()
            .filter(|block| matches!(block.start, 20 | 50))
        {
            let tail = block.stmts.pop().expect("a terminator");
            block.stmts.extend((1..=8).map(|value| {
                assign(Expr::bin(
                    BinOp::Xor,
                    Expr::reg(result, 64),
                    Expr::bin(BinOp::Add, Expr::reg(argument, 64), Expr::Const(value)),
                ))
            }));
            block.stmts.push(tail);
        }
        let candidate = printed_candidate(
            ir,
            (0..=202)
                .chain([u64::MAX])
                .map(|input| vec![input])
                .collect(),
        );
        assert!(candidate.code.contains("switch ("), "{}", candidate.code);
        assert!(
            candidate.code.contains("/* fallthrough */"),
            "{}",
            candidate.code
        );
        assert!(!candidate.code.contains("goto "), "{}", candidate.code);
        candidates.push(candidate);
    }
    check_candidates("switch-fallthrough", candidates, Mode::Registers, &[]);
}

#[test]
fn printed_switch_default_traps() {
    let argument = Convention::SysV.arguments()[0];
    let mut ir = synthetic_ir(
        "switch_default_trap",
        vec![Param {
            index: argument,
            name: "input".into(),
            ty: CType::U64,
        }],
        CType::U64,
        Vec::new(),
    );
    ir.blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt {
                at: None,
                kind: StmtKind::Switch {
                    index: Expr::reg(argument, 64),
                    cases: vec![(0, 10), (1, 20), (3, 10)],
                    default: Some(30),
                    open: false,
                },
            }],
        },
        Block {
            start: 10,
            stmts: vec![Stmt::ret(Expr::Const(7))],
        },
        Block {
            start: 20,
            stmts: vec![Stmt::ret(Expr::Const(11))],
        },
        Block {
            start: 30,
            stmts: vec![
                Stmt {
                    at: None,
                    kind: StmtKind::Call(Call {
                        target: Some(0x200),
                        args: Some(Vec::new()),
                        floats_named: true,
                        clobbers: Some(Default::default()),
                        ..Call::new(vlk::types::CallKind::Invoke, Convention::SysV)
                    }),
                },
                Stmt::trap(),
            ],
        },
    ];
    let mut candidate = printed_candidate(
        ir,
        (0..6).chain([u64::MAX]).map(|input| vec![input]).collect(),
    );
    assert!(candidate.code.contains("switch ("), "{}", candidate.code);
    assert!(candidate.code.contains("default:"), "{}", candidate.code);
    assert!(!candidate.code.contains("goto "), "{}", candidate.code);
    assert!(candidate.code.contains("sub_200();"), "{}", candidate.code);
    candidate.code = format!(
        "_Noreturn static uint64_t sub_200(void) {{ __builtin_trap(); }}\n{}",
        candidate.code
    );
    check_candidates("switch-default-trap", vec![candidate], Mode::Registers, &[]);
}

#[test]
fn printed_nested_switch_in_loop_continues_the_loop() {
    let argument = Convention::SysV.arguments()[0];
    let counter = vlk::ir::VARIABLE_BASE;
    let result = counter + 1;
    let assign = |index, value| Stmt::assign(RegRef { index, width: 64 }, value);
    let jump = || Stmt::branch(10);
    let add = |value| {
        assign(
            result,
            Expr::bin(BinOp::Add, Expr::reg(result, 64), Expr::Const(value)),
        )
    };
    let mut ir = synthetic_ir(
        "nested_switch_loop",
        vec![Param {
            index: argument,
            name: "limit".into(),
            ty: CType::U64,
        }],
        CType::U64,
        Vec::new(),
    );
    ir.blocks = vec![
        Block {
            start: 0,
            stmts: vec![
                assign(counter, Expr::Const(0)),
                assign(result, Expr::Const(0)),
            ],
        },
        Block {
            start: 10,
            stmts: vec![Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: Cond::Cs,
                    lhs: Expr::reg(counter, 64),
                    rhs: Expr::reg(argument, 64),
                    target: 100,
                },
            }],
        },
        Block {
            start: 20,
            stmts: vec![
                assign(
                    counter,
                    Expr::bin(BinOp::Add, Expr::reg(counter, 64), Expr::Const(1)),
                ),
                Stmt {
                    at: None,
                    kind: StmtKind::Switch {
                        index: Expr::bin(BinOp::And, Expr::reg(counter, 64), Expr::Const(3)),
                        cases: vec![(0, 10), (1, 40), (2, 60)],
                        default: Some(70),
                        open: false,
                    },
                },
            ],
        },
        Block {
            start: 40,
            stmts: vec![Stmt {
                at: None,
                kind: StmtKind::Switch {
                    index: Expr::bin(BinOp::And, Expr::reg(counter, 64), Expr::Const(4)),
                    cases: vec![(0, 50)],
                    default: Some(60),
                    open: false,
                },
            }],
        },
        Block {
            start: 50,
            stmts: vec![add(3), jump()],
        },
        Block {
            start: 60,
            stmts: vec![add(5), jump()],
        },
        Block {
            start: 70,
            stmts: vec![add(7), jump()],
        },
        Block {
            start: 100,
            stmts: vec![Stmt::ret(Expr::reg(result, 64))],
        },
    ];
    let candidate = printed_candidate(ir, (0..40).map(|input| vec![input]).collect());
    assert!(
        candidate.code.matches("switch (").count() >= 2,
        "{}",
        candidate.code
    );
    assert!(candidate.code.contains("continue;"), "{}", candidate.code);
    check_candidates("nested-switch-loop", vec![candidate], Mode::Registers, &[]);
}

#[test]
fn printed_switch_cases_skip_a_tiny_continuation_to_the_shared_exit() {
    let argument = Convention::SysV.arguments()[0];
    let result = vlk::ir::VARIABLE_BASE;
    let assign = |value| {
        Stmt::assign(
            RegRef {
                index: result,
                width: 64,
            },
            value,
        )
    };
    let jump = |target| Stmt::branch(target);
    let mut ir = synthetic_ir(
        "switch_shared_exit",
        vec![Param {
            index: argument,
            name: "input".into(),
            ty: CType::U64,
        }],
        CType::U64,
        Vec::new(),
    );
    ir.blocks = vec![
        Block {
            start: 0,
            stmts: vec![
                assign(Expr::Const(5)),
                Stmt {
                    at: None,
                    kind: StmtKind::Switch {
                        index: Expr::reg(argument, 64),
                        cases: vec![(0, 10), (1, 20)],
                        default: Some(90),
                        open: false,
                    },
                },
            ],
        },
        Block {
            start: 10,
            stmts: vec![assign(Expr::Const(7)), jump(60)],
        },
        Block {
            start: 20,
            stmts: vec![assign(Expr::Const(11)), jump(60)],
        },
        Block {
            start: 60,
            stmts: vec![
                assign(Expr::bin(BinOp::Add, Expr::reg(result, 64), Expr::Const(5))),
                jump(90),
            ],
        },
        Block {
            start: 90,
            stmts: (1..=8)
                .map(|value| {
                    assign(Expr::bin(
                        BinOp::Xor,
                        Expr::reg(result, 64),
                        Expr::bin(BinOp::Add, Expr::reg(argument, 64), Expr::Const(value)),
                    ))
                })
                .chain([Stmt::ret(Expr::reg(result, 64))])
                .collect(),
        },
    ];
    let candidate = printed_candidate(
        ir,
        (0..6).chain([u64::MAX]).map(|input| vec![input]).collect(),
    );
    assert!(candidate.code.contains("switch ("), "{}", candidate.code);
    assert!(!candidate.code.contains("goto "), "{}", candidate.code);
    assert_eq!(candidate.code.matches('^').count(), 8, "{}", candidate.code);
    check_candidates("switch-shared-exit", vec![candidate], Mode::Registers, &[]);
}

#[test]
fn printed_switch_identical_bodies_at_distinct_targets() {
    let mut candidates = Vec::new();
    for (isa, convention) in [
        (Isa::X86_64, Convention::SysV),
        (Isa::AArch64, Convention::Aapcs64),
    ] {
        for chained in [false, true] {
            for width in [32, 64] {
                let argument = convention.arguments()[0];
                let mut ir = synthetic_ir(
                    &format!("shared_cases_{isa:?}_{chained}_{width}"),
                    vec![Param {
                        index: argument,
                        name: "input".into(),
                        ty: CType::U64,
                    }],
                    CType::U64,
                    Vec::new(),
                );
                ir.isa = isa;
                ir.convention = convention;
                let index = Expr::reg(argument, width);
                let cases = [(1, 100), (17, 110), (99, 120), (200, 130)];
                ir.blocks = if chained {
                    cases
                        .iter()
                        .enumerate()
                        .map(|(position, (value, target))| Block {
                            start: position as u64 * 10,
                            stmts: vec![Stmt {
                                at: None,
                                kind: StmtKind::Brif {
                                    cond: Cond::Eq,
                                    lhs: index.clone(),
                                    rhs: Expr::Const(*value as u64),
                                    target: *target,
                                },
                            }],
                        })
                        .collect()
                } else {
                    vec![Block {
                        start: 0,
                        stmts: vec![Stmt {
                            at: None,
                            kind: StmtKind::Switch {
                                index,
                                cases: cases.to_vec(),
                                default: Some(40),
                                open: false,
                            },
                        }],
                    }]
                };
                for (start, value) in [(40, 89), (100, 77), (110, 77), (120, 83), (130, 77)] {
                    ir.blocks.push(Block {
                        start,
                        stmts: vec![Stmt::ret(Expr::Const(value))],
                    });
                }
                let inputs = (0..=202)
                    .chain([u64::MAX, 1 << 32, (1 << 32) + 17, 1 << 63])
                    .map(|input| vec![input])
                    .collect();
                let candidate = printed_candidate(ir, inputs);
                assert!(candidate.code.contains("switch ("), "{}", candidate.code);
                assert_eq!(
                    candidate.code.matches("return 77;").count(),
                    1,
                    "{}",
                    candidate.code
                );
                assert!(!candidate.code.contains("goto "), "{}", candidate.code);
                candidates.push(candidate);
            }
        }
    }
    check_candidates("switch-identical-bodies", candidates, Mode::Registers, &[]);
}

#[test]
fn printed_switch_shared_tails_preserve_store_order_and_default() {
    let mut candidates = Vec::new();
    for (isa, convention) in [
        (Isa::X86_64, Convention::SysV),
        (Isa::AArch64, Convention::Aapcs64),
    ] {
        for shared_default in [false, true] {
            let arguments = convention.arguments();
            let pointer = Expr::reg(arguments[0], 64);
            let load = Expr::Load {
                addr: Box::new(pointer.clone()),
                width: 8,
                signed: false,
            };
            let store = |op, value| Stmt {
                at: None,
                kind: StmtKind::Store {
                    addr: pointer.clone(),
                    width: 8,
                    value: Expr::bin(op, load.clone(), Expr::Const(value)),
                },
            };
            let mut ir = synthetic_ir(
                &format!("shared_tail_{isa:?}_{shared_default}"),
                vec![
                    Param {
                        index: arguments[0],
                        name: "pointer".into(),
                        ty: CType::pointer_to(CType::U64),
                    },
                    Param {
                        index: arguments[1],
                        name: "input".into(),
                        ty: CType::U64,
                    },
                ],
                CType::U64,
                Vec::new(),
            );
            ir.isa = isa;
            ir.convention = convention;
            ir.blocks = vec![Block {
                start: 0,
                stmts: vec![Stmt {
                    at: None,
                    kind: StmtKind::Switch {
                        index: Expr::reg(arguments[1], 64),
                        cases: vec![(0, 100), (1, 110), (2, 120)],
                        default: Some(130),
                        open: false,
                    },
                }],
            }];
            for (start, prefix) in [(100, 2), (110, 1), (120, 0), (130, 0)] {
                let mut stmts = Vec::new();
                if start == 130 && !shared_default {
                    stmts.push(store(BinOp::Xor, 91));
                } else {
                    if prefix == 2 {
                        stmts.push(store(BinOp::Xor, 7));
                    }
                    if prefix >= 1 {
                        stmts.push(store(BinOp::Add, 13));
                    }
                    stmts.push(store(BinOp::Mul, 3));
                }
                stmts.push(Stmt::ret(load.clone()));
                ir.blocks.push(Block { start, stmts });
            }
            let candidate = printed_candidate(
                ir,
                (0..6)
                    .chain([u64::MAX, 1 << 32, 1 << 63])
                    .map(|input| vec![REGION, input])
                    .collect(),
            );
            assert!(candidate.code.contains("switch ("), "{}", candidate.code);
            assert!(
                candidate.code.contains("/* fallthrough */"),
                "{}",
                candidate.code
            );
            assert_eq!(
                candidate.code.matches("*pointer *= 3;").count(),
                1,
                "{}",
                candidate.code
            );
            assert!(!candidate.code.contains("goto "), "{}", candidate.code);
            candidates.push(candidate);
        }
    }
    check_candidates("switch-shared-store-tails", candidates, Mode::Memory, &[]);
}

#[test]
fn printed_switch_prefixes_preserve_bounds_width_and_store_order() {
    let mut candidates = Vec::new();
    for (isa, convention) in [
        (Isa::X86_64, Convention::SysV),
        (Isa::AArch64, Convention::Aapcs64),
    ] {
        for width in [32, 64] {
            for variant in 0..4 {
                let write_index = variant == 1;
                let arguments = convention.arguments();
                let pointer = Expr::reg(arguments[0], 64);
                let load = Expr::Load {
                    addr: Box::new(pointer.clone()),
                    width: 8,
                    signed: false,
                };
                let mut ir = synthetic_ir(
                    &format!("shared_prefix_{isa:?}_{width}_{variant}"),
                    vec![
                        Param {
                            index: arguments[0],
                            name: "pointer".into(),
                            ty: CType::pointer_to(CType::U64),
                        },
                        Param {
                            index: arguments[1],
                            name: "input".into(),
                            ty: CType::U64,
                        },
                    ],
                    CType::U64,
                    Vec::new(),
                );
                ir.isa = isa;
                ir.convention = convention;
                ir.blocks = vec![Block {
                    start: 0,
                    stmts: vec![Stmt {
                        at: None,
                        kind: StmtKind::Switch {
                            index: Expr::reg(arguments[1], width),
                            cases: (0..10)
                                .map(|value| {
                                    (
                                        value + i64::from(variant == 2 && value >= 5),
                                        100 + value as u64 * 10,
                                    )
                                })
                                .collect(),
                            default: Some(if variant == 3 { 250 } else { 300 }),
                            open: false,
                        },
                    }],
                }];
                for value in 0..10 {
                    let mut stmts: Vec<_> = (0..=value)
                        .map(|step| Stmt {
                            at: None,
                            kind: StmtKind::Store {
                                addr: pointer.clone(),
                                width: 8,
                                value: Expr::bin(
                                    if step % 2 == 0 {
                                        BinOp::Add
                                    } else {
                                        BinOp::Mul
                                    },
                                    load.clone(),
                                    Expr::Const(step + 3),
                                ),
                            },
                        })
                        .collect();
                    if write_index {
                        stmts.insert(
                            0,
                            Stmt::assign(
                                RegRef {
                                    index: arguments[1],
                                    width: 64,
                                },
                                Expr::bin(BinOp::Add, Expr::reg(arguments[1], 64), Expr::Const(3)),
                            ),
                        );
                    }
                    stmts.push(Stmt::branch(300));
                    ir.blocks.push(Block {
                        start: 100 + value * 10,
                        stmts,
                    });
                }
                if variant == 3 {
                    ir.blocks.push(Block {
                        start: 250,
                        stmts: vec![
                            Stmt {
                                at: None,
                                kind: StmtKind::Store {
                                    addr: pointer.clone(),
                                    width: 8,
                                    value: Expr::bin(BinOp::Xor, load.clone(), Expr::Const(47)),
                                },
                            },
                            Stmt::branch(300),
                        ],
                    });
                }
                ir.blocks.push(Block {
                    start: 300,
                    stmts: (100..108)
                        .map(|value| Stmt {
                            at: None,
                            kind: StmtKind::Store {
                                addr: pointer.clone(),
                                width: 8,
                                value: Expr::bin(BinOp::Xor, load.clone(), Expr::Const(value)),
                            },
                        })
                        .chain([Stmt::ret(Expr::bin(
                            BinOp::Add,
                            load.clone(),
                            Expr::reg(arguments[1], 64),
                        ))])
                        .collect(),
                });
                let candidate = printed_candidate(
                    ir,
                    (0..=11)
                        .chain([u64::MAX, 1 << 32, (1 << 32) + 9, 1 << 63])
                        .map(|input| vec![REGION, input])
                        .collect(),
                );
                assert_eq!(
                    candidate.code.matches("*pointer += 3;").count(),
                    if variant == 0 { 1 } else { 10 },
                    "{}",
                    candidate.code
                );
                assert_eq!(
                    candidate.code.contains("switch ("),
                    variant != 0,
                    "{}",
                    candidate.code
                );
                assert!(!candidate.code.contains("goto "), "{}", candidate.code);
                candidates.push(candidate);
            }
        }
    }
    check_candidates("switch-shared-prefixes", candidates, Mode::Memory, &[]);
}

#[test]
fn printed_inline_jump_table_bytes_do_not_become_stack_operations() {
    let mut binary = common::compiler::assembled(
        "inline-jump-table",
        "x86_64-unknown-linux-gnu",
        ".text\n.globl inline_switch\n.type inline_switch,@function\ninline_switch:\ncmpq $1,%rdi\nja .Ldefault\nleaq .Ltable(%rip),%rdx\nmovslq (%rdx,%rdi,4),%rax\naddq %rdx,%rax\njmpq *%rax\n.Ldefault:\nmovl $44,%eax\nret\n.Ltable:\n.long .Lzero-.Ltable\n.long .Lone-.Ltable\n.fill 0x52-(.-.Ltable),1,0x90\n.Lzero:\nmovl $11,%eax\nret\n.Lone:\nmovl $22,%eax\nret\n.size inline_switch,.-inline_switch\n",
    );
    let address = binary.find("inline_switch").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert!(!code.contains("unsupported"), "{code}");
    assert!(!code.contains("vlk_entry_stack_pointer"), "{code}");
    syntax::run_printed(
        &code,
        "",
        "if(inline_switch(0)!=11 || inline_switch(1)!=22 || inline_switch(2)!=44 || inline_switch(UINT64_MAX)!=44) return 1;",
    );
}

#[test]
fn printed_identical_nested_switch_cases_share_their_bodies() {
    let mut candidates = Vec::new();
    for different in [false, true] {
        let mut ir = synthetic_ir(
            "nested_switch_cases",
            vec![
                Param {
                    index: 7,
                    name: "outer".into(),
                    ty: CType::U64,
                },
                Param {
                    index: 6,
                    name: "inner".into(),
                    ty: CType::U64,
                },
            ],
            CType::U64,
            Vec::new(),
        );
        ir.blocks.push(Block {
            start: 0,
            stmts: vec![Stmt {
                at: None,
                kind: StmtKind::Switch {
                    index: Expr::reg(7, 64),
                    cases: vec![(1, 10), (2, 50)],
                    default: Some(90),
                    open: false,
                },
            }],
        });
        for start in [10, 50] {
            ir.blocks.push(Block {
                start,
                stmts: vec![Stmt {
                    at: None,
                    kind: StmtKind::Switch {
                        index: Expr::reg(6, 64),
                        cases: vec![(3, start + 10), (4, start + 20)],
                        default: Some(start + 30),
                        open: false,
                    },
                }],
            });
            for (offset, value) in [(10, 17), (20, 23), (30, 31)] {
                ir.blocks.push(Block {
                    start: start + offset,
                    stmts: vec![Stmt::ret(Expr::Const(
                        value + u64::from(different && start == 50),
                    ))],
                });
            }
        }
        ir.blocks.push(Block {
            start: 90,
            stmts: vec![Stmt::ret(Expr::Const(41))],
        });
        ir.blocks.retain(|block| !block.stmts.is_empty());
        let candidate = printed_candidate(
            ir,
            [0, 1, 2, 3, u64::MAX]
                .into_iter()
                .flat_map(|outer| {
                    [0, 3, 4, 5, u64::MAX]
                        .into_iter()
                        .map(move |inner| vec![outer, inner])
                })
                .collect(),
        );
        assert_eq!(
            candidate.code.matches("switch (inner)").count(),
            if different { 2 } else { 1 },
            "{}",
            candidate.code
        );
        assert!(!candidate.code.contains("goto "), "{}", candidate.code);
        candidates.push(candidate);
    }
    check_candidates("nested-switch-cases", candidates, Mode::Registers, &[]);
}

#[test]
fn printed_nested_cases_preserve_call_arguments_and_effects() {
    for (different, exceptions) in [(false, false), (true, false), (false, true)] {
        let mut ir = synthetic_ir(
            "nested_case_calls",
            vec![Param {
                index: 7,
                name: "input".into(),
                ty: CType::U64,
            }],
            CType::U64,
            Vec::new(),
        );
        ir.blocks = vec![Block {
            start: 0,
            stmts: vec![Stmt {
                at: None,
                kind: StmtKind::Switch {
                    index: Expr::reg(7, 64),
                    cases: vec![(1, 10), (2, 40)],
                    default: Some(70),
                    open: false,
                },
            }],
        }];
        for start in [10, 40] {
            ir.blocks.push(Block {
                start,
                stmts: vec![Stmt {
                    at: None,
                    kind: StmtKind::Brif {
                        cond: Cond::Eq,
                        lhs: Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::Const(4)),
                        rhs: Expr::Const(0),
                        target: start + 20,
                    },
                }],
            });
            ir.blocks.push(Block {
                start: start + 10,
                stmts: vec![Stmt::ret(Expr::Const(31))],
            });
            ir.blocks.push(Block {
                start: start + 20,
                stmts: vec![
                    Stmt {
                        at: None,
                        kind: StmtKind::Call(Call {
                            target: Some(0x1000),
                            args: Some(vec![Expr::Const(17 + u64::from(different && start == 40))]),
                            floats_named: true,
                            clobbers: Some(Default::default()),
                            ..Call::new(vlk::types::CallKind::Invoke, Convention::SysV)
                        }),
                    },
                    Stmt::ret(Expr::Const(23)),
                ],
            });
        }
        ir.blocks.push(Block {
            start: 70,
            stmts: vec![Stmt::ret(Expr::Const(41))],
        });
        if exceptions {
            ir.landing_pads.push((70, vec![(10, 40)]));
        }
        let mut symbols = vlk::render::Symbols::default();
        symbols.functions.insert(0x1000, "effect".into());
        let code = vlk::render::render(&ir, &[], &symbols, &[]);
        assert_eq!(
            vlk::render::Prelude::default()
                .extract(&code)
                .matches("effect(")
                .count(),
            if different || exceptions { 2 } else { 1 },
            "{code}"
        );
        syntax::run_printed(
            &format!("static uint64_t total;\nuint64_t effect(uint64_t);\n{code}"),
            "uint64_t effect(uint64_t x) { total += x; return 0; }",
            &format!(
                "if (nested_case_calls(1) != 23 || nested_case_calls(2) != 23 || nested_case_calls(0) != 41) return 1; return total != {};",
                34 + u64::from(different)
            ),
        );
    }
}

#[test]
fn callers_pass_arguments_only_a_jump_table_case_reads() {
    let Some(mut binary) = common::compiler::object(
        "jump-table-arguments",
        &["--target=x86_64-unknown-linux-gnu", "-O2", "-ffreestanding"],
        "__attribute__((noinline)) long pick(int k, long a, long b, long c, long d) {\n\
         switch (k) {\n\
         case 0: return a * 3;\n\
         case 1: return b + 7;\n\
         case 2: return c ^ 5;\n\
         case 3: return a - b;\n\
         case 4: return d * 9;\n\
         case 5: return c * b;\n\
         case 6: return a | c;\n\
         default: return 0;\n\
         }\n\
         }\n\
         long caller(int k) { return pick(k, 1, 2, 3, 4); }\n",
    ) else {
        return;
    };
    let caller = binary
        .find("caller")
        .expect("the compiled fixture must contain the caller")
        .addr;
    let code = binary
        .decompile(caller, None)
        .expect("the caller decompiles");
    assert!(code.contains("pick(a0, 1, 2, 3, 4)"), "{code}");
}

#[test]
fn printed_switch_ranges_preserve_cases_across_negative_one_and_zero() {
    let mut candidates = Vec::new();
    for signed in [false, true] {
        for chained in [false, true] {
            let name = format!("switch_zero_{}_{}", u8::from(signed), u8::from(chained));
            let mut blocks = Vec::new();
            if chained {
                for (position, value) in [u64::MAX, 0, 1, 17].into_iter().enumerate() {
                    blocks.push(Block {
                        start: position as u64 * 0x10,
                        stmts: vec![Stmt {
                            at: None,
                            kind: StmtKind::Brif {
                                cond: Cond::Eq,
                                lhs: Expr::reg(7, 64),
                                rhs: Expr::Const(value),
                                target: if value == 17 { 0x120 } else { 0x100 },
                            },
                        }],
                    });
                }
            } else {
                blocks.push(Block {
                    start: 0,
                    stmts: vec![Stmt {
                        at: None,
                        kind: StmtKind::Switch {
                            index: Expr::reg(7, 64),
                            cases: vec![(-1, 0x100), (0, 0x100), (1, 0x100), (17, 0x120)],
                            default: Some(0x40),
                            open: false,
                        },
                    }],
                });
            }
            blocks.extend([
                Block {
                    start: 0x40,
                    stmts: vec![Stmt::ret(Expr::Const(99))],
                },
                Block {
                    start: 0x100,
                    stmts: vec![Stmt::ret(Expr::Const(11))],
                },
                Block {
                    start: 0x120,
                    stmts: vec![Stmt::ret(Expr::Const(12))],
                },
            ]);
            let ir = sc_ir(
                &name,
                vec![if signed { CType::I64 } else { CType::U64 }],
                blocks,
            );
            let rows = [
                u64::MAX - 1,
                u64::MAX,
                0,
                1,
                2,
                17,
                18,
                1 << 63,
                (1 << 63) - 1,
            ];
            let candidate =
                printed_candidate(ir, rows.into_iter().map(|value| vec![value]).collect());
            assert!(candidate.code.contains("switch ("), "{}", candidate.code);
            if signed {
                assert!(
                    candidate.code.contains("case -1 ... 1:"),
                    "{}",
                    candidate.code
                );
            } else {
                assert!(
                    !candidate.code.contains("case -1 ... 1:"),
                    "{}",
                    candidate.code
                );
                for value in [-1, 0, 1] {
                    assert!(
                        candidate.code.contains(&format!("case {value}:")),
                        "{}",
                        candidate.code
                    );
                }
            }
            candidates.push(candidate);
        }
    }
    check_candidates("switch-zero-ranges", candidates, Mode::Registers, &[]);
}

#[test]
fn printed_sparse_equality_dispatch_preserves_cases_and_effects() {
    let mut candidates = Vec::new();
    for (name, width, mixed, effect) in [
        ("sparse_eq32", 32, false, false),
        ("sparse_ne64", 64, true, false),
        ("sparse_effect64", 64, false, true),
        ("sparse_high64", 64, true, false),
    ] {
        let high = name == "sparse_high64";
        let values = if high {
            [1, 1 << 63, u64::MAX]
        } else {
            [1, 1000, 10000]
        };
        let rows = if high {
            [
                0,
                1,
                2,
                (1 << 63) - 1,
                1 << 63,
                (1 << 63) + 1,
                u64::MAX - 1,
                u64::MAX,
                0x1_0000_0001,
                1000,
                10000,
                0x1234,
            ]
        } else {
            [
                0,
                1,
                2,
                999,
                1000,
                1001,
                9999,
                10000,
                10001,
                u64::MAX,
                0x1234_5678_0000_03e8,
                0x8000_0000,
            ]
        };
        let body = |position: usize| Block {
            start: 0x100 + position as u64 * 0x20,
            stmts: vec![
                sc_store(SC_COUNTER, Expr::Const(position as u64 + 11)),
                Stmt::ret(Expr::Const(position as u64 + 11)),
            ],
        };
        let mut blocks = Vec::new();
        let mut later = Vec::new();
        for (position, value) in values.iter().enumerate() {
            let inverse = mixed && position == 1;
            let next = if position == 2 {
                0x80
            } else {
                (position as u64 + 1) * 0x20
            };
            let mut stmts = Vec::new();
            if position == 0 && effect {
                stmts.push(sc_store(
                    SC_RIGHT,
                    Expr::bin(BinOp::Add, sc_load(SC_RIGHT), Expr::Const(1)),
                ));
            }
            stmts.push(Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: if inverse { Cond::Ne } else { Cond::Eq },
                    lhs: Expr::reg(7, width),
                    rhs: Expr::Const(*value),
                    target: if inverse { next } else { body(position).start },
                },
            });
            blocks.push(Block {
                start: position as u64 * 0x20,
                stmts,
            });
            if inverse {
                blocks.push(body(position));
            } else {
                later.push(body(position));
            }
        }
        blocks.push(Block {
            start: 0x80,
            stmts: vec![
                sc_store(SC_COUNTER, Expr::Const(99)),
                Stmt::ret(Expr::Const(99)),
            ],
        });
        blocks.extend(later);
        let mut ir = sc_ir(
            name,
            vec![if width == 32 { CType::U32 } else { CType::U64 }],
            blocks,
        );
        ir.ret_type = CType::U64;
        let inputs = rows.into_iter().map(|value| vec![value]).collect();
        let candidate = printed_candidate(ir, inputs);
        for value in values {
            assert!(
                candidate.code.contains(&format!("case {}:", value as i64)),
                "{}",
                candidate.code
            );
        }
        let fixture = Fixture {
            name: "sparse dispatch oracle".into(),
            convention: eval::Convention {
                arguments: Convention::SysV.arguments(),
                ..Default::default()
            },
            entry_registers: Vec::new(),
            initial_memory: Vec::new(),
            functions: 1,
            excluded: BTreeMap::new(),
            candidates: Vec::new(),
        };
        for (trial, input) in candidate.inputs.iter().enumerate() {
            let discriminant = if width == 32 {
                input[0] & 0xffff_ffff
            } else {
                input[0]
            };
            let wanted = if high {
                match discriminant {
                    1 => 11,
                    0x8000_0000_0000_0000 => 12,
                    u64::MAX => 13,
                    _ => 99,
                }
            } else {
                match discriminant {
                    1 => 11,
                    1000 => 12,
                    10000 => 13,
                    _ => 99,
                }
            };
            let mut expected: BTreeMap<u64, u8> = (REGION..REGION + REGION_SIZE)
                .map(|address| (address, eval::hash(trial as u64, address) as u8))
                .collect();
            let mut updates = vec![(SC_COUNTER, wanted)];
            if effect {
                let original = u64::from_le_bytes(std::array::from_fn(|offset| {
                    expected[&(SC_RIGHT + offset as u64)]
                }));
                updates.push((SC_RIGHT, original.wrapping_add(1)));
            }
            for (address, value) in updates {
                for (offset, byte) in value.to_le_bytes().into_iter().enumerate() {
                    expected.insert(address + offset as u64, byte);
                }
            }
            let outcome = interpret(&fixture, &candidate, trial as u64, input, Mode::Memory)
                .unwrap_or_else(|reason| panic!("{} trial {trial}: {reason}", candidate.label));
            assert_eq!(
                outcome,
                Outcome::Return {
                    value: wanted,
                    calls: Vec::new(),
                    memory: expected
                },
                "{} trial {trial}",
                candidate.label
            );
        }
        candidates.push(candidate);
    }
    assert_eq!(candidates.len(), 4);
    assert_eq!(
        candidates
            .iter()
            .map(|candidate| candidate.inputs.len())
            .sum::<usize>(),
        48
    );
    check_candidates("sparse-equality-dispatch", candidates, Mode::Memory, &[]);
}
