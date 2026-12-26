use super::*;
use vlk::ir::VARIABLE_BASE;
use vlk_arch::arch::RegisterIndex;

/// `assign` as the lifter makes it, from the instruction at `at`.
fn step(at: u64, index: RegisterIndex, value: Expr) -> Stmt {
    let mut stmt = assign(index, 64, value);
    stmt.at = Some(at);
    stmt
}

fn branch(cond: Cond, lhs: Expr, rhs: Expr, target: u64) -> Stmt {
    Stmt::brif(cond, lhs, rhs, target)
}

#[test]
fn printed_counted_loops_match_bounds_and_exits() {
    let mut candidates = Vec::new();
    let i = VARIABLE_BASE;
    let sum = VARIABLE_BASE + 1;
    let counter = || Expr::reg(i, 64);
    let total = || Expr::reg(sum, 64);
    let bound = || Expr::reg(7, 64);
    for (name, signed, wrap, early) in [
        ("signed_count", true, false, false),
        ("unsigned_count", false, false, false),
        ("wrapping_count", false, true, false),
        ("early_count", false, false, true),
    ] {
        let initial = if wrap { u64::MAX - 2 } else { 0 };
        let mut ir = synthetic_ir(
            name,
            vec![Param::new(
                7,
                "bound",
                if signed { CType::I64 } else { CType::U64 },
            )],
            CType::U64,
            Vec::new(),
        );
        *ir.code.blocks = vec![
            Block {
                start: 0,
                stmts: vec![branch(
                    if signed { Cond::Le } else { Cond::Eq },
                    bound(),
                    Expr::number(initial),
                    50,
                )],
            },
            Block {
                start: 10,
                stmts: vec![
                    assign(i, 64, Expr::number(initial)),
                    assign(sum, 64, Expr::number(0)),
                ],
            },
            Block {
                start: 20,
                stmts: if early {
                    vec![branch(Cond::Eq, counter(), Expr::number(3), 40)]
                } else {
                    Vec::new()
                },
            },
            Block {
                start: 30,
                stmts: vec![
                    assign(sum, 64, Expr::bin(BinOp::Add, total(), counter())),
                    step(31, i, Expr::bin(BinOp::Add, counter(), Expr::number(1))),
                    branch(
                        if signed { Cond::Lt } else { Cond::Ne },
                        counter(),
                        bound(),
                        20,
                    ),
                ],
            },
            Block {
                start: 40,
                stmts: vec![Stmt::ret(total())],
            },
            Block {
                start: 50,
                stmts: vec![Stmt::ret(Expr::number(0))],
            },
        ];
        let inputs = if wrap {
            vec![initial, initial + 1, u64::MAX, 0, 1]
        } else if signed {
            vec![0, 1, 2, 7, u64::MAX, 1 << 63]
        } else {
            vec![0, 1, 2, 7]
        };
        let candidate = printed_candidate(ir, inputs.into_iter().map(|x| vec![x]).collect());
        assert!(candidate.code.contains("for ("), "{}", candidate.code);
        assert!(
            candidate.code.contains("++") || candidate.code.contains("+ 1"),
            "{}",
            candidate.code
        );
        candidates.push(candidate);
    }
    let mut ir = synthetic_ir(
        "unsigned_down",
        vec![Param::new(7, "bound", CType::U64)],
        CType::U64,
        Vec::new(),
    );
    *ir.code.blocks = vec![
        Block {
            start: 0,
            stmts: vec![assign(sum, 64, Expr::number(0)), assign(i, 64, bound())],
        },
        Block {
            start: 10,
            stmts: vec![branch(Cond::Eq, counter(), Expr::number(0), 30)],
        },
        Block {
            start: 20,
            stmts: vec![
                assign(sum, 64, Expr::bin(BinOp::Add, total(), counter())),
                step(21, i, Expr::bin(BinOp::Sub, counter(), Expr::number(1))),
                Stmt::branch(10),
            ],
        },
        Block {
            start: 30,
            stmts: vec![Stmt::ret(total())],
        },
    ];
    let candidate = printed_candidate(ir, vec![vec![0], vec![1], vec![2], vec![7]]);
    assert!(candidate.code.contains("for ("), "{}", candidate.code);
    assert!(
        candidate.code.contains("--") || candidate.code.contains("- 1"),
        "{}",
        candidate.code
    );
    candidates.push(candidate);
    check_candidates("counted-loops", candidates, Mode::Registers, &[]);
}

#[test]
fn printed_compound_updates_preserve_arithmetic_and_shift_counts() {
    let mut candidates = Vec::new();
    for (name, op, symbol) in [
        ("add_update", BinOp::Add, "+="),
        ("sub_update", BinOp::Sub, "-="),
        ("mul_update", BinOp::Mul, "*="),
        ("and_update", BinOp::And, "&="),
        ("or_update", BinOp::Or, "|="),
        ("xor_update", BinOp::Xor, "^="),
        ("left_update", BinOp::Shl, "<<="),
        ("right_update", BinOp::Shr, ">>="),
    ] {
        let ir = synthetic_ir(
            name,
            vec![
                Param::new(7, "value", CType::U64),
                Param::new(6, "amount", CType::U64),
            ],
            CType::U64,
            vec![
                assign(7, 64, Expr::bin(op, Expr::reg(7, 64), Expr::reg(6, 64))),
                Stmt::ret(Expr::reg(7, 64)),
            ],
        );
        let mut inputs = Vec::new();
        for value in [0, 1, 1 << 63, u64::MAX] {
            for amount in [0, 1, 31, 63, 64, 65, u64::MAX] {
                inputs.push(vec![value, amount]);
            }
        }
        let candidate = printed_candidate(ir, inputs);
        assert!(candidate.code.contains(symbol), "{}", candidate.code);
        candidates.push(candidate);
    }
    for (name, op, symbol) in [
        ("masked_add_update", BinOp::Add, "+="),
        ("masked_sub_update", BinOp::Sub, "-="),
        ("masked_mul_update", BinOp::Mul, "*="),
    ] {
        let mask = |value| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
        let ir = synthetic_ir(
            name,
            vec![
                Param::new(7, "value", CType::U32),
                Param::new(6, "amount", CType::U32),
            ],
            CType::U32,
            vec![
                assign(
                    7,
                    64,
                    mask(Expr::bin(
                        op,
                        mask(Expr::reg(7, 64)),
                        mask(Expr::reg(6, 64)),
                    )),
                ),
                Stmt::ret(Expr::reg(7, 64)),
            ],
        );
        let candidate = printed_candidate(
            ir,
            vec![
                vec![0, 1],
                vec![0xffff_ffff, 2],
                vec![0x8000_0000, 0xffff_ffff],
            ],
        );
        assert!(candidate.code.contains(symbol), "{}", candidate.code);
        candidates.push(candidate);
    }
    check_candidates("compound-updates", candidates, Mode::Registers, &[]);
}

#[test]
fn printed_do_loop_keeps_a_distinct_entry_guard() {
    let i = VARIABLE_BASE;
    let mut ir = synthetic_ir(
        "distinct_guard",
        vec![Param::new(7, "bound", CType::I64)],
        CType::U64,
        Vec::new(),
    );
    *ir.code.blocks = vec![
        Block {
            start: 0,
            stmts: vec![branch(Cond::Lt, Expr::reg(7, 64), Expr::number(0), 40)],
        },
        Block {
            start: 10,
            stmts: vec![assign(i, 64, Expr::number(0))],
        },
        Block {
            start: 20,
            stmts: vec![
                assign(
                    i,
                    64,
                    Expr::bin(BinOp::Add, Expr::reg(i, 64), Expr::number(1)),
                ),
                branch(Cond::Lt, Expr::reg(i, 64), Expr::reg(7, 64), 20),
            ],
        },
        Block {
            start: 30,
            stmts: vec![Stmt::ret(Expr::reg(i, 64))],
        },
        Block {
            start: 40,
            stmts: vec![Stmt::ret(Expr::number(0))],
        },
    ];
    let candidate = printed_candidate(ir, vec![vec![0], vec![1], vec![2], vec![u64::MAX]]);
    assert!(candidate.code.contains("do {"), "{}", candidate.code);
    check_candidates("distinct-loop-guard", vec![candidate], Mode::Registers, &[]);
}

#[test]
fn printed_continue_paths_update_the_counter_once() {
    let i = VARIABLE_BASE;
    let sum = VARIABLE_BASE + 1;
    let mut ir = synthetic_ir(
        "continued_count",
        vec![Param::new(7, "bound", CType::U64)],
        CType::U64,
        Vec::new(),
    );
    let step = || {
        assign(
            i,
            64,
            Expr::bin(BinOp::Add, Expr::reg(i, 64), Expr::number(1)),
        )
    };
    *ir.code.blocks = vec![
        Block {
            start: 0,
            stmts: vec![
                assign(sum, 64, Expr::number(0)),
                assign(i, 64, Expr::number(0)),
            ],
        },
        Block {
            start: 10,
            stmts: vec![branch(Cond::Cs, Expr::reg(i, 64), Expr::reg(7, 64), 50)],
        },
        Block {
            start: 20,
            stmts: vec![branch(Cond::Eq, Expr::reg(i, 64), Expr::number(1), 40)],
        },
        Block {
            start: 30,
            stmts: vec![
                assign(
                    sum,
                    64,
                    Expr::bin(BinOp::Add, Expr::reg(sum, 64), Expr::reg(i, 64)),
                ),
                step(),
                Stmt::branch(10),
            ],
        },
        Block {
            start: 40,
            stmts: vec![step(), Stmt::branch(10)],
        },
        Block {
            start: 50,
            stmts: vec![Stmt::ret(Expr::reg(sum, 64))],
        },
    ];
    let candidate = printed_candidate(ir, vec![vec![0], vec![1], vec![2], vec![7]]);
    assert!(candidate.code.contains("for ("), "{}", candidate.code);
    check_candidates("continued-count", vec![candidate], Mode::Registers, &[]);
}

#[test]
fn printed_guarded_initialization_stays_conditional() {
    let i = VARIABLE_BASE;
    let mut ir = synthetic_ir(
        "guarded_initialization",
        vec![Param::new(7, "bound", CType::U64)],
        CType::U64,
        Vec::new(),
    );
    *ir.code.blocks = vec![
        Block {
            start: 0,
            stmts: vec![
                assign(i, 64, Expr::number(9)),
                branch(Cond::Eq, Expr::reg(7, 64), Expr::number(0), 30),
            ],
        },
        Block {
            start: 10,
            stmts: vec![assign(i, 64, Expr::number(0))],
        },
        Block {
            start: 20,
            stmts: vec![
                assign(
                    i,
                    64,
                    Expr::bin(BinOp::Add, Expr::reg(i, 64), Expr::number(1)),
                ),
                branch(Cond::Ne, Expr::reg(7, 64), Expr::reg(i, 64), 20),
            ],
        },
        Block {
            start: 30,
            stmts: vec![Stmt::ret(Expr::reg(i, 64))],
        },
    ];
    let candidate = printed_candidate(ir, vec![vec![0], vec![1], vec![2], vec![7]]);
    assert!(candidate.code.contains("for ("), "{}", candidate.code);
    assert!(candidate.code.contains("if ("), "{}", candidate.code);
    check_candidates(
        "guarded-initialization",
        vec![candidate],
        Mode::Registers,
        &[],
    );
}

#[test]
fn printed_guarded_unsigned_do_countdown_preserves_zero() {
    let i = VARIABLE_BASE;
    let sum = VARIABLE_BASE + 1;
    let mut ir = synthetic_ir(
        "guarded_down",
        vec![Param::new(7, "bound", CType::U64)],
        CType::U64,
        Vec::new(),
    );
    *ir.code.blocks = vec![
        Block {
            start: 0,
            stmts: vec![branch(Cond::Eq, Expr::reg(7, 64), Expr::number(0), 40)],
        },
        Block {
            start: 10,
            stmts: vec![
                assign(sum, 64, Expr::number(0)),
                assign(i, 64, Expr::reg(7, 64)),
            ],
        },
        Block {
            start: 20,
            stmts: vec![
                assign(
                    sum,
                    64,
                    Expr::bin(BinOp::Add, Expr::reg(sum, 64), Expr::reg(i, 64)),
                ),
                assign(
                    i,
                    64,
                    Expr::bin(BinOp::Sub, Expr::reg(i, 64), Expr::number(1)),
                ),
                branch(Cond::Ne, Expr::reg(i, 64), Expr::number(0), 20),
            ],
        },
        Block {
            start: 30,
            stmts: vec![Stmt::ret(Expr::reg(sum, 64))],
        },
        Block {
            start: 40,
            stmts: vec![Stmt::ret(Expr::number(0))],
        },
    ];
    let candidate = printed_candidate(ir, vec![vec![0], vec![1], vec![2], vec![7]]);
    assert!(candidate.code.contains("for ("), "{}", candidate.code);
    assert!(
        candidate.code.contains("--") || candidate.code.contains("- 1"),
        "{}",
        candidate.code
    );
    check_candidates("guarded-down", vec![candidate], Mode::Registers, &[]);
}

#[test]
fn printed_stack_shifts_keep_the_stored_width() {
    let mut candidates = Vec::new();
    for width in [1, 2, 4, 8] {
        for (op, symbol) in [(BinOp::Shl, "<<="), (BinOp::Shr, ">>=")] {
            let address = Expr::bin(BinOp::Sub, Expr::reg(4, 64), Expr::number(8));
            let loaded = Expr::load(address.clone(), width);
            let ir = synthetic_ir(
                &format!(
                    "stack_shift_{width}_{}",
                    if op == BinOp::Shl { "left" } else { "right" }
                ),
                vec![Param::new(7, "value", CType::U64)],
                CType::U64,
                vec![
                    Stmt::store(address.clone(), Expr::reg(7, 64), width),
                    Stmt::store(
                        address,
                        Expr::bin(op, loaded.clone(), Expr::number(1)),
                        width,
                    ),
                    Stmt::ret(loaded),
                ],
            );
            let candidate = printed_candidate(
                ir,
                vec![vec![0], vec![1], vec![u64::MAX], vec![0x8000_0000]],
            );
            if width < 8 {
                assert!(candidate.code.contains(symbol), "{}", candidate.code);
            }
            candidates.push(candidate);
        }
    }
    check_candidates("stack-compound-shifts", candidates, Mode::Registers, &[]);
}

/// Loops that run past the largest or least value of their counter, and some that cannot:
/// the printed code traps where a signed sum overflows.
#[test]
fn printed_steps_that_may_wrap_stay_unsigned() {
    const PAST: u64 = 1 << 31;
    let i = VARIABLE_BASE;
    let sum = VARIABLE_BASE + 1;
    let counter = || Expr::reg(i, 32);
    let bound = || Expr::reg(7, 32);
    let word = |value| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
    let looped = |name: &str, start: Expr, by: u64, cond, limit: Expr, stepped_first: bool| {
        let mut ir = synthetic_ir(
            name,
            vec![
                Param::new(7, "bound", CType::I32),
                Param::new(6, "start", CType::I32),
            ],
            CType::U32,
            Vec::new(),
        );
        let step = step(
            31,
            i,
            word(Expr::bin(BinOp::Add, Expr::reg(i, 64), Expr::number(by))),
        );
        let test = branch(cond, counter(), limit, 20);
        let mix = assign(
            sum,
            64,
            word(Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::Mul, Expr::reg(sum, 64), Expr::number(3)),
                Expr::op(BinOp::Sar, 32, counter(), Expr::number(1)),
            )),
        );
        let blocks = if stepped_first {
            vec![
                (20, vec![mix, step, test]),
                (40, vec![Stmt::ret(Expr::reg(sum, 64))]),
            ]
        } else {
            let mut test = test;
            if let vlk::ir::StmtKind::Brif { cond, target, .. } = &mut test.kind {
                *cond = cond.invert();
                *target = 40;
            }
            vec![
                (20, vec![test]),
                (30, vec![mix, step, Stmt::branch(20)]),
                (40, vec![Stmt::ret(Expr::reg(sum, 64))]),
            ]
        };
        *ir.code.blocks = vec![Block {
            start: 0,
            stmts: vec![assign(sum, 64, Expr::number(1)), assign(i, 64, word(start))],
        }];
        ir.code.blocks.extend(
            blocks
                .into_iter()
                .map(|(start, stmts)| Block { start, stmts }),
        );
        ir
    };
    let start = || Expr::reg(6, 64);
    let mut candidates = Vec::new();
    let near = |bounds: &[u64], starts: &[u64]| -> Vec<Vec<u64>> {
        bounds
            .iter()
            .flat_map(|bound| starts.iter().map(|start| vec![*bound, *start]))
            .collect()
    };
    let top = [PAST - 1, PAST + 2];
    let low = [PAST - 6, PAST - 3, PAST - 2];
    let mut add = |ir: FunctionIr, inputs, exact: &str| {
        let candidate = printed_candidate(ir, inputs);
        let found = ["++", "+= 4)", "+= 4;", "--"]
            .into_iter()
            .any(|signed| candidate.code.contains(signed));
        assert_eq!(found, !exact.is_empty(), "{}", candidate.code);
        assert!(candidate.code.contains(exact), "{}", candidate.code);
        candidates.push(candidate);
    };
    let (up, down) = (1, u64::MAX);
    for first in [true, false] {
        let name = |name: &str| format!("{name}_{}", if first { "after" } else { "before" });
        add(
            looped(&name("ne"), start(), up, Cond::Ne, bound(), first),
            near(&top, &low),
            "",
        );
        add(
            looped(&name("by_four"), start(), 4, Cond::Ne, bound(), first),
            near(&[PAST + 8], &[PAST - 40, PAST - 4]),
            "",
        );
        add(
            looped(
                &name("down"),
                start(),
                down,
                Cond::Ne,
                Expr::number(PAST - 9),
                first,
            ),
            near(&[0], &[PAST - 1, PAST + 5]),
            "",
        );
        add(
            looped(&name("up_to"), start(), up, Cond::Ls, bound(), first),
            near(&[PAST + 1], &low),
            "",
        );
        add(
            looped(
                &name("constant"),
                Expr::number(0),
                4,
                Cond::Lt,
                Expr::number(50),
                first,
            ),
            near(&[0], &[0]),
            "+= 4",
        );
    }
    add(
        looped("tested", start(), up, Cond::Lt, bound(), false),
        near(&[PAST - 1, PAST + 1], &low),
        "++",
    );
    add(
        looped("lowered", start(), down, Cond::Gt, bound(), false),
        near(&[PAST, PAST + 3], &[PAST + 1, PAST + 9, PAST]),
        "--",
    );
    check_candidates(
        "wrapping-steps",
        candidates,
        Mode::Registers,
        &[
            "-fsanitize=signed-integer-overflow",
            "-fsanitize-trap=signed-integer-overflow",
        ],
    );
}
