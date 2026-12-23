use super::{Ranges, simplify};
use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::{BinOp, Block, Call, Cond, Expr, FunctionIr, Operation, RegRef, Stmt, StmtKind};

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::assign(RegRef { index, width: 64 }, value)
}

fn function(blocks: Vec<Vec<Stmt>>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    ir.blocks = blocks
        .into_iter()
        .enumerate()
        .map(|(index, stmts)| Block {
            start: 0x10 * index as u64,
            stmts,
        })
        .collect();
    ir
}

#[test]
fn result_groups_preserve_later_pieces_and_propagate_each_constant() {
    for last in [2, 3] {
        let mut ir = function(vec![vec![
            assign(0, Expr::Const(7)),
            assign(1, Expr::Const(last)),
            Stmt::ret(Expr::apply(
                Operation::Results,
                vec![Expr::reg(0, 64), Expr::reg(1, 64)],
            )),
        ]]);
        simplify(&mut ir);
        assert!(
            matches!(
                ir.blocks[0].stmts.last(),
                Some(Stmt { kind: StmtKind::Ret { value: Expr::Apply { op: Operation::Results, args }, .. }, .. })
                    if *args == vec![Expr::Const(7), Expr::Const(last)]
            ),
            "{}",
            ir.render()
        );
    }
}

#[test]
fn a_faulting_later_result_remains_observable() {
    let mut ir = function(vec![vec![
        assign(0, Expr::Const(7)),
        assign(1, Expr::Const(0)),
        Stmt::ret(Expr::apply(
            Operation::Results,
            vec![
                Expr::reg(0, 64),
                Expr::bin(BinOp::DivU, Expr::Const(1), Expr::reg(1, 64)),
            ],
        )),
    ]]);
    let run = |ir: &FunctionIr| {
        vlk_eval::eval::run(
            ir,
            &vlk_eval::eval::Setup {
                seed: 0,
                convention: vlk_eval::eval::Convention {
                    arguments: &[],
                    clobbered: &[],
                },
                registers: &[],
                memory: &[],
                step_limit: 100,
            },
        )
    };
    assert!(matches!(
        run(&ir),
        vlk_eval::eval::Outcome::Unknown("division by zero")
    ));
    simplify(&mut ir);
    crate::passes::simplify::simplify(&mut ir);
    assert!(
        matches!(
            ir.blocks[0].stmts.last(),
            Some(Stmt { kind: StmtKind::Ret { value: Expr::Apply { op: Operation::Results, args }, .. }, .. }) if args.len() == 2
        ),
        "{}",
        ir.render()
    );
    assert!(matches!(
        run(&ir),
        vlk_eval::eval::Outcome::Unknown("division by zero")
    ));
}

#[test]
fn a_constant_set_before_a_loop_reaches_the_loop() {
    let mut ir = function(vec![
        vec![assign(9, Expr::Const(0x100))],
        vec![
            Stmt::store(
                Expr::bin(BinOp::Add, Expr::reg(9, 64), Expr::Const(4)),
                Expr::reg(8, 64),
                4,
            ),
            Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: Cond::Ne,
                    lhs: Expr::reg(8, 64),
                    rhs: Expr::Const(0),
                    target: 0x10,
                },
            },
        ],
        vec![Stmt::ret(Expr::reg(0, 64))],
    ]);
    simplify(&mut ir);
    assert!(
        matches!(
            &ir.blocks[1].stmts[0].kind,
            StmtKind::Store {
                addr: Expr::Const(0x104),
                ..
            }
        ),
        "{}",
        ir.render()
    );
}

#[test]
fn a_branch_a_constant_decides_keeps_one_side_out_of_the_join() {
    // x = 1; if (x == 1) goto set; x = rdi (never runs); set: return x
    let mut ir = function(vec![
        vec![
            assign(0, Expr::Const(1)),
            Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: Cond::Eq,
                    lhs: Expr::reg(0, 64),
                    rhs: Expr::Const(1),
                    target: 0x20,
                },
            },
        ],
        vec![assign(0, Expr::reg(7, 64))],
        vec![Stmt::ret(Expr::reg(0, 64))],
    ]);
    simplify(&mut ir);
    assert!(
        matches!(
            &ir.blocks[1].stmts[0].kind,
            StmtKind::Ret {
                value: Expr::Const(1),
                ..
            }
        ),
        "{}",
        ir.render()
    );
}

#[test]
fn a_constant_under_a_comparison_keeps_the_comparison_width() {
    // x = 0x80000000; return (int32_t)x < 0 ? rdi : 0, which is rdi. As a constant
    // compared in 64 bits, x would not be negative.
    let select = Expr::Select {
        cond: Cond::Lt,
        lhs: Box::new(Expr::reg(0, 32)),
        rhs: Box::new(Expr::Const(0)),
        then: Box::new(Expr::reg(7, 64)),
        els: Box::new(Expr::Const(0)),
    };
    let mut ir = function(vec![vec![
        assign(0, Expr::Const(0x8000_0000)),
        Stmt::ret(select),
    ]]);
    simplify(&mut ir);
    let setup = eval::Setup {
        seed: 0,
        convention: eval::Convention {
            arguments: &[],
            clobbered: &[],
        },
        registers: &[(7, 42)],
        memory: &[],
        step_limit: 10,
    };
    let outcome = eval::run(&ir, &setup);
    assert!(
        matches!(outcome, eval::Outcome::Return { value: 42, .. }),
        "{outcome:?}\n{}",
        ir.render()
    );
}

#[test]
fn assignment_width_is_kept_by_wide_consumers_and_constant_branches() {
    use vlk_eval::eval::{self, Convention, Outcome, Setup};
    for width in [8, 16, 32, 64] {
        for raw in [0, 1, 0x100, 0x1_0000, 0x1_0000_0000, 1 << 63, u64::MAX] {
            let ir = function(vec![
                vec![
                    Stmt::assign(RegRef { index: 0, width }, Expr::Const(raw)),
                    Stmt::store(Expr::Const(0x4000), Expr::reg(0, 64), 8),
                    assign(
                        1,
                        Expr::apply(Operation::PopCount(64), vec![Expr::reg(0, 64)]),
                    ),
                    Stmt::store(Expr::Const(0x4008), Expr::reg(1, 64), 8),
                    Stmt {
                        at: None,
                        kind: StmtKind::Brif {
                            cond: Cond::Eq,
                            lhs: Expr::reg(1, 64),
                            rhs: Expr::Const(1),
                            target: 0x20,
                        },
                    },
                ],
                vec![assign(2, Expr::Const(3)), Stmt::branch(0x30)],
                vec![assign(2, Expr::Const(0)), Stmt::branch(0x30)],
                vec![Stmt::ret(Expr::reg(2, 64))],
            ]);
            let truncated = (u128::from(raw) % (1u128 << width)) as u64;
            let population = u64::from(truncated.count_ones());
            let returned = if population == 1 { 0 } else { 3 };
            let memory = [(0x4000, truncated), (0x4008, population)]
                .into_iter()
                .flat_map(|(address, value)| {
                    value
                        .to_le_bytes()
                        .into_iter()
                        .enumerate()
                        .map(move |(offset, byte)| (address + offset as u64, byte))
                })
                .collect();
            let expected = Outcome::Return {
                value: returned,
                calls: Vec::new(),
                memory,
            };
            let setup = Setup {
                seed: 0,
                convention: Convention {
                    arguments: &[],
                    clobbered: &[],
                },
                registers: &[],
                memory: &[],
                step_limit: 40,
            };
            let ssa = crate::ssa::build(&ir).unwrap();
            let ranges = Ranges::solve(&ssa);
            for (statement, expected_value) in [(0, truncated), (2, population)] {
                let StmtKind::Assign { dest, .. } = &ssa.ir.blocks[0].stmts[statement].kind else {
                    unreachable!()
                };
                assert_eq!(
                    ranges.constant(dest.index),
                    Some(expected_value),
                    "width {width}, raw {raw:#x}, statement {statement}"
                );
            }
            let lowered = crate::ssa::lower(ssa);
            let mut folded = ir.clone();
            simplify(&mut folded);
            for candidate in [&ir, &lowered, &folded] {
                assert_eq!(
                    eval::run(candidate, &setup),
                    expected,
                    "width {width}, raw {raw:#x}"
                );
            }
        }
    }
}

fn protected_call() -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x1000),
            args: Some(Vec::new()),
            floats_named: true,
            outputs: vlk_ir::ir::fallback_call_outputs(
                vlk_types::types::Convention::Aapcs64,
                vlk_base::target::Isa::AArch64,
                None,
            ),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        }),
    }
}

#[test]
fn a_landing_pad_joins_the_value_its_protected_call_leaves_behind_a_decided_branch() {
    // The call in the first block can unwind to the pad at 0x30 with x19 = 7, while the
    // only normal path into the pad sets 3; the decided branch does not decide the pad edge.
    let mut ir = function(vec![
        vec![
            assign(19, Expr::Const(7)),
            protected_call(),
            Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: Cond::Eq,
                    lhs: Expr::reg(19, 64),
                    rhs: Expr::Const(7),
                    target: 0x20,
                },
            },
        ],
        vec![Stmt::ret(Expr::Const(0))],
        vec![assign(19, Expr::Const(3)), Stmt::branch(0x30)],
        vec![Stmt::ret(Expr::reg(19, 64))],
    ]);
    ir.landing_pads = vec![(0x30, vec![(0x0, 0x10)])];
    simplify(&mut ir);
    assert!(
        matches!(
            ir.blocks[2].stmts.last(),
            Some(Stmt {
                kind: StmtKind::Ret {
                    value: Expr::Reg { index: 19, .. },
                    ..
                },
                ..
            })
        ),
        "{}",
        ir.render()
    );
    assert!(
        matches!(
            ir.blocks[0].stmts.last(),
            Some(Stmt {
                kind: StmtKind::Br { target: 0x20, .. },
                ..
            })
        ),
        "{}",
        ir.render()
    );
}
