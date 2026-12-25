use super::{Ranges, simplify};
use crate::testing::{self, assign};
use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::{BinOp, Call, Cond, Expr, FunctionIr, Operation, RegRef, Stmt, StmtKind};

fn function(blocks: Vec<Vec<Stmt>>) -> FunctionIr {
    testing::function(Isa::AArch64, blocks)
}

#[test]
fn result_groups_preserve_later_pieces_and_propagate_each_constant() {
    for last in [2, 3] {
        let mut ir = function(vec![vec![
            assign(0, Expr::number(7)),
            assign(1, Expr::number(last)),
            Stmt::ret(Expr::apply(
                Operation::Results,
                vec![Expr::reg(0, 64), Expr::reg(1, 64)],
            )),
        ]]);
        simplify(&mut ir);
        assert!(
            matches!(
                ir.code.blocks[0].stmts.last(),
                Some(Stmt { kind: StmtKind::Ret { value: Expr::Apply { op: Operation::Results, args }, .. }, .. })
                    if *args == vec![Expr::number(7), Expr::number(last)]
            ),
            "{}",
            ir.render()
        );
    }
}

#[test]
fn a_faulting_later_result_remains_observable() {
    let mut ir = function(vec![vec![
        assign(0, Expr::number(7)),
        assign(1, Expr::number(0)),
        Stmt::ret(Expr::apply(
            Operation::Results,
            vec![
                Expr::reg(0, 64),
                Expr::bin(BinOp::DivU, Expr::number(1), Expr::reg(1, 64)),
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
            ir.code.blocks[0].stmts.last(),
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
        vec![assign(9, Expr::number(0x100))],
        vec![
            Stmt::store(
                Expr::bin(BinOp::Add, Expr::reg(9, 64), Expr::number(4)),
                Expr::reg(8, 64),
                4,
            ),
            Stmt::brif(Cond::Ne, Expr::reg(8, 64), Expr::number(0), 0x10),
        ],
        vec![Stmt::ret(Expr::reg(0, 64))],
    ]);
    simplify(&mut ir);
    assert!(
        matches!(
            &ir.code.blocks[1].stmts[0].kind,
            StmtKind::Store {
                addr: Expr::Const(0x104, _),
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
            assign(0, Expr::number(1)),
            Stmt::brif(Cond::Eq, Expr::reg(0, 64), Expr::number(1), 0x20),
        ],
        vec![assign(0, Expr::reg(7, 64))],
        vec![Stmt::ret(Expr::reg(0, 64))],
    ]);
    simplify(&mut ir);
    assert!(
        matches!(
            &ir.code.blocks[1].stmts[0].kind,
            StmtKind::Ret {
                value: Expr::Const(1, _),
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
    let select = Expr::choice(
        Cond::Lt,
        Expr::reg(0, 32),
        Expr::number(0),
        Expr::reg(7, 64),
        Expr::number(0),
    );
    let mut ir = function(vec![vec![
        assign(0, Expr::number(0x8000_0000)),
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
                    Stmt::assign(RegRef { index: 0, width }, Expr::number(raw)),
                    Stmt::store(Expr::number(0x4000), Expr::reg(0, 64), 8),
                    assign(
                        1,
                        Expr::apply(Operation::PopCount(64), vec![Expr::reg(0, 64)]),
                    ),
                    Stmt::store(Expr::number(0x4008), Expr::reg(1, 64), 8),
                    Stmt::brif(Cond::Eq, Expr::reg(1, 64), Expr::number(1), 0x20),
                ],
                vec![assign(2, Expr::number(3)), Stmt::branch(0x30)],
                vec![assign(2, Expr::number(0)), Stmt::branch(0x30)],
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
                let StmtKind::Assign { dest, .. } = &ssa.ir.code.blocks[0].stmts[statement].kind
                else {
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
    Stmt::from(Call {
        floats_named: true,
        ..Call::to(0x1000, vlk_types::types::Convention::Aapcs64)
            .with_args(vec![])
            .with_results(vlk_base::target::Isa::AArch64)
    })
}

#[test]
fn a_landing_pad_joins_the_value_its_protected_call_leaves_behind_a_decided_branch() {
    // The call in the first block can unwind to the pad at 0x30 with x19 = 7, while the
    // only normal path into the pad sets 3; the decided branch does not decide the pad edge.
    let mut ir = function(vec![
        vec![
            assign(19, Expr::number(7)),
            protected_call(),
            Stmt::brif(Cond::Eq, Expr::reg(19, 64), Expr::number(7), 0x20),
        ],
        vec![Stmt::ret(Expr::number(0))],
        vec![assign(19, Expr::number(3)), Stmt::branch(0x30)],
        vec![Stmt::ret(Expr::reg(19, 64))],
    ]);
    ir.code.landing_pads = vec![(0x30, vec![(0x0, 0x10)])];
    simplify(&mut ir);
    assert!(
        matches!(
            ir.code.blocks[2].stmts.last(),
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
            ir.code.blocks[0].stmts.last(),
            Some(Stmt {
                kind: StmtKind::Br { target: 0x20, .. },
                ..
            })
        ),
        "{}",
        ir.render()
    );
}

/// A constant the ranges prove is what its definition is, or the constant a branch found
/// it equal to.
#[test]
fn a_proven_constant_keeps_where_it_comes_from() {
    use vlk_ir::ir::Origin;
    let returned = |blocks, at: usize| {
        let mut ir = function(blocks);
        simplify(&mut ir);
        match &ir.code.blocks[at].stmts.last().unwrap().kind {
            StmtKind::Ret {
                value: Expr::Const(value, origin),
                ..
            } => (*value, *origin),
            _ => panic!("{}", ir.render()),
        }
    };
    for (constant, origin) in [
        (Expr::address(0x1000), Origin::Address),
        (Expr::number(0x1000), Origin::Number),
    ] {
        let defined = vec![vec![
            assign(1, constant.clone()),
            Stmt::ret(Expr::bin(BinOp::Add, Expr::reg(1, 64), Expr::number(8))),
        ]];
        assert_eq!(returned(defined, 0), (0x1008, origin));
        let compared = vec![
            vec![Stmt::brif(
                Cond::Ne,
                Expr::reg(7, 64),
                constant.clone(),
                0x20,
            )],
            vec![Stmt::ret(Expr::reg(7, 64))],
            vec![Stmt::ret(Expr::number(0))],
        ];
        assert_eq!(returned(compared, 1), (0x1000, origin));
        // Two loops, each of which keeps it in another register meanwhile.
        let around = |kept, count, start| {
            vec![
                assign(kept, Expr::reg(1, 64)),
                assign(1, Expr::reg(kept, 64)),
                assign(
                    count,
                    Expr::bin(BinOp::Sub, Expr::reg(count, 64), Expr::number(1)),
                ),
                Stmt::brif(Cond::Ne, Expr::reg(count, 64), Expr::number(0), start),
            ]
        };
        let kept = vec![
            vec![assign(1, constant)],
            around(2, 7, 0x10),
            around(3, 8, 0x20),
            vec![Stmt::ret(Expr::reg(1, 64))],
        ];
        assert_eq!(returned(kept, 3), (0x1000, origin));
    }
}
