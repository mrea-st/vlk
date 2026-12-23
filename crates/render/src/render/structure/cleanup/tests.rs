use crate::render::structure::Node;
use crate::render::structure::equivalence::assert_equivalent;
use vlk_ir::ir::{BinOp, Call, Cond, Expr, RegRef, Stmt, StmtKind};

#[test]
fn nested_forward_exits_preserve_return_values_and_memory() {
    let guard = |register, then, els| Node::If {
        width: 64,
        cond: Cond::Eq,
        lhs: Expr::reg(register, 64),
        rhs: Expr::number(0),
        then,
        els,
        at: None,
    };
    let load = Expr::Load {
        addr: Box::new(Expr::reg(4, 64)),
        width: 8,
        signed: false,
    };
    let store = Node::Stmt(Stmt::store(
        Expr::reg(4, 64),
        Expr::bin(BinOp::Add, load.clone(), Expr::number(1)),
        8,
    ));
    for depth in 1..=3 {
        for in_else in [false, true] {
            let mut body = vec![
                guard(0, vec![Node::Stmt(Stmt::branch(10))], Vec::new()),
                store.clone(),
            ];
            for register in 1..=depth {
                body = if in_else {
                    vec![guard(register, Vec::new(), body)]
                } else {
                    vec![guard(register, body, Vec::new())]
                };
            }
            let mut before = body;
            before.extend([
                Node::Label(10),
                store.clone(),
                Node::Stmt(Stmt::ret(load.clone())),
            ]);
            let mut after = before.clone();
            super::fold_forward_exits(&mut after, &Default::default());
            let targets = crate::render::structure::node::jumps(&after);
            assert!(targets.is_empty(), "{after:?}");
            assert_equivalent(
                &format!("nested forward exit depth {depth} else {in_else}"),
                &before,
                &after,
                &[(0, &[0, 1]), (1, &[0, 1]), (2, &[0, 1]), (3, &[0, 1])],
            );
        }
    }
}

#[test]
fn forward_exit_moves_only_the_skipped_path() {
    for reverse in [false, true] {
        let jump = vec![Node::Stmt(Stmt::branch(20))];
        let mut nodes = vec![
            Node::If {
                width: 64,
                cond: Cond::Eq,
                lhs: Expr::reg(0, 64),
                rhs: Expr::number(0),
                then: if reverse { Vec::new() } else { jump.clone() },
                els: if reverse { jump } else { Vec::new() },
                at: None,
            },
            Node::Continue { at: None },
            Node::Label(20),
        ];
        super::fold_forward_exits(&mut nodes, &Default::default());
        assert_eq!(nodes.len(), 2);
        let Node::If {
            cond, then, els, ..
        } = &nodes[0]
        else {
            panic!("expected if");
        };
        assert_eq!(*cond, if reverse { Cond::Eq } else { Cond::Ne });
        assert!(els.is_empty());
        assert!(matches!(then.as_slice(), [Node::Continue { .. }]));
        assert!(matches!(nodes[1], Node::Label(20)));
    }
}

#[test]
fn forward_exit_preserves_another_entry() {
    let mut nodes = vec![
        Node::If {
            width: 64,
            cond: Cond::Eq,
            lhs: Expr::reg(0, 64),
            rhs: Expr::number(0),
            then: vec![Node::Stmt(Stmt::branch(20))],
            els: Vec::new(),
            at: None,
        },
        Node::Label(10),
        Node::Continue { at: None },
        Node::Label(20),
    ];
    let original = format!("{nodes:?}");
    super::fold_forward_exits(&mut nodes, &[10].into_iter().collect());
    assert_eq!(format!("{nodes:?}"), original);
    super::fold_forward_exits(&mut nodes, &Default::default());
    assert_eq!(nodes.len(), 2);
    assert!(matches!(&nodes[0], Node::If { then, .. }
        if matches!(then.as_slice(), [Node::Continue { .. }])));
}

#[test]
fn nested_terminal_exits_can_share_the_following_code() {
    let mut nodes = vec![
        Node::If {
            width: 64,
            cond: Cond::Eq,
            lhs: Expr::reg(0, 64),
            rhs: Expr::number(0),
            then: vec![Node::If {
                width: 64,
                cond: Cond::Eq,
                lhs: Expr::reg(1, 64),
                rhs: Expr::number(0),
                then: vec![Node::Stmt(Stmt::branch(20))],
                els: vec![Node::Stmt(Stmt::ret(Expr::number(7)))],
                at: None,
            }],
            els: Vec::new(),
            at: None,
        },
        Node::Continue { at: None },
        Node::Label(20),
    ];
    super::fold_forward_exits(&mut nodes, &Default::default());
    assert_eq!(nodes.len(), 2);
    let Node::If { then, els, .. } = &nodes[0] else {
        panic!("expected if");
    };
    assert!(matches!(els.as_slice(), [Node::Continue { .. }]));
    assert!(matches!(then.as_slice(), [Node::If { then, els, .. }]
        if then.is_empty() && matches!(els.as_slice(), [Node::Stmt(Stmt { kind: StmtKind::Ret { .. }, .. })])));
}

#[test]
fn a_nested_exit_with_a_fallthrough_path_keeps_its_jump() {
    let nested = Node::If {
        width: 64,
        cond: Cond::Eq,
        lhs: Expr::reg(1, 64),
        rhs: Expr::number(0),
        then: vec![Node::Stmt(Stmt::branch(20))],
        els: Vec::new(),
        at: None,
    };
    let mut nodes = vec![
        Node::If {
            width: 64,
            cond: Cond::Eq,
            lhs: Expr::reg(0, 64),
            rhs: Expr::number(0),
            then: vec![nested],
            els: Vec::new(),
            at: None,
        },
        Node::Continue { at: None },
        Node::Label(20),
    ];
    super::fold_forward_exits(&mut nodes, &Default::default());
    assert_eq!(nodes.len(), 3);
    let targets = crate::render::structure::node::jumps(&nodes);
    assert_eq!(targets.into_keys().collect::<Vec<_>>(), [20]);
}

fn conditional_branch(then: Vec<Node>) -> Node {
    Node::If {
        width: 64,
        cond: Cond::Ne,
        lhs: Expr::reg(0, 64),
        rhs: Expr::number(0),
        then,
        els: Vec::new(),
        at: None,
    }
}

fn call() -> Node {
    Node::Stmt(Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x1000),
            outputs: vlk_ir::ir::fallback_call_outputs(
                vlk_types::types::Convention::SysV,
                vlk_base::target::Isa::X86_64,
                None,
            ),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::SysV,
            )
        }),
    })
}

fn return_node() -> Node {
    Node::Stmt(Stmt::ret(Expr::number(0)))
}

#[test]
fn a_loop_that_starts_with_its_only_way_on_is_a_while() {
    // for (;;) { if (r0 != 0) { f(); continue; } return 0; }
    let mut nodes = vec![Node::Forever {
        body: vec![
            conditional_branch(vec![call(), Node::Continue { at: None }]),
            return_node(),
        ],
    }];
    super::shape_forever_loops(&mut nodes);
    assert!(
        matches!(nodes.as_slice(), [Node::While { body, .. }, Node::Stmt(Stmt { kind: StmtKind::Ret { .. }, .. })]
            if matches!(body.as_slice(), [Node::Stmt(Stmt { kind: StmtKind::Call(_), .. })])),
        "{nodes:?}"
    );
}

#[test]
fn a_loop_that_continues_on_a_last_test_is_a_do_while() {
    // for (;;) { f(); if (r0 != 0) continue; return 0; }
    let mut nodes = vec![Node::Forever {
        body: vec![
            call(),
            conditional_branch(vec![Node::Continue { at: None }]),
            return_node(),
        ],
    }];
    super::shape_forever_loops(&mut nodes);
    assert!(
        matches!(
            nodes.as_slice(),
            [
                Node::DoWhile { cond: Cond::Ne, .. },
                Node::Stmt(Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                })
            ]
        ),
        "{nodes:?}"
    );
    // A continue before the test would go to the test in a do/while.
    let mut nodes = vec![Node::Forever {
        body: vec![
            conditional_branch(vec![Node::Continue { at: None }]),
            call(),
            conditional_branch(vec![Node::Continue { at: None }]),
            return_node(),
        ],
    }];
    super::shape_forever_loops(&mut nodes);
    assert!(
        matches!(nodes.as_slice(), [Node::Forever { .. }]),
        "{nodes:?}"
    );
}

#[test]
fn nothing_after_a_switch_whose_cases_all_leave_is_printed() {
    let after = |arm: Vec<Node>, default| {
        let mut nodes = vec![
            Node::Switch {
                width: 64,
                index: Expr::reg(1, 64),
                arms: vec![(vec![0], vec![return_node()]), (vec![1], arm)],
                default,
                at: None,
            },
            return_node(),
        ];
        super::prune_unreachable(&mut nodes);
        nodes.len() - 1
    };
    let leave = || vec![return_node()];
    let stay = || vec![Node::Break { at: None }];
    assert_eq!(after(leave(), None), 0);
    assert_eq!(after(leave(), Some(leave())), 0);
    assert_eq!(after(stay(), None), 1);
    assert_eq!(after(leave(), Some(stay())), 1);
}

#[test]
fn a_loop_left_by_a_break_keeps_its_shape_and_what_follows() {
    let mut nodes = vec![
        Node::Forever {
            body: vec![conditional_branch(vec![Node::Break { at: None }]), call()],
        },
        return_node(),
    ];
    super::shape_forever_loops(&mut nodes);
    super::prune_unreachable(&mut nodes);
    assert!(matches!(
        nodes.as_slice(),
        [
            Node::Forever { .. },
            Node::Stmt(Stmt {
                kind: StmtKind::Ret { .. },
                ..
            })
        ]
    ));
    // Without a break, nothing after the loop runs; a break in a
    // switch only leaves the switch.
    let mut nodes = vec![
        Node::Forever {
            body: vec![
                Node::Switch {
                    width: 64,
                    index: Expr::reg(1, 64),
                    arms: vec![(vec![0], vec![Node::Break { at: None }])],
                    default: None,
                    at: None,
                },
                call(),
            ],
        },
        return_node(),
    ];
    super::prune_unreachable(&mut nodes);
    assert!(
        matches!(nodes.as_slice(), [Node::Forever { .. }]),
        "{nodes:?}"
    );
}

#[test]
fn a_continue_at_the_end_of_a_body_becomes_the_inverse_test() {
    // while (...) { f(); if (r0 != 0) continue; f(); }
    let mut nodes = vec![Node::While {
        width: 64,
        prefix: Vec::new(),
        cond: Cond::Eq,
        lhs: Expr::reg(1, 64),
        rhs: Expr::number(0),
        body: vec![
            call(),
            conditional_branch(vec![Node::Continue { at: None }]),
            call(),
        ],
        at: None,
    }];
    super::fold_trailing_continues(&mut nodes);
    let [Node::While { body, .. }] = nodes.as_slice() else {
        panic!("{nodes:?}");
    };
    assert!(
        matches!(body.as_slice(), [Node::Stmt(Stmt { kind: StmtKind::Call(_), .. }), Node::If { cond: Cond::Eq, then, .. }]
            if matches!(then.as_slice(), [Node::Stmt(Stmt { kind: StmtKind::Call(_), .. })])),
        "{body:?}"
    );
}

fn switch(arms: Vec<(Vec<i64>, Vec<Node>)>) -> Node {
    Node::Switch {
        width: 64,
        index: Expr::reg(0, 32),
        arms,
        default: None,
        at: None,
    }
}

#[test]
fn a_test_for_one_more_value_becomes_a_case() {
    let mut nodes = vec![
        Node::If {
            width: vlk_ir::ir::semantics::comparison_width(
                &Expr::bin(
                    vlk_ir::ir::BinOp::And,
                    Expr::reg(0, 64),
                    Expr::number(0xffff_ffff),
                ),
                &Expr::number(1),
            ),
            cond: Cond::Eq,
            lhs: Expr::bin(
                vlk_ir::ir::BinOp::And,
                Expr::reg(0, 64),
                Expr::number(0xffff_ffff),
            ),
            rhs: Expr::number(1),
            then: vec![return_node()],
            els: Vec::new(),
            at: None,
        },
        switch(vec![(vec![50], vec![return_node()])]),
    ];
    super::absorb_equalities(&mut nodes);
    assert!(
        matches!(nodes.as_slice(), [Node::Switch { arms, .. }]
            if arms.iter().map(|(values, _)| values[0]).collect::<Vec<_>>() == [1, 50]),
        "{nodes:?}"
    );
    // A test of the whole register is not one of its low half.
    let mut nodes = vec![
        Node::If {
            width: 64,
            cond: Cond::Eq,
            lhs: Expr::reg(0, 64),
            rhs: Expr::number(1),
            then: vec![return_node()],
            els: Vec::new(),
            at: None,
        },
        switch(vec![(vec![50], vec![return_node()])]),
    ];
    super::absorb_equalities(&mut nodes);
    assert_eq!(nodes.len(), 2);
}

/// Bits 32 and above decide what a comparison of the whole register does, and nothing of
/// one of its low word.
#[test]
fn tests_of_another_width_stay_apart() {
    let returns = |value| Node::Stmt(Stmt::ret(Expr::number(value)));
    let test = |width, cond, bound, then| Node::If {
        cond,
        width,
        lhs: Expr::reg(0, 64),
        rhs: Expr::number(bound),
        then,
        els: Vec::new(),
        at: None,
    };
    let switch = |width| Node::Switch {
        width,
        index: Expr::reg(0, 64),
        arms: vec![(vec![1], vec![returns(11)])],
        default: Some(vec![returns(12)]),
        at: None,
    };
    let high = 1 << 32;
    for (tested, switched) in [(32, 64), (64, 32), (32, 32), (64, 64)] {
        let before = vec![
            test(tested, Cond::Eq, 2, vec![returns(10)]),
            switch(switched),
        ];
        let mut after = before.clone();
        super::absorb_equalities(&mut after);
        assert_eq!(after.len(), if tested == switched { 1 } else { 2 });
        assert_equivalent(
            &format!("a test at {tested} before a switch at {switched}"),
            &before,
            &after,
            &[(0, &[1, 2, 3, high + 1, high + 2])],
        );
    }
    for (tested, looped) in [(64, 32), (32, 32), (64, 64)] {
        let before = vec![
            test(tested, Cond::Lt, 1, vec![returns(10)]),
            Node::Stmt(Stmt::assign(
                RegRef {
                    index: 1,
                    width: 64,
                },
                Expr::number(0),
            )),
            Node::DoWhile {
                cond: Cond::Ne,
                width: looped,
                lhs: Expr::reg(1, 64),
                rhs: Expr::reg(0, 64),
                body: vec![Node::Stmt(Stmt::assign(
                    RegRef {
                        index: 1,
                        width: 64,
                    },
                    Expr::bin(BinOp::Add, Expr::reg(1, 64), Expr::number(1)),
                ))],
                at: None,
            },
            Node::Stmt(Stmt::ret(Expr::reg(1, 64))),
        ];
        let mut after = before.clone();
        super::undo_loop_inversion(&mut after);
        let inverted = after.iter().any(|node| matches!(node, Node::While { .. }));
        assert_eq!(
            inverted,
            tested == looped,
            "tested at {tested}, looped at {looped}"
        );
    }
}

#[test]
fn unreachable_exits_after_terminal_nested_switches_are_removed() {
    use vlk_base::target::Isa;
    use vlk_eval::eval;
    use vlk_ir::ir::{Block, FunctionIr};
    use vlk_types::types::Registers;
    let leaf = |value| {
        vec![
            Stmt::store(Expr::number(0x1000), Expr::number(value), 8),
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(0x5000 + value),
                    args: Some(vec![Expr::number(value)]),
                    outputs: vlk_ir::ir::fallback_call_outputs(
                        vlk_types::types::Convention::Aapcs64,
                        vlk_base::target::Isa::AArch64,
                        Some(Registers::default()),
                    ),
                    clobbers: Some(Registers::default()),
                    ..Call::new(
                        vlk_types::types::CallKind::Invoke,
                        vlk_types::types::Convention::Aapcs64,
                    )
                }),
            },
            Stmt::trap(),
        ]
    };
    let test = |start, register, value, target| Block {
        start,
        stmts: vec![Stmt::brif(
            Cond::Eq,
            Expr::reg(register, 64),
            Expr::number(value),
            target,
        )],
    };
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    ir.blocks = vec![
        test(0, 0, 7, 0x70),
        test(0x10, 0, 8, 0x80),
        test(0x20, 0, 11, 0xb0),
        Block {
            start: 0x40,
            stmts: leaf(0x40),
        },
        Block {
            start: 0x70,
            stmts: leaf(0x70),
        },
        test(0x80, 1, 1, 0x81),
        test(0x84, 1, 2, 0x82),
        Block {
            start: 0x83,
            stmts: leaf(0x83),
        },
        Block {
            start: 0x81,
            stmts: leaf(0x81),
        },
        Block {
            start: 0x82,
            stmts: leaf(0x82),
        },
        Block {
            start: 0xb0,
            stmts: leaf(0xb0),
        },
    ];
    let nodes = |stmts: Vec<Stmt>| stmts.into_iter().map(Node::Stmt).collect::<Vec<_>>();
    for exit in [Node::Break { at: None }, Node::Continue { at: None }] {
        let inner = Node::Switch {
            width: 64,
            index: Expr::reg(1, 64),
            arms: vec![(vec![1], nodes(leaf(0x81))), (vec![2], nodes(leaf(0x82)))],
            default: Some(nodes(leaf(0x83))),
            at: None,
        };
        let before = vec![Node::Switch {
            width: 64,
            index: Expr::reg(0, 64),
            arms: vec![
                (vec![7], nodes(leaf(0x70))),
                (vec![8], vec![inner, exit]),
                (vec![11], nodes(leaf(0xb0))),
            ],
            default: Some(nodes(leaf(0x40))),
            at: None,
        }];
        let mut after = before.clone();
        super::prune_unreachable(&mut after);
        let [Node::Switch { arms, .. }] = after.as_slice() else {
            panic!("{after:?}")
        };
        assert!(matches!(arms[1].1.as_slice(), [Node::Switch { .. }]));
        let before_ir = crate::render::structure::lower::lower(&ir, &before);
        let after_ir = crate::render::structure::lower::lower(&ir, &after);
        for outer in [0, 7, 8, 11] {
            for inner in [0, 1, 2] {
                let registers = [(0, outer), (1, inner)];
                let setup = eval::Setup {
                    seed: 1,
                    convention: eval::Convention {
                        arguments: &[0, 1],
                        clobbered: &[],
                    },
                    registers: &registers,
                    memory: &[],
                    step_limit: 1000,
                };
                let value = match outer {
                    7 => 0x70_u64,
                    11 => 0xb0,
                    8 => match inner {
                        1 => 0x81,
                        2 => 0x82,
                        _ => 0x83,
                    },
                    _ => 0x40,
                };
                let memory = value
                    .to_le_bytes()
                    .into_iter()
                    .enumerate()
                    .map(|(offset, byte)| (0x1000 + offset as u64, byte))
                    .collect();
                let expected = eval::Outcome::Trap {
                    calls: vec![eval::Call {
                        target: Some(0x5000 + value),
                        arguments: vec![value],
                    }],
                    memory,
                };
                assert_eq!(eval::run(&ir, &setup), expected);
                assert_eq!(eval::run(&before_ir, &setup), expected);
                assert_eq!(eval::run(&after_ir, &setup), expected);
            }
        }
    }
}

#[test]
fn conditional_switch_breaks_keep_the_continuation_reachable() {
    let mut nodes = vec![
        Node::Switch {
            width: 64,
            index: Expr::reg(0, 64),
            arms: vec![(
                vec![1],
                vec![
                    Node::If {
                        width: 64,
                        cond: vlk_ir::ir::Cond::Eq,
                        lhs: Expr::reg(1, 64),
                        rhs: Expr::number(0),
                        then: vec![Node::Break { at: None }],
                        els: Vec::new(),
                        at: None,
                    },
                    Node::Stmt(Stmt::ret(Expr::number(0))),
                ],
            )],
            default: Some(vec![Node::Stmt(Stmt::ret(Expr::number(20)))]),
            at: None,
        },
        Node::Stmt(Stmt::ret(Expr::number(19))),
    ];
    assert!(!super::ends(&nodes[..1]));
    super::prune_unreachable(&mut nodes);
    assert_eq!(nodes.len(), 2);
}

#[test]
fn a_reachable_break_after_a_nonterminal_nested_switch_stays() {
    use vlk_base::target::Isa;
    use vlk_eval::eval;
    use vlk_ir::ir::FunctionIr;
    let returning_call = Node::Stmt(Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x123),
            args: Some(Vec::new()),
            outputs: vlk_ir::ir::fallback_call_outputs(
                vlk_types::types::Convention::Aapcs64,
                vlk_base::target::Isa::AArch64,
                Some(vlk_types::types::Registers::default()),
            ),
            clobbers: Some(vlk_types::types::Registers::default()),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        }),
    });
    let before = vec![
        Node::Switch {
            width: 64,
            index: Expr::reg(0, 64),
            arms: vec![(
                vec![7],
                vec![
                    Node::Switch {
                        width: 64,
                        index: Expr::reg(1, 64),
                        arms: vec![(vec![1], vec![returning_call, Node::Break { at: None }])],
                        default: Some(vec![Node::Stmt(Stmt::trap())]),
                        at: None,
                    },
                    Node::Break { at: None },
                ],
            )],
            default: Some(vec![Node::Stmt(Stmt::trap())]),
            at: None,
        },
        Node::Stmt(Stmt::ret(Expr::number(42))),
    ];
    let mut after = before.clone();
    super::prune_unreachable(&mut after);
    let [
        Node::Switch { arms, .. },
        Node::Stmt(Stmt {
            kind: StmtKind::Ret { .. },
            ..
        }),
    ] = after.as_slice()
    else {
        panic!("{after:?}")
    };
    assert!(matches!(
        arms[0].1.as_slice(),
        [Node::Switch { .. }, Node::Break { .. }]
    ));
    let ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    let original = crate::render::structure::lower::lower(&ir, &before);
    let rewritten = crate::render::structure::lower::lower(&ir, &after);
    for outer in [0, 7] {
        for inner in [0, 1, 2] {
            let registers = [(0, outer), (1, inner)];
            let setup = eval::Setup {
                seed: 1,
                convention: eval::Convention {
                    arguments: &[0, 1],
                    clobbered: &[],
                },
                registers: &registers,
                memory: &[],
                step_limit: 1000,
            };
            let expected = if outer == 7 && inner == 1 {
                eval::Outcome::Return {
                    value: 42,
                    calls: vec![eval::Call {
                        target: Some(0x123),
                        arguments: Vec::new(),
                    }],
                    memory: Default::default(),
                }
            } else {
                eval::Outcome::Trap {
                    calls: Vec::new(),
                    memory: Default::default(),
                }
            };
            assert_eq!(eval::run(&original, &setup), expected);
            assert_eq!(eval::run(&rewritten, &setup), expected);
        }
    }
}

#[test]
fn reachable_continues_and_label_entries_are_preserved() {
    use vlk_base::target::Isa;
    use vlk_eval::eval;
    use vlk_ir::ir::{BinOp, FunctionIr, RegRef};
    let before = vec![
        Node::Stmt(Stmt::assign(
            RegRef {
                index: 2,
                width: 64,
            },
            Expr::number(0),
        )),
        Node::Forever {
            body: vec![
                Node::Stmt(Stmt::assign(
                    RegRef {
                        index: 2,
                        width: 64,
                    },
                    Expr::bin(BinOp::Add, Expr::reg(2, 64), Expr::number(1)),
                )),
                Node::If {
                    width: 64,
                    cond: Cond::Cc,
                    lhs: Expr::reg(2, 64),
                    rhs: Expr::number(3),
                    then: vec![Node::Continue { at: None }],
                    els: vec![Node::Break { at: None }],
                    at: None,
                },
            ],
        },
        Node::Stmt(Stmt::ret(Expr::reg(2, 64))),
    ];
    let mut after = before.clone();
    super::prune_unreachable(&mut after);
    let [_, Node::Forever { body }, _] = after.as_slice() else {
        panic!("{after:?}")
    };
    assert!(
        matches!(&body[1], Node::If { then, els, .. } if matches!(then.as_slice(), [Node::Continue { .. }]) && matches!(els.as_slice(), [Node::Break { .. }]))
    );
    let ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    let setup = eval::Setup {
        seed: 1,
        convention: eval::Convention {
            arguments: &[],
            clobbered: &[],
        },
        registers: &[],
        memory: &[],
        step_limit: 1000,
    };
    let expected = eval::Outcome::Return {
        value: 3,
        calls: Vec::new(),
        memory: Default::default(),
    };
    for nodes in [&before, &after] {
        assert_eq!(
            eval::run(&crate::render::structure::lower::lower(&ir, nodes), &setup),
            expected
        );
    }
    let before = vec![
        Node::If {
            width: 64,
            cond: Cond::Eq,
            lhs: Expr::reg(0, 64),
            rhs: Expr::number(1),
            then: vec![Node::Stmt(Stmt::branch(0x100))],
            els: vec![Node::Stmt(Stmt::trap())],
            at: None,
        },
        Node::Break { at: None },
        Node::Continue { at: None },
        Node::Label(0x100),
        Node::Stmt(Stmt::store(Expr::number(0x1000), Expr::number(99), 8)),
        Node::Stmt(Stmt::ret(Expr::number(99))),
    ];
    let mut after = before.clone();
    super::prune_unreachable(&mut after);
    assert!(matches!(
        after.as_slice(),
        [
            Node::If { .. },
            Node::Label(0x100),
            Node::Stmt(Stmt {
                kind: StmtKind::Store { .. },
                ..
            }),
            Node::Stmt(Stmt {
                kind: StmtKind::Ret { .. },
                ..
            })
        ]
    ));
    for input in [0, 1] {
        let registers = [(0, input)];
        let setup = eval::Setup {
            seed: 1,
            convention: eval::Convention {
                arguments: &[0],
                clobbered: &[],
            },
            registers: &registers,
            memory: &[],
            step_limit: 1000,
        };
        let expected = if input == 1 {
            eval::Outcome::Return {
                value: 99,
                calls: Vec::new(),
                memory: (0..8)
                    .map(|offset| (0x1000 + offset, if offset == 0 { 99 } else { 0 }))
                    .collect(),
            }
        } else {
            eval::Outcome::Trap {
                calls: Vec::new(),
                memory: Default::default(),
            }
        };
        for nodes in [&before, &after] {
            assert_eq!(
                eval::run(&crate::render::structure::lower::lower(&ir, nodes), &setup),
                expected
            );
        }
    }
}

#[test]
fn statements_moved_before_a_label_let_earlier_exits_fold_too() {
    use vlk_ir::ir::BinOp;

    let guard = |register, then| Node::If {
        width: 64,
        cond: Cond::Eq,
        lhs: Expr::reg(register, 64),
        rhs: Expr::number(0),
        then,
        els: Vec::new(),
        at: None,
    };
    let jump = || Node::Stmt(Stmt::branch(10));
    let load = Expr::Load {
        addr: Box::new(Expr::reg(3, 64)),
        width: 8,
        signed: false,
    };
    let store = |offset| {
        Node::Stmt(Stmt::store(
            Expr::bin(BinOp::Add, Expr::reg(3, 64), Expr::number(offset)),
            Expr::bin(BinOp::Add, load.clone(), Expr::number(1)),
            8,
        ))
    };
    // if (r0 == 0) { if (r1 == 0) goto L; s; if (r2 == 0) goto L; } skipped; L: s; return
    let shape = |skipped: usize| {
        let mut nodes = vec![guard(
            0,
            vec![guard(1, vec![jump()]), store(0), guard(2, vec![jump()])],
        )];
        nodes.extend((0..skipped as u64).map(|offset| store(8 + offset * 8)));
        nodes.extend([
            Node::Label(10),
            store(0),
            Node::Stmt(Stmt::ret(load.clone())),
        ]);
        nodes
    };
    let before = shape(1);
    let mut after = before.clone();
    super::fold_forward_exits(&mut after, &Default::default());
    let targets = crate::render::structure::node::jumps(&after);
    assert!(targets.is_empty(), "{after:#?}");
    assert_equivalent(
        "exits folded after the skipped code moves",
        &before,
        &after,
        &[(0, &[0, 1]), (1, &[0, 1]), (2, &[0, 1])],
    );
    // Skipped code too long to copy into each path stays, and so do the jumps past it.
    let mut long = shape(crate::render::structure::node::REPEATED_LINES + 1);
    super::fold_forward_exits(&mut long, &Default::default());
    let targets = crate::render::structure::node::jumps(&long);
    assert_eq!(targets.into_keys().collect::<Vec<_>>(), [10], "{long:#?}");
}

fn shared_tail_cases() -> Vec<(&'static str, Vec<Node>)> {
    use vlk_ir::ir::BinOp;

    let test = |then, els| Node::If {
        width: 64,
        cond: Cond::Eq,
        lhs: Expr::reg(0, 64),
        rhs: Expr::number(0),
        then,
        els,
        at: Some(0x10),
    };
    let store = |value, at| {
        Node::Stmt(Stmt {
            at: Some(at),
            kind: StmtKind::Store {
                addr: Expr::reg(3, 64),
                value: Expr::bin(BinOp::Add, Expr::reg(1, 64), Expr::number(value)),
                width: 8,
            },
        })
    };
    let ret = || {
        Node::Stmt(Stmt {
            at: Some(0x40),
            kind: StmtKind::Ret {
                instruction: None,
                value: Expr::Load {
                    addr: Box::new(Expr::reg(3, 64)),
                    width: 8,
                    signed: false,
                },
            },
        })
    };
    vec![
        (
            "arms end alike",
            vec![
                test(
                    vec![store(1, 0x20), store(3, 0x30)],
                    vec![store(2, 0x24), store(3, 0x30)],
                ),
                ret(),
            ],
        ),
        (
            "one arm is the tail",
            vec![
                test(vec![store(3, 0x30)], vec![store(2, 0x24), store(3, 0x30)]),
                ret(),
            ],
        ),
        (
            "a leaving arm repeats the end",
            vec![
                test(vec![store(3, 0x30), ret()], Vec::new()),
                store(2, 0x24),
                store(3, 0x30),
                ret(),
            ],
        ),
    ]
}

#[test]
fn shared_tails_run_once_after_the_test() {
    for (name, before) in shared_tail_cases() {
        let mut after = before.clone();
        super::hoist_shared_tails(&mut after);
        assert!(
            crate::render::structure::node::size(&after)
                < crate::render::structure::node::size(&before),
            "{name}: {after:?}"
        );
        let Node::If {
            cond, then, els, ..
        } = &after[0]
        else {
            panic!("{name}: expected if");
        };
        match name {
            "arms end alike" => {
                assert_eq!(
                    (*cond, then.len(), els.len(), after.len()),
                    (Cond::Eq, 1, 1, 3)
                );
            }
            _ => assert_eq!(
                (*cond, then.len(), els.len(), after.len()),
                (Cond::Ne, 1, 0, 3)
            ),
        }
    }
}

#[test]
fn shared_tails_keep_return_values_and_memory() {
    for (name, before) in shared_tail_cases() {
        let mut after = before.clone();
        super::hoist_shared_tails(&mut after);
        assert_equivalent(name, &before, &after, &[(0, &[0, 1])]);
    }
}

#[test]
fn shared_tails_stay_apart_where_they_differ_or_hold_a_label() {
    let ret = |value, at| {
        Node::Stmt(Stmt {
            at: Some(at),
            kind: StmtKind::Ret {
                instruction: None,
                value: Expr::number(value),
            },
        })
    };
    let assign = |value, at| {
        Node::Stmt(Stmt {
            at: Some(at),
            kind: StmtKind::Assign {
                dest: vlk_ir::ir::RegRef {
                    index: 1,
                    width: 64,
                },
                value: Expr::number(value),
            },
        })
    };
    let test = |then, els| Node::If {
        width: 64,
        cond: Cond::Eq,
        lhs: Expr::reg(0, 64),
        rhs: Expr::number(0),
        then,
        els,
        at: None,
    };
    for before in [
        // The same value returned by other instructions.
        vec![test(vec![ret(1, 0x20)], vec![ret(1, 0x30)])],
        // A goto reaches into the shared code.
        vec![test(
            vec![
                assign(2, 0x28),
                test(vec![Node::Label(0x20), ret(1, 0x20)], Vec::new()),
            ],
            vec![
                assign(3, 0x2c),
                test(vec![Node::Label(0x20), ret(1, 0x20)], Vec::new()),
            ],
        )],
        vec![
            test(vec![ret(1, 0x20)], Vec::new()),
            Node::Label(0x18),
            ret(1, 0x20),
        ],
    ] {
        let mut after = before.clone();
        super::hoist_shared_tails(&mut after);
        assert_eq!(after, before);
    }
}

/// `if (n < 1) return; <between> i = 0; do { *(p + i) = 1; i += 1; } while (i != n); return;`
fn inverted_loop(guard: Expr, limit: Expr, between: Vec<Node>) -> Vec<Node> {
    use vlk_ir::ir::BinOp;
    let counter = |value| {
        Node::Stmt(Stmt::assign(
            vlk_ir::ir::RegRef {
                index: 1,
                width: 64,
            },
            value,
        ))
    };
    let mut nodes = vec![Node::If {
        width: vlk_ir::ir::semantics::comparison_width(&guard, &Expr::number(1)),
        cond: Cond::Lt,
        lhs: guard,
        rhs: Expr::number(1),
        then: vec![return_node()],
        els: Vec::new(),
        at: None,
    }];
    nodes.extend(between);
    nodes.extend([
        counter(Expr::number(0)),
        Node::DoWhile {
            width: vlk_ir::ir::semantics::comparison_width(&Expr::reg(1, 64), &limit),
            cond: Cond::Ne,
            lhs: Expr::reg(1, 64),
            rhs: limit,
            body: vec![
                Node::Stmt(Stmt::store(
                    Expr::bin(BinOp::Add, Expr::reg(3, 64), Expr::reg(1, 64)),
                    Expr::number(1),
                    1,
                )),
                counter(Expr::bin(BinOp::Add, Expr::reg(1, 64), Expr::number(1))),
            ],
            at: None,
        },
        return_node(),
    ]);
    nodes
}

fn loops_while(mut nodes: Vec<Node>) -> bool {
    super::undo_loop_inversion(&mut nodes);
    nodes
        .iter()
        .any(|node| matches!(node, Node::While { cond: Cond::Lt, .. }))
}

#[test]
fn a_loop_tested_at_its_end_after_a_guard_is_a_while() {
    let before = inverted_loop(Expr::reg(0, 64), Expr::reg(0, 64), Vec::new());
    let mut after = before.clone();
    super::undo_loop_inversion(&mut after);
    assert!(matches!(after[2], Node::While { .. }), "{after:?}");
    assert_equivalent("guarded", &before, &after, &[(0, &[0, 1, 2, 7, u64::MAX])]);
}

#[test]
fn a_loop_a_jump_enters_past_its_start_keeps_its_test() {
    let labelled = |jump: bool| {
        let mut nodes = inverted_loop(Expr::reg(0, 64), Expr::reg(0, 64), Vec::new());
        let looped = nodes.iter_mut().find_map(|node| match node {
            Node::DoWhile { body, .. } => Some(body),
            _ => None,
        });
        looped.expect("a loop").insert(0, Node::Label(0x40));
        if jump {
            nodes.insert(
                0,
                Node::If {
                    cond: Cond::Eq,
                    width: 64,
                    lhs: Expr::reg(4, 64),
                    rhs: Expr::number(0),
                    then: vec![Node::Stmt(Stmt::branch(0x40))],
                    els: Vec::new(),
                    at: None,
                },
            );
        }
        nodes
    };
    assert!(loops_while(labelled(false)));
    assert!(!loops_while(labelled(true)));
}

#[test]
fn a_guard_that_may_no_longer_hold_keeps_the_loop() {
    let n = || Expr::reg(0, 64);
    let clear = Node::Stmt(Stmt::assign(
        vlk_ir::ir::RegRef {
            index: 0,
            width: 64,
        },
        Expr::number(0),
    ));
    let conditional = conditional_branch(vec![clear]);
    assert!(!loops_while(inverted_loop(n(), n(), vec![conditional])));
    assert!(!loops_while(inverted_loop(
        n(),
        n(),
        vec![Node::Label(0x40)]
    )));
    assert!(!loops_while(inverted_loop(
        Expr::reg(0, 32),
        n(),
        Vec::new()
    )));
}

#[test]
fn a_branch_with_nothing_on_either_side_goes_unless_its_test_does_something() {
    let branch = |lhs: Expr, then| Node::If {
        width: vlk_ir::ir::semantics::comparison_width(&lhs, &Expr::number(0)),
        cond: Cond::Eq,
        lhs,
        rhs: Expr::number(0),
        then,
        els: Vec::new(),
        at: None,
    };
    let quotient = Expr::bin(vlk_ir::ir::BinOp::DivU, Expr::number(1), Expr::reg(0, 64));
    let mut nodes = vec![
        branch(Expr::reg(0, 64), vec![branch(Expr::reg(1, 64), Vec::new())]),
        branch(quotient.clone(), Vec::new()),
    ];
    super::drop_empty_branches(&mut nodes);
    assert_eq!(nodes, [branch(quotient, Vec::new())]);
}

/// `if (c) { nested } return value;` leaves early unless that repeats what `value` computes and
/// `nested` has no return of its own.
#[test]
fn an_end_that_computes_is_repeated_only_beside_other_returns() {
    let sum = || Expr::bin(BinOp::Add, Expr::reg(2, 64), Expr::reg(3, 64));
    for (value, returns, repeated) in [
        (Expr::reg(2, 64), false, true),
        (Expr::number(4), false, true),
        (Expr::load(Expr::reg(4, 64), 8), false, true),
        (sum(), false, false),
        (sum(), true, true),
    ] {
        let store = Stmt::store(Expr::reg(4, 64), Expr::number(1), 8);
        let mut nested = vec![Node::DoWhile {
            width: 64,
            cond: Cond::Ne,
            lhs: Expr::reg(1, 64),
            rhs: Expr::number(0),
            body: vec![Node::Stmt(store)],
            at: None,
        }];
        if returns {
            let leave = Node::Stmt(Stmt::ret(Expr::number(7)));
            nested.insert(0, conditional_branch(vec![leave]));
        }
        let mut nodes = vec![
            conditional_branch(nested),
            Node::Stmt(Stmt::ret(value.clone())),
        ];
        super::leave_early(&mut nodes);
        assert_eq!(nodes.len() > 2, repeated, "{value:?} {returns}");
    }
}
