use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Cond, RegRef};

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::assign(RegRef { index, width: 64 }, value)
}

fn diamond() -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
    ir.blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: Cond::Eq,
                    lhs: Expr::reg(0, 64),
                    rhs: Expr::Const(0),
                    target: 20,
                },
            }],
        },
        Block {
            start: 10,
            stmts: vec![
                assign(1, Expr::Const(19)),
                assign(2, Expr::Const(1)),
                Stmt::branch(30),
            ],
        },
        Block {
            start: 20,
            stmts: vec![
                assign(1, Expr::Const(19)),
                assign(2, Expr::Const(8)),
                Stmt::branch(30),
            ],
        },
        Block {
            start: 30,
            stmts: vec![Stmt::ret(Expr::reg(1, 64))],
        },
    ];
    ir
}

#[test]
fn sinks_interleaved_constants_but_preserves_observers() {
    let ir = diamond();
    let shared = share_assignments(&ir).unwrap();
    assert!(same_assignment(
        &shared.blocks[3].stmts[0],
        &ir.blocks[1].stmts[0]
    ));
    for observer in [
        assign(2, Expr::reg(1, 64)),
        Stmt::store(Expr::reg(3, 64), Expr::reg(1, 64), 8),
        Stmt::trap(),
        Stmt::unsupported("unknown instruction"),
        assign(
            2,
            Expr::Bin {
                op: vlk_ir::ir::BinOp::DivU,
                lhs: Box::new(Expr::Const(1)),
                rhs: Box::new(Expr::reg(3, 64)),
            },
        ),
        assign(
            2,
            Expr::Load {
                addr: Box::new(Expr::reg(3, 64)),
                width: 8,
                signed: false,
            },
        ),
        assign(1, Expr::Const(20)),
    ] {
        let mut ir = diamond();
        ir.blocks[1].stmts[1] = observer;
        // Prevent prefix hoisting so this assertion isolates sinking.
        ir.blocks[0].stmts[0] = Stmt {
            at: None,
            kind: StmtKind::Brif {
                cond: Cond::Eq,
                lhs: Expr::reg(1, 64),
                rhs: Expr::Const(0),
                target: 20,
            },
        };
        assert!(super::share_assignments(&ir).is_none());
    }
}

#[test]
fn hoists_only_when_the_test_and_all_incoming_edges_allow_it() {
    let mut ir = diamond();
    ir.blocks[2].stmts.pop();
    ir.blocks[2].stmts.push(Stmt::ret(Expr::reg(1, 64)));
    let result = share_assignments(&ir).unwrap();
    assert!(same_assignment(
        &result.blocks[0].stmts[0],
        &ir.blocks[1].stmts[0]
    ));
    ir.blocks[0].stmts[0] = Stmt {
        at: None,
        kind: StmtKind::Brif {
            cond: Cond::Eq,
            lhs: Expr::reg(1, 64),
            rhs: Expr::Const(0),
            target: 20,
        },
    };
    assert!(share_assignments(&ir).is_none());
    ir.blocks[0].stmts[0] = Stmt {
        at: None,
        kind: StmtKind::Brif {
            cond: Cond::Eq,
            lhs: Expr::reg(0, 64),
            rhs: Expr::Const(0),
            target: 20,
        },
    };
    ir.blocks[3].stmts = vec![Stmt::branch(20)];
    assert!(share_assignments(&ir).is_none());
}

#[test]
fn excludes_unknown_edges_and_exception_entries() {
    let mut ir = diamond();
    ir.landing_pads.push((30, vec![(10, 20)]));
    assert!(share_assignments(&ir).is_none());
    ir.landing_pads.clear();
    ir.blocks[3].stmts = vec![Stmt::jump(Expr::reg(0, 64))];
    assert!(share_assignments(&ir).is_none());
}

#[test]
fn sinks_a_sequence_from_explicit_and_fallthrough_edges() {
    let mut ir = diamond();
    for at in [1, 2] {
        ir.blocks[at].stmts.insert(1, assign(3, Expr::reg(1, 64)));
    }
    ir.blocks[2].stmts.pop();
    let result = share_assignments(&ir).unwrap();
    assert!(same_assignment(
        &result.blocks[3].stmts[0],
        &ir.blocks[1].stmts[0]
    ));
    assert!(same_assignment(
        &result.blocks[3].stmts[1],
        &ir.blocks[1].stmts[1]
    ));
    assert_eq!(result.blocks[1].stmts.len(), 2);
    assert_eq!(result.blocks[2].stmts.len(), 1);
}

#[test]
fn switch_requires_every_target_and_counts_repeated_targets_once() {
    let mut ir = diamond();
    ir.blocks[2].stmts.pop();
    ir.blocks[2].stmts.push(Stmt::ret(Expr::reg(1, 64)));
    ir.blocks[0].stmts = vec![Stmt {
        at: None,
        kind: StmtKind::Switch {
            index: Expr::reg(0, 64),
            cases: vec![(0, 10), (1, 10), (2, 20)],
            default: Some(20),
            open: false,
        },
    }];
    let result = share_assignments(&ir).unwrap();
    assert!(same_assignment(
        &result.blocks[0].stmts[0],
        &ir.blocks[1].stmts[0]
    ));
    if let StmtKind::Switch { cases, .. } = &mut ir.blocks[0].stmts[0].kind {
        cases.push((3, 999));
    }
    assert!(share_assignments(&ir).is_none());
}

#[test]
fn partial_writes_and_source_changes_block_sinking() {
    for width in [8, 16, 32, 64] {
        let mut ir = diamond();
        ir.blocks[0].stmts = vec![Stmt {
            at: None,
            kind: StmtKind::Brif {
                cond: Cond::Eq,
                lhs: Expr::reg(1, 64),
                rhs: Expr::Const(0),
                target: 20,
            },
        }];
        ir.blocks[1].stmts[1] = Stmt::assign(RegRef { index: 1, width }, Expr::Const(20));
        assert!(share_assignments(&ir).is_none());
    }
    let mut ir = diamond();
    for at in [1, 2] {
        ir.blocks[at].stmts[0] = assign(1, Expr::reg(2, 64));
    }
    ir.blocks[0].stmts = vec![Stmt {
        at: None,
        kind: StmtKind::Brif {
            cond: Cond::Eq,
            lhs: Expr::reg(1, 64),
            rhs: Expr::Const(0),
            target: 20,
        },
    }];
    assert!(share_assignments(&ir).is_none());
}
