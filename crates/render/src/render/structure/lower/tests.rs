use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt, VARIABLE_BASE};

#[test]
fn instruction_origins_do_not_change_exception_site_matching() {
    let call = Stmt::Call {
        at: Some(0x10),
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x30),
        through: None,
        convention: vlk_types::types::Convention::SysV,
        args: Some(Vec::new()),
        floats_named: true,
        outputs: Vec::new(),
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
    };
    let original = super::exception_statement(&call);
    let mut moved = call;
    moved.set_origin(Some(0x20));
    assert_eq!(super::exception_statement(&moved), original);
    let Stmt::Call { target, .. } = &mut moved else {
        panic!("call remains a call");
    };
    *target = Some(0x40);
    assert_ne!(super::exception_statement(&moved), original);
}

#[test]
fn coalesced_copy_is_removed_from_the_rendered_statements() {
    let source = VARIABLE_BASE;
    let copy = source + 1;
    let copy_next = source + 2;
    let copy_last = source + 3;
    let result = source + 4;
    let assign = |index, value| Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    };
    let ir = FunctionIr::single_block(
        vlk_base::target::Isa::X86_64,
        vec![
            assign(source, Expr::Const(19)),
            assign(copy, Expr::reg(source, 64)),
            assign(copy_next, Expr::reg(copy, 64)),
            assign(copy_last, Expr::reg(copy_next, 64)),
            assign(
                result,
                Expr::bin(BinOp::Add, Expr::reg(copy_last, 64), Expr::Const(5)),
            ),
            Stmt::Ret {
                value: Expr::reg(result, 64),
                at: None,
            },
        ],
    );
    let mut nodes = crate::render::structure::structure_best(&ir);
    let lowered = super::split_variables(&ir, &mut nodes);

    for stmt in lowered.blocks.iter().flat_map(|block| &block.stmts) {
        let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
        assert!(
            ![copy, copy_next, copy_last]
                .iter()
                .any(|value| writes.contains(value) || reads.contains(value))
        );
    }
    for node in &nodes {
        let crate::render::structure::Node::Stmt(stmt) = node else {
            continue;
        };
        let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
        assert!(
            ![copy, copy_next, copy_last]
                .iter()
                .any(|value| writes.contains(value) || reads.contains(value))
        );
    }
}

mod hand_written {
    //! `lower` against control-flow graphs written by hand from the C meaning of each
    //! node: `while` tests after its prefix, `continue` in a `do`/`while` goes to the
    //! test, case bodies fall into the next one, and `break` leaves the innermost loop or
    //! switch while `continue` passes through a switch.

    use crate::render::structure::{Node, lower::lower};
    use vlk_base::target::Isa;
    use vlk_eval::eval;
    use vlk_ir::ir::{BinOp, Block, Cond, Expr, FunctionIr, RegRef, Stmt};

    const COUNTER: u16 = 2;
    const CELL: u64 = 0x1000;

    fn set(value: Expr) -> Stmt {
        Stmt::Assign {
            dest: RegRef {
                index: COUNTER,
                width: 64,
            },
            value,
            at: None,
        }
    }

    fn step() -> Stmt {
        set(Expr::bin(
            BinOp::Add,
            Expr::reg(COUNTER, 64),
            Expr::Const(1),
        ))
    }

    /// `*CELL = *CELL * 8 + value`, so the order and number of runs show in memory.
    fn record(value: Expr) -> Stmt {
        let cell = Expr::Load {
            addr: Box::new(Expr::Const(CELL)),
            width: 8,
            signed: false,
        };
        Stmt::Store {
            addr: Expr::Const(CELL),
            value: Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::Mul, cell, Expr::Const(8)),
                value,
            ),
            width: 8,
            at: None,
        }
    }

    fn counter() -> Expr {
        Expr::reg(COUNTER, 64)
    }

    fn ret() -> Stmt {
        Stmt::Ret {
            value: Expr::reg(COUNTER, 64),
            at: None,
        }
    }

    fn brif(cond: Cond, rhs: Expr, target: u64) -> Stmt {
        Stmt::Brif {
            cond,
            lhs: Expr::reg(COUNTER, 64),
            rhs,
            target,
            at: None,
        }
    }

    fn br(target: u64) -> Stmt {
        Stmt::Br {
            target: Some(target),
            at: None,
        }
    }

    fn stmts(stmts: Vec<Stmt>) -> Vec<Node> {
        stmts.into_iter().map(Node::Stmt).collect()
    }

    fn cfg(blocks: Vec<(u64, Vec<Stmt>)>) -> FunctionIr {
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        ir.blocks = blocks
            .into_iter()
            .map(|(start, stmts)| Block { start, stmts })
            .collect();
        ir
    }

    fn agree(name: &str, expected: &FunctionIr, nodes: &[Node], limits: &[u64]) {
        let lowered = lower(expected, nodes);
        for &limit in limits {
            let registers = [(0, limit), (COUNTER, 0)];
            let setup = eval::Setup {
                seed: 1,
                convention: eval::Convention {
                    arguments: &[0, COUNTER],
                    clobbered: &[],
                },
                registers: &registers,
                memory: &[(CELL, 0)],
                step_limit: 10_000,
            };
            let outcome = eval::run(expected, &setup);
            assert!(
                matches!(outcome, eval::Outcome::Return { .. }),
                "{name} r0 = {limit}: {outcome:?}"
            );
            assert_eq!(
                eval::run(&lowered, &setup),
                outcome,
                "{name} r0 = {limit}: {nodes:#?}"
            );
        }
    }

    #[test]
    fn a_while_loop_tests_after_its_prefix() {
        // while (++n, n < r0) record(n);
        let nodes = [
            Node::While {
                at: None,
                prefix: stmts(vec![step()]),
                cond: Cond::Cc,
                lhs: Expr::reg(COUNTER, 64),
                rhs: Expr::reg(0, 64),
                body: stmts(vec![record(counter())]),
            },
            Node::Stmt(ret()),
        ];
        let expected = cfg(vec![
            (0, vec![step(), brif(Cond::Cs, Expr::reg(0, 64), 0x20)]),
            (0x10, vec![record(counter()), br(0)]),
            (0x20, vec![ret()]),
        ]);
        agree("while", &expected, &nodes, &[0, 1, 2, 4]);
    }

    #[test]
    fn a_continue_in_a_do_while_loop_goes_to_its_test() {
        // do { n++; if (n == 2) continue; record(n); } while (n != r0);
        let nodes = [
            Node::DoWhile {
                at: None,
                cond: Cond::Ne,
                lhs: Expr::reg(COUNTER, 64),
                rhs: Expr::reg(0, 64),
                body: vec![
                    Node::Stmt(step()),
                    Node::If {
                        at: None,
                        cond: Cond::Eq,
                        lhs: Expr::reg(COUNTER, 64),
                        rhs: Expr::Const(2),
                        then: vec![Node::Continue { at: None }],
                        els: Vec::new(),
                    },
                    Node::Stmt(record(counter())),
                ],
            },
            Node::Stmt(ret()),
        ];
        let expected = cfg(vec![
            (0, vec![step(), brif(Cond::Eq, Expr::Const(2), 0x20)]),
            (0x10, vec![record(counter())]),
            (0x20, vec![brif(Cond::Ne, Expr::reg(0, 64), 0)]),
            (0x30, vec![ret()]),
        ]);
        agree("do while", &expected, &nodes, &[1, 2, 3, 5]);
    }

    #[test]
    fn case_bodies_fall_into_the_next_and_the_default_runs_for_other_values() {
        // switch (r0) { case 1: case 5: record(1); case 2: record(2); break;
        // case 3: record(3); default: record(4); } record(5);
        let switch = Node::Switch {
            at: None,
            index: Expr::reg(0, 64),
            arms: vec![
                (vec![1, 5], stmts(vec![record(Expr::Const(1))])),
                (
                    vec![2],
                    vec![Node::Stmt(record(Expr::Const(2))), Node::Break { at: None }],
                ),
                (vec![3], stmts(vec![record(Expr::Const(3))])),
            ],
            default: Some(stmts(vec![record(Expr::Const(4))])),
        };
        let nodes = [
            switch,
            Node::Stmt(record(Expr::Const(5))),
            Node::Stmt(ret()),
        ];
        let expected = cfg(vec![
            (
                0,
                vec![Stmt::Switch {
                    index: Expr::reg(0, 64),
                    cases: vec![(1, 0x10), (5, 0x10), (2, 0x20), (3, 0x30)],
                    default: Some(0x40),
                    at: None,
                }],
            ),
            (0x10, vec![record(Expr::Const(1))]),
            (0x20, vec![record(Expr::Const(2)), br(0x50)]),
            (0x30, vec![record(Expr::Const(3))]),
            (0x40, vec![record(Expr::Const(4))]),
            (0x50, vec![record(Expr::Const(5)), ret()]),
        ]);
        agree("switch", &expected, &nodes, &[0, 1, 2, 3, 4, 5, 6]);
        // Without a default, other values leave the switch with nothing done.
        let mut nodes = nodes.to_vec();
        let Node::Switch { default, .. } = &mut nodes[0] else {
            unreachable!()
        };
        *default = None;
        let mut expected = expected;
        let Stmt::Switch { default, .. } = &mut expected.blocks[0].stmts[0] else {
            unreachable!()
        };
        *default = Some(0x50);
        expected.blocks.remove(4);
        agree(
            "switch without a default",
            &expected,
            &nodes,
            &[0, 1, 2, 3, 4],
        );
    }

    #[test]
    fn break_leaves_the_innermost_loop_or_switch_and_continue_passes_through_a_switch() {
        // for (;;) { n++; switch (n) { case 1: continue; case 2: break; }
        //            if (n == r0) break; record(n); }
        let nodes = [
            Node::Forever {
                body: vec![
                    Node::Stmt(step()),
                    Node::Switch {
                        at: None,
                        index: Expr::reg(COUNTER, 64),
                        arms: vec![
                            (vec![1], vec![Node::Continue { at: None }]),
                            (vec![2], vec![Node::Break { at: None }]),
                        ],
                        default: None,
                    },
                    Node::If {
                        at: None,
                        cond: Cond::Eq,
                        lhs: Expr::reg(COUNTER, 64),
                        rhs: Expr::reg(0, 64),
                        then: vec![Node::Break { at: None }],
                        els: Vec::new(),
                    },
                    Node::Stmt(record(counter())),
                ],
            },
            Node::Stmt(ret()),
        ];
        let expected = cfg(vec![
            (
                0,
                vec![
                    step(),
                    Stmt::Switch {
                        index: Expr::reg(COUNTER, 64),
                        cases: vec![(1, 0), (2, 0x10)],
                        default: Some(0x10),
                        at: None,
                    },
                ],
            ),
            (0x10, vec![brif(Cond::Eq, Expr::reg(0, 64), 0x30)]),
            (0x20, vec![record(counter()), br(0)]),
            (0x30, vec![ret()]),
        ]);
        agree("nested exits", &expected, &nodes, &[2, 3, 5]);
    }
}
