use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Block, Cond, Expr, FunctionIr, Stmt, StmtKind};

#[test]
fn equal_values_decide_every_comparison_and_the_selections_on_them() {
    use super::implied;
    let (a, b, c) = (Expr::reg(1, 64), Expr::reg(2, 64), Expr::reg(3, 64));
    // `a != b` is false: a and b are equal.
    let equal = ((Cond::Ne, 64, &a, &b), false);
    assert_eq!(implied(equal, (Cond::Cc, 64, &a, &b)), Some(false));
    assert_eq!(implied(equal, (Cond::Ls, 64, &b, &a)), Some(true));
    assert_eq!(implied(equal, (Cond::Ge, 64, &a, &b)), Some(true));
    // `a < b` holding says nothing about whether they are equal the other way round.
    assert_eq!(
        implied(((Cond::Lt, 64, &a, &b), true), (Cond::Le, 64, &a, &b)),
        None
    );
    assert_eq!(
        implied(((Cond::Lt, 64, &a, &b), false), (Cond::Eq, 64, &a, &b)),
        None
    );
    // (a < b ? -1 : 1) & 0x80000000 == 0, as a three-way compare's sign test.
    let sign = |left: &Expr, right: &Expr| {
        Expr::bin(
            vlk_ir::ir::BinOp::And,
            Expr::choice(
                Cond::Cc,
                left.clone(),
                right.clone(),
                Expr::number(0xffff_ffff),
                Expr::number(0xffff_ffff_0000_0001),
            ),
            Expr::number(0x8000_0000),
        )
    };
    let zero = Expr::number(0);
    assert_eq!(
        implied(equal, (Cond::Eq, 64, &sign(&a, &b), &zero)),
        Some(true)
    );
    // A selection on other values, or a value read elsewhere, stays unknown.
    assert_eq!(implied(equal, (Cond::Eq, 64, &sign(&a, &c), &zero)), None);
    assert_eq!(implied(equal, (Cond::Eq, 64, &sign(&a, &b), &c)), None);
}

#[test]
fn a_branch_past_a_three_way_compare_it_decided_goes_through_it_again() {
    // *r7 = r1; if (r1 != r2) goto test; goto join; test: if (sign of r1 <=> r2 is clear) goto join;
    let test = |rhs: u16| {
        Stmt::brif(
            Cond::Eq,
            Expr::bin(
                vlk_ir::ir::BinOp::And,
                Expr::choice(
                    Cond::Cc,
                    Expr::reg(1, 64),
                    Expr::reg(rhs, 64),
                    Expr::number(0xffff_ffff),
                    Expr::number(1),
                ),
                Expr::number(0x8000_0000),
            ),
            Expr::number(0),
            40,
        )
    };
    let ret = |value| Stmt::ret(Expr::number(value));
    let shape = |rhs| {
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        ir.code.blocks = vec![
            Block {
                start: 0,
                stmts: vec![
                    Stmt::store(Expr::reg(7, 64), Expr::reg(1, 64), 8),
                    Stmt::brif(Cond::Ne, Expr::reg(1, 64), Expr::reg(2, 64), 24),
                ],
            },
            Block {
                start: 8,
                stmts: Vec::new(),
            },
            Block {
                start: 16,
                stmts: vec![Stmt::branch(40)],
            },
            Block {
                start: 24,
                stmts: vec![test(rhs)],
            },
            Block {
                start: 32,
                stmts: vec![ret(1)],
            },
            Block {
                start: 40,
                stmts: vec![ret(0)],
            },
        ];
        ir
    };
    let again = super::unthreaded(&shape(2)).expect("the equal path goes through the test");
    assert!(again.code.blocks.iter().any(|block| matches!(
        block.stmts.as_slice(),
        [Stmt {
            kind: StmtKind::Br { target: 24, .. },
            ..
        }]
    )));
    assert!(super::unthreaded(&shape(3)).is_none());
}

#[test]
fn a_handler_goes_on_through_the_jump_it_falls_to() {
    // while (r0 != 0) { try { store 1; } catch (...) { store 2; } } store 3;
    let store = |value| Stmt::store(Expr::reg(7, 64), Expr::number(value), 8);
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    ir.code.blocks = [
        (
            0,
            vec![Stmt::brif(Cond::Eq, Expr::reg(0, 64), Expr::number(0), 40)],
        ),
        (10, vec![store(1), Stmt::branch(30)]),
        (20, vec![store(2)]),
        (30, vec![Stmt::branch(0)]),
        (40, vec![store(3), Stmt::ret(Expr::number(0))]),
    ]
    .into_iter()
    .map(|(start, stmts)| Block { start, stmts })
    .collect();
    ir.code.landing_pads = vec![(20, vec![(10, 20)])];
    let settled = super::settled(&ir);
    let graph = vlk_ir::ir::cfg::Cfg::normal(&settled.code.blocks);
    let handler = graph.index[&20];
    let ends = super::JumpEnds::new(&settled.code.blocks, &graph.index);
    let next: Vec<u64> = graph.successors[handler]
        .iter()
        .map(|next| ends.of(settled.code.blocks[*next].start))
        .collect();
    assert_eq!(next, [0]);
}

#[test]
fn a_store_that_changes_what_its_value_is_read_from_leaves_the_test() {
    let byte = |value: Expr| Expr::bin(BinOp::And, value, Expr::number(0xff));
    let next = |place: u16| {
        let read = Expr::Load {
            addr: Box::new(Expr::reg(place, 64)),
            width: 1,
            signed: false,
        };
        Expr::bin(BinOp::Add, read, Expr::number(1))
    };
    let ends = |value: &Expr| {
        [
            Stmt::store(Expr::reg(7, 64), value.clone(), 1),
            Stmt::ret(Expr::number(0)),
        ]
    };
    let value = next(7);
    let test = byte(value.clone());
    assert_eq!(super::stored_operand(&ends(&value), &test), test);
    let value = Expr::reg(1, 64);
    let test = byte(value.clone());
    assert_ne!(super::stored_operand(&ends(&value), &test), test);
}

#[test]
fn landing_pads_stay_where_exceptions_arrive() {
    let branch = |target| Stmt::branch(target);
    let store = |value| Stmt::store(Expr::reg(7, 64), Expr::number(value), 8);
    let ret = Stmt::ret(Expr::number(0));
    // Two landing pads jump to a third, which other calls reach, and the
    // entry branches to the first.
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    ir.code.blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt::brif(Cond::Eq, Expr::reg(0, 64), Expr::number(0), 8)],
        },
        Block {
            start: 4,
            stmts: vec![ret.clone()],
        },
        Block {
            start: 8,
            stmts: vec![branch(24)],
        },
        Block {
            start: 16,
            stmts: vec![branch(24)],
        },
        Block {
            start: 24,
            stmts: vec![store(1), branch(32)],
        },
        Block {
            start: 32,
            stmts: vec![ret],
        },
    ];
    ir.code.landing_pads = vec![(8, vec![(0, 4)]), (16, vec![(4, 8)]), (24, vec![(8, 12)])];
    let threaded = super::threaded(&ir).expect("the pads jump on to another block");
    let starts: Vec<u64> = threaded
        .code
        .blocks
        .iter()
        .map(|block| block.start)
        .collect();
    assert_eq!(starts, [0, 4, 8, 16, 24, 32]);
}

#[test]
fn a_test_of_bytes_its_block_just_stored_merges_with_a_test_that_loads_them() {
    // A: *(u8 *)(r7 + 8) = r1; if ((r1 & 0xff) == 0xff) goto 40;
    // B: if (*(u8 *)(r7 + 8) == 0xff) goto 40;  both otherwise go to 48.
    let slot = Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(7, 64), Expr::number(8));
    let shape = |between: Vec<Stmt>| {
        let mut stored = vec![Stmt::store(slot.clone(), Expr::reg(1, 64), 1)];
        stored.extend(between);
        stored.push(Stmt::brif(
            Cond::Eq,
            Expr::bin(vlk_ir::ir::BinOp::And, Expr::reg(1, 64), Expr::number(0xff)),
            Expr::number(0xff),
            40,
        ));
        let jump = |target| Stmt::branch(target);
        let ret = |value| Stmt::ret(Expr::number(value));
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        ir.code.blocks = vec![
            Block {
                start: 0,
                stmts: vec![Stmt::brif(Cond::Eq, Expr::reg(0, 64), Expr::number(0), 24)],
            },
            Block {
                start: 8,
                stmts: stored,
            },
            Block {
                start: 16,
                stmts: vec![jump(48)],
            },
            Block {
                start: 24,
                stmts: vec![Stmt::brif(
                    Cond::Eq,
                    Expr::Load {
                        addr: Box::new(slot.clone()),
                        width: 1,
                        signed: false,
                    },
                    Expr::number(0xff),
                    40,
                )],
            },
            Block {
                start: 32,
                stmts: vec![jump(48)],
            },
            Block {
                start: 40,
                stmts: vec![ret(0)],
            },
            Block {
                start: 48,
                stmts: vec![ret(1)],
            },
        ];
        ir
    };
    let merged = super::merged_checks(&shape(Vec::new())).expect("both test the stored byte");
    assert!(merged.code.blocks.iter().any(|block| matches!(
        block.stmts.as_slice(),
        [Stmt { kind: StmtKind::Brif { lhs: Expr::Load { .. }, target: 40, .. }, .. }]
            if block.start >= 0xf000_0000_0000_0000
    )));
    // Once the byte or the stored value may have changed, the tests differ.
    let overwritten = Stmt::store(Expr::reg(6, 64), Expr::number(0), 1);
    assert!(super::merged_checks(&shape(vec![overwritten])).is_none());
    let reassigned = Stmt::assign(
        vlk_ir::ir::RegRef {
            index: 1,
            width: 64,
        },
        Expr::number(0),
    );
    assert!(super::merged_checks(&shape(vec![reassigned])).is_none());
}

fn blocks(blocks: Vec<(u64, Vec<Stmt>)>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
    ir.code.blocks = blocks
        .into_iter()
        .map(|(start, stmts)| Block { start, stmts })
        .collect();
    ir
}

fn returns(value: u64) -> Vec<Stmt> {
    vec![Stmt::ret(Expr::number(value))]
}

/// `if (tested > 1) return 0; switch (switched) { case 10: return 1; case 11: return 2; }`
fn checked_switch(before: Vec<Stmt>, tested: Expr, switched: Expr) -> FunctionIr {
    let mut head = before;
    head.push(Stmt::brif(Cond::Hi, tested, Expr::number(1), 0x40));
    blocks(vec![
        (0, head),
        (
            0x10,
            vec![Stmt {
                at: None,
                kind: StmtKind::Switch {
                    width: 64,
                    index: switched,
                    cases: vec![(10, 0x20), (11, 0x30)],
                    default: None,
                    open: false,
                },
            }],
        ),
        (0x20, returns(1)),
        (0x30, returns(2)),
        (0x40, returns(0)),
    ])
}

fn less_ten(width: u8) -> Expr {
    Expr::bin(BinOp::Sub, Expr::reg(0, width), Expr::number(10))
}

/// The check reads the bits of `mask` of the difference, the switch all of `w0`.
fn kept_in_a_variable(mask: u64) -> FunctionIr {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let difference = Stmt::assign(
        vlk_ir::ir::RegRef {
            index: variable,
            width: 64,
        },
        Expr::bin(BinOp::And, less_ten(32), Expr::number(mask)),
    );
    checked_switch(vec![difference], Expr::reg(variable, 64), Expr::reg(0, 32))
}

#[test]
fn a_switch_takes_in_the_range_check_of_its_index() {
    use crate::render::structure::equivalence::assert_same_runs;

    let variable = vlk_ir::ir::VARIABLE_BASE;
    let difference = Stmt::assign(
        vlk_ir::ir::RegRef {
            index: variable,
            width: 32,
        },
        less_ten(32),
    );
    for ir in [
        checked_switch(Vec::new(), less_ten(32), Expr::reg(0, 32)),
        checked_switch(vec![difference], Expr::reg(variable, 32), Expr::reg(0, 32)),
        kept_in_a_variable(0xffff_ffff),
    ] {
        let joined = super::without_range_checks(&ir).expect("the switch tells the range");
        assert!(matches!(
            joined.code.blocks[0].stmts.last(),
            Some(Stmt {
                kind: StmtKind::Switch {
                    default: Some(0x40),
                    ..
                },
                ..
            })
        ));
        assert_same_runs(
            "range check",
            &ir,
            &joined,
            &[(0, &[0, 9, 10, 11, 12, 0x10a, u64::MAX, 0x1_0000_000a])],
        );
    }
}

#[test]
fn a_check_of_other_bits_than_the_index_stays() {
    let low = Expr::bin(BinOp::And, less_ten(32), Expr::number(0xff));
    let checked = checked_switch(Vec::new(), low, Expr::reg(0, 32));
    assert!(super::without_range_checks(&checked).is_none());
    // 0x10a passes the check and reaches no case.
    assert!(super::without_range_checks(&kept_in_a_variable(0xff)).is_none());
    // One value in the range has no case.
    let mut open = checked_switch(Vec::new(), less_ten(32), Expr::reg(0, 32));
    let Some(Stmt {
        kind: StmtKind::Switch { cases, .. },
        ..
    }) = open.code.blocks[1].stmts.last_mut()
    else {
        unreachable!()
    };
    cases.pop();
    assert!(super::without_range_checks(&open).is_none());
}

#[test]
fn a_test_that_only_leads_to_the_same_test_goes() {
    use crate::render::structure::equivalence::assert_same_runs;

    let test = |cond, target| Stmt::brif(cond, Expr::reg(0, 64), Expr::reg(1, 64), target);
    let shape = |other| {
        blocks(vec![
            (0x00, vec![test(Cond::Cc, other)]),
            (0x10, vec![test(Cond::Cc, 0x30)]),
            (0x20, returns(1)),
            (0x30, returns(2)),
            (0x40, returns(3)),
        ])
    };
    let ir = shape(0x30);
    let single = super::without_repeated_tests(&ir).expect("the second test tells both");
    assert_eq!(single.code.blocks[0].stmts, [Stmt::branch(0x10)]);
    let values: &[u64] = &[0, 1, 2];
    assert_same_runs("repeated test", &ir, &single, &[(0, values), (1, values)]);
    // The first test leads elsewhere when it holds.
    assert!(super::without_repeated_tests(&shape(0x40)).is_none());
}

#[test]
fn a_test_at_another_width_tells_nothing() {
    let shape = |first, second| {
        let test = |width, target| {
            vec![Stmt::branch_if(
                Cond::Eq,
                width,
                Expr::reg(0, 64),
                Expr::number(1),
                target,
            )]
        };
        blocks(vec![
            (0x00, test(first, 0x30)),
            (0x10, test(second, 0x30)),
            (0x20, returns(1)),
            (0x30, returns(2)),
        ])
    };
    assert!(super::without_repeated_tests(&shape(64, 64)).is_some());
    // 0x1_0000_0001 passes at 32 bits only.
    assert!(super::without_repeated_tests(&shape(64, 32)).is_none());
}

#[test]
fn a_value_equal_to_a_constant_decides_its_other_tests() {
    use super::implied;
    let (value, one, two) = (Expr::reg(1, 64), Expr::number(1), Expr::number(2));
    let equal = ((Cond::Ne, 64, &value, &one), false);
    assert_eq!(implied(equal, (Cond::Eq, 64, &value, &two)), Some(false));
    assert_eq!(implied(equal, (Cond::Hi, 64, &two, &value)), Some(true));
    // Equal low halves say nothing of the rest, nor does a value that is not the constant.
    assert_eq!(
        implied(
            ((Cond::Eq, 32, &value, &one), true),
            (Cond::Eq, 64, &value, &two)
        ),
        None
    );
    let other = ((Cond::Eq, 64, &value, &one), false);
    assert_eq!(implied(other, (Cond::Eq, 64, &value, &two)), None);
}
