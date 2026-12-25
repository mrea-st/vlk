use super::{chains, with_switches};
use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::{Block, Call, Cond, Expr, FunctionIr, Stmt, StmtKind};

/// `if (n <op> k) goto target; ...` over one 32-bit value, falling
/// through to a return of the block address.
fn chain(compares: &[(Cond, u64, u64)]) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    ir.code.blocks.clear();
    for (position, (cond, k, target)) in compares.iter().enumerate() {
        ir.code.blocks.push(Block {
            start: position as u64 * 4,
            stmts: vec![Stmt::brif(
                *cond,
                Expr::reg(0, 32),
                Expr::number(*k),
                *target,
            )],
        });
    }
    for start in [compares.len() as u64 * 4, 0x100, 0x200] {
        ir.code.blocks.push(Block {
            start,
            stmts: vec![Stmt::ret(Expr::number(start))],
        });
    }
    ir
}

#[test]
fn a_range_test_wider_than_its_cases_is_no_switch() {
    // `n <= 0` also takes every negative value, which no case covers.
    let ir = chain(&[(Cond::Le, 0, 0x100), (Cond::Ne, 1, 0x200)]);
    assert!(chains(&ir).is_empty());
}

#[test]
fn ranges_that_print_as_one_label_each_are_a_switch() {
    let mut ir = chain(&[
        (Cond::Cc, 192, 0x10),
        (Cond::Cc, 224, 0x100),
        (Cond::Cc, 240, 0x200),
        (Cond::Cc, 248, 0x300),
    ]);
    ir.code.blocks.push(Block {
        start: 0x300,
        stmts: vec![Stmt::ret(Expr::number(0x300))],
    });
    let [found] = &chains(&ir)[..] else {
        panic!("no switch");
    };
    assert_eq!(found.cases.len(), 56);
    assert_eq!(found.default, 0x10);
}

#[test]
fn tests_of_a_size_against_its_limits_stay_compares() {
    // `n == 0`, `n < 4`, `n < 32` and the rest: as many labels as compares.
    let mut ir = chain(&[
        (Cond::Eq, 0, 0x100),
        (Cond::Cc, 4, 0x200),
        (Cond::Cc, 32, 0x300),
    ]);
    ir.code.blocks.push(Block {
        start: 0x300,
        stmts: vec![Stmt::ret(Expr::number(0x300))],
    });
    assert!(chains(&ir).is_empty());
}

fn dispatch(values: &[u64], width: u8, mixed: bool) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    ir.code.blocks.clear();
    let body = |position: usize| Block {
        start: 0x10000 + position as u64 * 0x20,
        stmts: vec![
            Stmt::store(Expr::number(0x1000), Expr::number(position as u64 + 11), 8),
            Stmt::ret(Expr::number(position as u64 + 11)),
        ],
    };
    let mut later = Vec::new();
    for (position, value) in values.iter().enumerate() {
        let inverse = mixed && position % 2 == 1;
        let next = if position + 1 == values.len() {
            0x8000
        } else {
            (position as u64 + 1) * 0x20
        };
        ir.code.blocks.push(Block {
            start: position as u64 * 0x20,
            stmts: vec![Stmt::brif(
                if inverse { Cond::Ne } else { Cond::Eq },
                Expr::reg(0, width),
                Expr::number(*value),
                if inverse { next } else { body(position).start },
            )],
        });
        if inverse {
            ir.code.blocks.push(body(position));
        } else {
            later.push(body(position));
        }
    }
    ir.code.blocks.push(Block {
        start: 0x8000,
        stmts: vec![
            Stmt::store(Expr::number(0x1000), Expr::number(99), 8),
            Stmt::ret(Expr::number(99)),
        ],
    });
    ir.code.blocks.extend(later);
    ir
}

fn compare_dispatch(ir: &FunctionIr, values: &[u64], width: u8, inputs: &[u64]) {
    let chains = chains(ir);
    assert_eq!(chains.len(), 1);
    assert_eq!(chains[0].cases.len(), values.len());
    let rewritten = with_switches(ir).expect("the compares are a switch");
    let nodes = crate::render::structure::structure_best(ir);
    let lowered = crate::render::structure::lower::lower(ir, &nodes);
    for input in inputs {
        let registers = [(0, *input), (1, 17)];
        let setup = eval::Setup {
            seed: 123,
            convention: eval::Convention {
                arguments: &[0],
                clobbered: &[],
            },
            registers: &registers,
            memory: &[(0x1000, 777), (0x1010, 888)],
            step_limit: 4096,
        };
        let original = eval::run(ir, &setup);
        let eval::Outcome::Return {
            value,
            calls,
            memory,
        } = &original
        else {
            panic!("{original:?}")
        };
        let discriminant = if width == 32 {
            *input & 0xffff_ffff
        } else {
            *input
        };
        let expected = values
            .iter()
            .position(|value| *value == discriminant)
            .map_or(99, |position| position as u64 + 11);
        assert_eq!(*value, expected, "input {input:#x}");
        for offset in 0..8 {
            assert_eq!(memory[&(0x1000 + offset)], (expected >> (8 * offset)) as u8);
        }
        let head_call = matches!(
            ir.code.blocks[0].stmts.first(),
            Some(Stmt {
                kind: StmtKind::Call(_),
                ..
            })
        );
        assert_eq!(
            calls,
            &if head_call {
                vec![eval::Call {
                    target: Some(0x123),
                    arguments: vec![17],
                }]
            } else {
                Vec::new()
            }
        );
        for offset in 0..8 {
            let expected = if head_call { 123_u64 } else { 888 };
            assert_eq!(memory[&(0x1010 + offset)], (expected >> (8 * offset)) as u8);
        }
        assert_eq!(
            eval::run(&rewritten, &setup),
            original,
            "rewritten {input:#x}"
        );
        assert_eq!(
            eval::run(&lowered, &setup),
            original,
            "structured {input:#x}: {nodes:#?}"
        );
    }
}

#[test]
fn sparse_equality_dispatch_keeps_gaps_and_narrow_input_bits() {
    let values = [1, 1000, 10000];
    compare_dispatch(
        &dispatch(&values, 32, false),
        &values,
        32,
        &[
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
        ],
    );
    let mut masked = dispatch(&values, 32, false);
    for block in &mut masked.code.blocks {
        if let Some(Stmt {
            kind: StmtKind::Brif { lhs, .. },
            ..
        }) = block.stmts.last_mut()
        {
            *lhs = Expr::bin(
                vlk_ir::ir::BinOp::And,
                Expr::reg(0, 64),
                Expr::number(0xffff_ffff),
            );
        }
    }
    compare_dispatch(
        &masked,
        &values,
        32,
        &[1, 1000, 10000, 0x1234_5678_0000_03e8, u64::MAX],
    );
}

#[test]
fn sparse_inequality_continuations_keep_their_original_default() {
    let values = [1, 1000, 10000, 100000];
    compare_dispatch(
        &dispatch(&values, 64, true),
        &values,
        64,
        &[0, 1, 1000, 10000, 100000, 999, 1001, u64::MAX],
    );
    let values = [1000, 10000];
    compare_dispatch(
        &dispatch(&values, 32, true),
        &values,
        32,
        &[0, 999, 1000, 1001, 9999, 10000, 10001],
    );
}

#[test]
fn sparse_dispatch_preserves_all_head_effects() {
    let values = [1, 1000, 10000];
    let mut ir = dispatch(&values, 64, false);
    ir.code.blocks[0]
        .stmts
        .insert(0, Stmt::store(Expr::number(0x1010), Expr::number(123), 8));
    ir.code.blocks[0].stmts.insert(
        0,
        Stmt {
            at: None,
            kind: StmtKind::Call(Call {
                target: Some(0x123),
                args: Some(vec![Expr::reg(1, 64)]),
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
        },
    );
    compare_dispatch(&ir, &values, 64, &[0, 1, 1000, 10000, u64::MAX]);
    let after = with_switches(&ir).expect("the compares are a switch");
    assert_eq!(
        format!("{:?}", &after.code.blocks[0].stmts[..2]),
        format!("{:?}", &ir.code.blocks[0].stmts[..2])
    );
}

#[test]
fn sparse_dispatch_keeps_all_64_bit_case_patterns() {
    let values = [1, 1 << 63, u64::MAX];
    compare_dispatch(
        &dispatch(&values, 64, true),
        &values,
        64,
        &[
            0,
            1,
            2,
            (1 << 63) - 1,
            1 << 63,
            (1 << 63) + 1,
            u64::MAX - 1,
            u64::MAX,
        ],
    );
}

#[test]
fn sparse_dispatch_keeps_shared_case_bodies() {
    let mut ir = dispatch(&[1, 1000, 10000], 64, false);
    let StmtKind::Brif { target, .. } = &mut ir.code.blocks[1].stmts[0].kind else {
        unreachable!()
    };
    *target = 0x10000;
    let chains = chains(&ir);
    assert_eq!(chains.len(), 1);
    assert_eq!(
        chains[0].cases,
        vec![(1, 0x10000), (1000, 0x10000), (10000, 0x10040)]
    );
    let after = with_switches(&ir).expect("the compares are a switch");
    let nodes = crate::render::structure::structure_best(&ir);
    let lowered = crate::render::structure::lower::lower(&ir, &nodes);
    for input in [0, 1, 1000, 10000, u64::MAX] {
        let registers = [(0, input)];
        let setup = eval::Setup {
            seed: 123,
            convention: eval::Convention {
                arguments: &[0],
                clobbered: &[],
            },
            registers: &registers,
            memory: &[],
            step_limit: 1000,
        };
        let original = eval::run(&ir, &setup);
        let eval::Outcome::Return { value, .. } = original else {
            panic!("{original:?}")
        };
        assert_eq!(
            value,
            match input {
                1 | 1000 => 11,
                10000 => 13,
                _ => 99,
            }
        );
        assert_eq!(eval::run(&after, &setup), original);
        assert_eq!(eval::run(&lowered, &setup), original);
    }
}

#[test]
fn a_switch_has_no_more_cases_than_a_compiler_has_to_take() {
    let values: Vec<_> = (0..super::CASES as u64 + 1)
        .map(|index| index * 1000)
        .collect();
    let chains = chains(&dispatch(&values, 64, false));
    assert_eq!(chains.len(), 1);
    assert_eq!(chains[0].cases.len(), super::CASES);
    // The compare left over is where any other value goes.
    assert_eq!(chains[0].default, super::CASES as u64 * 0x20);
}

#[test]
fn sparse_dispatch_does_not_remove_effectful_or_shared_continuations() {
    let original = dispatch(&[1, 1000, 10000], 64, false);
    for effect in [
        Stmt::store(Expr::number(0x1000), Expr::number(12), 8),
        Stmt::assign(
            vlk_ir::ir::RegRef {
                index: 0,
                width: 64,
            },
            Expr::number(1000),
        ),
        Stmt {
            at: None,
            kind: StmtKind::Call(Call {
                target: Some(0x123),
                args: Some(Vec::new()),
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
        },
    ] {
        let mut ir = original.clone();
        ir.code.blocks[1].stmts.insert(0, effect);
        assert!(chains(&ir).iter().all(|chain| !chain.tests.contains(&1)));
    }
    let mut ir = original;
    ir.code.blocks.push(Block {
        start: 0x20000,
        stmts: vec![Stmt::branch(0x20)],
    });
    assert!(chains(&ir).iter().all(|chain| !chain.tests.contains(&1)));
}

#[test]
fn dispatch_recovery_keeps_the_implicit_entry_before_effectful_reentry() {
    for terminate_default in [false, true] {
        let test =
            |cond, value, target| Stmt::brif(cond, Expr::reg(0, 64), Expr::number(value), target);
        let finish = |start, value| Block {
            start,
            stmts: vec![
                Stmt::store(Expr::number(0x1010), Expr::number(value), 8),
                Stmt::ret(Expr::number(value)),
            ],
        };
        let mut effect = vec![Stmt {
            at: None,
            kind: StmtKind::Store {
                addr: Expr::number(0x1000),
                width: 8,
                value: Expr::bin(
                    vlk_ir::ir::BinOp::Add,
                    Expr::Load {
                        addr: Box::new(Expr::number(0x1000)),
                        width: 8,
                        signed: false,
                    },
                    Expr::number(1),
                ),
            },
        }];
        if terminate_default {
            effect.push(Stmt::assign(
                vlk_ir::ir::RegRef {
                    index: 0,
                    width: 64,
                },
                Expr::number(10000),
            ));
        }
        effect.push(Stmt::branch(0x30));
        let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
        ir.code.blocks = vec![
            Block {
                start: 0,
                stmts: vec![test(Cond::Eq, 1, 0x50)],
            },
            Block {
                start: 0x10,
                stmts: vec![test(Cond::Eq, 1000, 0x60)],
            },
            Block {
                start: 0x20,
                stmts: effect,
            },
            Block {
                start: 0x30,
                stmts: vec![test(Cond::Ne, 10000, 0)],
            },
            finish(0x40, 13),
            finish(0x50, 11),
            finish(0x60, 12),
        ];
        assert_eq!(vlk_ir::ir::cfg::Cfg::of(&ir).entries(0), 1);
        let chains = chains(&ir);
        assert_eq!(chains.len(), 1);
        assert_eq!(
            (chains[0].head, chains[0].tests.as_slice()),
            (0, [1].as_slice())
        );
        let rewritten = with_switches(&ir).expect("the compares are a switch");
        assert_eq!(rewritten.code.blocks[0].start, 0);
        let nodes = crate::render::structure::structure_best(&ir);
        let lowered = crate::render::structure::lower::lower(&ir, &nodes);
        let inputs: &[u64] = if terminate_default {
            &[1, 1000, 10000, 7]
        } else {
            &[1, 1000, 10000]
        };
        for input in inputs {
            let registers = [(0, *input)];
            let setup = eval::Setup {
                seed: 123,
                convention: eval::Convention {
                    arguments: &[0],
                    clobbered: &[],
                },
                registers: &registers,
                memory: &[(0x1000, 0), (0x1010, 0)],
                step_limit: 1000,
            };
            let value = match input {
                1 => 11,
                1000 => 12,
                _ => 13,
            };
            let count = u64::from(!matches!(input, 1 | 1000));
            let memory = [(0x1000, count), (0x1010, value)]
                .into_iter()
                .flat_map(|(address, word)| {
                    word.to_le_bytes()
                        .into_iter()
                        .enumerate()
                        .map(move |(offset, byte)| (address + offset as u64, byte))
                })
                .collect();
            let expected = eval::Outcome::Return {
                value,
                calls: Vec::new(),
                memory,
            };
            assert_eq!(eval::run(&ir, &setup), expected, "original {input}");
            assert_eq!(eval::run(&rewritten, &setup), expected, "rewritten {input}");
            assert_eq!(
                eval::run(&lowered, &setup),
                expected,
                "structured {input}: {nodes:#?}"
            );
        }
    }
}

/// Blocks at multiples of 16, each a test of register 0 or a return of its number.
fn tested(blocks: Vec<Vec<Stmt>>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    ir.code.blocks = blocks
        .into_iter()
        .enumerate()
        .map(|(position, stmts)| Block {
            start: position as u64 * 16,
            stmts: if stmts.is_empty() {
                vec![Stmt::ret(Expr::number(position as u64))]
            } else {
                stmts
            },
        })
        .collect();
    ir
}

fn branch(cond: Cond, width: u8, value: u64, block: u64) -> Vec<Stmt> {
    vec![Stmt::brif(
        cond,
        Expr::reg(0, width),
        Expr::number(value),
        block * 16,
    )]
}

fn assert_same(ir: &FunctionIr, inputs: &[u64]) {
    use crate::render::structure::equivalence::assert_same_runs;

    let nodes = crate::render::structure::structure_best(ir);
    let lowered = crate::render::structure::lower::lower(ir, &nodes);
    assert_same_runs("compares", ir, &lowered, &[(0, inputs)]);
}

#[test]
fn a_head_that_changes_the_value_forgets_the_test_before_it() {
    // if (x <= 4) return; x -= 5; then x > 9, x == 2 and x == 5 are tested.
    let mut blocks = vec![
        branch(Cond::Ls, 64, 4, 7),
        branch(Cond::Hi, 64, 9, 7),
        branch(Cond::Eq, 64, 2, 5),
        branch(Cond::Eq, 64, 5, 6),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    ];
    blocks[1].insert(
        0,
        Stmt::assign(
            vlk_ir::ir::RegRef {
                index: 0,
                width: 64,
            },
            Expr::bin(vlk_ir::ir::BinOp::Sub, Expr::reg(0, 64), Expr::number(5)),
        ),
    );
    let ir = tested(blocks);
    let inputs: Vec<u64> = (0..20).chain([u64::MAX]).collect();
    assert_same(&ir, &inputs);
}

#[test]
fn compares_of_every_kind_split_the_values_as_they_test_them() {
    let conditions = [
        Cond::Eq,
        Cond::Ne,
        Cond::Lt,
        Cond::Le,
        Cond::Gt,
        Cond::Ge,
        Cond::Cc,
        Cond::Ls,
        Cond::Hi,
        Cond::Cs,
    ];
    let edges = [0, 1, 2, 3, 0x7f, 0x80, 0x81, 0xfe, 0xff];
    for cond in conditions {
        for k in edges {
            let values = super::satisfying(cond, k, 8).expect("an integer condition");
            for value in 0..=0xff_u64 {
                let inside = values
                    .iter()
                    .any(|(low, high)| (*low..=*high).contains(&value));
                assert_eq!(
                    inside,
                    vlk_ir::ir::semantics::holds(cond, value, k, 8),
                    "{value:#x} {cond:?} {k:#x}"
                );
            }
        }
    }
}

#[test]
fn compares_that_repeat_or_go_back_run_as_before() {
    let inputs = [0, 1, 2, 3, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff, u64::MAX];
    // The second test of 1 never holds, and one of the values is negative.
    let repeated = tested(vec![
        branch(Cond::Eq, 32, 1, 4),
        branch(Cond::Eq, 32, 1, 5),
        branch(Cond::Eq, 32, 0xffff_ffff, 6),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    ]);
    assert_same(&repeated, &inputs);
    // A tree by signed ranges.
    let tree = tested(vec![
        branch(Cond::Gt, 32, 1, 4),
        branch(Cond::Eq, 32, 0, 7),
        branch(Cond::Eq, 32, 1, 8),
        Vec::new(),
        branch(Cond::Eq, 32, 2, 9),
        branch(Cond::Eq, 32, 3, 10),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    ]);
    assert_eq!(
        chains(&tree).len(),
        2,
        "each side takes other values elsewhere"
    );
    assert_same(&tree, &inputs);
}

#[test]
fn a_switch_does_not_stand_where_its_break_would_have_to_leave_a_loop() {
    // for (;;) { x += 1; if (x == 1) long exit; if (x == 5) other; }
    let step = Stmt::assign(
        vlk_ir::ir::RegRef {
            index: 0,
            width: 64,
        },
        Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(0, 64), Expr::number(1)),
    );
    let mut head = branch(Cond::Eq, 64, 10, 4);
    head.insert(0, step.clone());
    let mut other = vec![step];
    other.push(Stmt::branch(0));
    let long: Vec<Stmt> = (0..9)
        .map(|offset| Stmt::store(Expr::number(0x1000 + offset * 8), Expr::reg(0, 64), 8))
        .chain([Stmt::ret(Expr::number(7))])
        .collect();
    let ir = tested(vec![
        head,
        branch(Cond::Eq, 64, 5, 3),
        vec![Stmt::branch(0)],
        other,
        long,
    ]);
    assert!(chains(&ir).is_empty());
    assert_same(&ir, &[0, 3, 4, 9]);
}

#[test]
fn a_switch_in_a_loop_does_not_repeat_the_exit_of_the_loop_in_every_case() {
    let test = |register, value, target| {
        Stmt::brif(
            Cond::Eq,
            Expr::reg(register, 32),
            Expr::number(value),
            target,
        )
    };
    let store = |line: u64| Stmt::store(Expr::number(0x1000 + line * 8), Expr::number(line), 8);
    let build = |lines: u64| {
        let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
        ir.code.blocks.clear();
        let mut add = |start, stmts| ir.code.blocks.push(Block { start, stmts });
        for (position, target) in [0x100, 0x140, 0x180].into_iter().enumerate() {
            let position = position as u64;
            add(position * 4, vec![test(0, position + 2, target)]);
        }
        add(0xc, vec![Stmt::branch(0x200)]);
        for case in [0x100, 0x140, 0x180] {
            for way in 0..3 {
                let start = case + way * 8;
                add(
                    start,
                    vec![store(start), test(1 + way as u16, start, 0x200)],
                );
            }
            add(case + 0x18, vec![store(case + 0x18), Stmt::branch(0x1c0)]);
        }
        add(0x1c0, vec![store(0x1c0), Stmt::branch(0)]);
        let mut exit: Vec<Stmt> = (0..lines).map(store).collect();
        exit.push(Stmt::ret(Expr::number(0)));
        add(0x200, exit);
        ir
    };
    assert_eq!(chains(&build(4)).len(), 0);
    // A return is as good as a `break`.
    assert_eq!(chains(&build(0)).len(), 1);
}

#[test]
fn a_head_that_changes_the_value_is_not_bounded_by_the_test_before_it() {
    let test = |cond, k, target| Stmt::brif(cond, Expr::reg(0, 64), Expr::number(k), target);
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    let mut blocks = vec![
        vec![test(Cond::Le, 4, 0x400)],
        vec![
            Stmt::assign(
                vlk_ir::ir::RegRef {
                    index: 0,
                    width: 64,
                },
                Expr::bin(vlk_ir::ir::BinOp::Sub, Expr::reg(0, 64), Expr::number(5)),
            ),
            test(Cond::Gt, 9, 0x300),
        ],
        vec![test(Cond::Eq, 2, 0x202)],
    ];
    blocks.extend((5..10).map(|value| vec![test(Cond::Eq, value, 0x200 + value)]));
    ir.code.blocks = blocks
        .into_iter()
        .enumerate()
        .map(|(position, stmts)| Block {
            start: position as u64 * 0x10,
            stmts,
        })
        .collect();
    for start in [0x300, 0x202, 0x205, 0x206, 0x207, 0x208, 0x209, 0x400] {
        ir.code.blocks.push(Block {
            start,
            stmts: vec![Stmt::ret(Expr::number(start))],
        });
    }
    let rewritten = with_switches(&ir).unwrap_or_else(|| ir.clone());
    let inputs: Vec<u64> = (0..20).collect();
    crate::render::structure::equivalence::assert_same_runs(
        "head writes",
        &ir,
        &rewritten,
        &[(0, &inputs)],
    );
}

#[test]
fn a_test_against_the_least_value_is_divided_without_overflow() {
    let least = i64::MIN as u64;
    chains(&chain(&[
        (Cond::Lt, least, 0x100),
        (Cond::Eq, least, 0x200),
    ]));
}
