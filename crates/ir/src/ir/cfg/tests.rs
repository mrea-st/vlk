use super::{all_edges, all_successors};
use crate::ir::{Block, Expr, FunctionIr, Stmt};
use vlk_base::target::Isa;
use vlk_types::types::Convention;

#[test]
fn cyclic_edges_match_start_map_dispatch() {
    use crate::ir::Cond;
    use rustc_hash::FxHashSet;
    let branches = vec![
        Vec::new(),
        vec![Stmt::Br {
            target: None,
            at: None,
        }],
        vec![Stmt::Br {
            target: Some(8),
            at: None,
        }],
        vec![Stmt::Br {
            target: Some(99),
            at: None,
        }],
        vec![Stmt::Brif {
            cond: Cond::Eq,
            lhs: Expr::reg(0, 64),
            rhs: Expr::Const(0),
            target: 8,
            at: None,
        }],
        vec![Stmt::BrifFlags {
            cond: Cond::Eq,
            target: 99,
            at: None,
        }],
        vec![Stmt::Switch {
            index: Expr::reg(0, 64),
            cases: vec![(0, 8), (1, 8), (2, 99)],
            default: Some(0),
            at: None,
        }],
        vec![Stmt::Ret {
            value: Expr::Const(0),
            at: None,
        }],
        vec![Stmt::Trap { at: None }],
        vec![Stmt::BrIndirect {
            target: Expr::reg(0, 64),
            at: None,
        }],
    ];
    for starts in [[0, 8, 16], [0, 0, 8], [8, 0, 8]] {
        // A branch enters the first block at its target, as a search from the front finds.
        let find = |address: u64| starts.iter().position(|start| *start == address);
        for first in &branches {
            for second in &branches {
                for third in &branches {
                    let blocks = vec![
                        Block {
                            start: starts[0],
                            stmts: first.clone(),
                        },
                        Block {
                            start: starts[1],
                            stmts: second.clone(),
                        },
                        Block {
                            start: starts[2],
                            stmts: third.clone(),
                        },
                    ];
                    let mut successors = Vec::new();
                    for (position, block) in blocks.iter().enumerate() {
                        let mut next = Vec::new();
                        match block.stmts.last() {
                            Some(Stmt::Brif { target, .. })
                            | Some(Stmt::BrifFlags { target, .. }) => {
                                if let Some(target) = find(*target) {
                                    next.push(target);
                                }
                                next.push(position + 1);
                            }
                            Some(Stmt::Br {
                                target: Some(target),
                                ..
                            }) => {
                                if let Some(target) = find(*target) {
                                    next.push(target);
                                }
                            }
                            Some(Stmt::Switch { cases, default, .. }) => {
                                for (_, target) in cases {
                                    if let Some(target) = find(*target) {
                                        next.push(target);
                                    }
                                }
                                if let Some(target) = default.and_then(find) {
                                    next.push(target);
                                }
                            }
                            Some(Stmt::Ret { .. })
                            | Some(Stmt::BrIndirect { .. })
                            | Some(Stmt::Trap { .. } | Stmt::ExceptionReturn { .. }) => {}
                            _ => next.push(position + 1),
                        }
                        next.retain(|position| *position < blocks.len());
                        let mut actual = super::normal_successors(
                            block.stmts.last(),
                            Some(position + 1),
                            find,
                            super::UnknownBranch::Fallthrough,
                        );
                        actual.retain(|position| *position < blocks.len());
                        assert_eq!(actual, next);
                        successors.push(next);
                    }
                    let mut expected = FxHashSet::default();
                    for start in 0..blocks.len() {
                        let mut seen = FxHashSet::default();
                        let mut work = successors[start].clone();
                        while let Some(next) = work.pop() {
                            if next == start {
                                expected.insert(start);
                                break;
                            }
                            if seen.insert(next) {
                                work.extend(successors[next].iter().copied());
                            }
                        }
                    }
                    let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
                    ir.blocks = blocks;
                    assert_eq!(super::cyclic_blocks(&ir), expected);
                }
            }
        }
    }
}

#[test]
fn normal_edge_order_and_unknown_branch_policies() {
    let mut blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt::Switch {
                index: Expr::reg(0, 64),
                cases: vec![(0, 16), (1, 8), (2, 16), (3, 99)],
                default: Some(8),
                at: None,
            }],
        },
        Block {
            start: 8,
            stmts: Vec::new(),
        },
        Block {
            start: 16,
            stmts: Vec::new(),
        },
    ];
    assert_eq!(super::block_successors(&blocks)[0], vec![2, 1, 2, 1]);
    for branch in [
        Stmt::Br {
            target: None,
            at: None,
        },
        Stmt::BrIndirect {
            target: Expr::reg(0, 64),
            at: None,
        },
    ] {
        let direct = matches!(branch, Stmt::Br { .. });
        blocks[0].stmts = vec![branch];
        assert_eq!(
            super::block_successors(&blocks)[0],
            if direct { vec![1] } else { vec![] }
        );
        assert_eq!(
            super::normal_successors(
                blocks[0].stmts.last(),
                Some(1),
                |address| blocks.iter().position(|block| block.start == address),
                super::UnknownBranch::Stop,
            ),
            Vec::<usize>::new()
        );
    }
}

fn call() -> Stmt {
    Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention: Convention::Aapcs64,
        args: Some(Vec::new()),
        floats_named: true,
        outputs: crate::ir::fallback_call_outputs(
            Convention::Aapcs64,
            vlk_base::target::Isa::AArch64,
            None,
        ),
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    }
}

#[test]
fn protected_ranges_cover_each_call_block_and_have_half_open_ends() {
    let blocks: Vec<_> = [0, 8, 16, 24, 32]
        .into_iter()
        .map(|start| Block {
            start,
            stmts: vec![call()],
        })
        .collect();
    let pads = [(32, vec![(8, 24)])];
    for (index, expected) in [(0, vec![]), (1, vec![4]), (2, vec![4]), (3, vec![])] {
        let edges = all_edges(&blocks, &pads).remove(index);
        assert_eq!(edges.exceptional, expected);
        assert!(!edges.unknown_exceptional);
    }
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    ir.blocks = blocks;
    ir.landing_pads = pads.to_vec();
    assert_eq!(all_successors(&ir)[1], vec![2, 4]);
}

#[test]
fn unknown_normal_and_exception_targets_are_independent() {
    for branch in [
        Stmt::Br {
            target: None,
            at: None,
        },
        Stmt::BrIndirect {
            target: Expr::reg(1, 64),
            at: None,
        },
    ] {
        let blocks = [
            Block {
                start: 0,
                stmts: vec![branch],
            },
            Block {
                start: 8,
                stmts: Vec::new(),
            },
        ];
        let edges = all_edges(&blocks, &[]).remove(0);
        assert!(edges.normal.is_empty());
        assert!(edges.unknown_normal);
        assert!(!edges.unknown_exceptional);
    }
    let blocks = [Block {
        start: 0,
        stmts: vec![call()],
    }];
    let edges = all_edges(&blocks, &[(16, vec![(0, 4)])]).remove(0);
    assert!(!edges.unknown_normal);
    assert!(edges.unknown_exceptional);
    assert!(edges.exceptional.is_empty());
}

#[test]
fn opaque_protected_blocks_keep_the_exception_edge() {
    let blocks = [
        Block {
            start: 0,
            stmts: vec![Stmt::Unsupported {
                at: None,
                text: "opaque".to_owned(),
                writes: Some(Vec::new()),
            }],
        },
        Block {
            start: 8,
            stmts: vec![Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            }],
        },
    ];
    assert_eq!(
        all_edges(&blocks, &[(8, vec![(0, 8)])])
            .remove(0)
            .exceptional,
        vec![1]
    );
    let known = [Block {
        start: 0,
        stmts: vec![Stmt::Store {
            addr: Expr::Const(0),
            value: Expr::Const(0),
            width: 8,
            at: None,
        }],
    }];
    let edges = all_edges(&known, &[(8, vec![(0, 8)])]).remove(0);
    assert!(edges.exceptional.is_empty());
    assert!(!edges.unknown_exceptional);
}

#[test]
fn a_repeated_start_names_its_first_block() {
    let blocks: Vec<_> = [8, 0, 8]
        .into_iter()
        .map(|start| Block {
            start,
            stmts: vec![Stmt::Br {
                target: Some(8),
                at: None,
            }],
        })
        .collect();
    let index = super::index(&blocks);
    assert_eq!((index[&8], index[&0]), (0, 1));
    assert_eq!(super::block_successors(&blocks), vec![vec![0]; 3]);
}

fn ret() -> Stmt {
    Stmt::Ret {
        value: Expr::Const(0),
        at: None,
    }
}

fn jump(target: Option<u64>) -> Stmt {
    Stmt::Br { target, at: None }
}

#[test]
fn reachable_follows_landing_pads_and_stops_at_unknown_edges() {
    let mut blocks = vec![
        Block {
            start: 0,
            stmts: vec![call(), jump(Some(16))],
        },
        Block {
            start: 8,
            stmts: vec![ret()],
        },
        Block {
            start: 16,
            stmts: vec![ret()],
        },
        Block {
            start: 24,
            stmts: vec![ret()],
        },
    ];
    let pads = [(24, vec![(0, 8)])];
    assert_eq!(
        super::reachable(&blocks, &pads),
        Some(vec![true, false, true, true])
    );
    assert_eq!(
        super::reachable(&blocks, &[]),
        Some(vec![true, false, true, false])
    );
    assert_eq!(super::reachable(&blocks, &[(40, vec![(0, 8)])]), None);
    blocks[1].stmts = vec![jump(None)];
    assert!(super::reachable(&blocks, &[]).is_some());
    blocks[2].stmts = vec![jump(None)];
    assert_eq!(super::reachable(&blocks, &[]), None);
}

#[test]
fn closed_blocks_name_every_target() {
    use super::Closure::{Branches, Function};
    let mut blocks = vec![
        Block {
            start: 0,
            stmts: vec![call(), jump(Some(8))],
        },
        Block {
            start: 8,
            stmts: vec![ret()],
        },
    ];
    let pads = [(8, vec![(0, 8)])];
    assert!(super::closed(&blocks, &[], Branches));
    assert!(super::closed(&blocks, &[], Function));
    assert!(!super::closed(&blocks, &pads, Branches));
    assert!(!super::closed(&blocks, &pads, Function));
    // A pad no call in the blocks unwinds to leaves the function closed.
    assert!(super::closed(&blocks, &[(8, vec![(64, 72)])], Function));
    blocks[1].stmts = vec![call()];
    assert!(super::closed(&blocks, &[], Branches));
    assert!(!super::closed(&blocks, &[], Function));
    blocks[1].stmts = vec![ret()];
    blocks[0].stmts = vec![jump(Some(4))];
    assert!(!super::closed(&blocks, &[], Branches));
    assert!(!super::closed(&blocks, &[], Function));
    blocks[0].stmts = vec![jump(None)];
    assert!(!super::closed(&blocks, &[], Branches));
}

#[test]
fn live_registers_flow_back_through_writes_calls_and_opaque_blocks() {
    use rustc_hash::FxHashSet;
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let assign = |dest: u16, value: Expr| Stmt::Assign {
        dest: crate::ir::RegRef {
            index: dest,
            width: 64,
        },
        value,
        at: None,
    };
    let temp = crate::ir::TEMP_BASE + 5;
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    ir.blocks = vec![
        Block {
            start: 0,
            stmts: vec![
                assign(temp, Expr::reg(2, 64)),
                assign(1, Expr::reg(temp, 64)),
                Stmt::Brif {
                    cond: crate::ir::Cond::Eq,
                    lhs: Expr::reg(3, 64),
                    rhs: Expr::Const(0),
                    target: 16,
                    at: None,
                },
            ],
        },
        Block {
            start: 8,
            stmts: vec![
                Stmt::Unsupported {
                    at: None,
                    text: "opaque".to_owned(),
                    writes: Some(Vec::new()),
                },
                ret(),
            ],
        },
        Block {
            start: 16,
            stmts: vec![call(), ret()],
        },
    ];
    let (live, leaving) = super::live_in_and_out(&ir);
    let everything: FxHashSet<u16> = super::registers_used_or_machine(&ir).into_iter().collect();
    // An opaque block reads every register, and only those.
    assert_eq!(live[1], everything);
    assert!(live[2].contains(&sp));
    assert!(!live[2].contains(&temp));
    assert!(live[0].contains(&2) && live[0].contains(&3));
    assert!(!live[0].contains(&temp) && !live[0].contains(&1));
    assert_eq!(leaving[0], &live[1] | &live[2]);
    assert_eq!(leaving[1], everything);
    assert!(leaving[2].is_empty());
    assert_eq!(super::live_in(&ir), live);
    assert_eq!(super::live_out(&ir), leaving);
}
