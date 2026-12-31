use super::Cfg;
use crate::ir::{BinOp, Block, Call, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_types::types::Convention;

fn graph(blocks: &[(u64, Option<Stmt>)]) -> Cfg {
    let blocks: Vec<_> = blocks
        .iter()
        .map(|(start, last)| Block {
            start: *start,
            stmts: last.iter().cloned().collect(),
        })
        .collect();
    Cfg::normal(&blocks)
}

fn branch(target: u64) -> Stmt {
    Stmt::brif(
        crate::ir::Cond::Eq,
        Expr::reg(0, 64),
        Expr::number(0),
        target,
    )
}

#[test]
fn cyclic_blocks_are_those_a_path_leads_back_to() {
    let cyclic = |blocks: &[(u64, Option<Stmt>)]| {
        let graph = graph(blocks);
        let loops = graph.loops();
        (0..loops.len())
            .filter(|block| loops[*block].is_some())
            .collect::<Vec<_>>()
    };
    // A loop of two blocks between an entry and an exit.
    assert_eq!(
        cyclic(&[
            (0, None),
            (8, Some(branch(24))),
            (16, Some(jump(8))),
            (24, Some(ret())),
        ]),
        [1, 2]
    );
    // A block that branches to itself, and two loops that share a block.
    assert_eq!(
        cyclic(&[(0, None), (8, Some(branch(8))), (16, Some(ret()))]),
        [1]
    );
    assert_eq!(
        cyclic(&[
            (0, Some(branch(16))),
            (8, Some(jump(0))),
            (16, Some(branch(0))),
            (24, Some(ret())),
        ]),
        [0, 1, 2]
    );
    // Neither a branch out of the function nor one forward makes a cycle.
    assert_eq!(cyclic(&[(0, Some(branch(99))), (8, Some(ret()))]), [0; 0]);
    assert_eq!(
        cyclic(&[(0, Some(branch(16))), (8, None), (16, Some(ret()))]),
        [0; 0]
    );
}

#[test]
fn each_last_statement_leads_where_it_says() {
    let next =
        |last: Option<Stmt>| graph(&[(0, last), (8, None), (16, None)]).successors[0].to_vec();
    assert_eq!(next(None), [1]);
    assert_eq!(next(Some(jump(16))), [2]);
    assert_eq!(next(Some(jump(99))), [0; 0]);
    assert_eq!(next(Some(branch(16))), [2, 1]);
    assert_eq!(next(Some(branch(99))), [1]);
    let flags = Stmt::branch_on_flags(crate::ir::Cond::Eq, 16);
    assert_eq!(next(Some(flags)), [2, 1]);
    assert_eq!(next(Some(ret())), [0; 0]);
    assert_eq!(next(Some(Stmt::trap())), [0; 0]);
}

#[test]
fn edges_keep_their_order_and_unknown_ones_are_told_apart() {
    let table = |open| {
        Stmt::from(StmtKind::Switch {
            width: 64,
            index: Expr::reg(0, 64),
            cases: vec![(0, 16), (1, 8), (2, 16)],
            default: Some(8),
            open,
        })
    };
    let outside = Stmt::brif(crate::ir::Cond::Eq, Expr::reg(0, 64), Expr::number(0), 99);
    let indirect = Stmt::jump(Expr::reg(0, 64));
    for (last, successors, leaves) in [
        (table(false), vec![2, 1, 2, 1], false),
        (table(true), vec![2, 1, 2, 1], true),
        (outside, vec![1], true),
        (indirect, vec![], true),
        (ret(), vec![], false),
    ] {
        let blocks: Vec<Block> = [(0, vec![last]), (8, Vec::new()), (16, Vec::new())]
            .into_iter()
            .map(|(start, stmts)| Block { start, stmts })
            .collect();
        let cfg = Cfg::normal(&blocks);
        assert_eq!(cfg.successors[0], successors);
        assert_eq!(cfg.leaves(0), leaves);
    }
}

#[test]
fn a_branch_before_the_end_of_its_block_leads_where_no_edge_does() {
    let branch = |target| {
        Stmt::brif(
            crate::ir::Cond::Eq,
            Expr::reg(0, 64),
            Expr::number(0),
            target,
        )
    };
    for target in [0, 99] {
        let blocks = [Block {
            start: 0,
            stmts: vec![branch(target), ret()],
        }];
        assert!(Cfg::normal(&blocks).leaves(0));
        assert!(!super::closed(&blocks, &[], super::Closure::Function));
    }
}

fn call() -> Stmt {
    Stmt::from(Call {
        floats_named: true,
        outputs: crate::ir::fallback_call_outputs(
            Convention::Aapcs64,
            vlk_base::target::Isa::AArch64,
            None,
        ),
        ..Call::to(0x1000, Convention::Aapcs64).with_args(Vec::new())
    })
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
        let cfg = Cfg::new(&blocks, &pads);
        assert_eq!(cfg.landing_pads(index), expected);
        assert!(!cfg.leaves(index));
    }
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    *ir.code.blocks = blocks;
    ir.code.landing_pads = pads.to_vec();
    assert_eq!(Cfg::of(&ir).successors[1], vec![2, 4]);
}

#[test]
fn a_call_unwinds_from_where_it_is() {
    let at = |address: Option<u64>, kind: vlk_types::types::CallKind| {
        let mut call = call().with_origin(address);
        let Some(Call { kind: own, .. }) = call.call_mut() else {
            unreachable!()
        };
        *own = kind;
        call
    };
    use vlk_types::types::CallKind::{Invoke, Tail};
    let blocks = [
        Block {
            start: 0,
            stmts: vec![
                at(Some(0), Invoke),
                at(Some(4), Invoke),
                at(None, Invoke),
                at(Some(4), Tail),
            ],
        },
        Block {
            start: 16,
            stmts: vec![ret()],
        },
    ];
    let cfg = Cfg::new(&blocks, &[(16, vec![(4, 8)])]);
    let pad = |position| super::Unwind { position, pad: 1 };
    assert_eq!(cfg.unwinds[0], vec![pad(1), pad(2)]);
    assert_eq!(cfg.successors[0], vec![1, 1]);
    assert_eq!(cfg.branches(0), [1]);
    // A landing pad that starts no block is a way out all the same.
    let cfg = Cfg::new(&blocks, &[(20, vec![(4, 8)])]);
    assert!(cfg.leaves(0) && cfg.unwinds[0].is_empty());
}

#[test]
fn opaque_protected_blocks_keep_the_exception_edge() {
    let blocks = [
        Block {
            start: 0,
            stmts: vec![Stmt::from(StmtKind::Unsupported {
                text: "opaque".to_owned(),
                writes: Some(Vec::new()),
                reads: None,
            })],
        },
        Block {
            start: 8,
            stmts: vec![Stmt::ret(Expr::number(0))],
        },
    ];
    assert_eq!(Cfg::new(&blocks, &[(8, vec![(0, 8)])]).landing_pads(0), [1]);
    let known = [Block {
        start: 0,
        stmts: vec![Stmt::store(Expr::number(0), Expr::number(0), 8)],
    }];
    let cfg = Cfg::new(&known, &[(8, vec![(0, 8)])]);
    assert!(cfg.landing_pads(0).is_empty() && !cfg.leaves(0));
}

#[test]
fn a_repeated_start_names_its_first_block() {
    let blocks: Vec<_> = [8, 0, 8]
        .into_iter()
        .map(|start| Block {
            start,
            stmts: vec![Stmt::branch(8)],
        })
        .collect();
    let index = super::index(&blocks);
    assert_eq!((index[&8], index[&0]), (0, 1));
    assert!(Cfg::normal(&blocks).successors.iter().eq([[0]; 3]));
}

fn ret() -> Stmt {
    Stmt::ret(Expr::number(0))
}

fn jump(target: u64) -> Stmt {
    Stmt::branch(target)
}

#[test]
fn reachable_follows_landing_pads_and_stops_at_unknown_edges() {
    let mut blocks = vec![
        Block {
            start: 0,
            stmts: vec![call(), jump(16)],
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
        Cfg::new(&blocks, &pads).reached_within(),
        Some([true, false, true, true].as_slice())
    );
    assert_eq!(
        Cfg::new(&blocks, &[]).reached_within(),
        Some([true, false, true, false].as_slice())
    );
    assert_eq!(
        Cfg::new(&blocks, &[(40, vec![(0, 8)])]).reached_within(),
        None
    );
    blocks[1].stmts = vec![Stmt::jump(Expr::reg(1, 64))];
    assert!(Cfg::new(&blocks, &[]).reached_within().is_some());
    blocks[2].stmts = vec![Stmt::jump(Expr::reg(1, 64))];
    assert_eq!(Cfg::new(&blocks, &[]).reached_within(), None);
}

#[test]
fn closed_blocks_name_every_target() {
    use super::Closure::{Branches, Function};
    let mut blocks = vec![
        Block {
            start: 0,
            stmts: vec![call(), jump(8)],
        },
        Block {
            start: 8,
            stmts: vec![ret()],
        },
    ];
    let pads = [(8, vec![(0, 8)])];
    assert!(super::closed(&blocks, &[], Branches));
    assert!(super::closed(&blocks, &[], Function));
    assert!(super::closed(&blocks, &pads, Branches));
    assert!(!super::closed(&blocks, &[(16, vec![(0, 8)])], Branches));
    assert!(!super::closed(&blocks, &pads, Function));
    // A pad no call in the blocks unwinds to leaves the function closed.
    assert!(super::closed(&blocks, &[(8, vec![(64, 72)])], Function));
    blocks[1].stmts = vec![call()];
    assert!(super::closed(&blocks, &[], Branches));
    assert!(!super::closed(&blocks, &[], Function));
    blocks[1].stmts = vec![ret()];
    blocks[0].stmts = vec![jump(4)];
    assert!(!super::closed(&blocks, &[], Branches));
    assert!(!super::closed(&blocks, &[], Function));
    blocks[0].stmts = vec![Stmt::jump(Expr::reg(1, 64))];
    assert!(!super::closed(&blocks, &[], Branches));
    // Without a default, a switch that may have more cases leads elsewhere.
    for open in [false, true] {
        blocks[0].stmts = vec![Stmt::from(StmtKind::Switch {
            width: 64,
            index: Expr::reg(1, 64),
            cases: vec![(0, 8)],
            default: None,
            open,
        })];
        assert_eq!(super::closed(&blocks, &[], Branches), !open);
    }
}

#[test]
fn live_registers_flow_back_through_writes_calls_and_opaque_blocks() {
    use rustc_hash::FxHashSet;
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let assign =
        |dest: RegisterIndex, value: Expr| Stmt::assign(crate::ir::RegRef::new(dest, 64), value);
    let temp = crate::ir::TEMP_BASE + 5;
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    *ir.code.blocks = vec![
        Block {
            start: 0,
            stmts: vec![
                assign(temp, Expr::reg(2, 64)),
                assign(1, Expr::reg(temp, 64)),
                Stmt::brif(crate::ir::Cond::Eq, Expr::reg(3, 64), Expr::number(0), 16),
            ],
        },
        Block {
            start: 8,
            stmts: vec![
                Stmt::from(StmtKind::Unsupported {
                    text: "opaque".to_owned(),
                    writes: Some(Vec::new()),
                    reads: None,
                }),
                ret(),
            ],
        },
        Block {
            start: 16,
            stmts: vec![call(), ret()],
        },
    ];
    let liveness = super::Liveness::of(&ir);
    let live: Vec<FxHashSet<RegisterIndex>> = (0..ir.code.blocks.len())
        .map(|block| liveness.entering(block).collect())
        .collect();
    let leaving: Vec<FxHashSet<RegisterIndex>> = (0..ir.code.blocks.len())
        .map(|block| liveness.at_end(block).registers().collect())
        .collect();
    let everything: FxHashSet<RegisterIndex> = super::liveness::Registers::of(&ir)
        .held(&[u64::MAX; 64])
        .collect();
    // An opaque block reads every register, and only those.
    assert_eq!(live[1], everything);
    assert!(live[2].contains(&sp));
    assert!(!live[2].contains(&temp));
    assert!(live[0].contains(&2) && live[0].contains(&3));
    assert!(!live[0].contains(&temp) && !live[0].contains(&1));
    assert_eq!(leaving[0], &live[1] | &live[2]);
    assert_eq!(leaving[1], everything);
    assert!(leaving[2].is_empty());
}

#[test]
fn an_unknown_case_reads_what_the_blocks_it_may_lead_to_and_code_outside_read() {
    let assign =
        |index: RegisterIndex| Stmt::assign(crate::ir::RegRef::new(index, 64), Expr::number(1));
    let [read, unread, unentered] = [5, 6, 7].map(|at| crate::ir::VARIABLE_BASE + at);
    let [machine, valueless] = [3, 4];
    let place = |position| super::Place { block: 0, position };
    for (open, dropped) in [(false, vec![1, 2, 3, 4]), (true, vec![1, 4])] {
        // 0 -> 8 -> 16; nothing known leads to 24.
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        *ir.code.blocks = vec![
            Block {
                start: 0,
                stmts: vec![
                    assign(read),
                    assign(unread),
                    assign(unentered),
                    assign(machine),
                    Stmt::assign(
                        crate::ir::RegRef::new(valueless, 64),
                        Expr::apply(crate::ir::Operation::Undefined, Vec::new()),
                    ),
                    Stmt::from(StmtKind::Switch {
                        width: 64,
                        index: Expr::reg(1, 64),
                        cases: vec![(0, 8)],
                        default: None,
                        open,
                    }),
                ],
            },
            Block {
                start: 8,
                stmts: vec![jump(16)],
            },
            Block {
                start: 16,
                stmts: vec![Stmt::ret(Expr::reg(read, 64))],
            },
            Block {
                start: 24,
                stmts: vec![Stmt::ret(Expr::reg(unentered, 64))],
            },
        ];
        let liveness = super::Liveness::of(&ir);
        assert!(liveness.leaves(0, read));
        assert!(!liveness.leaves(0, unread));
        assert_eq!(liveness.leaves(0, unentered), open);
        assert_eq!(liveness.leaves(0, machine), open);
        assert!(!liveness.leaves(0, valueless));
        let unneeded = super::unneeded(&ir, |stmt| matches!(stmt.kind, StmtKind::Assign { .. }));
        assert_eq!(unneeded, dropped.into_iter().map(place).collect());
    }
}

#[test]
fn an_unmodeled_instruction_reads_what_the_statements_before_it_left() {
    let set = |value| Stmt::assign(crate::ir::RegRef::new(1, 64), Expr::number(value));
    let ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![set(1), Stmt::unsupported("opaque"), set(2), ret()],
    );
    let liveness = super::Liveness::of(&ir);
    let stmts = &ir.code.blocks[0].stmts;
    let mut live = liveness.at_end(0);
    for (position, stmt) in stmts.iter().enumerate().skip(1).rev() {
        live.before(position, stmt);
    }
    assert!(live.contains(1));
    assert!(liveness.read_after(0, stmts, 1, 1));
}

#[test]
fn a_landing_pad_reads_what_the_call_found() {
    let assign = |value: u64| Stmt::assign(crate::ir::RegRef::new(19, 64), Expr::number(value));
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    *ir.code.blocks = vec![
        Block {
            start: 0,
            stmts: vec![assign(1), call(), assign(2), ret()],
        },
        Block {
            start: 8,
            stmts: vec![Stmt::ret(Expr::reg(19, 64))],
        },
    ];
    ir.code.landing_pads = vec![(8, vec![(0, 8)])];
    let liveness = super::Liveness::of(&ir);
    assert!(liveness.enters(1, 19));
    assert!(!liveness.enters(0, 19) && !liveness.leaves(0, 19));
    let mut live = liveness.at_end(0);
    let mut before = Vec::new();
    for (position, stmt) in ir.code.blocks[0].stmts.iter().enumerate().rev() {
        live.before(position, stmt);
        before.push(live.contains(19));
    }
    assert_eq!(before, [false, false, true, false]);
    let read = |from| liveness.read_after(0, &ir.code.blocks[0].stmts, from, 19);
    assert_eq!([0, 1, 2, 3].map(read), [false, true, false, false]);
}

#[test]
fn jumps_are_followed_to_their_end_and_a_circle_of_them_stays() {
    let jump = |start, target| Block {
        start,
        stmts: vec![Stmt::branch(target)],
    };
    let mut blocks: Vec<Block> = (0..20).map(|start| jump(start, start + 1)).collect();
    blocks.extend([
        jump(20, 40),
        jump(29, 31),
        jump(30, 31),
        jump(31, 32),
        jump(32, 30),
    ]);
    blocks.push(Block {
        start: 40,
        stmts: Vec::new(),
    });
    blocks.push(Block {
        start: 50,
        stmts: vec![Stmt::jump(Expr::reg(0, 64))],
    });
    let ends = super::JumpEnds::new(&blocks, &super::index(&blocks));
    for (start, end) in [
        (0, 50),
        (19, 50),
        (40, 50),
        (50, 50),
        (29, 31),
        (30, 30),
        (31, 31),
        (32, 32),
        (99, 99),
    ] {
        assert_eq!(ends.of(start), end);
    }
}

#[test]
fn an_open_graph_leads_from_a_jump_through_one_block_to_every_other() {
    let blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt::branch(16)],
        },
        Block {
            start: 8,
            stmts: vec![Stmt::ret(Expr::number(0))],
        },
        Block {
            start: 16,
            stmts: vec![Stmt::jump(Expr::reg(1, 64))],
        },
    ];
    let cfg = Cfg::open(&blocks, &[]);
    assert_eq!(cfg.anywhere, Some(3));
    let lists = |edges: &super::Lists<usize>| edges.iter().map(<[_]>::to_vec).collect::<Vec<_>>();
    assert_eq!(
        lists(&cfg.successors),
        [vec![2], vec![], vec![3], vec![0, 1, 2]]
    );
    assert_eq!(
        lists(&cfg.predecessors),
        [vec![3], vec![3], vec![0, 3], vec![2]]
    );

    // An unwinding call leaves before what follows it has run.
    let call = Stmt::unsupported("may unwind").with_origin(Some(0));
    let blocks = [Block {
        start: 0,
        stmts: vec![call, Stmt::ret(Expr::number(0))],
    }];
    let cfg = Cfg::open(&blocks, &[(0x100, vec![(0, 4)])]);
    assert_eq!(
        cfg.unwinds[0],
        [super::Unwind {
            position: 0,
            pad: 1
        }]
    );
    assert!(cfg.unwinds[1].is_empty());
    assert!(cfg.branches(0).is_empty());
}

#[test]
fn an_open_graph_grows_with_the_jumps_and_not_with_their_square() {
    let blocks: Vec<Block> = (0..100)
        .map(|start| Block {
            start,
            stmts: vec![Stmt::jump(Expr::reg(1, 64))],
        })
        .collect();
    let cfg = Cfg::open(&blocks, &[]);
    assert_eq!(cfg.successors.items().len(), 200);
    assert!(cfg.reached().iter().all(|reached| *reached));
}

#[test]
fn a_return_reads_a_stack_pointer_that_is_not_back() {
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let raised = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(16));
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt::assign(RegRef::new(sp, 64), raised),
            Stmt::ret(Expr::number(0)),
        ],
    );
    let read =
        |ir: &FunctionIr| super::Liveness::of(ir).read_after(0, &ir.code.blocks[0].stmts, 1, sp);
    assert!(!read(&ir));
    assert!(crate::ir::frame::returns_moved(&ir));
    ir.frame.returns_moved = true;
    assert!(read(&ir));
    let assigns = |stmt: &Stmt| matches!(stmt.kind, StmtKind::Assign { .. });
    assert!(super::unneeded(&ir, assigns).is_empty());
}
