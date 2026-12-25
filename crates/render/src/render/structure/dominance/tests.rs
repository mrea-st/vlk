use super::{laid_out, structure};
use crate::render::structure::Node;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Block, Call, CallOutput, Cond, Expr, FunctionIr, RegRef, Stmt, StmtKind};

fn cleanup_joins() -> FunctionIr {
    let branch = |target| Stmt::branch(target);
    let cleanup = |value| {
        let mut statements: Vec<Stmt> = (0..8)
            .map(|offset| {
                Stmt::store(
                    Expr::bin(BinOp::Add, Expr::reg(1, 64), Expr::number(offset * 8)),
                    Expr::number(value + offset),
                    8,
                )
            })
            .collect();
        statements.push(branch(60));
        statements
    };
    let mut ir = function(vec![
        (0, vec![brif(40)]),
        (10, vec![branch(60)]),
        (20, vec![branch(40)]),
        (30, vec![branch(60)]),
        (40, cleanup(100)),
        (60, vec![ret()]),
    ]);
    ir.code.landing_pads = vec![(20, vec![(0, 10)]), (30, vec![(10, 20)])];
    ir
}

#[test]
fn normal_cleanup_precedes_handlers_and_shared_tails_follow_predecessors() {
    let ir = cleanup_joins();
    let nodes = laid_out(&ir).0;
    let labels: Vec<u64> = nodes
        .iter()
        .filter_map(|node| match node {
            Node::Label(address) => Some(*address),
            _ => None,
        })
        .collect();
    assert_eq!(labels, [0, 60, 20, 30]);
    // The way through the function has none; each of the two landing pads takes one to join it.
    assert_eq!(gotos(&nodes), 2, "{nodes:#?}");
}

#[test]
fn cleanup_layout_preserves_each_entry_and_memory() {
    use crate::render::structure::equivalence::assert_same_runs;
    use crate::render::structure::lower;

    let ir = cleanup_joins();
    let nodes = laid_out(&ir).0;
    let lowered = lower::lower(&ir, &nodes);
    for entry in [0, 20, 30, 40, 60] {
        let start = Block {
            start: 1000,
            stmts: vec![Stmt::branch(entry)],
        };
        let mut before = ir.clone();
        before.code.blocks.insert(0, start.clone());
        let mut after = lowered.clone();
        after.code.blocks.insert(0, start);
        assert_same_runs(
            &format!("entry {entry}"),
            &before,
            &after,
            &[(1, &[0x1000]), (6, &[0x1000, 0x2000])],
        );
    }
}

fn function(blocks: Vec<(u64, Vec<Stmt>)>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
    ir.code.blocks = blocks
        .into_iter()
        .map(|(start, stmts)| Block { start, stmts })
        .collect();
    ir
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::assign(RegRef { index, width: 64 }, value)
}

fn brif(target: u64) -> Stmt {
    Stmt::brif(Cond::Ne, Expr::reg(1, 64), Expr::reg(6, 64), target)
}

fn ret() -> Stmt {
    Stmt::ret(Expr::reg(0, 64))
}

fn count(nodes: &[Node], matches: &dyn Fn(&Node) -> bool) -> usize {
    let mut found = 0;
    crate::render::structure::node::for_each(nodes, &mut |node| {
        found += usize::from(matches(node));
    });
    found
}

fn gotos(nodes: &[Node]) -> usize {
    count(nodes, &|node| {
        matches!(
            node,
            Node::Stmt(Stmt {
                kind: StmtKind::Br { .. },
                ..
            })
        )
    })
}

#[test]
fn a_loop_entered_at_its_test_is_a_while() {
    // rcx = 0; goto test; body: rcx += 1; test: if (rcx != rsi) goto body; return
    let ir = function(vec![
        (0x0, vec![assign(1, Expr::number(0)), Stmt::branch(0x20)]),
        (
            0x10,
            vec![assign(
                1,
                Expr::bin(BinOp::Add, Expr::reg(1, 64), Expr::number(1)),
            )],
        ),
        (0x20, vec![brif(0x10)]),
        (0x30, vec![ret()]),
    ]);
    let nodes = structure(&ir).0;
    assert_eq!(
        count(&nodes, &|node| matches!(node, Node::While { .. })),
        1,
        "{nodes:#?}"
    );
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn a_block_entered_past_its_dominator_keeps_its_code() {
    // A loop entered both at its body (from 0x20) and at its test (from
    // 0x40): the test's one forward edge comes from 0x40, which does not
    // dominate it, so no branch inlines it.
    let ir = function(vec![
        (0x0, vec![brif(0x40)]),
        (0x20, vec![Stmt::branch(0x60)]),
        (0x40, vec![assign(0, Expr::number(2)), Stmt::branch(0x70)]),
        (0x60, vec![assign(0, Expr::number(1))]),
        (0x70, vec![brif(0x60)]),
        (0x80, vec![ret()]),
    ]);
    let nodes = structure(&ir).0;
    assert_eq!(
        count(&nodes, &|node| matches!(
            node,
            Node::Stmt(Stmt {
                kind: StmtKind::Ret { .. },
                ..
            })
        )),
        1,
        "the return stays:\n{nodes:#?}"
    );
}

#[test]
fn a_shared_return_reads_in_place() {
    // if (..) goto out; r0 = 1; out: return r0
    let ir = function(vec![
        (0x0, vec![brif(0x20)]),
        (0x10, vec![assign(0, Expr::number(1))]),
        (0x20, vec![ret()]),
    ]);
    let nodes = structure(&ir).0;
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn switch_values_sharing_a_case_enter_it_once() {
    // switch (r1) { case 0, 1: r0 = 1; } return r0
    let ir = function(vec![
        (
            0x0,
            vec![Stmt {
                at: None,
                kind: StmtKind::Switch {
                    width: 64,
                    index: Expr::reg(1, 64),
                    cases: vec![(0, 0x10), (1, 0x10)],
                    default: Some(0x20),
                    open: false,
                },
            }],
        ),
        (0x10, vec![assign(0, Expr::number(1)), Stmt::branch(0x20)]),
        (0x20, vec![ret()]),
    ]);
    let nodes = structure(&ir).0;
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn an_inner_loop_ending_its_outer_body_leaves_to_it_by_break() {
    // for (;;) { if (r1 == r6) return; for (;;) { r2 += 1;
    //   if (r2 == r6) continue outer; if (r1 != r6) return; } }
    let ir = function(vec![
        (0x0, vec![assign(1, Expr::number(0))]),
        (
            0x10,
            vec![Stmt::brif(
                Cond::Eq,
                Expr::reg(1, 64),
                Expr::reg(6, 64),
                0x60,
            )],
        ),
        (
            0x20,
            vec![
                assign(2, Expr::bin(BinOp::Add, Expr::reg(2, 64), Expr::number(1))),
                Stmt::brif(Cond::Ne, Expr::reg(2, 64), Expr::reg(6, 64), 0x40),
            ],
        ),
        (0x30, vec![Stmt::branch(0x10)]),
        (0x40, vec![brif(0x20)]),
        (0x50, vec![ret()]),
        (0x60, vec![ret()]),
    ]);
    let nodes = crate::render::structure::structure_best(&ir);
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn a_switch_whose_arms_all_leave_its_loop_breaks_twice() {
    // for (;;) { r2 += 1; if (r2 == r6) continue;
    //   switch (r1) { case 0: r0 = 1; goto out; case 1: r0 = 2; goto out;
    //   case 2: continue; default: return; } }
    // out: a tail too long to copy.
    let tail: Vec<Stmt> = (0..8)
        .map(|offset| {
            Stmt::store(
                Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(offset * 8)),
                Expr::reg(0, 64),
                8,
            )
        })
        .chain(std::iter::once(ret()))
        .collect();
    let ir = function(vec![
        (0x0, vec![assign(2, Expr::number(0))]),
        (
            0x10,
            vec![
                assign(2, Expr::bin(BinOp::Add, Expr::reg(2, 64), Expr::number(1))),
                Stmt::brif(Cond::Eq, Expr::reg(2, 64), Expr::reg(6, 64), 0x10),
            ],
        ),
        (
            0x20,
            vec![Stmt {
                at: None,
                kind: StmtKind::Switch {
                    width: 64,
                    index: Expr::reg(1, 64),
                    cases: vec![(0, 0x30), (1, 0x40), (2, 0x10)],
                    default: Some(0x50),
                    open: false,
                },
            }],
        ),
        (0x30, vec![assign(0, Expr::number(1)), Stmt::branch(0x60)]),
        (0x40, vec![assign(0, Expr::number(2)), Stmt::branch(0x60)]),
        (0x50, vec![ret()]),
        (0x60, tail),
    ]);
    let nodes = crate::render::structure::structure_best(&ir);
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn a_loop_exit_sent_past_a_test_it_decided_meets_the_others_there() {
    // r4 = 0; if (r5 != r6) do { r4 += 1; if (r7 == r6) break; } while (r1 != r4);
    // if (r4 != r1) { ...; return; } then a tail too long to copy, which
    // the loop's end jumps to straight, knowing r4 == r1.
    let tail = |count: u64| -> Vec<Stmt> {
        (0..count)
            .map(|offset| {
                Stmt::store(
                    Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(offset * 8)),
                    Expr::reg(0, 64),
                    8,
                )
            })
            .chain(std::iter::once(ret()))
            .collect()
    };
    let test = |cond: Cond, lhs: u16, rhs: u16, target: u64| {
        Stmt::brif(cond, Expr::reg(lhs, 64), Expr::reg(rhs, 64), target)
    };
    let ir = function(vec![
        (
            0x0,
            vec![assign(4, Expr::number(0)), test(Cond::Eq, 5, 6, 0x50)],
        ),
        (
            0x10,
            vec![
                assign(4, Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(1))),
                test(Cond::Eq, 7, 6, 0x50),
            ],
        ),
        (
            0x18,
            vec![assign(8, Expr::reg(4, 64)), test(Cond::Ne, 1, 4, 0x10)],
        ),
        (0x20, vec![Stmt::branch(0x60)]),
        (0x50, vec![test(Cond::Eq, 4, 1, 0x60)]),
        (0x58, tail(7)),
        (0x60, tail(8)),
    ]);
    let nodes = crate::render::structure::structure_best(&ir);
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn a_test_that_completes_another_joins_it() {
    // if (r1 != r6 && r2 != r6) r0 = 1; else { r2 = ... = r6 = 2; }
    // then a tail too long to copy.
    let stores: Vec<Stmt> = (0..8)
        .map(|offset| {
            Stmt::store(
                Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(offset * 8)),
                Expr::reg(0, 64),
                8,
            )
        })
        .chain(std::iter::once(ret()))
        .collect();
    let fails = |lhs: u16| Stmt::brif(Cond::Eq, Expr::reg(lhs, 64), Expr::reg(6, 64), 0x30);
    let ir = function(vec![
        (0x0, vec![fails(1)]),
        (0x10, vec![fails(2)]),
        (0x20, vec![assign(0, Expr::number(1)), Stmt::branch(0x40)]),
        (
            0x30,
            (2..7).map(|index| assign(index, Expr::number(2))).collect(),
        ),
        (0x40, stores),
    ]);
    let nodes = crate::render::structure::structure_best(&ir);
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

/// `if (r5 != r6) do { r4 += 1; if (r7 == r6) goto out; } while (r1 != r4); r8 = r4;`
/// then `out:` and a tail too long to copy; `exit` is the code the latch's test leaves to.
fn loop_leaving_to_its_dominator_join(exit: Vec<Stmt>) -> FunctionIr {
    let test = |cond: Cond, lhs: u16, rhs: u16, target: u64| {
        Stmt::brif(cond, Expr::reg(lhs, 64), Expr::reg(rhs, 64), target)
    };
    let tail: Vec<Stmt> = (0..8)
        .map(|offset| {
            Stmt::store(
                Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(offset * 8)),
                Expr::reg(8, 64),
                8,
            )
        })
        .chain(std::iter::once(ret()))
        .collect();
    function(vec![
        (0x0, vec![test(Cond::Eq, 5, 6, 0x50)]),
        (
            0x10,
            vec![
                assign(4, Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(1))),
                test(Cond::Eq, 7, 6, 0x50),
            ],
        ),
        (0x18, vec![test(Cond::Ne, 1, 4, 0x10)]),
        (0x20, exit),
        (0x50, tail),
    ])
}

#[test]
fn a_loop_exit_breaks_to_a_join_the_code_before_the_loop_dominates() {
    let ir = loop_leaving_to_its_dominator_join(vec![assign(8, Expr::reg(4, 64))]);
    // The latch's exit is the one block the loop leaves to that it dominates; the other
    // place it leaves to still makes two, so that exit's code sits at its branch.
    let graph = super::Graph::new(&ir);
    let exit = ir.code.blocks.iter().position(|block| block.start == 0x20);
    assert_eq!(graph.placed, exit.into_iter().collect(),);
    let nodes = crate::render::structure::structure_best(&ir);
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn a_loop_leaving_to_one_place_keeps_its_exit_after_it() {
    // Without the jump out of the body, the latch's exit is the only place left to.
    let mut ir = loop_leaving_to_its_dominator_join(vec![assign(8, Expr::reg(4, 64))]);
    ir.code.blocks[1].stmts.pop();
    let graph = super::Graph::new(&ir);
    assert!(graph.placed.is_empty());
    // An exit that is itself a join stays where its paths meet.
    let mut joined =
        loop_leaving_to_its_dominator_join(vec![assign(8, Expr::reg(4, 64)), Stmt::branch(0x50)]);
    joined.code.blocks[0].stmts[0] = Stmt::brif(Cond::Eq, Expr::reg(5, 64), Expr::reg(6, 64), 0x20);
    let graph = super::Graph::new(&joined);
    assert!(graph.placed.is_empty());
}

/// Small numbers that look random and are the same on every run.
struct Numbers(u64);

impl Numbers {
    fn below(&mut self, limit: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) % limit
    }
}

/// Blocks that each add their number to a trace and take the next bits of `r1` for where to
/// go on.
fn generated(numbers: &mut Numbers) -> FunctionIr {
    let count = 3 + numbers.below(9);
    let blocks = (0..count).map(|block| {
        let trace = Expr::bin(BinOp::Mul, Expr::reg(0, 64), Expr::number(31));
        let mut stmts = Vec::new();
        for _ in 0..numbers.below(4) {
            stmts.push(assign(
                0,
                Expr::bin(BinOp::Add, trace.clone(), Expr::number(block + 1)),
            ));
        }
        let bits = || Expr::bin(BinOp::And, Expr::reg(2, 64), Expr::number(3));
        stmts.push(assign(2, Expr::reg(1, 64)));
        stmts.push(assign(
            1,
            Expr::bin(BinOp::Shr, Expr::reg(1, 64), Expr::number(2)),
        ));
        let mut target = || numbers.below(count) * 16;
        let one = target();
        let other = target();
        match if block + 1 == count { 0 } else { target() % 11 } {
            0 | 1 => stmts.push(ret()),
            2 | 3 => stmts.push(Stmt::branch(one)),
            4 => stmts.push(Stmt {
                at: None,
                kind: StmtKind::Switch {
                    width: 64,
                    index: bits(),
                    cases: vec![(0, one), (1, other), (2, target())],
                    default: Some(target()),
                    open: false,
                },
            }),
            5 => {}
            6 | 7 => {
                stmts.clear();
                stmts.push(Stmt::brif(
                    Cond::Eq,
                    Expr::reg(2, 64),
                    Expr::number(one / 16),
                    other,
                ));
            }
            _ => stmts.push(Stmt::brif(
                Cond::Ne,
                bits(),
                Expr::number(one / 16 % 4),
                other,
            )),
        }
        (block * 16, stmts)
    });
    function(blocks.collect())
}

#[test]
fn structured_code_runs_as_its_blocks_do() {
    use vlk_eval::eval;

    let mut numbers = Numbers(7);
    let mut compared = 0;
    for case in 0..2000 {
        let ir = generated(&mut numbers);
        let nodes = crate::render::structure::structure_best(&ir);
        let lowered = crate::render::structure::lower::lower(&ir, &nodes);
        for path in 0..6 {
            let registers = [
                (0, 0),
                (1, numbers.below(1 << 30) << 30 | numbers.below(1 << 30)),
                (2, path),
            ];
            let setup = eval::Setup {
                seed: 1,
                convention: eval::Convention {
                    arguments: &[0, 1, 2],
                    clobbered: &[],
                },
                registers: &registers,
                memory: &[],
                step_limit: 2000,
            };
            let expected = eval::run(&ir, &setup);
            if matches!(expected, eval::Outcome::Unknown(_)) {
                continue;
            }
            compared += 1;
            assert_eq!(
                eval::run(&lowered, &setup),
                expected,
                "case {case} {registers:?}\n{ir:#?}\n{nodes:#?}"
            );
        }
    }
    assert!(compared > 4000, "{compared} runs ended");
}

#[test]
fn code_of_any_depth_nests_no_deeper_than_a_compiler_takes() {
    use crate::render::structure::node::height;

    let mut numbers = Numbers(3);
    let count = 6000_u64;
    // Each test skips a different distance ahead, or goes back to where a loop starts.
    let mut blocks: Vec<(u64, Vec<Stmt>)> = (0..count)
        .map(|block| {
            let target = if block % 40 == 39 {
                block - 39 + numbers.below(3)
            } else {
                (block + 2 + numbers.below(300)).min(count)
            };
            (
                block * 16,
                vec![assign(0, Expr::number(block)), brif(target * 16)],
            )
        })
        .collect();
    blocks.push((count * 16, vec![ret()]));
    let nested: Vec<(u64, Vec<Stmt>)> = (0..count)
        .map(|block| {
            // Every other test starts a loop that a later one closes.
            let target = if block < count / 2 {
                block + 1
            } else {
                count - 1 - block
            };
            (
                block * 16,
                vec![assign(0, Expr::number(block)), brif(target * 16)],
            )
        })
        .chain([(count * 16, vec![ret()])])
        .collect();
    for blocks in [blocks, nested] {
        let nodes = crate::render::structure::structure_best(&function(blocks));
        assert!(height(&nodes) <= 127, "{}", height(&nodes));
    }
}

/// Two tests that go to one short store, the first on flags when `flags`, at `base`.
fn shared_store(base: u64, flags: bool) -> FunctionIr {
    let store = Stmt::store(Expr::reg(7, 64), Expr::number(1), 8);
    let shared = base + 32;
    let first = if flags {
        Stmt::branch_on_flags(Cond::Eq, shared)
    } else {
        brif(shared)
    };
    function(vec![
        (base, vec![first]),
        (base + 16, vec![assign(3, Expr::number(2)), brif(shared)]),
        (base + 24, vec![ret()]),
        (shared, vec![store]),
        (base + 40, vec![ret()]),
    ])
}

#[test]
fn every_jump_left_has_its_label() {
    let nodes = crate::render::structure::structure_best(&shared_store(0x1000, true));
    let jumps = crate::render::structure::node::jumps(&nodes);
    assert!(!jumps.is_empty(), "the branch on flags stays: {nodes:#?}");
    for target in jumps.into_keys() {
        let labels = count(
            &nodes,
            &|node| matches!(node, Node::Label(label) if *label == target),
        );
        assert_eq!(labels, 1, "{target:#x}: {nodes:#?}");
    }
}

#[test]
fn code_at_a_high_address_reads_like_any_other() {
    let shape = |base| {
        let nodes = crate::render::structure::structure_best(&shared_store(base, false));
        let size = crate::render::structure::node::size(&nodes);
        (gotos(&nodes), size)
    };
    assert_eq!(shape(0x1000), shape(0xffff_ffff_8100_0000));
    assert_eq!(shape(0x1000), shape(0xf000_0000_0000_0000));
}

/// `trace = trace * 31 + number`, a line that shows which way the code went.
fn mark(number: u64) -> Stmt {
    let before = Expr::bin(BinOp::Mul, Expr::reg(0, 64), Expr::number(31));
    assign(0, Expr::bin(BinOp::Add, before, Expr::number(number)))
}

/// Goes to `target` when bit `bit` of `r1` is set.
fn bit(bit: u64, target: u64) -> Stmt {
    Stmt::brif(
        Cond::Ne,
        Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::number(1 << bit)),
        Expr::number(0),
        target,
    )
}

/// Goes to `target` as long as the count in this register has not run out.
fn again(counter: u16, target: u64) -> [Stmt; 2] {
    let count = Expr::bin(BinOp::Sub, Expr::reg(counter, 64), Expr::number(1));
    let left = Stmt::brif(Cond::Ne, Expr::reg(counter, 64), Expr::number(0), target);
    [assign(counter, count), left]
}

/// Structures the blocks, checks that every path does what it did, and gives the tree.
fn read(name: &str, blocks: Vec<(u64, Vec<Stmt>)>) -> Vec<Node> {
    use crate::render::structure::{equivalence::assert_same_runs, lower, structure_best};

    let ir = function(blocks);
    let nodes = structure_best(&ir);
    let bits: Vec<u64> = (0..32).collect();
    assert_same_runs(
        name,
        &ir,
        &lower::lower(&ir, &nodes),
        &[(0, &[0]), (1, &bits), (2, &[1, 2, 3]), (6, &[0, 1])],
    );
    nodes
}

#[test]
fn a_loop_entered_at_two_blocks_starts_at_one() {
    // The first test may skip the first half of the loop.
    let nodes = read(
        "two entries",
        vec![
            (0x00, vec![bit(0, 0x20)]),
            (0x10, vec![mark(1), mark(2), mark(3), Stmt::branch(0x20)]),
            (0x20, vec![mark(4), bit(1, 0x40)]),
            (0x30, [mark(5)].into_iter().chain(again(2, 0x10)).collect()),
            (0x40, vec![ret()]),
        ],
    );
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn an_inner_loop_that_leaves_the_outer_one_too_is_one_loop_with_it() {
    let nodes = read(
        "one start",
        vec![
            (0x00, vec![mark(1), bit(2, 0x60)]),
            (0x10, vec![assign(3, Expr::number(2))]),
            (0x20, vec![mark(2), bit(0, 0x60)]),
            (0x30, again(3, 0x20).into()),
            (0x40, [mark(3)].into_iter().chain(again(2, 0x10)).collect()),
            (0x50, vec![mark(4)]),
            (0x60, (5..20).map(mark).chain([ret()]).collect()),
        ],
    );
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn a_line_some_ways_pass_by_is_made_again_for_the_others() {
    let nodes = read(
        "own lines",
        vec![
            (0x00, vec![bit(0, 0x40)]),
            (0x10, vec![mark(1), bit(1, 0x40)]),
            (0x20, vec![mark(2), bit(2, 0x40)]),
            (0x30, vec![mark(3), Stmt::branch(0x50)]),
            (0x40, vec![mark(4)]),
            (0x50, (5..20).map(mark).chain([ret()]).collect()),
        ],
    );
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn ways_out_that_cross_leave_by_code_of_their_own() {
    let nodes = read(
        "crossing",
        vec![
            (0x00, vec![bit(0, 0x20)]),
            (0x10, vec![mark(1), bit(1, 0x40)]),
            (0x18, vec![Stmt::branch(0x30)]),
            (0x20, vec![mark(2), bit(2, 0x40)]),
            (0x30, vec![mark(3), mark(4), ret()]),
            (0x40, (5..20).map(mark).chain([ret()]).collect()),
        ],
    );
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn a_test_made_before_a_loop_and_in_it_is_where_the_loop_starts() {
    let nodes = read(
        "test at the start",
        vec![
            (0x00, vec![mark(1), bit(0, 0x30)]),
            (0x10, vec![mark(2), bit(1, 0x30)]),
            (
                0x20,
                (3..15).map(mark).chain([Stmt::branch(0x40)]).collect(),
            ),
            (0x30, (15..27).map(mark).collect()),
            (0x40, vec![mark(27)]),
            (0x50, again(2, 0x70).into()),
            (0x60, vec![ret()]),
            (0x70, vec![mark(28), bit(0, 0x30)]),
            (0x80, vec![Stmt::branch(0x10)]),
        ],
    );
    assert!(gotos(&nodes) <= 1, "{nodes:#?}");
}

#[test]
fn a_short_end_that_branches_of_a_loop_share_does_not_follow_it() {
    let nodes = read(
        "short end",
        vec![
            (0x00, vec![mark(1), bit(4, 0x50)]),
            (0x10, vec![mark(2), bit(0, 0x60)]),
            (0x20, vec![mark(3), bit(1, 0x60)]),
            (0x30, again(2, 0x10).into()),
            (0x40, vec![mark(4), Stmt::branch(0x70)]),
            (0x50, vec![mark(5), Stmt::branch(0x70)]),
            (
                0x60,
                vec![
                    Stmt::store(Expr::reg(6, 64), Expr::number(1), 8),
                    Stmt::trap(),
                ],
            ),
            (0x70, (6..20).map(mark).chain([ret()]).collect()),
        ],
    );
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn an_edge_doubled_by_a_branch_to_the_next_block_is_one() {
    let nodes = read(
        "doubled",
        vec![
            (0x00, vec![mark(1), bit(0, 0x10)]),
            (0x10, vec![mark(2), ret()]),
        ],
    );
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn lines_that_cases_share_in_a_row_are_made_again_for_every_way() {
    // 0x30 goes on to 0x40, which other ways enter too.
    let nodes = read(
        "steps in a row",
        vec![
            (0x00, vec![bit(0, 0x20)]),
            (0x08, vec![bit(1, 0x30)]),
            (0x10, vec![mark(1), bit(2, 0x40)]),
            (0x18, vec![mark(2), Stmt::branch(0x50)]),
            (0x20, vec![mark(3), bit(3, 0x30)]),
            (0x28, vec![mark(4), Stmt::branch(0x40)]),
            (0x30, vec![mark(5)]),
            (0x40, vec![mark(6)]),
            (0x50, (7..20).map(mark).chain([ret()]).collect()),
        ],
    );
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn a_return_two_ways_out_of_a_loop_share_leaves_the_way_on_to_a_break() {
    // 0x50 follows the loop and is entered from before it as well.
    let nodes = read(
        "shared return",
        vec![
            (0x00, vec![bit(0, 0x50)]),
            (0x10, vec![mark(1), bit(1, 0x40)]),
            (0x20, vec![mark(2), bit(2, 0x50)]),
            (0x30, vec![mark(3), bit(3, 0x40)]),
            (0x38, again(2, 0x10).to_vec()),
            (0x3c, vec![Stmt::branch(0x50)]),
            (0x40, vec![ret()]),
            (0x50, (7..20).map(mark).chain([ret()]).collect()),
        ],
    );
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn a_test_before_a_loop_and_at_its_end_is_where_the_loop_starts() {
    // Both tests choose between 0x20 and 0x30, which are in the loop.
    let nodes = read(
        "test at both ends",
        vec![
            (0x00, vec![bit(0, 0x30)]),
            (0x20, vec![mark(1), mark(2), mark(3), mark(4), bit(1, 0x60)]),
            (0x28, (20..30).map(mark).collect()),
            (0x30, vec![mark(5), bit(2, 0x60)]),
            (0x38, again(2, 0x50).to_vec()),
            (0x40, vec![Stmt::branch(0x60)]),
            (0x50, vec![mark(6), bit(0, 0x30)]),
            (0x58, vec![Stmt::branch(0x20)]),
            (0x60, (7..20).map(mark).chain([ret()]).collect()),
        ],
    );
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn an_exit_the_cases_of_a_switch_share_stands_behind_it_in_the_loop() {
    let dispatch = Stmt {
        at: None,
        kind: StmtKind::Switch {
            width: 64,
            index: Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::number(3)),
            cases: vec![(0, 0x20), (1, 0x30), (2, 0x40)],
            default: Some(0x50),
            open: false,
        },
    };
    let nodes = read(
        "exit of the cases",
        vec![
            (0x00, vec![mark(1)]),
            (0x10, vec![mark(2), dispatch]),
            (0x20, vec![mark(3), bit(2, 0x60)]),
            (0x28, again(2, 0x10).to_vec()),
            (0x2c, vec![Stmt::branch(0x60)]),
            (0x30, vec![mark(4), bit(3, 0x60)]),
            (0x38, again(2, 0x10).to_vec()),
            (0x3c, vec![Stmt::branch(0x60)]),
            (0x40, vec![mark(5), bit(4, 0x60)]),
            (0x48, again(2, 0x10).to_vec()),
            (0x4c, vec![Stmt::branch(0x60)]),
            (0x50, vec![mark(6), Stmt::branch(0x60)]),
            (0x60, (7..27).map(mark).chain([ret()]).collect()),
        ],
    );
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn a_loop_entered_at_its_test_and_past_it_repeats_the_test() {
    let left = Stmt::brif(Cond::Ne, Expr::reg(2, 64), Expr::number(0), 0x20);
    let count = Expr::bin(BinOp::Sub, Expr::reg(2, 64), Expr::number(1));
    let nodes = read(
        "test or body",
        vec![
            (0x00, vec![bit(0, 0x20)]),
            (
                0x10,
                (7..27).map(mark).chain([Stmt::branch(0x30)]).collect(),
            ),
            (0x20, vec![mark(1), assign(2, count)]),
            (0x30, vec![left]),
            (0x40, vec![ret()]),
        ],
    );
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn a_variable_set_on_every_way_to_its_return_is_returned_there() {
    let result = vlk_ir::ir::VARIABLE_BASE;
    let set = |value| assign(result, value);
    let last = Expr::bin(BinOp::And, Expr::reg(2, 64), Expr::number(1));
    let nodes = read(
        "own values",
        vec![
            (0x00, vec![set(Expr::number(1)), bit(0, 0x20)]),
            (0x10, vec![set(last)]),
            (0x20, vec![Stmt::ret(Expr::reg(result, 64))]),
        ],
    );
    let one = |node: &Node| matches!(node, Node::Stmt(stmt) if *stmt == Stmt::ret(Expr::number(1)));
    assert_eq!(count(&nodes, &one), 1, "{nodes:#?}");
}

#[test]
fn a_variable_a_call_sets_on_one_way_to_its_return_is_returned_on_the_others() {
    let result = vlk_ir::ir::VARIABLE_BASE;
    let convention = vlk_types::types::Convention::SysV;
    let call = Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x1000),
            outputs: vec![CallOutput {
                register: 0,
                dest: RegRef {
                    index: result,
                    width: 64,
                },
            }],
            ..Call::new(vlk_types::types::CallKind::Invoke, convention)
        }),
    };
    let nodes = read(
        "own values of calls",
        vec![
            (0x00, vec![assign(result, Expr::number(1)), bit(0, 0x20)]),
            (0x10, vec![call, mark(1)]),
            (0x20, vec![Stmt::ret(Expr::reg(result, 64))]),
        ],
    );
    let one = |node: &Node| matches!(node, Node::Stmt(stmt) if *stmt == Stmt::ret(Expr::number(1)));
    assert_eq!(count(&nodes, &one), 1, "{nodes:#?}");
}

#[test]
fn cases_return_their_values_where_the_default_is_shared_with_the_range_check() {
    let result = vlk_ir::ir::VARIABLE_BASE;
    let set = |value| assign(result, Expr::number(value));
    let dispatch = Stmt {
        at: None,
        kind: StmtKind::Switch {
            width: 64,
            index: Expr::reg(1, 64),
            cases: vec![(0, 0x10), (1, 0x20)],
            default: Some(0x30),
            open: false,
        },
    };
    let nodes = read(
        "values of cases",
        vec![
            (0x00, vec![mark(1), bit(4, 0x30)]),
            (0x08, vec![dispatch]),
            (0x10, vec![set(7), Stmt::branch(0x40)]),
            (0x20, vec![set(11), Stmt::branch(0x40)]),
            (0x30, vec![set(0)]),
            (0x40, vec![Stmt::ret(Expr::reg(result, 64))]),
        ],
    );
    for value in [7, 11] {
        let own = |node: &Node| matches!(node, Node::Stmt(stmt) if *stmt == Stmt::ret(Expr::number(value)));
        assert_eq!(count(&nodes, &own), 1, "{nodes:#?}");
    }
}

#[test]
fn a_way_returns_its_own_value_though_others_do_not() {
    let result = vlk_ir::ir::VARIABLE_BASE;
    let set = |value| assign(result, Expr::number(value));
    let low = Expr::bin(BinOp::And, Expr::reg(result, 64), Expr::number(0xff));
    for (name, value) in [("whole", Expr::reg(result, 64)), ("low bits", low)] {
        let nodes = read(
            name,
            vec![
                (0x00, vec![assign(result, Expr::reg(2, 64)), bit(0, 0x20)]),
                (0x08, vec![mark(1), bit(1, 0x30)]),
                (0x10, vec![mark(2), bit(2, 0x30)]),
                (0x18, vec![mark(3), Stmt::branch(0x20)]),
                (0x20, vec![mark(4), set(7), Stmt::branch(0x40)]),
                (0x30, vec![mark(5)]),
                (0x40, vec![Stmt::ret(value)]),
            ],
        );
        let sets = |node: &Node| {
            matches!(node, Node::Stmt(Stmt { kind: StmtKind::Assign { dest, .. }, .. })
                if dest.index == result)
        };
        assert_eq!(count(&nodes, &sets), 1, "{name}: {nodes:#?}");
    }
}

#[test]
fn a_variable_a_loop_computes_is_returned_once_behind_it() {
    let result = vlk_ir::ir::VARIABLE_BASE;
    let more = Expr::bin(BinOp::Add, Expr::reg(result, 64), Expr::reg(2, 64));
    let none = Stmt::brif(Cond::Eq, Expr::reg(2, 64), Expr::number(0), 0x30);
    let nodes = read(
        "value of a loop",
        vec![
            (0x00, vec![assign(result, Expr::number(0)), none]),
            (
                0x20,
                [vec![assign(result, more)], again(2, 0x20).to_vec()].concat(),
            ),
            (0x30, vec![Stmt::ret(Expr::reg(result, 64))]),
        ],
    );
    let returns = |node: &Node| {
        matches!(
            node,
            Node::Stmt(Stmt {
                kind: StmtKind::Ret { .. },
                ..
            })
        )
    };
    assert_eq!(count(&nodes, &returns), 1, "{nodes:#?}");
}

#[test]
fn the_exit_that_cases_share_through_a_short_tail_is_said_once() {
    let dispatch = Stmt {
        at: None,
        kind: StmtKind::Switch {
            width: 64,
            index: Expr::reg(1, 64),
            cases: vec![(0, 0x10), (1, 0x20)],
            default: Some(0x40),
            open: false,
        },
    };
    let set = |value| assign(0, Expr::number(value));
    for long in [4, 8] {
        let nodes = read(
            "short tail before the exit",
            vec![
                (0x00, vec![set(5), dispatch.clone()]),
                (0x10, vec![set(7), Stmt::branch(0x30)]),
                (0x20, vec![set(11), Stmt::branch(0x30)]),
                (0x30, vec![mark(5), Stmt::branch(0x40)]),
                (0x40, (11..11 + long).map(mark).chain([ret()]).collect()),
            ],
        );
        let last = |node: &Node| matches!(node, Node::Stmt(stmt) if *stmt == mark(10 + long));
        assert_eq!(count(&nodes, &last), 1, "{nodes:#?}");
        assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
    }
}

#[test]
fn code_one_way_falls_into_goes_there_though_it_is_jumped_to() {
    let long = |from: u64| (from..from + 10).map(mark);
    let nodes = read(
        "other arm",
        vec![
            (0x00, vec![bit(0, 0x80)]),
            (0x10, vec![mark(1), bit(1, 0x30)]),
            (0x20, vec![mark(2), bit(2, 0x80)]),
            (0x28, long(30).chain([Stmt::branch(0x40)]).collect()),
            (0x30, long(40).collect()),
            (0x40, long(50).chain([Stmt::branch(0x90)]).collect()),
            (0x80, long(10).collect()),
            (0x90, long(20).chain([ret()]).collect()),
        ],
    );
    assert_eq!(gotos(&nodes), 1, "{nodes:#?}");
}

#[test]
fn a_loop_entered_twice_starts_where_it_leaves() {
    let count = Expr::bin(BinOp::Sub, Expr::reg(2, 64), Expr::number(1));
    let left = |target| Stmt::brif(Cond::Ne, Expr::reg(2, 64), Expr::number(0), target);
    let long = |from: u64| (from..from + 10).map(mark);
    let nodes = read(
        "short body",
        vec![
            (0x00, vec![bit(0, 0x60)]),
            (0x10, vec![mark(1), bit(1, 0x20)]),
            (0x18, long(20).chain([Stmt::branch(0x30)]).collect()),
            (0x20, vec![mark(2), assign(2, count)]),
            (0x30, vec![left(0x20)]),
            (0x40, vec![Stmt::branch(0x70)]),
            (0x60, vec![mark(3)]),
            (0x70, long(40).chain([ret()]).collect()),
        ],
    );
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn a_switch_breaks_to_the_rest_of_its_loop_before_the_exit_of_that() {
    let dispatch = Stmt {
        at: None,
        kind: StmtKind::Switch {
            width: 64,
            index: Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::number(3)),
            cases: vec![(0, 0x20), (1, 0x30), (2, 0x40)],
            default: Some(0x48),
            open: false,
        },
    };
    let long = |from: u64| (from..from + 20).map(mark);
    let nodes = read(
        "rest of the loop",
        vec![
            (0x00, vec![mark(1)]),
            (0x08, vec![mark(2), bit(5, 0x50)]),
            (0x10, vec![mark(3), dispatch]),
            (0x20, vec![mark(4), bit(2, 0x60)]),
            (0x28, vec![mark(5), Stmt::branch(0x50)]),
            (0x30, vec![mark(6), bit(3, 0x60)]),
            (0x38, vec![mark(7), Stmt::branch(0x50)]),
            (0x40, vec![mark(8), Stmt::branch(0x50)]),
            (0x48, vec![mark(9)]),
            (0x50, long(10).chain(again(2, 0x08)).collect()),
            (0x58, vec![ret()]),
            (0x60, long(40).chain([ret()]).collect()),
        ],
    );
    assert_eq!(gotos(&nodes), 2, "{nodes:#?}");
}

#[test]
fn an_arm_that_jumps_past_a_test_it_decided_goes_on_to_that() {
    let equal = |value, target| Stmt::brif(Cond::Ne, Expr::reg(1, 64), Expr::number(value), target);
    let long = |from: u64| (from..from + 10).map(mark);
    let nodes = read(
        "arms past tests",
        vec![
            (0x00, vec![equal(0, 0x20)]),
            (0x10, long(10).chain([Stmt::branch(0x40)]).collect()),
            (0x20, vec![equal(1, 0x40)]),
            (0x30, long(20).chain([Stmt::branch(0x60)]).collect()),
            (0x40, vec![equal(2, 0x60)]),
            (0x50, long(30).collect()),
            (0x60, vec![equal(3, 0x80)]),
            (0x70, long(40).collect()),
            (0x80, long(50).chain([ret()]).collect()),
        ],
    );
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn a_test_copied_to_the_end_of_a_loop_is_made_once() {
    let short = |target| {
        let limit = Expr::load(Expr::reg(1, 64), 8);
        Stmt::brif(Cond::Cc, Expr::reg(6, 64), limit, target)
    };
    let long = |from: u64| (from..from + 10).map(mark);
    let nodes = read(
        "copied test",
        vec![
            (0x00, vec![mark(1), bit(4, 0x80)]),
            (0x08, vec![mark(1), bit(0, 0x17)]),
            (0x0c, vec![mark(6), bit(5, 0x80)]),
            (0x10, vec![mark(2), bit(2, 0x40)]),
            (0x14, again(2, 0x10).to_vec()),
            (0x16, vec![Stmt::branch(0x28)]),
            (0x17, vec![mark(7), bit(6, 0x80)]),
            (0x18, vec![mark(3), bit(3, 0x40)]),
            (0x20, again(2, 0x18).to_vec()),
            (0x28, vec![assign(6, Expr::number(3)), short(0x80)]),
            (0x30, vec![Stmt::branch(0x50)]),
            (0x40, vec![short(0x80)]),
            (0x50, long(20).chain([Stmt::branch(0x90)]).collect()),
            (0x80, long(30).collect()),
            (0x90, long(40).chain([ret()]).collect()),
        ],
    );
    let test = |node: &Node| {
        matches!(node, Node::If { lhs, rhs, .. }
            if [lhs, rhs].iter().any(|side| **side == Expr::reg(6, 64)))
    };
    assert_eq!(count(&nodes, &test), 1, "{nodes:#?}");
}

#[test]
fn a_case_others_run_into_stays_in_a_switch_whose_ways_all_go_on_outside() {
    let nodes = read(
        "switch in an arm",
        vec![
            (0x00, vec![bit(0, 0x80)]),
            (
                0x10,
                vec![cases(
                    vec![(0, 0x20), (1, 0x30), (2, 0x40), (3, 0x50)],
                    0x90,
                )],
            ),
            (0x20, vec![mark(1), Stmt::branch(0x90)]),
            (0x30, vec![mark(2), Stmt::branch(0x90)]),
            (0x40, vec![mark(3), bit(2, 0x90)]),
            (0x50, vec![mark(4), Stmt::branch(0x90)]),
            (0x80, vec![mark(5)]),
            (0x90, (6..26).map(mark).chain([ret()]).collect()),
        ],
    );
    let shared = |node: &Node| *node == Node::Stmt(mark(4));
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
    assert_eq!(count(&nodes, &shared), 1, "{nodes:#?}");
}

#[test]
fn a_loop_leaves_by_break_whether_its_test_jumps_out_or_past_a_jump() {
    let sum = vlk_ir::ir::VARIABLE_BASE;
    let add = |register| {
        let value = Expr::bin(BinOp::Add, Expr::reg(sum, 64), Expr::reg(register, 64));
        assign(sum, value)
    };
    let nodes = read(
        "sum",
        vec![
            (0x00, vec![assign(sum, Expr::number(0))]),
            (0x10, vec![mark(1), add(1), bit(0, 0x20)]),
            (0x18, vec![Stmt::branch(0x60)]),
            (0x20, vec![mark(2), bit(1, 0x60)]),
            (
                0x28,
                [mark(3), add(0)]
                    .into_iter()
                    .chain(again(2, 0x10))
                    .collect(),
            ),
            (0x60, vec![Stmt::ret(Expr::reg(sum, 64))]),
        ],
    );
    let returns = |node: &Node| {
        matches!(
            node,
            Node::Stmt(Stmt {
                kind: StmtKind::Ret { .. },
                ..
            })
        )
    };
    assert_eq!(count(&nodes, &returns), 1, "{nodes:#?}");
}

#[test]
fn a_first_test_that_ends_shortly_does_not_wait_for_the_last() {
    let value = vlk_ir::ir::VARIABLE_BASE;
    let zero = |target| Stmt::brif(Cond::Eq, Expr::reg(value, 64), Expr::number(0), target);
    let end = |from: u64| [mark(from), Stmt::trap()].to_vec();
    let nodes = read(
        "first and last test",
        vec![
            (0x00, vec![assign(value, Expr::reg(1, 64)), zero(0x40)]),
            (0x10, (10..20).map(mark).chain([bit(3, 0x30)]).collect()),
            (0x20, vec![mark(20), ret()]),
            (0x30, vec![assign(value, Expr::reg(2, 64)), bit(4, 0x50)]),
            (0x38, vec![zero(0x40)]),
            (0x3c, end(30)),
            (0x40, end(40)),
            (0x50, vec![mark(50), ret()]),
        ],
    );
    // The body does not stand in the arm of the first test.
    assert!(
        nodes.iter().any(|node| *node == Node::Stmt(mark(10))),
        "{nodes:#?}"
    );
}

#[test]
fn arms_that_meet_before_shared_lines_have_them_once() {
    let result = vlk_ir::ir::VARIABLE_BASE;
    let set = |value| assign(result, Expr::number(value));
    let arm = |start: u64, line: u64, first: u64| {
        (0..3u64).map(move |way| {
            let at = start + way * 8;
            let code = vec![
                mark(line + way),
                bit(first + way, if way == 0 { 0x80 } else { 0x70 }),
            ];
            (at, code)
        })
    };
    let mut blocks = vec![(0x00, vec![set(1), bit(0, 0x40)])];
    blocks.extend(arm(0x08, 1, 1));
    blocks.push((0x20, vec![mark(4), Stmt::branch(0x70)]));
    blocks.extend(arm(0x40, 5, 4));
    blocks.push((0x58, vec![mark(8)]));
    blocks.push((0x70, vec![mark(9), mark(10), set(0)]));
    blocks.push((0x80, vec![mark(11), Stmt::ret(Expr::reg(result, 64))]));
    let nodes = read("lines shared by arms", blocks);
    let shared = |node: &Node| *node == Node::Stmt(mark(9));
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
    assert_eq!(count(&nodes, &shared), 2, "{nodes:#?}");
}

#[test]
fn the_arm_of_an_equality_stands_first() {
    let nodes = read(
        "equalities",
        vec![
            (
                0x00,
                vec![Stmt::brif(
                    Cond::Ne,
                    Expr::reg(1, 32),
                    Expr::number(0),
                    0x10,
                )],
            ),
            (0x08, vec![mark(1), mark(2), Stmt::branch(0x30)]),
            (
                0x10,
                vec![Stmt::brif(
                    Cond::Ne,
                    Expr::reg(2, 32),
                    Expr::number(1),
                    0x20,
                )],
            ),
            (0x18, vec![mark(3), mark(4), Stmt::branch(0x30)]),
            (0x20, vec![mark(5)]),
            (0x30, vec![mark(6), ret()]),
        ],
    );
    let unequal =
        |node: &Node| matches!(node, Node::If { cond: Cond::Ne, els, .. } if !els.is_empty());
    assert_eq!(count(&nodes, &unequal), 0, "{nodes:#?}");
}

/// Goes on by the low bits of `r1`.
fn cases(cases: Vec<(i64, u64)>, default: u64) -> Stmt {
    Stmt::from(StmtKind::Switch {
        width: 64,
        index: Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::number(3)),
        cases,
        default: Some(default),
        open: false,
    })
}

#[test]
fn a_short_end_is_made_again_rather_than_the_lines_more_cases_share_before_it() {
    let nodes = read(
        "short end after shared lines",
        vec![
            (
                0x00,
                vec![cases(vec![(0, 0x10), (1, 0x20), (2, 0x30)], 0x40)],
            ),
            (0x10, vec![mark(1), bit(2, 0x60)]),
            (0x18, vec![ret()]),
            (0x20, vec![mark(2), bit(3, 0x60)]),
            (0x28, vec![ret()]),
            (0x30, vec![mark(3), bit(4, 0x60)]),
            (0x38, vec![ret()]),
            (0x40, vec![mark(4), mark(5), Stmt::branch(0x70)]),
            (0x60, vec![mark(6), mark(7), Stmt::branch(0x70)]),
            (0x70, vec![mark(8), ret()]),
        ],
    );
    let shared = |node: &Node| matches!(node, Node::Stmt(stmt) if *stmt == mark(6));
    assert_eq!(count(&nodes, &shared), 1, "{nodes:#?}");
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn an_end_of_every_case_is_not_made_again_for_lines_two_ways_share_in_each() {
    let mut blocks = vec![(
        0x00,
        vec![cases(
            vec![(0, 0x100), (1, 0x200), (2, 0x300), (3, 0x400)],
            0x900,
        )],
    )];
    for case in 1..5 {
        let (at, line) = (case * 0x100, case * 10);
        blocks.push((at, vec![mark(line), bit(case, at + 0x20)]));
        blocks.push((at + 0x10, vec![mark(line + 1), bit(case + 4, 0x900)]));
        let shared = (2..5).map(|step| mark(line + step));
        blocks.push((at + 0x20, shared.chain([Stmt::branch(0x900)]).collect()));
    }
    blocks.push((0x900, vec![mark(90), ret()]));
    let nodes = read("end of every case", blocks);
    let end = |node: &Node| *node == Node::Stmt(mark(90));
    assert_eq!(count(&nodes, &end), 1, "{nodes:#?}");
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn early_ends_of_tests_stay_apart_from_the_end_of_the_code_after_them() {
    let set = |value| Stmt::store(Expr::number(0x1000 + value * 8), Expr::number(value), 8);
    let nodes = read(
        "early ends",
        vec![
            (0x00, vec![set(1), bit(1, 0x20)]),
            (0x10, vec![set(2), Stmt::branch(0x80)]),
            (0x20, vec![set(3), bit(2, 0x40)]),
            (0x30, vec![set(4), Stmt::branch(0x80)]),
            (0x40, vec![set(5), bit(3, 0x60)]),
            (0x50, vec![set(6), Stmt::branch(0x80)]),
            (0x60, vec![set(7), set(8), set(9), Stmt::branch(0x90)]),
            (0x80, vec![set(20)]),
            (0x90, vec![ret()]),
        ],
    );
    assert_eq!(super::super::node::height(&nodes), 1, "{nodes:#?}");
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}

#[test]
fn a_case_falls_through_to_the_one_it_goes_on_to() {
    let nodes = read(
        "case after case",
        vec![
            (0x00, vec![cases(vec![(0, 0x20), (1, 0x10)], 0x40)]),
            (0x10, vec![mark(1), bit(2, 0x20)]),
            (0x18, vec![Stmt::branch(0x50)]),
            (0x20, vec![mark(2), mark(3), Stmt::branch(0x50)]),
            (0x40, vec![mark(4)]),
            (0x50, (5..25).map(mark).chain([ret()]).collect()),
        ],
    );
    let shared = |node: &Node| matches!(node, Node::Stmt(stmt) if *stmt == mark(2));
    assert_eq!(count(&nodes, &shared), 1, "{nodes:#?}");
    assert_eq!(gotos(&nodes), 0, "{nodes:#?}");
}
