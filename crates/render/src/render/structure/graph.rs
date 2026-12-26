//! The graph of a function put the way it reads best before it is structured: branches go
//! where they end up, and each test is made once.

use std::borrow::Cow;
use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::cfg::{self, Cfg, Dominators, JumpEnds, UnusedStarts};
use vlk_ir::ir::visit;
use vlk_ir::ir::{BinOp, Block, Cond, Expr, FunctionIr, Select, Stmt, StmtKind, semantics};

/// The function with every rewrite made that reads better.
pub(super) fn settled(ir: &FunctionIr) -> Cow<'_, FunctionIr> {
    let mut ir = Cow::Borrowed(ir);
    let rewrites: [fn(&FunctionIr) -> Option<FunctionIr>; 11] = [
        compared,
        threaded,
        without_repeated_tests,
        with_checks_merged,
        unthreaded,
        with_one_entry,
        with_one_start,
        without_range_checks,
        super::compare_chain::with_switches,
        super::short_circuit::short_circuited,
        with_own_lines,
    ];
    let mut unreached = None;
    for rewrite in rewrites {
        if let Some(mut rewritten) = rewrite(&ir) {
            let unreached = unreached.get_or_insert_with(|| {
                let graph = Cfg::normal(&ir.code.blocks);
                std::iter::zip(&ir.code.blocks, graph.reached())
                    .filter(|(_, reached)| !**reached)
                    .map(|(block, _)| block.start)
                    .collect()
            });
            drop_left_behind(&mut rewritten, unreached);
            ir = Cow::Owned(rewritten);
        }
    }
    ir
}

/// Drops the blocks the rewrites left unreached: those that neither the entry leads to nor
/// what was `unreached` before, such as the handlers of exceptions.
fn drop_left_behind(ir: &mut FunctionIr, unreached: &FxHashSet<u64>) {
    let graph = Cfg::normal(&ir.code.blocks);
    let kept = |block: usize| block == 0 || unreached.contains(&ir.code.blocks[block].start);
    let after = graph.after((0..ir.code.blocks.len()).filter(|block| kept(*block)));
    let keeps: Vec<bool> = after
        .into_iter()
        .enumerate()
        .map(|(block, after)| after || kept(block))
        .collect();
    let mut keeps = keeps.into_iter();
    ir.code.blocks.retain(|_| keeps.next() == Some(true));
}

/// The function with each branch on the outcome of a compare made on the compare.
fn compared(ir: &FunctionIr) -> Option<FunctionIr> {
    let mut rewritten: Option<FunctionIr> = None;
    for (block, code) in ir.code.blocks.iter().enumerate() {
        let Some(Stmt {
            kind:
                StmtKind::Brif {
                    cond,
                    width,
                    lhs,
                    rhs,
                    ..
                },
            ..
        }) = code.stmts.last()
        else {
            continue;
        };
        let (mut cond, mut width, mut lhs, mut rhs) = (*cond, *width, lhs, rhs);
        let mut found = false;
        while let (Cond::Eq | Cond::Ne, Expr::Select(select), Expr::Const(0, _)) = (cond, lhs, rhs)
        {
            let Select {
                cond: inner,
                width: at,
                lhs: left,
                rhs: right,
                then,
                els,
            } = &**select;
            let holds = match (then, els) {
                (Expr::Const(1, _), Expr::Const(0, _)) => true,
                (Expr::Const(0, _), Expr::Const(1, _)) => false,
                _ => break,
            };
            cond = if holds == (cond == Cond::Ne) {
                *inner
            } else {
                inner.invert()
            };
            (width, lhs, rhs) = (*at, left, right);
            found = true;
        }
        if !found {
            continue;
        }
        let plain = (cond, width, lhs.clone(), rhs.clone());
        if let Some(Stmt {
            kind:
                StmtKind::Brif {
                    cond,
                    width,
                    lhs,
                    rhs,
                    ..
                },
            ..
        }) = rewritten.get_or_insert_with(|| ir.clone()).code.blocks[block]
            .stmts
            .last_mut()
        {
            (*cond, *width, *lhs, *rhs) = plain;
        }
    }
    rewritten
}

/// The function with each branch to a block that only jumps on sent to where the jumps end,
/// and such blocks nothing reaches any more dropped.
pub(super) fn threaded(ir: &FunctionIr) -> Option<FunctionIr> {
    let index = cfg::index(&ir.code.blocks);
    let ends = JumpEnds::new(&ir.code.blocks, &index);
    let targets = || {
        ir.code
            .blocks
            .iter()
            .filter_map(|block| block.stmts.last())
            .flat_map(Stmt::targets)
    };
    if targets().all(|target| ends.of(*target) == *target) {
        return None;
    }
    let mut threaded = ir.clone();
    for last in threaded
        .code
        .blocks
        .iter_mut()
        .filter_map(|block| block.stmts.last_mut())
    {
        for target in last.targets_mut() {
            *target = ends.of(*target);
        }
    }
    // A block that only jumps stays while anything still falls into it or exceptions
    // arrive at it.
    let graph = Cfg::of(&threaded);
    let mut position = 0;
    threaded.code.blocks.retain(|block| {
        position += 1;
        position == 1
            || !graph.predecessors[position - 1].is_empty()
            || ir
                .code
                .landing_pads
                .iter()
                .any(|(pad, _)| *pad == block.start)
            || !matches!(
                block.stmts.as_slice(),
                [Stmt {
                    kind: StmtKind::Br { .. },
                    ..
                }]
            )
    });
    Some(threaded)
}

/// The test a block ends with, and where it goes when the test holds and when it does not,
/// past blocks that only jump.
struct Exit {
    block: usize,
    cond: Cond,
    width: u8,
    lhs: Expr,
    rhs: Expr,
    taken: u64,
    otherwise: u64,
}

impl Exit {
    fn test(&self) -> Test<'_> {
        (self.cond, self.width, &self.lhs, &self.rhs)
    }
}

fn exits_of(ir: &FunctionIr, ends: &JumpEnds) -> Vec<Exit> {
    ir.code
        .blocks
        .windows(2)
        .enumerate()
        .filter_map(|(block, pair)| match pair[0].stmts.last() {
            Some(Stmt {
                kind:
                    StmtKind::Brif {
                        cond,
                        width,
                        lhs,
                        rhs,
                        target,
                        ..
                    },
                ..
            }) => Some(Exit {
                block,
                cond: *cond,
                width: *width,
                lhs: lhs.clone(),
                rhs: rhs.clone(),
                taken: ends.of(*target),
                otherwise: ends.of(pair[1].start),
            }),
            _ => None,
        })
        .collect()
}

fn loops(graph: &Cfg) -> super::dominance::Loops {
    super::dominance::Loops::new(graph.order(), &graph.predecessors, |upper, lower| {
        graph.dominators().dominates(upper, lower)
    })
}

/// The function without each test that only leads to one with the same outcome.
fn without_repeated_tests(ir: &FunctionIr) -> Option<FunctionIr> {
    let ends = JumpEnds::new(&ir.code.blocks, &cfg::index(&ir.code.blocks));
    let exits = exits_of(ir, &ends);
    let tests: FxHashMap<u64, &Exit> = exits
        .iter()
        .filter(|exit| ir.code.blocks[exit.block].stmts.len() == 1)
        .map(|exit| (ir.code.blocks[exit.block].start, exit))
        .collect();
    let mut rewritten: Option<FunctionIr> = None;
    // Of tests that lead to each other in a circle one stays.
    let mut gone = FxHashSet::default();
    for exit in &exits {
        let sides = [(exit.taken, true), (exit.otherwise, false)];
        let again = sides.iter().find_map(|(place, _)| {
            let test = tests
                .get(place)
                .filter(|test| test.block != exit.block && !gone.contains(&test.block))?;
            let same = sides.iter().all(|(place, holds)| {
                implied((exit.test(), *holds), test.test()).is_some_and(|outcome| {
                    let then = if outcome { test.taken } else { test.otherwise };
                    *place == then || *place == ir.code.blocks[test.block].start
                })
            });
            same.then_some(*place)
        });
        if let Some(again) = again {
            gone.insert(exit.block);
            let rewritten = rewritten.get_or_insert_with(|| ir.clone());
            *rewritten.code.blocks[exit.block]
                .stmts
                .last_mut()
                .expect("a test") = Stmt::branch(again);
        }
    }
    rewritten
}

/// The function with its copied tests merged, which can make the tests before them equal.
fn with_checks_merged(ir: &FunctionIr) -> Option<FunctionIr> {
    let mut merged: Option<FunctionIr> = None;
    while let Some(again) = merged_checks(merged.as_ref().unwrap_or(ir)) {
        merged = Some(threaded(&again).unwrap_or(again));
    }
    merged
}

/// A test and where it goes, whichever of the two ways it is written.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Check {
    cond: Cond,
    width: u8,
    lhs: Expr,
    rhs: Expr,
    taken: u64,
    otherwise: u64,
}

/// A test a compiler copied into several branches before shared code, made once in a block
/// of its own they all jump to.
fn merged_checks(ir: &FunctionIr) -> Option<FunctionIr> {
    let graph = Cfg::normal(&ir.code.blocks);
    let mut groups: FxHashMap<Check, Vec<usize>> = FxHashMap::default();
    let mut order = Vec::new();
    let mut going_back = FxHashSet::default();
    for exit in exits_of(ir, &JumpEnds::new(&ir.code.blocks, &graph.index)) {
        let goes_back = [exit.taken, exit.otherwise].iter().any(|target| {
            graph
                .index
                .get(target)
                .is_some_and(|target| graph.dominators().dominates(*target, exit.block))
        });
        let stmts = &ir.code.blocks[exit.block].stmts;
        let (lhs, rhs) = (
            stored_operand(stmts, &exit.lhs),
            stored_operand(stmts, &exit.rhs),
        );
        let (cond, taken, otherwise) = if exit.taken <= exit.otherwise {
            (exit.cond, exit.taken, exit.otherwise)
        } else {
            (exit.cond.invert(), exit.otherwise, exit.taken)
        };
        let key = Check {
            cond,
            width: exit.width,
            lhs,
            rhs,
            taken,
            otherwise,
        };
        let members = groups.entry(key.clone()).or_default();
        if members.is_empty() {
            order.push(key);
        }
        members.push(exit.block);
        if goes_back {
            going_back.insert(exit.block);
        }
    }
    let number = numbered(&graph);
    let returning =
        super::dominance::returning(&ir.code.blocks, &graph.successors, &graph.predecessors);
    order.retain(|key| {
        let members = &groups[key];
        let targets = [key.taken, key.otherwise];
        members.len() > 1
            && (enter_a_loop(&graph, &number, members, targets)
                || !members.iter().any(|member| going_back.contains(member))
                    && leave_fewer_jumps(&graph, &returning, members, targets))
    });
    if order.is_empty() {
        return None;
    }
    let mut merged = ir.clone();
    let mut starts = UnusedStarts::of(ir);
    for key in order {
        let (check, on) = (starts.take(), starts.take());
        for member in &groups[&key] {
            let last = merged.code.blocks[*member]
                .stmts
                .last_mut()
                .expect("a test");
            *last = Stmt::branch(check);
        }
        let Check {
            cond,
            width,
            lhs,
            rhs,
            taken,
            otherwise,
        } = key;
        merged.code.blocks.push(Block {
            start: check,
            stmts: vec![Stmt::branch_if(cond, width, lhs, rhs, taken)],
        });
        merged.code.blocks.push(Block {
            start: on,
            stmts: vec![Stmt::branch(otherwise)],
        });
    }
    Some(merged)
}

/// Whether `members` lead to a loop from outside and from inside it at a block that not all of
/// it passes. The test made once is where it starts.
fn enter_a_loop(graph: &Cfg, number: &[usize], members: &[usize], targets: [u64; 2]) -> bool {
    let dominators = graph.dominators();
    let [taken, otherwise] = targets.map(|target| graph.index.get(&target).copied());
    let (Some(taken), Some(otherwise)) = (taken, otherwise) else {
        return false;
    };
    [(taken, otherwise), (otherwise, taken)]
        .iter()
        .any(|(target, other)| {
            let goes_back = |from: &&usize| number[**from] >= number[*target];
            // The walk may come to either of two entries first.
            let entered_past = graph.predecessors[*target].iter().any(|from| {
                goes_back(&from)
                    && !dominators.dominates(*target, *from)
                    && dominators.dominates(*other, *from)
            });
            members.iter().any(|member| !goes_back(&member))
                && members
                    .iter()
                    .filter(goes_back)
                    .any(|member| entered_past || !dominators.dominates(*target, *member))
        })
}

/// The place of each block in the order, past all of them where no path reaches it.
fn numbered(graph: &Cfg) -> Vec<usize> {
    let mut number = vec![usize::MAX; graph.len()];
    for (position, block) in graph.order().iter().enumerate() {
        number[*block] = position;
    }
    number
}

/// Whether fewer ways than `members` come to `targets` past these from below the block that
/// dominates them, so that merging leaves fewer jumps. Where one target goes on to the other,
/// that is where all of it meets.
fn leave_fewer_jumps(
    graph: &Cfg,
    returning: &Dominators,
    members: &[usize],
    targets: [u64; 2],
) -> bool {
    let dominators = graph.dominators();
    let top = std::iter::successors(Some(members[0]), |top| dominators.idom[*top]).find(|top| {
        members
            .iter()
            .all(|member| dominators.dominates(*top, *member))
    });
    let Some(top) = top.filter(|top| !members.contains(top)) else {
        return false;
    };
    let [taken, otherwise] = targets.map(|target| graph.index.get(&target).copied());
    let (Some(taken), Some(otherwise)) = (taken, otherwise) else {
        return false;
    };
    let goes_on = |from: usize, to: usize| {
        returning.reachable(from + 1) && returning.dominates(to + 1, from + 1)
    };
    let mut seen = FxHashSet::from_iter(members.iter().copied());
    let mut pending = vec![top];
    let mut past = 0;
    while let Some(block) = pending.pop() {
        for next in &graph.successors[block] {
            let passes = *next == taken && !goes_on(otherwise, taken)
                || *next == otherwise && !goes_on(taken, otherwise);
            past += usize::from(passes && !dominators.dominates(*next, block));
            if dominators.dominates(top, *next) && seen.insert(*next) {
                pending.push(*next);
            }
        }
    }
    past < members.len()
}

/// A test operand that is the low bytes of a value the block stored and left
/// in place, as the load of those bytes: the test then reads what a copy of it
/// in a block that did not store them reads.
fn stored_operand(stmts: &[Stmt], operand: &Expr) -> Expr {
    use vlk_ir::ir::memory::{disjoint, loads_avoid};
    let Expr::Bin {
        op: BinOp::And,
        lhs: value,
        rhs: mask,
        ..
    } = operand
    else {
        return operand.clone();
    };
    let Some(position) = stmts.len().checked_sub(1) else {
        return operand.clone();
    };
    for (index, stmt) in stmts[..position].iter().enumerate().rev() {
        let StmtKind::Store {
            addr,
            value: stored,
            width,
            ..
        } = &stmt.kind
        else {
            continue;
        };
        if **mask != Expr::number(semantics::mask(u32::from(*width) * 8))
            || stored != value.as_ref()
            || !loads_avoid(value, addr, *width)
            || !loads_avoid(addr, addr, *width)
        {
            continue;
        }
        let mut read = FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(value, &mut read);
        vlk_ir::ir::visit::collect_reads(addr, &mut read);
        let kept = stmts[index + 1..position]
            .iter()
            .all(|later| match &later.kind {
                StmtKind::Store {
                    addr: written,
                    width: written_width,
                    ..
                } => {
                    disjoint(addr, *width, written, *written_width)
                        && loads_avoid(value, written, *written_width)
                        && loads_avoid(addr, written, *written_width)
                }
                StmtKind::Assign { .. } => vlk_ir::ir::visit::statement_writes(later)
                    .iter()
                    .all(|register| !read.contains(&register)),
                _ => false,
            });
        if kept {
            return Expr::Load {
                addr: Box::new(addr.clone()),
                width: *width,
                signed: false,
            };
        }
    }
    operand.clone()
}

/// Where a block goes on.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Edge {
    Taken,
    Fallen,
    End,
}

/// A way on from a block, with a test whose outcome is known there.
struct Way<'a> {
    block: usize,
    known: Fact<'a>,
    edge: Edge,
}

/// Whether the test of `exit` has the same outcome after `arm` as before it.
fn keeps(arm: &Block, exit: &Exit) -> bool {
    let sides = [&exit.lhs, &exit.rhs];
    !sides.iter().any(|side| visit::reads_memory(side))
        && !arm.stmts.iter().any(|stmt| {
            visit::statement_writes(stmt).iter().any(|written| {
                sides
                    .iter()
                    .any(|side| visit::reads_register(side, written))
            })
        })
}

/// A compiler that knows `i == n` where a loop ends or in the arm of an `if` sends the way on
/// straight to where a later `if (i != n)` would go, making that place a join only a goto
/// reaches. Through the test again, that way meets the other paths before it.
fn unthreaded(ir: &FunctionIr) -> Option<FunctionIr> {
    let graph = Cfg::normal(&ir.code.blocks);
    let ends = JumpEnds::new(&ir.code.blocks, &graph.index);
    let exits = exits_of(ir, &ends);
    let (tests, sources): (Vec<&Exit>, Vec<&Exit>) = exits
        .iter()
        .partition(|exit| ir.code.blocks[exit.block].stmts.len() == 1);
    if tests.is_empty() {
        return None;
    }
    // Which blocks go to each place, past those that only jump.
    let mut entering: FxHashMap<u64, Vec<usize>> = FxHashMap::default();
    for (block, next) in graph.successors.iter().enumerate() {
        let start = ir.code.blocks[block].start;
        if ends.of(start) != start {
            continue;
        }
        for next in next {
            let end = ends.of(ir.code.blocks[*next].start);
            entering.entry(end).or_default().push(block);
        }
    }
    let mut leading: FxHashMap<u64, Vec<Way>> = FxHashMap::default();
    for source in sources {
        for (place, holds, edge) in [
            (source.taken, true, Edge::Taken),
            (source.otherwise, false, Edge::Fallen),
        ] {
            leading.entry(place).or_default().push(Way {
                block: source.block,
                known: (source.test(), holds),
                edge,
            });
        }
    }
    for exit in exits.iter().filter(|exit| exit.taken != exit.otherwise) {
        for (arm, holds) in [(exit.taken, true), (exit.otherwise, false)] {
            if let Some(arm) = graph.index.get(&arm).copied()
                && let [_] = &graph.predecessors[arm]
                && let [next] = &graph.successors[arm]
                && keeps(&ir.code.blocks[arm], exit)
            {
                let place = ends.of(ir.code.blocks[*next].start);
                leading.entry(place).or_default().push(Way {
                    block: arm,
                    known: (exit.test(), holds),
                    edge: Edge::End,
                });
            }
        }
    }
    let number = numbered(&graph);
    let loops = loops(&graph);
    let mut written: FxHashMap<RegisterIndex, Vec<usize>> = FxHashMap::default();
    for (block, code) in ir.code.blocks.iter().enumerate() {
        for register in code.stmts.iter().flat_map(visit::statement_writes) {
            written.entry(register).or_default().push(block);
        }
    }
    // Whether what a test reads is set again on the way there from `block`.
    let changes_after = |block: usize, test: &Exit| {
        [&test.lhs, &test.rhs].iter().any(|side| {
            visit::reads_any(side, |read| {
                written.get(&read).into_iter().flatten().any(|writer| {
                    *writer != block
                        && number[*writer] < number[test.block]
                        && graph.dominators().dominates(block, *writer)
                })
            })
        })
    };
    let mut sent: Vec<(usize, Edge, u64)> = Vec::new();
    for test in tests {
        for (place, outcome) in [(test.taken, true), (test.otherwise, false)] {
            let short = super::exits::leaving_lines(&ir.code.blocks, &graph.index, place)
                .is_some_and(|lines| super::node::repeats_well(lines, 1));
            let ways = leading.get(&place).map_or(&[][..], Vec::as_slice);
            let again = |way: &&Way| {
                // Going back to the test would make a loop, and going to it past the start
                // of its loop would give that a second one.
                number[way.block] < number[test.block]
                    && loops
                        .left(test.block, way.block)
                        .all(|header| header == test.block)
                    && implied(way.known, test.test()) == Some(outcome)
                    // Another value has its own test, where the end can be made again.
                    && !(short && changes_after(way.block, test))
            };
            // Then all ways to the place come through the test.
            let settles = entering.get(&place).is_some_and(|entering| {
                entering.iter().all(|from| {
                    graph.dominators().dominates(test.block, *from)
                        || ways
                            .iter()
                            .filter(|way| way.block == *from)
                            .any(|way| again(&way))
                })
            });
            if !settles {
                continue;
            }
            let start = ir.code.blocks[test.block].start;
            for way in ways.iter().filter(again) {
                let known = |(block, edge, _): &(usize, Edge, u64)| {
                    *block == way.block && *edge == way.edge
                };
                if !sent.iter().any(known) {
                    sent.push((way.block, way.edge, start));
                }
            }
        }
    }
    if sent.is_empty() {
        return None;
    }
    let mut rewritten = ir.clone();
    let mut starts = UnusedStarts::of(ir);
    // Later positions first, so the earlier ones stay where they were.
    sent.sort_by_key(|(block, _, _)| std::cmp::Reverse(*block));
    for (block, edge, start) in sent {
        match (edge, rewritten.code.blocks[block].stmts.last_mut()) {
            (
                Edge::Taken,
                Some(Stmt {
                    kind: StmtKind::Brif { target, .. },
                    ..
                }),
            )
            | (
                Edge::End,
                Some(Stmt {
                    kind: StmtKind::Br { target },
                    ..
                }),
            ) => *target = start,
            _ => {
                let jump = Block {
                    start: starts.take(),
                    stmts: vec![Stmt::branch(start)],
                };
                rewritten.code.blocks.insert(block + 1, jump);
            }
        }
    }
    // Both ways on from an earlier copy of a test may lead through that now.
    Some(without_repeated_tests(&rewritten).unwrap_or(rewritten))
}

/// `base + offset`, taken at `bits` bits.
struct Shifted {
    base: Expr,
    offset: u64,
    bits: u32,
}

/// `expr` as a sum with a constant, where `stmts` run before it.
fn shifted(expr: &Expr, stmts: &[Stmt], bits: u32) -> Shifted {
    let opaque = || Shifted {
        base: expr.clone(),
        offset: 0,
        bits,
    };
    let sum = |lhs: &Expr, constant: u64| {
        let inner = shifted(lhs, stmts, bits);
        if inner.bits == bits {
            Shifted {
                offset: inner.offset.wrapping_add(constant) & semantics::mask(bits),
                ..inner
            }
        } else {
            opaque()
        }
    };
    match expr {
        Expr::Bin { op, lhs, rhs, .. } => match (op, rhs.as_ref()) {
            (BinOp::And, Expr::Const(mask, _))
                if *mask & semantics::mask(bits) == semantics::mask(bits) =>
            {
                shifted(lhs, stmts, bits)
            }
            (BinOp::And, Expr::Const(mask @ (0xff | 0xffff | 0xffff_ffff), _)) => {
                shifted(lhs, stmts, mask.count_ones())
            }
            (BinOp::Add, Expr::Const(constant, _)) => sum(lhs, *constant),
            (BinOp::Sub, Expr::Const(constant, _)) => sum(lhs, constant.wrapping_neg()),
            _ => opaque(),
        },
        Expr::Reg { index, width } => {
            let bits = bits.min(u32::from(*width));
            let written = stmts
                .iter()
                .rposition(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, *index));
            if let Some(position) = written
                && let StmtKind::Assign { dest, value, .. } = &stmts[position].kind
                && u32::from(dest.width) >= bits
                && !vlk_ir::ir::visit::reads_memory(value)
            {
                let mut read = FxHashSet::default();
                vlk_ir::ir::visit::collect_reads(value, &mut read);
                if stmts[position..].iter().all(|later| {
                    vlk_ir::ir::visit::statement_writes(later)
                        .iter()
                        .all(|register| !read.contains(&register))
                }) {
                    return shifted(value, &stmts[..position], bits);
                }
            }
            Shifted {
                base: Expr::reg(*index, bits as u8),
                offset: 0,
                bits,
            }
        }
        _ => opaque(),
    }
}

/// A loop entered at two blocks, with the code from the shorter of them to the other made again
/// for the ways in, so that the other is where the loop starts.
fn with_one_entry(ir: &FunctionIr) -> Option<FunctionIr> {
    let graph = Cfg::normal(&ir.code.blocks);
    let dominators = graph.dominators();
    let number = numbered(&graph);
    // The blocks from `entry` to `start`, where they only compute and test, with their lines.
    let code_to = |entry: usize, start: usize, inside: &[bool]| {
        let mut code = Vec::new();
        let mut pending = vec![entry];
        let mut lines = 0;
        while let Some(block) = pending.pop() {
            if block == start || !inside[block] || code.contains(&block) {
                continue;
            }
            code.push(block);
            let stmts = &ir.code.blocks[block].stmts;
            let computed = |stmt: &Stmt| plain(stmt) || matches!(stmt.kind, StmtKind::Brif { .. });
            let turns = |next: &usize| *next != start && number[*next] <= number[block];
            lines += stmts
                .iter()
                .filter(|stmt| !matches!(stmt.kind, StmtKind::Br { .. }))
                .count();
            if block == 0
                || !stmts.iter().all(computed)
                || graph.successors[block].iter().any(turns)
                || !super::node::repeats_well(lines, 1)
            {
                return None;
            }
            pending.extend(&graph.successors[block]);
        }
        Some((lines, code))
    };
    let mut copied: BTreeMap<usize, (Vec<usize>, Vec<usize>)> = BTreeMap::new();
    for header in graph.order().iter().copied() {
        let mut pending: Vec<usize> = graph.predecessors[header]
            .iter()
            .copied()
            .filter(|from| {
                number[*from] != usize::MAX
                    && number[*from] >= number[header]
                    && !dominators.dominates(header, *from)
            })
            .collect();
        let Some(above) = dominators.idom[header].filter(|_| !pending.is_empty()) else {
            continue;
        };
        let mut returns = vec![false; ir.code.blocks.len()];
        returns[header] = true;
        while let Some(block) = pending.pop() {
            if block != above
                && number[block] != usize::MAX
                && !std::mem::replace(&mut returns[block], true)
            {
                pending.extend(&graph.predecessors[block]);
            }
        }
        // Code before the loop leads to its header too, but is not reached from there.
        let mut inside = vec![false; ir.code.blocks.len()];
        pending.push(header);
        while let Some(block) = pending.pop() {
            if returns[block] && !std::mem::replace(&mut inside[block], true) {
                pending.extend(&graph.successors[block]);
            }
        }
        let entries: Vec<usize> = (0..ir.code.blocks.len())
            .filter(|block| {
                inside[*block]
                    && graph.predecessors[*block]
                        .iter()
                        .any(|from| number[*from] != usize::MAX && !inside[*from])
            })
            .collect();
        if let [one, other] = entries[..]
            && let Some((_, (_, code))) = [(one, other), (other, one)]
                .into_iter()
                .filter_map(|(entry, start)| {
                    // From a start that leaves the loop no way in has to jump past it.
                    let leaves = graph.successors[start].iter().any(|next| !inside[*next]);
                    Some((!leaves, code_to(entry, start, &inside)?))
                })
                .min()
        {
            let mut from = graph.predecessors[code[0]].to_vec();
            from.retain(|from| !inside[*from]);
            copied.entry(code[0]).or_insert((code, from));
        }
    }
    made_again(ir, copied.into_values().collect())
}

/// A loop whose first lines only lead into a loop inside it that also leaves both, with the
/// lines made again where the outer loop goes back, so that the two are one loop.
fn with_one_start(ir: &FunctionIr) -> Option<FunctionIr> {
    let graph = Cfg::normal(&ir.code.blocks);
    let loops = loops(&graph);
    // A place that other code comes to as well, and that is no short way out.
    let shared = |exit: usize| {
        graph.predecessors[exit].len() > 1
            && super::exits::leaving_lines(
                &ir.code.blocks,
                &graph.index,
                ir.code.blocks[exit].start,
            )
            .is_none()
    };
    let leaves_both = |outer: usize, inner: usize| {
        let within = |block: &&usize| loops.contains(inner, **block);
        let mut exits: Vec<usize> = graph
            .order()
            .iter()
            .filter(within)
            .flat_map(|block| &graph.successors[*block])
            .copied()
            .filter(|exit| !loops.contains(inner, *exit))
            .collect();
        exits.sort_unstable();
        exits.dedup();
        // One of several ways out stands in the inner loop.
        let parts = exits.len() > 1;
        let stands = |exit: &&usize| parts && graph.predecessors[**exit].len() == 1;
        let ways = exits
            .iter()
            .filter(stands)
            .flat_map(|exit| &graph.successors[*exit]);
        exits
            .iter()
            .chain(ways)
            .any(|exit| !loops.contains(outer, *exit) && shared(*exit))
    };
    let mut copied = Vec::new();
    for outer in graph.order().iter().copied() {
        let [inner] = &graph.successors[outer] else {
            continue;
        };
        let stmts = &ir.code.blocks[outer].stmts;
        let joined = outer != 0
            && loops.around(outer) == Some(outer)
            && *inner != outer
            && loops.around(*inner) == Some(*inner)
            && loops.contains(outer, *inner)
            && stmts.iter().all(plain)
            && super::node::repeats_well(stmts.len(), 1)
            && leaves_both(outer, *inner);
        if joined {
            let mut from = graph.predecessors[outer].to_vec();
            from.retain(|from| loops.contains(outer, *from));
            copied.push((vec![outer], from));
        }
    }
    made_again(ir, copied)
}

/// A few lines that several branches share while others pass them by, made again for each, so
/// that every way goes on to the same place or leaves.
fn with_own_lines(ir: &FunctionIr) -> Option<FunctionIr> {
    // Lines made again can bring more ways to the lines after them.
    let mut done = FxHashSet::default();
    let mut rewritten = with_shared_lines_made_again(ir, &mut done)?;
    while let Some(again) = with_shared_lines_made_again(&rewritten, &mut done) {
        rewritten = again;
    }
    Some(rewritten)
}

/// The same, once for each block but those in `done`, which the ones made again join.
fn with_shared_lines_made_again(ir: &FunctionIr, done: &mut FxHashSet<u64>) -> Option<FunctionIr> {
    let graph = Cfg::normal(&ir.code.blocks);
    let dominators = graph.dominators();
    let number = numbered(&graph);
    let loops = loops(&graph);
    let joins = |block: usize| {
        let ahead = |from: &&usize| number[**from] < number[block];
        graph.predecessors[block].iter().filter(ahead).count() > 1
    };
    // Where the ways on from each block and those below it lead at the highest.
    let mut depth = vec![0; ir.code.blocks.len()];
    for block in graph.order() {
        depth[*block] = dominators.idom[*block].map_or(0, |above| depth[above] + 1);
    }
    let own: Vec<usize> = (0..ir.code.blocks.len())
        .map(|block| {
            graph.successors[block]
                .iter()
                .filter(|next| number[block] < number[**next])
                .filter(|next| {
                    let start = ir.code.blocks[**next].start;
                    super::exits::leaving_lines(&ir.code.blocks, &graph.index, start).is_none()
                })
                .map(|next| depth[*next])
                .min()
                .unwrap_or(usize::MAX)
        })
        .collect();
    let mut highest = own.clone();
    for block in graph.order().iter().rev() {
        if let Some(above) = dominators.idom[*block] {
            highest[above] = highest[above].min(highest[*block]);
        }
    }
    let ends = JumpEnds::new(&ir.code.blocks, &graph.index);
    let returning =
        super::dominance::returning(&ir.code.blocks, &graph.successors, &graph.predecessors);
    let mut copied: Vec<(Vec<usize>, Vec<usize>)> = Vec::new();
    // What the lines made again go on to waits until all ways there are known.
    let mut later = FxHashSet::default();
    // The cases that already fall through to another.
    let mut falling = FxHashSet::default();
    for shared in graph.order().iter().copied() {
        let mut from: Vec<usize> = graph.predecessors[shared]
            .iter()
            .copied()
            .filter(|from| number[*from] != usize::MAX)
            .collect();
        from.dedup();
        let Some(above) = dominators.idom[shared].filter(|_| from.len() > 1) else {
            continue;
        };
        // The ways out of a loop part at any of its blocks.
        let above = from
            .iter()
            .filter_map(|from| loops.left(*from, shared).last())
            .filter(|header| dominators.dominates(*header, above))
            .min_by_key(|header| number[*header])
            .unwrap_or(above);
        let stmts = &ir.code.blocks[shared].stmts;
        let leaving = super::exits::leaving_lines(
            &ir.code.blocks,
            &graph.index,
            ir.code.blocks[shared].start,
        );
        let mut goes_on = None;
        // The ways that pass the lines by.
        let mut passing: Vec<usize> = Vec::new();
        // Lines that others pass by on the way to the same place are made again without it.
        let passed = match &graph.successors[shared] {
            [next] => {
                let next = ends.of(ir.code.blocks[*next].start);
                let Some(next) = graph.index.get(&next) else {
                    continue;
                };
                goes_on = Some(*next);
                passing = graph.predecessors[*next].to_vec();
                passing.retain(|other| {
                    *other != shared
                        && number[*other] < number[*next]
                        && dominators.dominates(above, *other)
                        && !dominators.dominates(shared, *other)
                });
                passing.dedup();
                let passed_by = number[*next] > number[shared]
                    && !passing.is_empty()
                    && falls_from(ir, &graph, &loops, above, shared, &from)
                        .is_none_or(|case| !falling.insert(case));
                let steps = stmts
                    .iter()
                    .filter(|stmt| !matches!(stmt.kind, StmtKind::Br { .. }))
                    .count();
                (steps > 0
                    && passed_by
                    && stmts
                        .iter()
                        .all(|stmt| plain(stmt) || matches!(stmt.kind, StmtKind::Call(_))))
                .then_some(steps)
            }
            _ => None,
        };
        let giving = giving_the_result(ir, &graph, &loops, shared, &from);
        // What leaves is passed by where the ways to other shared code cross those to it.
        let lines = passed.or_else(|| {
            let next = &graph.successors[shared];
            if giving.len() == from.len() {
                return Some(0);
            }
            leaving.filter(|_| {
                own[above] <= depth[above]
                    || dominators.children(above).iter().any(|other| {
                        *other != shared
                            && !next.contains(other)
                            && (highest[*other] <= depth[above]
                                || joins(*other)
                                    && copied.iter().all(|(code, _)| code[0] != *other))
                    })
            })
        });
        let start = ir.code.blocks[shared].start;
        if lines.is_none() && giving.is_empty() || done.contains(&start) {
            continue;
        }
        // Ways that all of the code below some block takes there have the lines once.
        let mut ways: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for from in &from {
            let meets = |block: &usize| {
                *block != above
                    && returning.reachable(block + 1)
                    && returning.dominates(shared + 1, block + 1)
            };
            let first = std::iter::successors(Some(*from), |block| dominators.idom[*block])
                .take_while(|block| passed.is_some() && meets(block))
                .last();
            ways.entry(first.unwrap_or(*from)).or_default().push(*from);
        }
        let mut ways: Vec<Vec<usize>> = ways.into_values().collect();
        let again = lines.map(|lines| lines * (ways.len() - 1));
        // Where the lines go on to a short end, all others that come there can have that instead.
        // Cases break out to the lines then; tests would nest around them.
        let parts = matches!(
            ir.code.blocks[above].stmts.last().map(|stmt| &stmt.kind),
            Some(StmtKind::Switch { .. })
        );
        let end = goes_on.filter(|_| parts && passed.is_some()).filter(|end| {
            let lines = super::exits::leaving_lines(
                &ir.code.blocks,
                &graph.index,
                ir.code.blocks[*end].start,
            );
            passing.len() + 1 == graph.predecessors[*end].len()
                && lines
                    .is_some_and(|lines| again.is_some_and(|again| lines * passing.len() < again))
                && passing
                    .iter()
                    .all(|way| loops.left(*way, *end).next().is_none())
        });
        let repeats = from.iter().all(|from| number[*from] < number[shared])
            && ways.len() > 1
            && again.is_some_and(|again| super::node::repeats_well(again, 1));
        if !repeats && giving.is_empty() {
            continue;
        }
        if repeats {
            later.extend(goes_on);
        }
        if !later.contains(&shared) {
            let onward = |start: usize| -> Vec<usize> {
                let next = |block: &usize| match &graph.successors[*block] {
                    [next] => Some(*next),
                    _ => None,
                };
                std::iter::successors(Some(start), next).collect()
            };
            if let Some(end) = end.filter(|_| repeats) {
                copied.extend(passing.into_iter().map(|way| (onward(end), vec![way])));
                continue;
            }
            done.insert(start);
            if repeats {
                // The block before runs on into the lines.
                let stays = ways
                    .iter()
                    .position(|from| from.iter().any(|from| from + 1 == shared));
                ways.swap_remove(stays.unwrap_or(ways.len() - 1));
            } else {
                ways = giving.into_iter().map(|from| vec![from]).collect();
            }
            let code: Vec<usize> = if passed.is_some() {
                vec![shared]
            } else {
                onward(shared)
            };
            copied.extend(ways.into_iter().map(|from| (code.clone(), from)));
        }
    }
    made_again(ir, copied)
}

/// The one other case that goes on to `shared`, a case of the switch in `above`: it can stand
/// before that and fall through, and its other ways break out.
fn falls_from(
    ir: &FunctionIr,
    graph: &Cfg,
    loops: &super::dominance::Loops,
    above: usize,
    shared: usize,
    from: &[usize],
) -> Option<usize> {
    let StmtKind::Switch { cases, .. } = &ir.code.blocks[above].stmts.last()?.kind else {
        return None;
    };
    let dominators = graph.dominators();
    let is_case = |block: usize| {
        cases
            .iter()
            .any(|(_, target)| graph.index.get(target) == Some(&block))
    };
    let others = || from.iter().filter(|from| **from != above);
    let mut siblings = dominators.children(above).iter().copied();
    siblings.find(|case| {
        is_case(shared)
            && *case != shared
            && is_case(*case)
            && others().all(|from| {
                dominators.dominates(*case, *from) && loops.left(*from, shared).next().is_none()
            })
    })
}

/// The blocks of `from` that set what `shared` does no more than return, so that each can return
/// its own value there. Unless all of them do, those that test something first go on to `shared`,
/// and a loop left there goes on with the variable.
fn giving_the_result(
    ir: &FunctionIr,
    graph: &Cfg,
    loops: &super::dominance::Loops,
    shared: usize,
    from: &[usize],
) -> Vec<usize> {
    let [
        Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        },
    ] = ir.code.blocks[shared].stmts.as_slice()
    else {
        return Vec::new();
    };
    let mut reads = FxHashSet::default();
    visit::collect_reads(value, &mut reads);
    if reads.len() != 1 || visit::reads_memory(value) {
        return Vec::new();
    }
    let sets =
        |stmt: &Stmt| visit::statement_destinations(stmt).any(|dest| reads.contains(&dest.index));
    let before_jump = |block: &usize| {
        let jumps = matches!(
            ir.code.blocks[*block].stmts.as_slice(),
            [Stmt {
                kind: StmtKind::Br { .. },
                ..
            }]
        );
        match &graph.predecessors[*block] {
            [before] if jumps => Some(*before),
            _ => None,
        }
    };
    let setting = |from: &usize| {
        std::iter::successors(Some(*from), before_jump)
            .find(|block| ir.code.blocks[*block].stmts.iter().any(sets))
            .filter(|block| loops.left(*block, shared).next().is_none())
    };
    let mut giving: Vec<usize> = from.to_vec();
    giving.retain(|from| setting(from).is_some());
    if giving.len() < from.len() {
        giving.retain(|from| setting(from).is_some_and(|block| graph.successors[block].len() == 1));
    }
    giving
}

fn plain(stmt: &Stmt) -> bool {
    matches!(
        stmt.kind,
        StmtKind::Assign { .. } | StmtKind::Store { .. } | StmtKind::Br { .. }
    )
}

/// The function with each of these pieces of code made again for the blocks named with it, which
/// enter it at its first block.
fn made_again(ir: &FunctionIr, copied: Vec<(Vec<usize>, Vec<usize>)>) -> Option<FunctionIr> {
    if copied.is_empty() {
        return None;
    }
    let mut rewritten = ir.clone();
    let mut starts = UnusedStarts::of(ir);
    let redirect = |stmts: &mut [Stmt], places: &FxHashMap<u64, u64>| {
        for target in stmts.iter_mut().flat_map(Stmt::targets_mut) {
            if let Some(place) = places.get(target) {
                *target = *place;
            }
        }
    };
    let mut added: Vec<(usize, Block)> = Vec::new();
    for (code, mut sources) in copied {
        let places: FxHashMap<u64, u64> = code
            .iter()
            .map(|block| (ir.code.blocks[*block].start, starts.take()))
            .collect();
        let first = ir.code.blocks[code[0]].start;
        let entry = FxHashMap::from_iter([(first, places[&first])]);
        sources.dedup();
        for from in sources {
            redirect(&mut rewritten.code.blocks[from].stmts, &entry);
            if from + 1 == code[0] && cfg::runs_on(ir.code.blocks[from].stmts.last()) {
                let block = Block {
                    start: starts.take(),
                    stmts: vec![Stmt::branch(places[&first])],
                };
                added.push((from + 1, block));
            }
        }
        let end = ir.code.blocks.len();
        for block in code {
            let mut stmts = ir.code.blocks[block].stmts.clone();
            redirect(&mut stmts, &places);
            let start = places[&ir.code.blocks[block].start];
            added.push((end, Block { start, stmts }));
            if cfg::runs_on(ir.code.blocks[block].stmts.last())
                && let Some(next) = ir.code.blocks.get(block + 1)
            {
                let next = places.get(&next.start).copied().unwrap_or(next.start);
                let block = Block {
                    start: starts.take(),
                    stmts: vec![Stmt::branch(next)],
                };
                added.push((end, block));
            }
        }
    }
    added.sort_by_key(|(position, _)| *position);
    let mut blocks = Vec::with_capacity(rewritten.code.blocks.len() + added.len());
    let mut added = added.into_iter().peekable();
    for (position, block) in rewritten.code.blocks.drain(..).enumerate() {
        while let Some((_, block)) = added.next_if(|(at, _)| *at <= position) {
            blocks.push(block);
        }
        blocks.push(block);
    }
    blocks.extend(added.map(|(_, block)| block));
    rewritten.code.blocks = blocks.into();
    Some(rewritten)
}

/// A test before a jump table for whether the index lies in it goes where the switch goes
/// for any other value: the switch tells both.
fn without_range_checks(ir: &FunctionIr) -> Option<FunctionIr> {
    let graph = Cfg::of(ir);
    let index = &graph.index;
    let ends = JumpEnds::new(&ir.code.blocks, index);
    let mut rewritten: Option<FunctionIr> = None;
    let mut dropped = FxHashSet::default();
    for (block, pair) in ir.code.blocks.windows(2).enumerate() {
        let Some((
            Stmt {
                kind:
                    StmtKind::Brif {
                        cond,
                        width: tested,
                        lhs,
                        rhs: Expr::Const(bound, _),
                        target,
                        ..
                    },
                ..
            },
            before,
        )) = pair[0].stmts.split_last()
        else {
            continue;
        };
        let following = pair[1].start;
        let bound = bound & semantics::mask(u32::from(*tested));
        let (last, inside, outside) = match cond {
            Cond::Hi => (Some(bound), following, *target),
            Cond::Ls => (Some(bound), *target, following),
            Cond::Cs => (bound.checked_sub(1), following, *target),
            Cond::Cc => (bound.checked_sub(1), *target, following),
            _ => continue,
        };
        let Some((last, switch)) = last.zip(index.get(&inside).copied()) else {
            continue;
        };
        let [
            Stmt {
                at,
                kind:
                    StmtKind::Switch {
                        width,
                        index: value,
                        cases,
                        default,
                        open: false,
                    },
            },
        ] = ir.code.blocks[switch].stmts.as_slice()
        else {
            continue;
        };
        if switch == 0 || switch == block || graph.predecessors[switch].len() != 1 {
            continue;
        }
        let tested = shifted(lhs, before, u32::from(*tested));
        let switched = shifted(value, before, u32::from(*width));
        if tested.base != switched.base || tested.bits != switched.bits {
            continue;
        }
        let low = semantics::mask(tested.bits);
        let first = switched.offset.wrapping_sub(tested.offset);
        let cases: Vec<(i64, u64)> = cases
            .iter()
            .copied()
            .filter(|(value, _)| (*value as u64).wrapping_sub(first) & low <= last)
            .collect();
        let listed: FxHashSet<u64> = cases.iter().map(|(value, _)| *value as u64 & low).collect();
        let complete = last.checked_add(1) == Some(listed.len() as u64);
        if !complete && default.map(|default| ends.of(default)) != Some(ends.of(outside)) {
            continue;
        }
        let rewritten = rewritten.get_or_insert_with(|| ir.clone());
        *rewritten.code.blocks[block]
            .stmts
            .last_mut()
            .expect("a test") = Stmt {
            at: *at,
            kind: StmtKind::Switch {
                width: *width,
                index: value.clone(),
                cases,
                default: Some(outside),
                open: false,
            },
        };
        dropped.insert(switch);
    }
    let mut rewritten = rewritten?;
    let mut position = 0;
    rewritten.code.blocks.retain(|_| {
        position += 1;
        !dropped.contains(&(position - 1))
    });
    // The difference the test read may have fed nothing else.
    let unused = vlk_ir::ir::visit::unused_temporaries(&rewritten);
    for block in &mut rewritten.code.blocks {
        block.stmts.retain(|stmt| {
            !matches!(&stmt.kind, StmtKind::Assign { dest, value, .. }
                if unused.contains(&dest.index) && !vlk_ir::ir::visit::faults(value))
        });
    }
    Some(rewritten)
}

/// A condition, the width it compares at, and its operands.
type Test<'a> = (Cond, u8, &'a Expr, &'a Expr);

type Fact<'a> = (Test<'a>, bool);

/// What a test comes to where `fact` is known to hold or not: when the
/// two compare the same values, or when the test's operands come to constants once a value
/// equal to a constant is that and each selection made on the fact's comparison takes the side
/// the fact decides.
fn implied(fact: Fact<'_>, test: Test<'_>) -> Option<bool> {
    if let Some(outcome) = same_comparison(fact, test) {
        return Some(outcome);
    }
    use vlk_ir::ir::semantics;
    let (cond, width, lhs, rhs) = test;
    let ((known, known_width, left, right), holds) = fact;
    let equal = width == known_width
        && (known == Cond::Eq) == holds
        && matches!(known, Cond::Eq | Cond::Ne);
    let value = |operand: &Expr| {
        let mut operand = match (left, right) {
            (value, constant @ Expr::Const(..)) | (constant @ Expr::Const(..), value)
                if equal && operand == value =>
            {
                constant.clone()
            }
            _ => operand.clone(),
        };
        decide(&mut operand, fact);
        semantics::evaluate(&operand, &|_| None)
    };
    Some(semantics::holds(
        cond,
        value(lhs)?,
        value(rhs)?,
        u32::from(width),
    ))
}

/// Replaces each selection on the fact's comparison with the side it takes.
fn decide(expr: &mut Expr, fact: Fact<'_>) {
    if let Some(Select {
        cond,
        width,
        lhs,
        rhs,
        then,
        els,
    }) = expr.as_select_mut()
        && let Some(outcome) = same_comparison(fact, (*cond, *width, lhs, rhs))
    {
        let side = if outcome { then } else { els };
        *expr = std::mem::replace(side, Expr::number(0));
        decide(expr, fact);
        return;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        decide(child, fact);
    }
}

fn same_comparison(fact: Fact<'_>, test: Test<'_>) -> Option<bool> {
    let ((known, known_width, left, right), holds) = fact;
    let (cond, width, lhs, rhs) = test;
    let flags = |cond: Cond| matches!(cond, Cond::Mi | Cond::Pl | Cond::Vs | Cond::Vc);
    if flags(known) || flags(cond) || known_width != width {
        return None;
    }
    let cond = if (lhs, rhs) == (left, right) {
        cond
    } else if (lhs, rhs) == (right, left) {
        cond.swap()?
    } else {
        return None;
    };
    if cond == known {
        Some(holds)
    } else if cond == known.invert() {
        Some(!holds)
    } else if (known == Cond::Eq) == holds && matches!(known, Cond::Eq | Cond::Ne) {
        // The values are equal, which decides every comparison between them.
        Some(vlk_ir::ir::semantics::holds(cond, 0, 0, 64))
    } else {
        None
    }
}

#[cfg(test)]
mod tests;
