use rustc_hash::FxHashSet;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind};

/// The first address given to a copied block: no code lies this high, so
/// the copies' starts never meet a real one.
const COPY_ADDRESS_BASE: u64 = 0xc000_0000_0000_0000;

/// Copies each short block that several branches enter and that only assigns, stores or
/// calls into each of them, so the branches meet where structuring needs no `goto`.
pub(super) fn tail_duplicated(ir: &FunctionIr) -> Option<FunctionIr> {
    let mut ir = ir.clone();
    let mut next_copy = COPY_ADDRESS_BASE;
    let mut changed = false;
    let mut candidate = 1;
    let mut incoming = None;
    while candidate < ir.blocks.len() {
        let block = &ir.blocks[candidate];
        let short = block.stmts.len() <= 3
            && block.start < COPY_ADDRESS_BASE
            // Keep shared constant setup together instead of repeating it in each arm.
            && !(block.stmts.iter().filter(|stmt| matches!(&stmt.kind, StmtKind::Assign { .. })).count() >= 2
                && block.stmts.iter().all(|stmt| {
                    matches!(&stmt.kind, StmtKind::Assign { value: vlk_ir::ir::Expr::Const(_), .. }
                        | StmtKind::Br { .. })
                }))
            && block.stmts.iter().enumerate().all(|(position, stmt)| {
                is_straight_line_statement(stmt)
                    || (position + 1 == block.stmts.len()
                        && matches!(&stmt.kind, StmtKind::Br { .. }))
            });
        let follow = match block.stmts.last() {
            Some(Stmt {
                kind: StmtKind::Br { target, .. },
                ..
            }) => Some(*target),
            _ => ir.blocks.get(candidate + 1).map(|next| next.start),
        };
        let (true, Some(follow)) = (short, follow) else {
            candidate += 1;
            continue;
        };
        let predecessors = incoming.get_or_insert_with(|| {
            let mut incoming = vlk_ir::ir::cfg::Cfg::normal(&ir.blocks).predecessors;
            for entering in &mut incoming {
                entering.dedup();
            }
            incoming
        });
        let entered = &predecessors[candidate];
        // A landing pad is also entered by exceptions, so it stays where they arrive.
        if entered.len() < 2
            || entered.contains(&candidate)
            || landing_pad(&ir, ir.blocks[candidate].start)
        {
            candidate += 1;
            continue;
        }
        let start = ir.blocks[candidate].start;
        let body: Vec<Stmt> = ir.blocks[candidate]
            .stmts
            .iter()
            .filter(|stmt| is_straight_line_statement(stmt))
            .cloned()
            .chain(std::iter::once(Stmt {
                at: ir.blocks[candidate]
                    .stmts
                    .last()
                    .filter(|stmt| matches!(&stmt.kind, StmtKind::Br { .. }))
                    .and_then(Stmt::origin),
                kind: StmtKind::Br { target: follow },
            }))
            .collect();
        // Each branch to the block goes to a copy of its own; one falling
        // into it falls into a copy placed after it.
        let mut copies = Vec::new();
        for from in entered {
            let copy = next_copy;
            next_copy += 1;
            let falls = *from + 1 == candidate
                && !matches!(
                    ir.blocks[*from].stmts.last(),
                    Some(
                        Stmt {
                            kind: StmtKind::Br { .. },
                            ..
                        } | Stmt {
                            kind: StmtKind::Switch { .. },
                            ..
                        }
                    )
                );
            if let Some(last) = ir.blocks[*from].stmts.last_mut() {
                retarget(last, start, copy);
            }
            copies.push((*from, copy, falls));
        }
        // Copies a block falls into go right after it; the others at the end.
        let mut fallthrough = None;
        for (from, copy, falls) in copies {
            let block = vlk_ir::ir::Block {
                start: copy,
                stmts: body.clone(),
            };
            if falls {
                fallthrough = Some((from, block));
            } else {
                ir.blocks.push(block);
            }
        }
        ir.blocks.remove(candidate);
        if let Some((from, block)) = fallthrough {
            ir.blocks.insert(from + 1, block);
        }
        changed = true;
        // Removing and inserting blocks changes both indices and edges.
        incoming = None;
    }
    changed.then_some(ir)
}

fn landing_pad(ir: &FunctionIr, start: u64) -> bool {
    ir.landing_pads.iter().any(|(pad, _)| *pad == start)
}

fn is_straight_line_statement(stmt: &Stmt) -> bool {
    matches!(
        &stmt.kind,
        StmtKind::Assign { .. } | StmtKind::Store { .. } | StmtKind::Call(_)
    )
}

/// A test a compiler copied into several branches before shared code, made once in a
/// block of its own they all jump to.
pub(super) fn merged_checks(ir: &FunctionIr) -> Option<FunctionIr> {
    use vlk_ir::ir::Cond;
    let original = ir;
    let starts = vlk_ir::ir::cfg::index(&ir.blocks);
    let settle = |target| super::short_circuit::follow_branches(ir, &starts, target);
    // Each conditional exit as (cond, lhs, rhs, taken, otherwise), the
    // condition put the way that compares smaller first.
    type Exit = (Cond, Expr, Expr, u64, u64);
    let mut exits: Vec<(usize, Exit)> = Vec::new();
    for (position, block) in ir.blocks.iter().enumerate() {
        let Some(Stmt {
            kind:
                StmtKind::Brif {
                    cond,
                    lhs,
                    rhs,
                    target,
                    ..
                },
            ..
        }) = block.stmts.last()
        else {
            continue;
        };
        let Some(next) = ir.blocks.get(position + 1) else {
            continue;
        };
        let (taken, otherwise) = (settle(*target), settle(next.start));
        let (lhs, rhs) = (
            &stored_operand(&block.stmts, lhs),
            &stored_operand(&block.stmts, rhs),
        );
        let exit = if taken <= otherwise {
            (*cond, lhs.clone(), rhs.clone(), taken, otherwise)
        } else {
            (cond.invert(), lhs.clone(), rhs.clone(), otherwise, taken)
        };
        exits.push((position, exit));
    }
    let mut ir = ir.clone();
    let mut next_copy = COPY_ADDRESS_BASE + 0x1000_0000;
    let mut changed = false;
    let mut done = vec![false; exits.len()];
    for first in 0..exits.len() {
        if done[first] {
            continue;
        }
        let same: Vec<usize> = (first..exits.len())
            .filter(|other| !done[*other] && exits[*other].1 == exits[first].1)
            .collect();
        if same.len() < 2 {
            continue;
        }
        let (cond, lhs, rhs, taken, otherwise) = exits[first].1.clone();
        let check = next_copy;
        next_copy += 2;
        for member in &same {
            done[*member] = true;
            let block = &mut ir.blocks[exits[*member].0];
            block.stmts.pop();
            block.stmts.push(Stmt::branch(check));
        }
        // The test falls into a jump to the other place.
        ir.blocks.push(vlk_ir::ir::Block {
            start: check,
            stmts: vec![Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond,
                    lhs,
                    rhs,
                    target: taken,
                },
            }],
        });
        ir.blocks.push(vlk_ir::ir::Block {
            start: check + 1,
            stmts: vec![Stmt::branch(otherwise)],
        });
        changed = true;
    }
    if !changed {
        return None;
    }
    // A block only the old tests fell into is left behind.
    let before = reached(original);
    let after = reached(&ir);
    let mut position = 0;
    ir.blocks.retain(|_| {
        position += 1;
        after[position - 1] || !before.get(position - 1).copied().unwrap_or(false)
    });
    Some(ir)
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
        if **mask != Expr::Const(low_bytes(*width)) || stored != value.as_ref() {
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
                    disjoint(addr, *width, written, *written_width, None)
                        && loads_avoid(value, written, *written_width, None)
                        && loads_avoid(addr, written, *written_width, None)
                }
                StmtKind::Assign { .. } => vlk_ir::ir::visit::statement_writes(later)
                    .iter()
                    .all(|register| !read.contains(register)),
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

fn low_bytes(width: u8) -> u64 {
    match width {
        8.. => u64::MAX,
        _ => (1 << (u32::from(width) * 8)) - 1,
    }
}

fn reached(ir: &FunctionIr) -> Vec<bool> {
    vlk_ir::ir::cfg::reach(&vlk_ir::ir::cfg::Cfg::normal(&ir.blocks).successors)
}

fn retarget(stmt: &mut Stmt, from: u64, to: u64) {
    let replace = |target: &mut u64| {
        if *target == from {
            *target = to;
        }
    };
    match &mut stmt.kind {
        StmtKind::Br { target, .. } | StmtKind::Brif { target, .. } => replace(target),
        StmtKind::Switch { cases, default, .. } => {
            for (_, target) in cases {
                replace(target);
            }
            if let Some(target) = default {
                replace(target);
            }
        }
        _ => {}
    }
}

/// The function with each branch to a block that only jumps on sent to
/// where the jumps end, and such blocks nothing reaches any more dropped.
pub(super) fn threaded(ir: &FunctionIr) -> Option<FunctionIr> {
    let only_jump = |stmts: &[Stmt]| match stmts {
        [
            Stmt {
                kind: StmtKind::Br { target, .. },
                ..
            },
        ] => Some(*target),
        _ => None,
    };
    let jumps: rustc_hash::FxHashMap<u64, u64> = ir
        .blocks
        .iter()
        .skip(1)
        .filter_map(|block| {
            let Some(jump) = only_jump(&block.stmts) else {
                return None;
            };
            Some((block.start, jump))
        })
        .collect();
    if jumps.is_empty() {
        return None;
    }
    let end = |mut target: u64| {
        for _ in 0..8 {
            match jumps.get(&target) {
                Some(next) if *next != target => target = *next,
                _ => break,
            }
        }
        target
    };
    let mut ir = ir.clone();
    let mut changed = false;
    for block in &mut ir.blocks {
        let Some(last) = block.stmts.last_mut() else {
            continue;
        };
        let mut redirect = |target: &mut u64| {
            let threaded = end(*target);
            if threaded != *target {
                *target = threaded;
                changed = true;
            }
        };
        match &mut last.kind {
            StmtKind::Br { target, .. } | StmtKind::Brif { target, .. } => redirect(target),
            StmtKind::Switch { cases, default, .. } => {
                for (_, target) in cases {
                    redirect(target);
                }
                if let Some(target) = default {
                    redirect(target);
                }
            }
            _ => {}
        }
    }
    if !changed {
        return None;
    }
    // A jump-only block stays while anything still falls or branches to it,
    // or exceptions arrive at it.
    let reached: rustc_hash::FxHashSet<usize> = vlk_ir::ir::cfg::Cfg::normal(&ir.blocks)
        .successors
        .into_iter()
        .flatten()
        .collect();
    let pads: Vec<bool> = ir
        .blocks
        .iter()
        .map(|block| landing_pad(&ir, block.start))
        .collect();
    let mut position = 0;
    ir.blocks.retain(|block| {
        position += 1;
        position == 1
            || reached.contains(&(position - 1))
            || pads[position - 1]
            || only_jump(&block.stmts).is_none()
    });
    Some(ir)
}

/// A compiler that knows `i == n` where a loop ends sends the exit straight to where a
/// later `if (i != n)` would go, making that test a join reachable only by a goto.
/// Through the test again, the exit meets the other paths before it.
pub(super) fn unthreaded(ir: &FunctionIr) -> Option<FunctionIr> {
    use vlk_ir::ir::{Block, Cond, Expr};
    type Test<'a> = (usize, Cond, &'a Expr, &'a Expr, u64, u64);
    let tests: Vec<Test> = ir
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(position, block)| match block.stmts.as_slice() {
            [
                Stmt {
                    kind:
                        StmtKind::Brif {
                            cond,
                            lhs,
                            rhs,
                            target,
                            ..
                        },
                    ..
                },
            ] => {
                let Some(next) = ir.blocks.get(position + 1) else {
                    return None;
                };
                let next = next.start;
                Some((position, *cond, lhs, rhs, *target, next))
            }
            _ => None,
        })
        .collect();
    if tests.is_empty() {
        return None;
    }
    let starts = vlk_ir::ir::cfg::index(&ir.blocks);
    let settle = |target| super::short_circuit::follow_branches(ir, &starts, target);
    let original = ir;
    let mut ir = ir.clone();
    let mut next_copy = COPY_ADDRESS_BASE + 0x2000_0000;
    let mut jumps: Vec<(usize, u64)> = Vec::new();
    let mut changed = false;
    for position in 0..ir.blocks.len() {
        // A test sent on to another would go back and forth with it.
        if tests.iter().any(|(test, ..)| *test == position) {
            continue;
        }
        let Some(Stmt {
            kind:
                StmtKind::Brif {
                    cond,
                    lhs,
                    rhs,
                    target,
                    ..
                },
            ..
        }) = ir.blocks[position].stmts.last()
        else {
            continue;
        };
        let Some(fallthrough) = ir.blocks.get(position + 1).map(|block| block.start) else {
            continue;
        };
        let (cond, lhs, rhs, target) = (*cond, lhs.clone(), rhs.clone(), *target);
        for (edge, holds) in [(target, true), (fallthrough, false)] {
            let again = tests
                .iter()
                .find(|(test, other, left, right, taken, otherwise)| {
                    *test != position
                        && settle(original.blocks[*test].start) != settle(edge)
                        && implied((cond, &lhs, &rhs, holds), (*other, left, right)).is_some_and(
                            |outcome| {
                                settle(edge) == settle(if outcome { *taken } else { *otherwise })
                            },
                        )
                });
            let Some((test, ..)) = again else {
                continue;
            };
            let start = ir.blocks[*test].start;
            if holds {
                if let Some(Stmt {
                    kind: StmtKind::Brif { target, .. },
                    ..
                }) = ir.blocks[position].stmts.last_mut()
                {
                    *target = start;
                }
            } else {
                jumps.push((position, start));
            }
            changed = true;
        }
    }
    if !changed {
        return None;
    }
    // Later positions first, so the earlier ones stay where they were.
    for (position, start) in jumps.into_iter().rev() {
        ir.blocks.insert(
            position + 1,
            Block {
                start: next_copy,
                stmts: vec![Stmt::branch(start)],
            },
        );
        next_copy += 1;
    }
    // A block only the old branches went to is left behind.
    let before: rustc_hash::FxHashMap<u64, bool> = original
        .blocks
        .iter()
        .zip(reached(original))
        .map(|(block, reached)| (block.start, reached))
        .collect();
    let after = reached(&ir);
    let mut position = 0;
    ir.blocks.retain(|block| {
        position += 1;
        after[position - 1] || !before.get(&block.start).copied().unwrap_or(false)
    });
    Some(ir)
}

type Fact<'a> = (
    vlk_ir::ir::Cond,
    &'a vlk_ir::ir::Expr,
    &'a vlk_ir::ir::Expr,
    bool,
);

/// What a test `(cond, lhs, rhs)` comes to where `fact` is known to hold or not: when the
/// two compare the same values, or when the test's operands come to constants once each
/// selection made on the fact's comparison takes the side the fact decides.
fn implied(
    fact: Fact<'_>,
    test: (vlk_ir::ir::Cond, &vlk_ir::ir::Expr, &vlk_ir::ir::Expr),
) -> Option<bool> {
    if let Some(outcome) = same_comparison(fact, test) {
        return Some(outcome);
    }
    use vlk_ir::ir::semantics;
    let (cond, lhs, rhs) = test;
    let value = |operand: &vlk_ir::ir::Expr| {
        let mut operand = operand.clone();
        decide(&mut operand, fact);
        semantics::evaluate(&operand, &|_| None)
    };
    let bits = semantics::operand_width(lhs, rhs);
    Some(semantics::holds(cond, value(lhs)?, value(rhs)?, bits))
}

/// Replaces each selection on the fact's comparison with the side it takes.
fn decide(expr: &mut vlk_ir::ir::Expr, fact: Fact<'_>) {
    if let vlk_ir::ir::Expr::Select {
        cond,
        lhs,
        rhs,
        then,
        els,
    } = expr
        && let Some(outcome) = same_comparison(fact, (*cond, lhs, rhs))
    {
        let side = if outcome { then } else { els };
        *expr = std::mem::replace(side.as_mut(), vlk_ir::ir::Expr::Const(0));
        decide(expr, fact);
        return;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        decide(child, fact);
    }
}

fn same_comparison(
    fact: Fact<'_>,
    test: (vlk_ir::ir::Cond, &vlk_ir::ir::Expr, &vlk_ir::ir::Expr),
) -> Option<bool> {
    use vlk_ir::ir::Cond;
    let (known, left, right, holds) = fact;
    let (cond, lhs, rhs) = test;
    let flags = |cond: Cond| matches!(cond, Cond::Mi | Cond::Pl | Cond::Vs | Cond::Vc);
    if flags(known) || flags(cond) {
        return None;
    }
    let cond = if (lhs, rhs) == (left, right) {
        cond
    } else if (lhs, rhs) == (right, left) {
        match cond {
            Cond::Lt => Cond::Gt,
            Cond::Gt => Cond::Lt,
            Cond::Le => Cond::Ge,
            Cond::Ge => Cond::Le,
            Cond::Cc => Cond::Hi,
            Cond::Hi => Cond::Cc,
            Cond::Cs => Cond::Ls,
            Cond::Ls => Cond::Cs,
            other => other,
        }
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
mod tests {
    use super::COPY_ADDRESS_BASE;
    use vlk_base::target::Isa;
    use vlk_ir::ir::{Block, Cond, Expr, FunctionIr, Stmt, StmtKind};

    #[test]
    fn tail_copies_keep_source_order_and_refresh_edges_after_removal() {
        let branch = |target| Stmt::branch(target);
        let store = |value| Stmt::store(Expr::reg(7, 64), Expr::Const(value), 8);
        let switch = |first, second| Stmt {
            at: None,
            kind: StmtKind::Switch {
                index: Expr::reg(0, 64),
                cases: vec![(0, first), (1, first), (2, second)],
                default: Some(8),
                open: false,
            },
        };
        let conditional = |target| Stmt {
            at: None,
            kind: StmtKind::Brif {
                cond: Cond::Eq,
                lhs: Expr::reg(0, 64),
                rhs: Expr::Const(0),
                target,
            },
        };
        let ret = Stmt::ret(Expr::Const(0));
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        ir.blocks = vec![
            Block {
                start: 0,
                stmts: vec![switch(16, 32)],
            },
            Block {
                start: 8,
                stmts: vec![branch(16)],
            },
            Block {
                start: 16,
                stmts: vec![store(1), branch(24)],
            },
            Block {
                start: 24,
                stmts: vec![conditional(32)],
            },
            Block {
                start: 32,
                stmts: vec![store(2), branch(40)],
            },
            Block {
                start: 40,
                stmts: vec![ret.clone()],
            },
        ];
        let copied = super::tail_duplicated(&ir).expect("both stores have two incoming blocks");
        let base = COPY_ADDRESS_BASE;
        let expected = vec![
            Block {
                start: 0,
                stmts: vec![switch(base, base + 2)],
            },
            Block {
                start: 8,
                stmts: vec![branch(base + 1)],
            },
            Block {
                start: 24,
                stmts: vec![conditional(base + 3)],
            },
            Block {
                start: base + 3,
                stmts: vec![store(2), branch(40)],
            },
            Block {
                start: 40,
                stmts: vec![ret],
            },
            Block {
                start: base,
                stmts: vec![store(1), branch(24)],
            },
            Block {
                start: base + 1,
                stmts: vec![store(1), branch(24)],
            },
            Block {
                start: base + 2,
                stmts: vec![store(2), branch(40)],
            },
        ];
        assert_eq!(format!("{:?}", copied.blocks), format!("{expected:?}"));
    }

    #[test]
    fn equal_values_decide_every_comparison_and_the_selections_on_them() {
        use super::implied;
        let (a, b, c) = (Expr::reg(1, 64), Expr::reg(2, 64), Expr::reg(3, 64));
        // `a != b` is false: a and b are equal.
        let equal = (Cond::Ne, &a, &b, false);
        assert_eq!(implied(equal, (Cond::Cc, &a, &b)), Some(false));
        assert_eq!(implied(equal, (Cond::Ls, &b, &a)), Some(true));
        assert_eq!(implied(equal, (Cond::Ge, &a, &b)), Some(true));
        // `a < b` holding says nothing about whether they are equal the other way round.
        assert_eq!(implied((Cond::Lt, &a, &b, true), (Cond::Le, &a, &b)), None);
        assert_eq!(implied((Cond::Lt, &a, &b, false), (Cond::Eq, &a, &b)), None);
        // (a < b ? -1 : 1) & 0x80000000 == 0, as a three-way compare's sign test.
        let sign = |left: &Expr, right: &Expr| {
            Expr::bin(
                vlk_ir::ir::BinOp::And,
                Expr::Select {
                    cond: Cond::Cc,
                    lhs: Box::new(left.clone()),
                    rhs: Box::new(right.clone()),
                    then: Box::new(Expr::Const(0xffff_ffff)),
                    els: Box::new(Expr::Const(0xffff_ffff_0000_0001)),
                },
                Expr::Const(0x8000_0000),
            )
        };
        let zero = Expr::Const(0);
        assert_eq!(implied(equal, (Cond::Eq, &sign(&a, &b), &zero)), Some(true));
        // A selection on other values, or a value read elsewhere, stays unknown.
        assert_eq!(implied(equal, (Cond::Eq, &sign(&a, &c), &zero)), None);
        assert_eq!(implied(equal, (Cond::Eq, &sign(&a, &b), &c)), None);
    }

    #[test]
    fn a_branch_past_a_three_way_compare_it_decided_goes_through_it_again() {
        // *r7 = r1; if (r1 != r2) goto test; goto join; test: if (sign of r1 <=> r2 is clear) goto join;
        let test = |rhs: u16| Stmt {
            at: None,
            kind: StmtKind::Brif {
                cond: Cond::Eq,
                lhs: Expr::bin(
                    vlk_ir::ir::BinOp::And,
                    Expr::Select {
                        cond: Cond::Cc,
                        lhs: Box::new(Expr::reg(1, 64)),
                        rhs: Box::new(Expr::reg(rhs, 64)),
                        then: Box::new(Expr::Const(0xffff_ffff)),
                        els: Box::new(Expr::Const(1)),
                    },
                    Expr::Const(0x8000_0000),
                ),
                rhs: Expr::Const(0),
                target: 40,
            },
        };
        let ret = |value| Stmt::ret(Expr::Const(value));
        let shape = |rhs| {
            let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
            ir.blocks = vec![
                Block {
                    start: 0,
                    stmts: vec![
                        Stmt::store(Expr::reg(7, 64), Expr::reg(1, 64), 8),
                        Stmt {
                            at: None,
                            kind: StmtKind::Brif {
                                cond: Cond::Ne,
                                lhs: Expr::reg(1, 64),
                                rhs: Expr::reg(2, 64),
                                target: 24,
                            },
                        },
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
        assert!(again.blocks.iter().any(|block| matches!(
            block.stmts.as_slice(),
            [Stmt {
                kind: StmtKind::Br { target: 24, .. },
                ..
            }]
        )));
        assert!(super::unthreaded(&shape(3)).is_none());
    }

    #[test]
    fn landing_pads_stay_where_exceptions_arrive() {
        let branch = |target| Stmt::branch(target);
        let store = |value| Stmt::store(Expr::reg(7, 64), Expr::Const(value), 8);
        let ret = Stmt::ret(Expr::Const(0));
        // Two landing pads jump to a third, which other calls reach, and the
        // entry branches to the first.
        let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
        ir.blocks = vec![
            Block {
                start: 0,
                stmts: vec![Stmt {
                    at: None,
                    kind: StmtKind::Brif {
                        cond: Cond::Eq,
                        lhs: Expr::reg(0, 64),
                        rhs: Expr::Const(0),
                        target: 8,
                    },
                }],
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
        ir.landing_pads = vec![(8, vec![(0, 4)]), (16, vec![(4, 8)]), (24, vec![(8, 12)])];
        assert!(super::tail_duplicated(&ir).is_none());
        let threaded = super::threaded(&ir).expect("the pads jump on to another block");
        let starts: Vec<u64> = threaded.blocks.iter().map(|block| block.start).collect();
        assert_eq!(starts, [0, 4, 8, 16, 24, 32]);
    }

    #[test]
    fn a_test_of_bytes_its_block_just_stored_merges_with_a_test_that_loads_them() {
        // A: *(u8 *)(r7 + 8) = r1; if ((r1 & 0xff) == 0xff) goto 40;
        // B: if (*(u8 *)(r7 + 8) == 0xff) goto 40;  both otherwise go to 48.
        let slot = Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(7, 64), Expr::Const(8));
        let shape = |between: Vec<Stmt>| {
            let mut stored = vec![Stmt::store(slot.clone(), Expr::reg(1, 64), 1)];
            stored.extend(between);
            stored.push(Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: Cond::Eq,
                    lhs: Expr::bin(vlk_ir::ir::BinOp::And, Expr::reg(1, 64), Expr::Const(0xff)),
                    rhs: Expr::Const(0xff),
                    target: 40,
                },
            });
            let jump = |target| Stmt::branch(target);
            let ret = |value| Stmt::ret(Expr::Const(value));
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
                            target: 24,
                        },
                    }],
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
                    stmts: vec![Stmt {
                        at: None,
                        kind: StmtKind::Brif {
                            cond: Cond::Eq,
                            lhs: Expr::Load {
                                addr: Box::new(slot.clone()),
                                width: 1,
                                signed: false,
                            },
                            rhs: Expr::Const(0xff),
                            target: 40,
                        },
                    }],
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
        assert!(merged.blocks.iter().any(|block| matches!(
            block.stmts.as_slice(),
            [Stmt { kind: StmtKind::Brif { lhs: Expr::Load { .. }, target: 40, .. }, .. }]
                if block.start >= COPY_ADDRESS_BASE
        )));
        // Once the byte or the stored value may have changed, the tests differ.
        let overwritten = Stmt::store(Expr::reg(6, 64), Expr::Const(0), 1);
        assert!(super::merged_checks(&shape(vec![overwritten])).is_none());
        let reassigned = Stmt::assign(
            vlk_ir::ir::RegRef {
                index: 1,
                width: 64,
            },
            Expr::Const(0),
        );
        assert!(super::merged_checks(&shape(vec![reassigned])).is_none());
    }
}
