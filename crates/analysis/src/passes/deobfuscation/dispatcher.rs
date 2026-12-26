//! Bypass decision blocks only when every incoming state is constant.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::cfg::{Closure, UnusedStarts, closed};
use vlk_ir::ir::{Block, Expr, FunctionIr, Select, Stmt, StmtKind};

pub(super) fn remove(ir: &mut FunctionIr) -> usize {
    crate::observer::checked("passes::deobfuscation::dispatcher", ir, remove_unchecked)
}

fn remove_unchecked(ir: &mut FunctionIr) -> usize {
    vlk_base::timing::scope!("deobfuscation::dispatcher");
    if !ir
        .code
        .blocks
        .iter()
        .skip(1)
        .any(|block| state_register(block).is_some())
    {
        return 0;
    }
    // A call unwinds from within its block, where the state may differ from that at the end.
    if !ir.code.landing_pads.is_empty() || !closed(&ir.code.blocks, &[], Closure::Branches) {
        return 0;
    }
    let mut removed = 0;
    // Each success deletes at least one decision block, and may let another go.
    loop {
        let before = removed;
        let headers: Vec<u64> = ir
            .code
            .blocks
            .iter()
            .skip(1)
            .filter(|block| state_register(block).is_some())
            .map(|block| block.start)
            .collect();
        for start in headers {
            if let Some(header) = ir.code.blocks.iter().position(|block| block.start == start)
                && let Some(state) = state_register(&ir.code.blocks[header])
                && let Some(count) = rewrite(ir, header, state)
            {
                removed += count;
            }
        }
        if removed == before {
            return removed;
        }
    }
}

fn state_register(block: &Block) -> Option<RegisterIndex> {
    if block.stmts.len() != 1 {
        return None;
    }
    let mut reads = FxHashSet::default();
    match &block.stmts[0].kind {
        StmtKind::Brif { lhs, rhs, .. } => {
            if !super::total(lhs) || !super::total(rhs) {
                return None;
            }
            vlk_ir::ir::visit::collect_reads(lhs, &mut reads);
            vlk_ir::ir::visit::collect_reads(rhs, &mut reads);
        }
        StmtKind::Switch { index, .. } if super::total(index) => {
            vlk_ir::ir::visit::collect_reads(index, &mut reads);
        }
        _ => return None,
    }
    if reads.len() != 1 {
        return None;
    }
    reads
        .into_iter()
        .next()
        .filter(|register| *register >= vlk_ir::ir::VARIABLE_BASE)
}

fn dispatcher_block(block: &Block, state: RegisterIndex) -> bool {
    block.stmts.is_empty()
        || matches!(
            block.stmts.as_slice(),
            [Stmt {
                kind: StmtKind::Br { .. },
                ..
            }]
        )
        || state_register(block) == Some(state)
}

fn resolve(
    ir: &FunctionIr,
    starts: &FxHashMap<u64, usize>,
    region: &FxHashSet<usize>,
    header: usize,
    state: RegisterIndex,
    value: u64,
) -> Option<u64> {
    let known = |index| (index == state).then_some(value);
    let mut at = header;
    let mut seen = FxHashSet::default();
    while region.contains(&at) {
        if !seen.insert(at) {
            return None;
        }
        let fallthrough = ir.code.blocks.get(at + 1).map(|block| block.start);
        let next = match ir.code.blocks[at].stmts.last() {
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
            }) => {
                let a = vlk_ir::ir::semantics::evaluate(lhs, &known)?;
                let b = vlk_ir::ir::semantics::evaluate(rhs, &known)?;
                if vlk_ir::ir::semantics::holds(*cond, a, b, u32::from(*width)) {
                    Some(*target)
                } else {
                    fallthrough
                }
            }
            Some(Stmt {
                kind:
                    StmtKind::Switch {
                        width,
                        index,
                        cases,
                        default,
                        ..
                    },
                ..
            }) => {
                let value = vlk_ir::ir::semantics::evaluate(index, &known)?;
                vlk_ir::ir::semantics::case_taken(value, *width, cases, *default)
            }
            Some(Stmt {
                kind: StmtKind::Br { target, .. },
                ..
            }) => Some(*target),
            None => fallthrough,
            _ => None,
        };
        at = *starts.get(&next?)?;
    }
    Some(ir.code.blocks[at].start)
}

fn constants(expr: &Expr) -> Option<Vec<u64>> {
    match expr {
        Expr::Const(value, _) => Some(vec![*value]),
        Expr::Select(select)
            if let Select {
                then,
                els,
                lhs,
                rhs,
                ..
            } = &**select
                && super::total(lhs)
                && super::total(rhs) =>
        {
            match (then, els) {
                (Expr::Const(a, _), Expr::Const(b, _)) => Some(vec![*a, *b]),
                _ => None,
            }
        }
        _ => None,
    }
}

struct Transition {
    value: Expr,
    targets: FxHashMap<u64, Vec<u64>>,
}

struct Transitions {
    edits: FxHashMap<usize, Transition>,
    state_count: usize,
}

fn region(
    ir: &FunctionIr,
    successors: &vlk_ir::ir::cfg::Lists<usize>,
    header: usize,
    state: RegisterIndex,
) -> FxHashSet<usize> {
    let mut region = FxHashSet::default();
    let mut pending = vec![header];
    while let Some(at) = pending.pop() {
        if dispatcher_block(&ir.code.blocks[at], state) && region.insert(at) {
            pending.extend(&successors[at]);
        }
    }
    // Empty return-to-dispatcher blocks are shared by the case bodies.
    loop {
        let mut added = false;
        for (at, (block, next)) in ir
            .code
            .blocks
            .iter()
            .zip(successors.iter())
            .enumerate()
            .skip(1)
        {
            if region.contains(&at)
                || !matches!(
                    block.stmts.as_slice(),
                    [Stmt {
                        kind: StmtKind::Br { .. },
                        ..
                    }]
                )
            {
                continue;
            }
            if let [next] = next[..]
                && region.contains(&next)
            {
                region.insert(at);
                added = true;
            }
        }
        if !added {
            break;
        }
    }
    region
}

fn prove_transitions(
    ir: &FunctionIr,
    successors: &vlk_ir::ir::cfg::Lists<usize>,
    region: &FxHashSet<usize>,
    state: RegisterIndex,
) -> Option<Transitions> {
    // Unknown state definitions anywhere in the function require the original CFG.
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let written = vlk_ir::ir::visit::statement_writes(stmt);
        if !written.contains(&state) {
            continue;
        }
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if dest.width == 32 || dest.width == 64 => {
                constants(value)?;
            }
            _ => return None,
        }
    }
    let predecessors = successors.reversed();
    let starts = vlk_ir::ir::cfg::index(&ir.code.blocks);
    let mut edits = FxHashMap::default();
    let mut states = FxHashSet::default();
    for (at, next) in successors.iter().enumerate() {
        if region.contains(&at) {
            continue;
        }
        let entries: Vec<usize> = next
            .iter()
            .copied()
            .filter(|next| region.contains(next))
            .collect();
        if entries.is_empty() {
            continue;
        }
        // The state must be fixed before this edge; do not speculate through joins.
        let mut from = at;
        let mut seen = FxHashSet::default();
        let value = loop {
            if !seen.insert(from) {
                return None;
            }
            if let Some((position, dest, value)) = ir.code.blocks[from]
                .stmts
                .iter()
                .enumerate()
                .rev()
                .find_map(|(position, stmt)| match &stmt.kind {
                    StmtKind::Assign { dest, value, .. } if dest.index == state => {
                        Some((position, dest, value))
                    }
                    _ => None,
                })
            {
                let mut value = value.clone();
                let mask = vlk_ir::ir::semantics::mask(u32::from(dest.width));
                match &mut value {
                    Expr::Const(value, _) => *value &= mask,
                    Expr::Select(select) => {
                        let Select {
                            then,
                            els,
                            lhs,
                            rhs,
                            ..
                        } = &mut **select;
                        // Reusing the condition is valid only while its operands
                        // still have the values read by the state assignment.
                        let mut reads = FxHashSet::default();
                        vlk_ir::ir::visit::collect_reads(lhs, &mut reads);
                        vlk_ir::ir::visit::collect_reads(rhs, &mut reads);
                        if reads.contains(&state)
                            || from != at
                            || !matches!(
                                ir.code.blocks[from].stmts.get(position + 1..),
                                Some(
                                    [] | [Stmt {
                                        kind: StmtKind::Br { .. },
                                        ..
                                    }]
                                )
                            )
                        {
                            return None;
                        }
                        for arm in [then, els] {
                            let Expr::Const(value, _) = arm else {
                                return None;
                            };
                            *value &= mask;
                        }
                    }
                    _ => return None,
                }
                break value;
            }
            if predecessors[from].len() != 1 {
                return None;
            }
            let [previous] = &predecessors[from] else {
                return None;
            };
            if region.contains(previous) {
                return None;
            }
            from = *previous;
        };
        let values = constants(&value)?;
        states.extend(values.iter().copied());
        let mut targets = FxHashMap::default();
        for entry in entries {
            let mut resolved = Vec::new();
            for value in &values {
                resolved.push(resolve(ir, &starts, region, entry, state, *value)?);
            }
            targets.insert(ir.code.blocks[entry].start, resolved);
        }
        if values.len() == 2 && next.len() != 1 {
            return None;
        }
        edits.insert(at, Transition { value, targets });
    }
    if edits.is_empty() || states.len() < 2 {
        return None;
    }
    Some(Transitions {
        edits,
        state_count: states.len(),
    })
}

fn edit_blocks(ir: &FunctionIr, edits: &FxHashMap<usize, Transition>) -> Option<Vec<Block>> {
    let mut blocks = Vec::new();
    let mut starts = UnusedStarts::of(ir);
    for (at, original) in ir.code.blocks.iter().enumerate() {
        let mut block = original.clone();
        if let Some(Transition { value, targets }) = edits.get(&at) {
            if let Some(Select {
                cond,
                width,
                lhs,
                rhs,
                ..
            }) = value.as_select()
            {
                let resolved = targets.values().next()?;
                if matches!(
                    block.stmts.last(),
                    Some(Stmt {
                        kind: StmtKind::Br { .. },
                        ..
                    })
                ) {
                    block.stmts.pop();
                }
                block.stmts.push(Stmt::branch_if(
                    *cond,
                    *width,
                    lhs.clone(),
                    rhs.clone(),
                    resolved[0],
                ));
                blocks.push(block);
                blocks.push(Block {
                    start: starts.take(),
                    stmts: vec![Stmt::branch(resolved[1])],
                });
                continue;
            }
            match block.stmts.last_mut() {
                Some(Stmt {
                    kind: StmtKind::Br { target, .. },
                    ..
                })
                | Some(Stmt {
                    kind: StmtKind::Brif { target, .. },
                    ..
                }) => {
                    if let Some(resolved) = targets.get(target) {
                        *target = resolved[0];
                    }
                }
                Some(Stmt {
                    kind: StmtKind::Switch { .. },
                    ..
                }) => return None,
                _ => {}
            }
            let fallthrough = ir
                .code
                .blocks
                .get(at + 1)
                .and_then(|next| targets.get(&next.start));
            if let Some(resolved) = fallthrough {
                if matches!(
                    block.stmts.last(),
                    Some(Stmt {
                        kind: StmtKind::Brif { .. },
                        ..
                    })
                ) {
                    blocks.push(block);
                    blocks.push(Block {
                        start: starts.take(),
                        stmts: vec![Stmt::branch(resolved[0])],
                    });
                    continue;
                }
                if !matches!(
                    block.stmts.last(),
                    Some(Stmt {
                        kind: StmtKind::Br { .. },
                        ..
                    })
                ) {
                    block.stmts.push(Stmt::branch(resolved[0]));
                }
            }
        }
        blocks.push(block);
    }
    Some(blocks)
}

fn rewrite(ir: &mut FunctionIr, header: usize, state: RegisterIndex) -> Option<usize> {
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let successors = &cfg.successors;
    let region = region(ir, successors, header, state);
    if region.contains(&0) {
        return None;
    }
    let decisions = region
        .iter()
        .filter(|at| state_register(&ir.code.blocks[**at]) == Some(state))
        .count();
    if decisions < 2
        && !matches!(
            ir.code.blocks[header].stmts.last(),
            Some(Stmt {
                kind: StmtKind::Switch { .. },
                ..
            })
        )
    {
        return None;
    }
    let transitions = prove_transitions(ir, successors, &region, state)?;
    let blocks = edit_blocks(ir, &transitions.edits)?;
    let original = std::mem::replace(&mut ir.code.blocks, blocks.into());
    let reached = vlk_ir::ir::cfg::Cfg::of(ir);
    if region.iter().any(|at| reached.reaches(original[*at].start)) {
        ir.code.blocks = original;
        return None;
    }
    ir.code.blocks.retain(|block| reached.reaches(block.start));
    Some(transitions.state_count)
}
