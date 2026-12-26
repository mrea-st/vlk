use vlk_ir::ir::visit::statement_registers;
use vlk_ir::ir::{Expr, FunctionIr, Stmt, StmtKind};

fn same_assignment(left: &Stmt, right: &Stmt) -> bool {
    matches!(left.kind, StmtKind::Assign { .. }) && super::merge_exits::same_statement(left, right)
}

// Keep memory reads and potentially trapping operations in place.
fn safe_to_move_expression(expr: &Expr) -> bool {
    match expr {
        Expr::Const(..) | Expr::Reg { .. } => true,
        Expr::SignExtend { value, .. } => safe_to_move_expression(value),
        Expr::Bin {
            op:
                vlk_ir::ir::BinOp::Add
                | vlk_ir::ir::BinOp::Sub
                | vlk_ir::ir::BinOp::And
                | vlk_ir::ir::BinOp::Or
                | vlk_ir::ir::BinOp::Xor,
            lhs,
            rhs,
            ..
        } => safe_to_move_expression(lhs) && safe_to_move_expression(rhs),
        _ => false,
    }
}

fn movable(stmt: &Stmt) -> bool {
    match &stmt.kind {
        StmtKind::Assign { value, .. } => safe_to_move_expression(value),
        _ => false,
    }
}

fn independent(left: &Stmt, right: &Stmt) -> bool {
    if !matches!(&right.kind, StmtKind::Assign { value, .. } if safe_to_move_expression(value)) {
        return false;
    }
    let (left_writes, left_reads) = statement_registers(left);
    let (right_writes, right_reads) = statement_registers(right);
    left_writes
        .iter()
        .all(|register| !right_writes.contains(&register) && !right_reads.contains(&register))
        && right_writes
            .iter()
            .all(|register| !left_reads.contains(&register))
}

fn body_end(stmts: &[Stmt]) -> usize {
    if matches!(
        stmts.last(),
        Some(Stmt {
            kind: StmtKind::Br { .. },
            ..
        })
    ) {
        stmts.len() - 1
    } else {
        stmts.len()
    }
}

/// Move identical setup to joins, and identical branch prefixes before the test.
/// Only independent register assignments may be crossed; memory order is unchanged.
pub(super) fn share_assignments(ir: &FunctionIr) -> Option<FunctionIr> {
    if !ir.code.landing_pads.is_empty()
        || ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(&stmt.kind, StmtKind::BrIndirect { .. }))
    {
        return None;
    }
    let mut out = ir.clone();
    let mut changed = false;
    let mut edges = vlk_ir::ir::cfg::Lists::with_capacity(ir.code.blocks.len());
    for next in vlk_ir::ir::cfg::Cfg::of(ir).successors.iter() {
        let mut next = next.to_vec();
        next.sort_unstable();
        next.dedup();
        edges.push(next);
    }
    let incoming = edges.reversed();
    let later_incoming = incoming.iter().enumerate().skip(1);
    for (join, predecessors) in later_incoming {
        if predecessors.len() < 2
            || predecessors.contains(&join)
            || !predecessors.iter().all(|from| edges[*from] == [join])
        {
            continue;
        }
        let mut moved = Vec::new();
        loop {
            let first = &out.code.blocks[predecessors[0]].stmts;
            let end = body_end(first);
            let candidate = (0..end).rev().find_map(|at| {
                let stmt = &first[at];
                if !movable(stmt)
                    || !first[at + 1..end]
                        .iter()
                        .all(|other| independent(stmt, other))
                {
                    return None;
                }
                let mut positions = vec![at];
                for from in &predecessors[1..] {
                    let body = &out.code.blocks[*from].stmts;
                    let end = body_end(body);
                    let position = (0..end).rev().find(|position| {
                        same_assignment(&body[*position], stmt)
                            && body[*position + 1..end]
                                .iter()
                                .all(|other| independent(stmt, other))
                    })?;
                    positions.push(position);
                }
                Some((stmt.clone(), positions))
            });
            let Some((mut stmt, positions)) = candidate else {
                break;
            };
            for (from, position) in predecessors.iter().zip(positions) {
                let other = out.code.blocks[*from].stmts.remove(position);
                stmt.join_origins(&other);
            }
            moved.push(stmt);
            changed = true;
        }
        moved.reverse();
        out.code.blocks[join].stmts.splice(0..0, moved);
    }
    for (from, successors) in edges.iter().enumerate() {
        if successors.len() < 2
            || successors.contains(&from)
            || !successors
                .iter()
                .all(|to| *to != 0 && incoming[*to] == [from])
        {
            continue;
        }
        while let Some(mut stmt) = out.code.blocks[successors[0]].stmts.first().cloned() {
            if !movable(&stmt)
                || !successors.iter().all(|to| {
                    out.code.blocks[*to]
                        .stmts
                        .first()
                        .is_some_and(|other| same_assignment(other, &stmt))
                })
            {
                break;
            }
            let Some(test) = out.code.blocks[from].stmts.last() else {
                break;
            };
            let resolved = |target: &u64| ir.code.blocks.iter().any(|block| block.start == *target);
            let complete = match &test.kind {
                StmtKind::Brif {
                    target, lhs, rhs, ..
                } => {
                    resolved(target)
                        && from + 1 < ir.code.blocks.len()
                        && safe_to_move_expression(lhs)
                        && safe_to_move_expression(rhs)
                }
                StmtKind::Switch {
                    index,
                    cases,
                    default: Some(default),
                    ..
                } => {
                    safe_to_move_expression(index)
                        && resolved(default)
                        && cases.iter().all(|(_, target)| resolved(target))
                }
                _ => false,
            };
            if !complete {
                break;
            }
            let writes = vlk_ir::ir::visit::statement_writes(&stmt);
            let reads = vlk_ir::ir::visit::statement_reads(test);
            if writes.iter().any(|register| reads.contains(&register)) {
                break;
            }
            for to in successors {
                let other = out.code.blocks[*to].stmts.remove(0);
                stmt.join_origins(&other);
            }
            let end = out.code.blocks[from].stmts.len() - 1;
            out.code.blocks[from].stmts.insert(end, stmt);
            changed = true;
        }
    }
    changed.then_some(out)
}

#[cfg(test)]
mod tests;
