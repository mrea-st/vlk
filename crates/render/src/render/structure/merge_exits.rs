use rustc_hash::FxHashMap;

use vlk_ir::ir::cfg::{Cfg, UnusedStarts};
use vlk_ir::ir::{Block, Expr, FunctionIr, RegRef, Stmt, StmtKind};

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) enum Statement {
    Assign(RegRef, Expr),
    Store(Expr, Expr, u8),
    Return(Expr),
    Branch(u64),
}

pub(super) fn comparable_statement(stmt: &Stmt) -> Option<Statement> {
    match &stmt.kind {
        StmtKind::Assign { dest, value, .. } => Some(Statement::Assign(*dest, value.clone())),
        StmtKind::Store {
            addr, value, width, ..
        } => Some(Statement::Store(addr.clone(), value.clone(), *width)),
        StmtKind::Ret { value, .. } => Some(Statement::Return(value.clone())),
        StmtKind::Br { target, .. } => Some(Statement::Branch(*target)),
        _ => None,
    }
}

pub(super) fn same_statement(left: &Stmt, right: &Stmt) -> bool {
    match (left, right) {
        (
            Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            },
            Stmt {
                kind:
                    StmtKind::Assign {
                        dest: other_dest,
                        value: other_value,
                        ..
                    },
                ..
            },
        ) => dest == other_dest && value == other_value,
        (
            Stmt {
                kind: StmtKind::Store {
                    addr, value, width, ..
                },
                ..
            },
            Stmt {
                kind:
                    StmtKind::Store {
                        addr: other_addr,
                        value: other_value,
                        width: other_width,
                        ..
                    },
                ..
            },
        ) => width == other_width && addr == other_addr && value == other_value,
        (
            Stmt {
                kind: StmtKind::Ret { value, .. },
                ..
            },
            Stmt {
                kind: StmtKind::Ret { value: other, .. },
                ..
            },
        ) => value == other,
        (
            Stmt {
                kind: StmtKind::Br { target, .. },
                ..
            },
            Stmt {
                kind: StmtKind::Br { target: other, .. },
                ..
            },
        ) => target == other,
        _ => false,
    }
}

/// Whether every way on from the block that dominates `members` and returns ends in one of
/// them, so that code they share follows without a jump.
fn meet(ir: &FunctionIr, graph: &Cfg, members: &[usize]) -> bool {
    let dominators = graph.dominators();
    let mut top = members[0];
    while !members
        .iter()
        .all(|member| dominators.dominates(top, *member))
    {
        match dominators.idom[top] {
            Some(parent) => top = parent,
            None => return false,
        }
    }
    if members.contains(&top) {
        return false;
    }
    let mut seen = rustc_hash::FxHashSet::default();
    let mut pending = vec![top];
    while let Some(block) = pending.pop() {
        if members.contains(&block) || !seen.insert(block) {
            continue;
        }
        if !dominators.dominates(top, block)
            || graph.successors[block].contains(&top)
            || matches!(
                ir.blocks[block].stmts.last(),
                Some(
                    Stmt {
                        kind: StmtKind::Ret { .. },
                        ..
                    } | Stmt {
                        kind: StmtKind::ExceptionReturn,
                        ..
                    }
                )
            )
        {
            return false;
        }
        pending.extend(&graph.successors[block]);
    }
    true
}

/// Share exact suffixes, including their explicit successor. Calls and
/// exception regions stay at their original addresses.
pub(in crate::render) fn merged(ir: &FunctionIr) -> Option<FunctionIr> {
    if !ir.landing_pads.is_empty()
        || ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(&stmt.kind, StmtKind::BrIndirect { .. }))
        || !matches!(
            ir.blocks.last().and_then(|block| block.stmts.last()),
            Some(
                Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::Br { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::Trap(_),
                    ..
                } | Stmt {
                    kind: StmtKind::ExceptionReturn,
                    ..
                } | Stmt {
                    kind: StmtKind::Switch { .. },
                    ..
                }
            )
        )
    {
        return None;
    }
    let shared = super::motion::share_assignments(ir);
    let ir = shared.as_ref().unwrap_or(ir);
    // Intern suffixes from the end, so each statement is visited once.
    let mut suffixes = FxHashMap::default();
    let mut occurrences: Vec<Vec<(usize, usize)>> = Vec::new();
    for (block_index, block) in ir.blocks.iter().enumerate() {
        if !matches!(
            block.stmts.last(),
            Some(
                Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::Br { .. },
                    ..
                }
            )
        ) {
            continue;
        }
        let mut suffix = 0;
        let reversed_statements = block.stmts.iter().enumerate().rev();
        for (position, stmt) in reversed_statements {
            let Some(key) = comparable_statement(stmt) else {
                break;
            };
            // Only the final statement may transfer control.
            if position + 1 < block.stmts.len()
                && matches!(&stmt.kind, StmtKind::Ret { .. } | StmtKind::Br { .. })
            {
                break;
            }
            let next = suffixes.len() + 1;
            suffix = *suffixes.entry((key, suffix)).or_insert(next);
            if occurrences.len() < suffix {
                occurrences.push(Vec::new());
            }
            occurrences[suffix - 1].push((block_index, position));
        }
    }
    let mut groups: Vec<_> = occurrences
        .into_iter()
        .filter(|group| group.len() > 1 && ir.blocks[group[0].0].stmts.len() - group[0].1 > 1)
        .collect();
    groups.sort_by_key(|group| {
        std::cmp::Reverse(
            (ir.blocks[group[0].0].stmts.len() - group[0].1 - 1).saturating_mul(group.len() - 1),
        )
    });
    if groups.is_empty() {
        return shared;
    }
    let mut merged = ir.clone();
    let mut used = vec![false; ir.blocks.len()];
    let graph = Cfg::of(ir);
    let mut starts = UnusedStarts::of(ir);
    let mut changed = false;
    for group in groups {
        let members: Vec<_> = group
            .into_iter()
            .filter(|(block, _)| !used[*block])
            .collect();
        let Some((first, position)) = members.first().copied() else {
            continue;
        };
        let blocks: Vec<usize> = members.iter().map(|(block, _)| *block).collect();
        let lines = ir.blocks[first].stmts.len() - position - 1;
        if blocks.len() < 2
            || super::node::repeats_well(lines * (blocks.len() - 1), blocks.len())
                && !meet(ir, &graph, &blocks)
        {
            continue;
        }
        let address = starts.take();
        let mut stmts = ir.blocks[first].stmts[position..].to_vec();
        for (offset, stmt) in stmts.iter_mut().enumerate() {
            if members.iter().any(|(block, position)| {
                ir.blocks[*block].stmts[*position + offset].origin() != stmt.origin()
            }) {
                stmt.set_origin(None);
            }
        }
        for (block, position) in members {
            used[block] = true;
            merged.blocks[block].stmts.truncate(position);
            merged.blocks[block].stmts.push(Stmt::branch(address));
        }
        merged.blocks.push(Block {
            start: address,
            stmts,
        });
        changed = true;
    }
    if !changed {
        return shared;
    }
    Some(super::graph::threaded(&merged).unwrap_or(merged))
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;

    fn exits() -> FunctionIr {
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        ir.blocks = vec![10, 20]
            .into_iter()
            .map(|start| Block {
                start,
                stmts: vec![
                    Stmt::assign(
                        RegRef {
                            index: 0,
                            width: 64,
                        },
                        Expr::number(19),
                    ),
                    Stmt::ret(Expr::reg(0, 64)),
                ],
            })
            .collect();
        ir.blocks.insert(
            0,
            Block {
                start: 0,
                stmts: vec![Stmt::brif(
                    vlk_ir::ir::Cond::Eq,
                    Expr::reg(1, 64),
                    Expr::number(0),
                    20,
                )],
            },
        );
        ir
    }

    #[test]
    fn a_few_shared_lines_stay_where_another_path_would_have_to_jump_past_them() {
        let mut ir = exits();
        ir.blocks[1].stmts.insert(
            0,
            Stmt::brif(vlk_ir::ir::Cond::Eq, Expr::reg(2, 64), Expr::number(0), 30),
        );
        let rest = ir.blocks[1].stmts.split_off(1);
        ir.blocks.insert(
            2,
            Block {
                start: 15,
                stmts: rest,
            },
        );
        ir.blocks.push(Block {
            start: 30,
            stmts: vec![Stmt::ret(Expr::number(3))],
        });
        assert!(merged(&ir).is_none());
        // Many lines are worth the jump.
        for block in [2, 3] {
            let line = ir.blocks[block].stmts[0].clone();
            ir.blocks[block].stmts.splice(
                0..0,
                std::iter::repeat_n(line, 2 * super::super::node::REPEATED_LINES),
            );
        }
        assert!(merged(&ir).is_some());
    }

    #[test]
    fn constants_and_successors_must_match() {
        let mut ir = exits();
        assert!(merged(&ir).is_some());
        ir.blocks[2].stmts[0] = Stmt::assign(
            RegRef {
                index: 0,
                width: 64,
            },
            Expr::number(20),
        );
        assert!(merged(&ir).is_none());
        ir.blocks[2].stmts[0] = ir.blocks[1].stmts[0].clone();
        ir.blocks[1].stmts[1] = Stmt::branch(100);
        ir.blocks[2].stmts[1] = Stmt::branch(200);
        // The assignment may move before the test, but each block goes on to its own place.
        let merged = merged(&ir).unwrap_or(ir);
        assert_eq!(merged.blocks[1].stmts.last(), Some(&Stmt::branch(100)));
        assert_eq!(merged.blocks[2].stmts.last(), Some(&Stmt::branch(200)));
    }

    #[test]
    fn excludes_exception_regions() {
        let mut ir = exits();
        ir.landing_pads.push((20, vec![(10, 20)]));
        assert!(merged(&ir).is_none());
    }

    #[test]
    fn new_blocks_do_not_capture_external_branches() {
        let mut ir = exits();
        let outside = UnusedStarts::of(&ir).take();
        for block in &mut ir.blocks[1..] {
            block.stmts[1] = Stmt::branch(outside);
        }
        let merged = merged(&ir).unwrap();
        assert!(merged.blocks.iter().all(|block| block.start != outside));
        assert!(matches!(
            merged.blocks.last().unwrap().stmts.last(),
            Some(Stmt { kind: StmtKind::Br {
                target,
                ..
            }, .. }) if *target == outside
        ));
    }
}
