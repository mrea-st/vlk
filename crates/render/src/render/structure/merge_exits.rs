use rustc_hash::FxHashMap;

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
    // Unresolved direct targets must not become edges to a new block.
    let mut next = ir.blocks.iter().map(|block| block.start).max().unwrap_or(0);
    for target in ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(Stmt::targets)
    {
        next = next.max(*target);
    }
    let mut changed = false;
    for group in groups {
        let members: Vec<_> = group
            .into_iter()
            .filter(|(block, _)| !used[*block])
            .collect();
        if members.len() < 2 {
            continue;
        }
        let Some(address) = next.checked_add(1) else {
            break;
        };
        next = address;
        let (first, position) = members[0];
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
    Some(super::duplicate::threaded(&merged).unwrap_or(merged))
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
        ir
    }

    #[test]
    fn constants_and_successors_must_match() {
        let mut ir = exits();
        assert!(merged(&ir).is_some());
        ir.blocks[1].stmts[0] = Stmt::assign(
            RegRef {
                index: 0,
                width: 64,
            },
            Expr::number(20),
        );
        assert!(merged(&ir).is_none());
        ir.blocks[1].stmts[0] = ir.blocks[0].stmts[0].clone();
        ir.blocks[0].stmts[1] = Stmt::branch(100);
        ir.blocks[1].stmts[1] = Stmt::branch(200);
        assert!(merged(&ir).is_none());
    }

    #[test]
    fn excludes_exception_regions_and_address_overflow() {
        let mut ir = exits();
        ir.landing_pads.push((20, vec![(10, 20)]));
        assert!(merged(&ir).is_none());
        ir.landing_pads.clear();
        ir.blocks[1].start = u64::MAX;
        assert!(merged(&ir).is_none());
    }

    #[test]
    fn new_blocks_do_not_capture_external_branches() {
        let mut ir = exits();
        for block in &mut ir.blocks {
            block.stmts[1] = Stmt::branch(21);
        }
        let merged = merged(&ir).unwrap();
        assert!(merged.blocks.iter().all(|block| block.start != 21));
        assert!(matches!(
            merged.blocks.last().unwrap().stmts.last(),
            Some(Stmt {
                kind: StmtKind::Br { target: 21, .. },
                ..
            })
        ));
    }
}
