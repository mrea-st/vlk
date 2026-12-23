use vlk_ir::ir::{FunctionIr, Stmt, StmtKind};

/// Reorders blocks depth-first, preferring the fall-through edge: the structurer treats
/// fall-through as "the next block", so a latch before its header leaves a label.
pub fn normalize_layout(ir: &mut FunctionIr) {
    if ir.blocks.len() < 2 {
        return;
    }
    let position = vlk_ir::ir::cfg::index(&ir.blocks);
    let fallthrough: rustc_hash::FxHashMap<u64, Option<u64>> = ir
        .blocks
        .iter()
        .enumerate()
        .map(|(index, block)| (block.start, ir.blocks.get(index + 1).map(|next| next.start)))
        .collect();

    let mut order: Vec<usize> = Vec::new();
    let mut seen = vec![false; ir.blocks.len()];
    let mut stack = vec![0usize];
    while let Some(index) = stack.pop() {
        if seen[index] {
            continue;
        }
        seen[index] = true;
        order.push(index);
        let mut next: Vec<usize> = Vec::new();
        let following = (index + 1 < ir.blocks.len()).then_some(index + 1);
        match ir.blocks[index].stmts.last() {
            Some(Stmt {
                kind: StmtKind::Br { target, .. },
                ..
            }) => next.extend(position.get(target).copied()),
            Some(Stmt {
                kind: StmtKind::Brif { target, .. },
                ..
            })
            | Some(Stmt {
                kind: StmtKind::BrifFlags { target, .. },
                ..
            }) => {
                next.extend(following);
                next.extend(position.get(target).copied());
            }
            Some(Stmt {
                kind: StmtKind::Switch { cases, default, .. },
                ..
            }) => {
                next.extend(following);
                for (_, target) in cases {
                    next.extend(position.get(target).copied());
                }
                next.extend(default.and_then(|target| position.get(&target).copied()));
            }
            Some(Stmt {
                kind: StmtKind::Ret { .. },
                ..
            })
            | Some(Stmt {
                kind: StmtKind::BrIndirect { .. },
                ..
            })
            | Some(
                Stmt {
                    kind: StmtKind::Trap,
                    ..
                }
                | Stmt {
                    kind: StmtKind::ExceptionReturn,
                    ..
                },
            ) => {}
            _ => next.extend(following),
        }
        next.dedup();
        for successor in next.into_iter().rev() {
            if !seen[successor] {
                stack.push(successor);
            }
        }
    }
    order.extend(
        seen.iter()
            .enumerate()
            .filter(|(_, seen)| !**seen)
            .map(|(index, _)| index),
    );
    let mut old: Vec<Option<vlk_ir::ir::Block>> = std::mem::take(&mut ir.blocks)
        .into_iter()
        .map(Some)
        .collect();
    ir.blocks = order
        .into_iter()
        .map(|index| old[index].take().expect("each block once"))
        .collect();

    for index in 0..ir.blocks.len() {
        let next = ir.blocks.get(index + 1).map(|block| block.start);
        let last = ir.blocks[index].stmts.last().cloned();
        let statement_count = ir.blocks[index].stmts.len();
        match last {
            Some(Stmt {
                kind: StmtKind::Br { target, .. },
                ..
            }) if Some(target) == next => {
                ir.blocks[index].stmts.remove(statement_count - 1);
            }
            Some(Stmt {
                kind: StmtKind::Br { .. },
                ..
            }) => {}
            Some(
                Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::BrIndirect { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::Trap,
                    ..
                }
                | Stmt {
                    kind: StmtKind::ExceptionReturn,
                    ..
                }
                | Stmt {
                    kind: StmtKind::Switch { .. },
                    ..
                },
            ) => {}
            // A block that fell through keeps going where it went before.
            _ => {
                let original = fallthrough.get(&ir.blocks[index].start).copied().flatten();
                if let Some(original) = original
                    && Some(original) != next
                {
                    ir.blocks[index].stmts.push(Stmt::branch(original));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::normalize_layout;
    use vlk_base::target::Isa;
    use vlk_ir::ir::{Block, Cond, Expr, FunctionIr, Stmt, StmtKind};

    #[test]
    fn a_block_moved_last_still_reaches_its_fall_through() {
        // 0: if (x0 == 0) goto 0x30; 0x10: return; 0x20: if (x1 == 0) goto 0x10;
        // (falls through to) 0x30: goto 0x20. Depth-first order puts 0x20 last.
        let brif = |register, target| Stmt {
            at: None,
            kind: StmtKind::Brif {
                cond: Cond::Eq,
                lhs: Expr::reg(register, 64),
                rhs: Expr::Const(0),
                target,
            },
        };
        let mut ir = FunctionIr::single_block(Isa::AArch64, vec![brif(0, 0x30)]);
        for (start, stmts) in [
            (0x10, vec![Stmt::ret(Expr::Const(0))]),
            (0x20, vec![brif(1, 0x10)]),
            (0x30, vec![Stmt::branch(0x20)]),
        ] {
            ir.blocks.push(Block { start, stmts });
        }

        normalize_layout(&mut ir);

        for (index, block) in ir.blocks.iter().enumerate() {
            let falls = !matches!(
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
            );
            assert!(
                !falls || index + 1 < ir.blocks.len(),
                "the last block must not fall off the end:\n{}",
                ir.render()
            );
        }
    }

    #[test]
    fn a_switch_stays_its_block_s_last_statement() {
        // 0: goto 0x20; 0x10: switch to 0x30 or 0x40; 0x20: goto 0x10; 0x30, 0x40: return.
        // Depth-first order puts 0x20 before 0x10, so the switch's old next block moves.
        let ret = || Stmt::ret(Expr::Const(0));
        let br = |target| Stmt::branch(target);
        let mut ir = FunctionIr::single_block(Isa::AArch64, vec![br(0x20)]);
        for (start, stmts) in [
            (
                0x10,
                vec![Stmt {
                    at: None,
                    kind: StmtKind::Switch {
                        index: Expr::reg(0, 64),
                        cases: vec![(0, 0x30)],
                        default: Some(0x40),
                        open: false,
                    },
                }],
            ),
            (0x20, vec![br(0x10)]),
            (0x30, vec![ret()]),
            (0x40, vec![ret()]),
        ] {
            ir.blocks.push(Block { start, stmts });
        }

        normalize_layout(&mut ir);

        let switch = ir.blocks.iter().find(|block| block.start == 0x10).unwrap();
        assert!(
            matches!(
                switch.stmts.as_slice(),
                [Stmt {
                    kind: StmtKind::Switch { .. },
                    ..
                }]
            ),
            "{}",
            ir.render()
        );
    }
}
