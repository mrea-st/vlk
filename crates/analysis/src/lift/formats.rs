use vlk_ir::ir::{Call, Expr, Stmt, StmtKind};

use super::Summaries;

/// The address the statements leave whole in `register`, where the last
/// write of it is a constant.
fn left_in(stmts: &[Stmt], register: u16) -> Option<u64> {
    stmts.iter().fold(None, |held, stmt| match stmt {
        Stmt {
            kind:
                StmtKind::Assign {
                    dest,
                    value: Expr::Const(value, _),
                    ..
                },
            ..
        } if dest.index == register => Some(*value),
        other if vlk_ir::ir::visit::statement_writes_register(other, register) => None,
        _ => held,
    })
}

fn calls(stmt: &Stmt) -> bool {
    matches!(&stmt.kind, StmtKind::Call(_))
}

/// Compilers merge calls of a function that reads a format; the shared block is copied
/// to the end of each block that sets a format and jumps to it, so each copy gets its
/// own arguments. A block that makes other calls too is more than a call's tail, and
/// stays. `kept` names blocks reached in ways the statements do not show.
pub(super) fn split_shared_calls(
    summaries: Summaries<'_>,
    kept: &rustc_hash::FxHashSet<u64>,
    blocks: &mut Vec<vlk_ir::ir::Block>,
) {
    let mut index = 1;
    while index < blocks.len() {
        let shared = &blocks[index];
        let ends = matches!(
            shared.stmts.last(),
            Some(
                Stmt {
                    kind: StmtKind::Br { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::Trap(_),
                    ..
                } | Stmt {
                    kind: StmtKind::ExceptionReturn,
                    ..
                }
            )
        );
        // The first call of the block whose format the block does not set.
        let call = shared.stmts.iter().enumerate().find_map(|(at, stmt)| {
            let StmtKind::Call(Call {
                target: Some(target),
                convention,
                ..
            }) = &stmt.kind
            else {
                return None;
            };
            let named = summaries(*target).arguments?.counted(*convention);
            let register = convention.arguments().get(named.checked_sub(1)?)?;
            Some((at, *register))
        });
        let Some((_, register)) = call.filter(|(at, register)| {
            ends && !shared.stmts[*at + 1..].iter().any(calls)
                && !shared.stmts[..*at].iter().any(|stmt| {
                    calls(stmt) || vlk_ir::ir::visit::statement_writes_register(stmt, *register)
                })
        }) else {
            index += 1;
            continue;
        };
        let start = shared.start;
        let jumps_here = |block: &vlk_ir::ir::Block| matches!(block.stmts.last(), Some(Stmt { kind: StmtKind::Br { target, .. }, .. }) if *target == start);
        let setting: Vec<(usize, u64)> = blocks
            .iter()
            .enumerate()
            .filter(|(other, block)| *other != index && jumps_here(block))
            .filter_map(|(other, block)| Some((other, left_in(&block.stmts, register)?)))
            .collect();
        if setting.len() < 2 || setting.iter().all(|(_, format)| *format == setting[0].1) {
            index += 1;
            continue;
        }
        let copied = blocks[index].stmts.clone();
        for (other, _) in &setting {
            let stmts = &mut blocks[*other].stmts;
            stmts.pop();
            stmts.extend(copied.iter().cloned());
        }
        let falls_in = !matches!(
            blocks[index - 1].stmts.last(),
            Some(
                Stmt {
                    kind: StmtKind::Br { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::Trap(_),
                    ..
                } | Stmt {
                    kind: StmtKind::ExceptionReturn,
                    ..
                } | Stmt {
                    kind: StmtKind::BrIndirect { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::Switch { .. },
                    ..
                }
            )
        );
        let reached = falls_in
            || kept.contains(&start)
            || blocks.iter().any(|block| {
                block.stmts.iter().any(|stmt| match &stmt.kind {
                    StmtKind::Br { target, .. }
                    | StmtKind::Brif { target, .. }
                    | StmtKind::BrifFlags { target, .. } => *target == start,
                    StmtKind::Switch { cases, default, .. } => {
                        cases.iter().any(|(_, target)| *target == start) || *default == Some(start)
                    }
                    _ => false,
                })
            });
        if reached {
            index += 1;
        } else {
            blocks.remove(index);
        }
    }
}

#[cfg(test)]
mod tests {
    use rustc_hash::FxHashSet;

    use vlk_base::target::Isa;
    use vlk_ir::ir::{Block, Call, Cond, Expr, RegRef, Stmt, StmtKind};
    use vlk_loader::loader::Image;
    use vlk_program::program::{Arguments, Further, Summary};
    use vlk_types::types::{CallKind, Convention};

    const START: u64 = 0x1000;
    const CALLEE: u64 = 0x2000;

    /// An image whose bytes hold "done" at `START` and "%d of %d" after it.
    fn image() -> Image {
        Image::from_code(Isa::Mips32, START, b"done\0%d of %d\0\0\0".to_vec())
    }

    fn summaries(target: u64) -> Summary {
        Summary {
            arguments: (target == CALLEE).then(|| {
                std::sync::Arc::new(Arguments {
                    further: Some(Further {
                        integers: true,
                        floats: false,
                    }),
                    ..Arguments::leading(Convention::O32, 1, 0)
                })
            }),
            ..Summary::default()
        }
    }

    fn set(value: u64) -> Stmt {
        Stmt::assign(
            RegRef {
                index: Convention::O32.arguments()[0],
                width: 64,
            },
            Expr::number(value),
        )
    }

    fn jump(target: u64) -> Stmt {
        Stmt::branch(target)
    }

    fn returns() -> Stmt {
        Stmt::ret(Expr::reg(vlk_arch::arch::RETURN, 32))
    }

    fn blocks(program: &vlk_program::program::Program, first: u64, second: u64) -> Vec<Block> {
        let call = crate::lift::call(CallKind::Invoke, program, &summaries, Some(CALLEE), 0);
        vec![
            Block {
                start: 0x100,
                stmts: vec![Stmt::brif(
                    Cond::Eq,
                    Expr::reg(9, 64),
                    Expr::number(0),
                    0x120,
                )],
            },
            Block {
                start: 0x110,
                stmts: vec![set(first), jump(0x130)],
            },
            Block {
                start: 0x120,
                stmts: vec![set(second), jump(0x130)],
            },
            Block {
                start: 0x130,
                stmts: vec![call, returns()],
            },
        ]
    }

    fn count(program: &vlk_program::program::Program, blocks: &mut [Block]) {
        crate::lift::count_further_arguments(program, &summaries, Convention::O32, blocks);
    }

    fn arguments(block: &Block) -> usize {
        block
            .stmts
            .iter()
            .find_map(|stmt| match &stmt.kind {
                StmtKind::Call(Call {
                    args: Some(args), ..
                }) => Some(args.len()),
                _ => None,
            })
            .unwrap_or_else(|| panic!("{block:?}"))
    }

    #[test]
    fn a_call_two_formats_reach_is_made_once_for_each() {
        let program = vlk_program::program::Program::new(image());
        let mut split = blocks(&program, START, START + 5);
        super::split_shared_calls(&summaries, &FxHashSet::default(), &mut split);
        count(&program, &mut split);
        assert_eq!(
            split.iter().map(|block| block.start).collect::<Vec<_>>(),
            [0x100, 0x110, 0x120]
        );
        assert!(matches!(
            split[1].stmts.last(),
            Some(Stmt {
                kind: StmtKind::Ret { .. },
                ..
            })
        ));
        assert_eq!(arguments(&split[1]), 1);
        assert_eq!(arguments(&split[2]), 3);
    }

    #[test]
    fn a_shared_call_stays_where_copying_would_not_help() {
        let program = vlk_program::program::Program::new(image());
        let same = blocks(&program, START, START);
        let mut split = same.clone();
        super::split_shared_calls(&summaries, &FxHashSet::default(), &mut split);
        count(&program, &mut split);
        assert_eq!(split.len(), same.len());
        // A block reached in a way the statements do not show is kept
        // beside its copies.
        let mut split = blocks(&program, START, START + 5);
        super::split_shared_calls(&summaries, &FxHashSet::from_iter([0x130]), &mut split);
        count(&program, &mut split);
        assert_eq!(split.len(), 4);
        assert_eq!(arguments(&split[1]), 1);
        // A block that sets the format itself is not shared in that sense.
        let mut own = blocks(&program, START, START + 5);
        own[3].stmts.insert(0, set(START));
        let before = own.len();
        super::split_shared_calls(&summaries, &FxHashSet::default(), &mut own);
        assert_eq!(own.len(), before);
    }
}
