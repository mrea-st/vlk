use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{Block, Call, Stmt, StmtKind};
use vlk_loader::loader::Image;

use super::Summaries;
use super::constants::{Facts, Rules, apply, entries};

/// The constant that the statements leave in `register`, where `known` holds before them.
fn left_in(
    image: &Image,
    rules: &Rules,
    mut known: Facts,
    stmts: &[Stmt],
    register: RegisterIndex,
) -> Option<u64> {
    for stmt in stmts {
        apply(&mut known, stmt, image, rules);
    }
    known.registers.get(&register).map(|(value, _)| *value)
}

fn calls(stmt: &Stmt) -> bool {
    matches!(&stmt.kind, StmtKind::Call(_))
}

/// Ends the block at `index` after the instruction of its call at `position`, and leaves what
/// comes next to a block of its own. Tells whether that was possible.
fn end_after(blocks: &mut Vec<Block>, index: usize, position: usize) -> bool {
    let following = blocks.get(index + 1).map(|block| block.start);
    let stmts = &mut blocks[index].stmts;
    let called = stmts[position].at;
    let mut after = stmts[position + 1..].iter().zip(position + 1..);
    let next = match after.find(|(stmt, _)| stmt.at.is_some() && stmt.at != called) {
        Some((stmt, from)) => stmt.at.map(|start| (start, from)),
        None if vlk_ir::ir::cfg::runs_on(stmts.last()) => {
            following.map(|start| (start, stmts.len()))
        }
        None => None,
    };
    let Some((start, from)) = next else {
        return false;
    };
    let rest = stmts.split_off(from);
    stmts.push(Stmt::branch(start));
    if !rest.is_empty() {
        blocks.insert(index + 1, Block { start, stmts: rest });
    }
    true
}

/// Compilers merge calls of a function that reads a format; the shared block, up to that call
/// where it makes others after it, is copied to the end of each block that sets a format and
/// goes on to it, so each copy gets its own arguments. `kept` names blocks reached in ways the
/// statements do not show.
pub(super) fn split_shared_calls(
    image: &Image,
    rules: &Rules,
    summaries: Summaries<'_>,
    kept: &rustc_hash::FxHashSet<u64>,
    blocks: &mut Vec<Block>,
) {
    let begins = std::cell::OnceCell::new();
    let mut index = 1;
    while index < blocks.len() {
        let shared = &blocks[index];
        let ends = matches!(
            shared.stmts.last().map(|stmt| &stmt.kind),
            Some(
                StmtKind::Br { .. }
                    | StmtKind::Ret { .. }
                    | StmtKind::Trap(_)
                    | StmtKind::ExceptionReturn
            )
        );
        // The first call of the block whose format the block does not set.
        let call = shared.stmts.iter().enumerate().find_map(|(at, stmt)| {
            let Some(Call {
                target: Some(target),
                convention,
                ..
            }) = stmt.call()
            else {
                return None;
            };
            let prototype = super::calls::variadic_prototype(image, stmt, None);
            let declared = prototype.and_then(|prototype| prototype.format);
            let format = match declared {
                Some(format) => format,
                None => {
                    let named = summaries(*target).arguments?.counted(*convention);
                    named.checked_sub(1)?
                }
            };
            let register = *convention.arguments().get(format)?;
            Some((at, register, declared.is_some()))
        });
        let Some((position, register, declared)) = call.filter(|(at, register, _)| {
            !shared.stmts[..*at].iter().any(|stmt| {
                calls(stmt) || vlk_ir::ir::visit::statement_writes_register(stmt, *register)
            })
        }) else {
            index += 1;
            continue;
        };
        let whole = ends && !shared.stmts[position + 1..].iter().any(calls);
        let start = shared.start;
        let jumps_here =
            |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Br { target, .. } if *target == start);
        let runs_into = |other: usize, block: &Block| {
            let last = block.stmts.last();
            other + 1 == index
                && vlk_ir::ir::cfg::runs_on(last)
                && last.is_none_or(|last| last.targets().next().is_none())
        };
        // A block may also hand on what one before it sets, or take a format that another
        // register holds, as over a loop.
        let format = |Block { start, stmts }: &Block| {
            let set = left_in(image, rules, Facts::default(), stmts, register);
            let hands_on = |stmt: &Stmt| {
                !calls(stmt) && !vlk_ir::ir::visit::statement_writes_register(stmt, register)
            };
            if set.is_some() || stmts.iter().all(hands_on) {
                return Some(set);
            }
            let begins = begins.get_or_init(|| entries(image, blocks, kept, rules));
            let known = begins.get(start).cloned().unwrap_or_default();
            left_in(image, rules, known, stmts, register).map(Some)
        };
        let setting: Vec<(usize, Option<u64>)> = blocks
            .iter()
            .enumerate()
            .filter(|(other, block)| {
                *other != index
                    && (block.stmts.last().is_some_and(jumps_here) || runs_into(*other, block))
            })
            .filter_map(|(other, block)| Some((other, format(block)?)))
            .collect();
        // Only a conversion in it tells that such a constant is a format; one that a block
        // hands on is not known yet.
        let converts = || {
            let set = setting.iter().filter_map(|(_, format)| *format);
            let texts: Option<Vec<String>> = set
                .map(|at| super::calls::format_string(image, at))
                .collect();
            let open = setting.iter().any(|(_, format)| format.is_none());
            texts.is_some_and(|texts| open || texts.iter().any(|text| text.contains('%')))
        };
        let count = blocks.len();
        if setting.len() < 2
            || setting.iter().all(|(_, format)| *format == setting[0].1)
            || !declared && !converts()
            || !whole && !end_after(blocks, index, position)
        {
            index += 1;
            continue;
        }
        let copied = blocks[index].stmts.clone();
        for (other, _) in &setting {
            let moved = if *other > index {
                blocks.len() - count
            } else {
                0
            };
            let stmts = &mut blocks[*other + moved].stmts;
            stmts.pop_if(|stmt| jumps_here(stmt));
            stmts.extend(copied.iter().cloned());
        }
        let falls_in = vlk_ir::ir::cfg::runs_on(blocks[index - 1].stmts.last());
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
        if let Some((handing, _)) = setting.iter().find(|(_, format)| format.is_none()) {
            index = index.min(*handing).max(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use rustc_hash::FxHashSet;

    use vlk_base::target::Isa;
    use vlk_ir::ir::{Block, Cond, Expr, RegRef, Stmt, StmtKind};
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
            RegRef::new(Convention::O32.arguments()[0], 64),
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
                StmtKind::Call(call) if let Some(args) = &call.args => Some(args.len()),
                _ => None,
            })
            .unwrap_or_else(|| panic!("{block:?}"))
    }

    #[test]
    fn a_call_two_formats_reach_is_made_once_for_each() {
        let program = vlk_program::program::Program::new(image());
        let mut split = blocks(&program, START, START + 5);
        super::split_shared_calls(
            program.image(),
            &crate::lift::constants::Rules::default(),
            &summaries,
            &FxHashSet::default(),
            &mut split,
        );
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
    fn a_call_whose_last_argument_is_no_format_stays_one() {
        for (first, second) in [(1, 2), (START, 2), (START, START + 1)] {
            let program = vlk_program::program::Program::new(image());
            let mut shared = blocks(&program, first, second);
            super::split_shared_calls(
                program.image(),
                &crate::lift::constants::Rules::default(),
                &summaries,
                &FxHashSet::default(),
                &mut shared,
            );
            assert_eq!(shared.len(), 4);
        }
    }

    #[test]
    fn a_format_set_right_before_the_shared_call_is_one_of_them() {
        let program = vlk_program::program::Program::new(image());
        let mut split = blocks(&program, START, START + 5);
        split[2].stmts.pop();
        super::split_shared_calls(
            program.image(),
            &crate::lift::constants::Rules::default(),
            &summaries,
            &FxHashSet::default(),
            &mut split,
        );
        count(&program, &mut split);
        assert_eq!(split.len(), 3);
        assert_eq!(arguments(&split[1]), 1);
        assert_eq!(arguments(&split[2]), 3);
    }

    #[test]
    fn what_follows_the_call_in_its_block_stays_shared() {
        let program = vlk_program::program::Program::new(image());
        let mut split = blocks(&program, START, START + 5);
        split[3].stmts[0].at = Some(0x130);
        let mut other = split[3].stmts[0].clone();
        other.at = Some(0x134);
        split[3].stmts.insert(1, other);
        super::split_shared_calls(
            program.image(),
            &crate::lift::constants::Rules::default(),
            &summaries,
            &FxHashSet::default(),
            &mut split,
        );
        count(&program, &mut split);
        assert_eq!(
            split.iter().map(|block| block.start).collect::<Vec<_>>(),
            [0x100, 0x110, 0x120, 0x134]
        );
        assert_eq!(arguments(&split[1]), 1);
        assert_eq!(arguments(&split[2]), 3);
        for block in &split[1..3] {
            assert_eq!(block.stmts.last().unwrap().targets().next(), Some(&0x134));
        }
    }

    #[test]
    fn a_register_may_hold_the_format_from_an_earlier_block() {
        let program = vlk_program::program::Program::new(image());
        let mut split = blocks(&program, START, START + 5);
        for (block, register, format) in [(1, 16, START), (2, 17, START + 5)] {
            let held = Stmt::assign(RegRef::new(register, 64), Expr::number(format));
            split[0].stmts.insert(0, held);
            let StmtKind::Assign { value, .. } = &mut split[block].stmts[0].kind else {
                panic!("{:?}", split[block]);
            };
            *value = Expr::reg(register, 64);
        }
        super::split_shared_calls(
            program.image(),
            &crate::lift::constants::Rules::default(),
            &summaries,
            &FxHashSet::default(),
            &mut split,
        );
        assert_eq!(split.len(), 3);
        for block in &split[1..] {
            assert!(block.stmts.iter().any(super::calls), "{block:?}");
        }
    }

    #[test]
    fn a_block_between_may_hand_the_format_on() {
        let program = vlk_program::program::Program::new(image());
        let mut split = blocks(&program, START, START + 5);
        let last = split.pop().unwrap();
        split[2].stmts.pop();
        let between = |start: u64, stmts| Block { start, stmts };
        let move_other = Stmt::assign(RegRef::new(9, 64), Expr::number(1));
        split.push(between(0x128, vec![move_other]));
        split.push(last);
        split.push(between(0x140, vec![set(START), jump(0x128)]));
        super::split_shared_calls(
            program.image(),
            &crate::lift::constants::Rules::default(),
            &summaries,
            &FxHashSet::default(),
            &mut split,
        );
        count(&program, &mut split);
        assert_eq!(
            split.iter().map(|block| block.start).collect::<Vec<_>>(),
            [0x100, 0x110, 0x120, 0x140]
        );
        assert_eq!(arguments(&split[1]), 1);
        assert_eq!(arguments(&split[2]), 3);
        assert_eq!(arguments(&split[3]), 1);
    }

    #[test]
    fn a_shared_call_stays_where_copying_would_not_help() {
        let program = vlk_program::program::Program::new(image());
        let same = blocks(&program, START, START);
        let mut split = same.clone();
        super::split_shared_calls(
            program.image(),
            &crate::lift::constants::Rules::default(),
            &summaries,
            &FxHashSet::default(),
            &mut split,
        );
        count(&program, &mut split);
        assert_eq!(split.len(), same.len());
        // A block reached in a way the statements do not show is kept
        // beside its copies.
        let mut split = blocks(&program, START, START + 5);
        super::split_shared_calls(
            program.image(),
            &crate::lift::constants::Rules::default(),
            &summaries,
            &FxHashSet::from_iter([0x130]),
            &mut split,
        );
        count(&program, &mut split);
        assert_eq!(split.len(), 4);
        assert_eq!(arguments(&split[1]), 1);
        // A block that sets the format itself is not shared in that sense.
        let mut own = blocks(&program, START, START + 5);
        own[3].stmts.insert(0, set(START));
        let before = own.len();
        super::split_shared_calls(
            program.image(),
            &crate::lift::constants::Rules::default(),
            &summaries,
            &FxHashSet::default(),
            &mut own,
        );
        assert_eq!(own.len(), before);
    }
}
