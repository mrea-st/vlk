use vlk_ir::ir::{Expr, Stmt};
use vlk_types::types::Convention;

use crate::lift::{Summaries, arguments};

/// Gives a call to a function that names `named` arguments and takes
/// further ones as many as the format at `address` asks for.
pub(super) fn count_from_format(
    image: &vlk_loader::loader::Image,
    made: &mut Stmt,
    named: usize,
    address: Option<u64>,
) {
    if let Some(address) = address
        && let Some(format) = crate::ssa::c_string(image, address)
        && let Stmt::Call {
            kind,
            args,
            convention,
            ..
        } = made
        && let Some((words, skipped)) =
            crate::analysis::variadic::argument_words(*convention, &format, named)
    {
        let registers = convention.arguments().len();
        *args = arguments(
            *kind,
            *convention,
            image.isa,
            Some(words.min(registers)),
            words.saturating_sub(registers),
        );
        if let Some(args) = args {
            for word in skipped.into_iter().rev() {
                args.remove(word);
            }
        }
    }
}

/// Gives a direct call, made after the block was lifted, the arguments its
/// format asks for, where the statements before it in the block set the
/// format's address whole.
pub(crate) fn count_from_block_format(
    image: &vlk_loader::loader::Image,
    summaries: Summaries<'_>,
    before: &[Stmt],
    made: &mut Stmt,
) {
    let Stmt::Call {
        target: Some(target),
        convention: convention @ (Convention::O32 | Convention::N64),
        ..
    } = made
    else {
        return;
    };
    let named = usize::from(summaries(*target).further_from);
    let Some(&register) = named
        .checked_sub(1)
        .and_then(|last| convention.arguments().get(last))
    else {
        return;
    };
    let format = left_in(before, register);
    count_from_format(image, made, named, format);
}

/// Gives a direct call the arguments its format asks for, where `held`
/// gives the address the format's register holds at the call.
pub(in crate::lift) fn count_format(
    image: &vlk_loader::loader::Image,
    summaries: Summaries<'_>,
    made: &mut Stmt,
    held: impl Fn(u16) -> Option<u64>,
) {
    let Stmt::Call {
        target: Some(target),
        convention: convention @ (Convention::O32 | Convention::N64),
        ..
    } = made
    else {
        return;
    };
    let named = usize::from(summaries(*target).further_from);
    let Some(&register) = named
        .checked_sub(1)
        .and_then(|last| convention.arguments().get(last))
    else {
        return;
    };
    let format = held(register);
    count_from_format(image, made, named, format);
}

/// The address the statements leave whole in `register`, where the last
/// write of it is a constant.
fn left_in(stmts: &[Stmt], register: u16) -> Option<u64> {
    stmts.iter().fold(None, |held, stmt| match stmt {
        Stmt::Assign {
            dest,
            value: Expr::Const(value),
            ..
        } if dest.index == register => Some(*value),
        other if vlk_ir::ir::visit::statement_writes_register(other, register) => None,
        _ => held,
    })
}

const COPIED: usize = 24;

/// Compilers merge calls of a function that reads a format; the shared block is copied
/// to the end of each block that sets a format and jumps to it, so each copy gets its
/// own arguments. `kept` names blocks reached in ways the statements do not show.
pub(in crate::lift) fn split_shared_calls(
    image: &vlk_loader::loader::Image,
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
                Stmt::Br {
                    target: Some(_),
                    ..
                } | Stmt::Ret { .. }
                    | Stmt::Trap { .. }
                    | Stmt::ExceptionReturn { .. }
            )
        );
        // The first call of the block whose format the block does not set.
        let call = shared.stmts.iter().enumerate().find_map(|(at, stmt)| {
            let Stmt::Call {
                target: Some(target),
                convention: convention @ (Convention::O32 | Convention::N64),
                ..
            } = stmt
            else {
                return None;
            };
            let named = usize::from(summaries(*target).further_from);
            let register = convention.arguments().get(named.checked_sub(1)?)?;
            Some((at, *register))
        });
        let Some((at, register)) = call.filter(|(at, register)| {
            ends && shared.stmts.len() <= COPIED
                && !shared.stmts[..*at]
                    .iter()
                    .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, *register))
        }) else {
            index += 1;
            continue;
        };
        let start = shared.start;
        let jumps_here = |block: &vlk_ir::ir::Block| matches!(block.stmts.last(), Some(Stmt::Br { target: Some(target), .. }) if *target == start);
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
            let call_at = stmts.len() + at;
            stmts.extend(copied.iter().cloned());
            let (before, rest) = stmts.split_at_mut(call_at);
            count_from_block_format(image, summaries, before, &mut rest[0]);
        }
        let falls_in = !matches!(
            blocks[index - 1].stmts.last(),
            Some(
                Stmt::Br { .. }
                    | Stmt::Ret { .. }
                    | Stmt::Trap { .. }
                    | Stmt::ExceptionReturn { .. }
                    | Stmt::BrIndirect { .. }
                    | Stmt::Switch { .. }
            )
        );
        let reached = falls_in
            || kept.contains(&start)
            || blocks.iter().any(|block| {
                block.stmts.iter().any(|stmt| match stmt {
                    Stmt::Br {
                        target: Some(target),
                        ..
                    }
                    | Stmt::Brif { target, .. }
                    | Stmt::BrifFlags { target, .. } => *target == start,
                    Stmt::Switch { cases, default, .. } => {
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

    use super::split_shared_calls;
    use vlk_base::target::Isa;
    use vlk_ir::ir::{Block, Cond, Expr, RegRef, Stmt};
    use vlk_loader::loader::{Image, Summary};
    use vlk_types::types::{CallKind, Convention};

    const START: u64 = 0x1000;
    const CALLEE: u64 = 0x2000;

    /// An image whose bytes hold "done" at `START` and "%d of %d" after it.
    fn image() -> Image {
        Image::from_code(Isa::Mips32, START, b"done\0%d of %d\0\0\0".to_vec())
    }

    fn summaries(target: u64) -> Summary {
        Summary {
            further_from: u8::from(target == CALLEE),
            ..Summary::default()
        }
    }

    fn set(value: u64) -> Stmt {
        Stmt::Assign {
            dest: RegRef {
                index: Convention::O32.arguments()[0],
                width: 64,
            },
            value: Expr::Const(value),
            at: None,
        }
    }

    fn jump(target: u64) -> Stmt {
        Stmt::Br {
            target: Some(target),
            at: None,
        }
    }

    fn returns() -> Stmt {
        Stmt::Ret {
            value: Expr::reg(vlk_arch::arch::RETURN, 32),
            at: None,
        }
    }

    fn blocks(image: &Image, first: u64, second: u64) -> Vec<Block> {
        let call = crate::lift::call(CallKind::Invoke, image, &summaries, Some(CALLEE), 0);
        vec![
            Block {
                start: 0x100,
                stmts: vec![Stmt::Brif {
                    cond: Cond::Eq,
                    lhs: Expr::reg(9, 64),
                    rhs: Expr::Const(0),
                    target: 0x120,
                    at: None,
                }],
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

    fn arguments(block: &Block) -> usize {
        block
            .stmts
            .iter()
            .find_map(|stmt| match stmt {
                Stmt::Call {
                    args: Some(args), ..
                } => Some(args.len()),
                _ => None,
            })
            .unwrap_or_else(|| panic!("{block:?}"))
    }

    #[test]
    fn a_call_two_formats_reach_is_made_once_for_each() {
        let image = image();
        let mut split = blocks(&image, START, START + 5);
        split_shared_calls(&image, &summaries, &FxHashSet::default(), &mut split);
        assert_eq!(
            split.iter().map(|block| block.start).collect::<Vec<_>>(),
            [0x100, 0x110, 0x120]
        );
        assert!(matches!(split[1].stmts.last(), Some(Stmt::Ret { .. })));
        assert_eq!(arguments(&split[1]), 1);
        assert_eq!(arguments(&split[2]), 3);
    }

    #[test]
    fn a_shared_call_stays_where_copying_would_not_help() {
        let image = image();
        let same = blocks(&image, START, START);
        let mut split = same.clone();
        split_shared_calls(&image, &summaries, &FxHashSet::default(), &mut split);
        assert_eq!(split.len(), same.len());
        // A block reached in a way the statements do not show is kept
        // beside its copies.
        let mut split = blocks(&image, START, START + 5);
        split_shared_calls(
            &image,
            &summaries,
            &FxHashSet::from_iter([0x130]),
            &mut split,
        );
        assert_eq!(split.len(), 4);
        assert_eq!(arguments(&split[1]), 1);
        // A block that sets the format itself is not shared in that sense.
        let mut own = blocks(&image, START, START + 5);
        own[3].stmts.insert(0, set(START));
        let before = own.len();
        split_shared_calls(&image, &summaries, &FxHashSet::default(), &mut own);
        assert_eq!(own.len(), before);
    }
}
