use rustc_hash::FxHashSet;

use super::Summaries;
use vlk_ir::ir::{Block, Call, Expr, Stmt, StmtKind};

/// What a call to `target` under Go's assembly ABI leaves past its stack
/// arguments: its results, stored from the registers the convention moves
/// them through, so the caller's loads of them read the call's results.
pub(crate) fn stack_results(
    program: &vlk_program::program::Program,
    summaries: Summaries<'_>,
    target: u64,
) -> Vec<Stmt> {
    let image = program.image();
    let convention = crate::lift::convention_of(program, target);
    if !convention.go_assembly() {
        return Vec::new();
    }
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    // The summary counts from the first argument; the caller's stack
    // pointer is short of it by what the call pushes.
    let first = convention.stack_arguments().unwrap_or(0) - convention.pushed_by_call();
    summaries(target)
        .stack_results
        .iter()
        .take_while(|(_, width)| *width != 0)
        .zip(convention.results())
        .map(|((offset, width), register)| {
            Stmt::store(
                // Addressed as the caller's own loads of it are.
                match u64::from(*offset).wrapping_add(first as u64) {
                    0 => Expr::reg(sp, 64),
                    offset => Expr::bin(
                        vlk_ir::ir::BinOp::Add,
                        Expr::reg(sp, 64),
                        Expr::Const(offset),
                    ),
                },
                Expr::reg(*register, 64),
                *width,
            )
        })
        .collect()
}

fn stack_offset(addr: &Expr, sp: u16) -> Option<u64> {
    match addr {
        Expr::Reg { index, width: 64 } if *index == sp => Some(0),
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Add,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, width: 64 }, Expr::Const(offset)) if *index == sp => Some(*offset),
            _ => None,
        },
        _ => None,
    }
}

/// A caller of Go's assembly ABI reads results right after the call; each such read
/// takes the register `stack_results` stored it from, while that still holds it.
pub(super) fn take_stack_results(
    blocks: &mut [Block],
    program: &vlk_program::program::Program,
    summaries: Summaries<'_>,
) {
    let image = program.image();
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    // Taking results keeps every block's terminator and so its successors.
    let mut successors = None;
    for index in 0..blocks.len() {
        let mut at = 0;
        while at < blocks[index].stmts.len() {
            let stmts = &mut blocks[index].stmts;
            let StmtKind::Call(Call {
                target: Some(target),
                convention,
                ..
            }) = &stmts[at].kind
            else {
                at += 1;
                continue;
            };
            if !convention.go_assembly() {
                at += 1;
                continue;
            }
            let stored = stack_results(program, summaries, *target).len();
            let fields: Vec<(u64, u8, u16)> = stmts
                .get(at + 1..at + 1 + stored)
                .unwrap_or_default()
                .iter()
                .filter_map(|stmt| match &stmt.kind {
                    StmtKind::Store {
                        addr,
                        value: Expr::Reg { index, .. },
                        width,
                        ..
                    } => {
                        let Some(offset) = stack_offset(addr, sp) else {
                            return None;
                        };
                        Some((offset, *width, *index))
                    }
                    _ => None,
                })
                .collect();
            if fields.len() != stored {
                at += 1;
                continue;
            }
            // Whether the register still holds each result, and whether
            // the slot does, so that a later read may see it.
            let mut held = vec![true; stored];
            let mut open = vec![true; stored];
            let mut needed = vec![false; stored];
            let mut moved = Some(0u64);
            for stmt in &mut stmts[at + 1 + stored..] {
                let Some(delta) = moved else {
                    break;
                };
                for operand in stmt.operands_mut() {
                    take_result_reads(operand, sp, delta, &fields, &held, &open, &mut needed);
                }
                let written = vlk_ir::ir::visit::statement_writes(stmt);
                moved = stack_moved(stmt, sp, delta);
                for (position, field) in fields.iter().enumerate() {
                    if written.contains(&field.2) {
                        held[position] = false;
                    }
                    if let Some(covers) = stored_over(stmt, sp, delta, *field)
                        && open[position]
                    {
                        // Overwritten in part, the rest may still be read.
                        needed[position] |= !covers;
                        open[position] = false;
                    }
                }
            }
            for (position, field) in fields.iter().enumerate() {
                if open[position] && !needed[position] {
                    // Past an unknown move of the stack pointer, the slot is
                    // out of sight.
                    needed[position] = match moved {
                        None => true,
                        Some(delta) => {
                            let successors = successors.get_or_insert_with(|| {
                                vlk_ir::ir::cfg::Cfg::normal(blocks).successors
                            });
                            ends_unknown(blocks, index)
                                || read_later(blocks, successors, index, sp, delta, *field)
                        }
                    };
                }
            }
            let mut position = 0;
            blocks[index].stmts.retain(|_| {
                let index = position;
                position += 1;
                !(at < index && index <= at + stored) || needed[index - at - 1]
            });
            at += 1;
        }
    }
}

fn take_result_reads(
    expr: &mut Expr,
    sp: u16,
    delta: u64,
    fields: &[(u64, u8, u16)],
    held: &[bool],
    open: &[bool],
    needed: &mut [bool],
) {
    if let Expr::Load {
        addr,
        width,
        signed,
    } = expr
        && let Some(offset) = stack_offset(addr, sp)
    {
        let offset = offset.wrapping_add(delta);
        let (width, signed) = (*width, *signed);
        for (position, field) in fields.iter().enumerate() {
            if !open[position] || !overlaps((offset, width), *field) {
                continue;
            }
            if held[position] && (offset, width) == (field.0, field.1) {
                let register = Expr::reg(field.2, 8 * width);
                *expr = match signed {
                    true => Expr::SignExtend {
                        value: Box::new(register),
                        width,
                    },
                    false => register,
                };
                return;
            }
            needed[position] = true;
        }
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        take_result_reads(child, sp, delta, fields, held, open, needed);
    }
}

fn overlaps((offset, width): (u64, u8), field: (u64, u8, u16)) -> bool {
    offset < field.0 + u64::from(field.1) && field.0 < offset + u64::from(width)
}

fn stored_over(stmt: &Stmt, sp: u16, delta: u64, field: (u64, u8, u16)) -> Option<bool> {
    let StmtKind::Store { addr, width, .. } = &stmt.kind else {
        return None;
    };
    let Some(base_offset) = stack_offset(addr, sp) else {
        return None;
    };
    let offset = base_offset.wrapping_add(delta);
    overlaps((offset, *width), field)
        .then(|| offset <= field.0 && field.0 + u64::from(field.1) <= offset + u64::from(*width))
}

fn stack_moved(stmt: &Stmt, sp: u16, delta: u64) -> Option<u64> {
    if let StmtKind::Assign { dest, value, .. } = &stmt.kind
        && dest.index == sp
    {
        return match value {
            Expr::Bin { op, lhs, rhs } if stack_offset(lhs, sp) == Some(0) => {
                match (op, rhs.as_ref()) {
                    (vlk_ir::ir::BinOp::Add, Expr::Const(by)) => Some(delta.wrapping_add(*by)),
                    (vlk_ir::ir::BinOp::Sub, Expr::Const(by)) => Some(delta.wrapping_sub(*by)),
                    _ => None,
                }
            }
            _ => None,
        };
    }
    (!vlk_ir::ir::visit::statement_writes_register(stmt, sp)).then_some(delta)
}

fn ends_unknown(blocks: &[Block], index: usize) -> bool {
    let known = |target: &u64| blocks.iter().any(|block| block.start == *target);
    match blocks[index].stmts.last() {
        Some(Stmt {
            kind: StmtKind::BrIndirect { .. },
            ..
        }) => true,
        Some(Stmt {
            kind: StmtKind::Br { target, .. },
            ..
        }) => !known(target),
        Some(
            Stmt {
                kind: StmtKind::Brif { target, .. },
                ..
            }
            | Stmt {
                kind: StmtKind::BrifFlags { target, .. },
                ..
            },
        ) => !known(target) || index + 1 == blocks.len(),
        Some(
            Stmt {
                kind: StmtKind::Ret { .. },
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
        ) => false,
        _ => index + 1 == blocks.len(),
    }
}

/// Whether some path through the blocks from `starts` may load the field
/// before storing over all of it or returning, with the stack pointer
/// `delta` past where the call left it and moved only by constants.
fn read_later(
    blocks: &[Block],
    successors: &[Vec<usize>],
    from: usize,
    sp: u16,
    delta: u64,
    field: (u64, u8, u16),
) -> bool {
    fn reads(expr: &Expr, sp: u16, delta: u64, field: (u64, u8, u16)) -> bool {
        if let Expr::Load { addr, width, .. } = expr
            && stack_offset(addr, sp)
                .is_some_and(|offset| overlaps((offset.wrapping_add(delta), *width), field))
        {
            return true;
        }
        vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|child| reads(child, sp, delta, field))
    }
    let mut seen = FxHashSet::default();
    let mut work: Vec<(usize, u64)> = successors[from]
        .iter()
        .map(|index| (*index, delta))
        .collect();
    'blocks: while let Some((index, mut delta)) = work.pop() {
        if !seen.insert((index, delta)) {
            continue;
        }
        // A loop that moves the stack pointer each time round never settles.
        if seen.len() > 4 * blocks.len() {
            return true;
        }
        for stmt in &blocks[index].stmts {
            if stmt
                .operands()
                .into_iter()
                .any(|operand| reads(operand, sp, delta, field))
            {
                return true;
            }
            if stored_over(stmt, sp, delta, field) == Some(true) {
                continue 'blocks;
            }
            let Some(moved) = stack_moved(stmt, sp, delta) else {
                return true;
            };
            delta = moved;
        }
        if ends_unknown(blocks, index) {
            return true;
        }
        work.extend(successors[index].iter().map(|next| (*next, delta)));
    }
    false
}
