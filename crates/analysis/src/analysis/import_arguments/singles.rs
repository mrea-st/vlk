//! Whether a call passes a `float` or a `double` in a floating-point register: nothing but how
//! the value was made tells it.

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{BinOp, Block, Expr, Stmt, StmtKind};
use vlk_types::types::Precision;

/// What each call finds set since the last one, by its place in `blocks`: a `float` and a
/// `double`, one bit for each register, as `set` tells of the statement at a position.
pub(super) fn set_for_calls(
    blocks: &[Block],
    set: impl Fn(&[Stmt], usize) -> (u16, u16),
) -> FxHashMap<(usize, usize), (u16, u16)> {
    let successors = vlk_ir::ir::cfg::Cfg::normal(blocks).successors;
    let mut found = FxHashMap::default();
    let mut entered: Vec<Option<(u16, u16)>> = vec![None; blocks.len()];
    let mut pending = vec![(0, (0, 0))];
    while let Some((index, more)) = pending.pop() {
        let Some(block) = blocks.get(index) else {
            continue;
        };
        let known = entered[index].unwrap_or_default();
        let (mut singles, mut doubles) = (known.0 | more.0, known.1 | more.1);
        if entered[index] == Some((singles, doubles)) {
            continue;
        }
        entered[index] = Some((singles, doubles));
        for (position, stmt) in block.stmts.iter().enumerate() {
            if matches!(&stmt.kind, StmtKind::Call(_)) {
                found.insert((index, position), (singles, doubles));
                (singles, doubles) = (0, 0);
                continue;
            }
            let (single, double) = set(&block.stmts, position);
            let kept = !(single | double);
            (singles, doubles) = (singles & kept | single, doubles & kept | double);
        }
        pending.extend((successors[index].iter()).map(|next| (*next, (singles, doubles))));
    }
    found
}

/// The one of `registers` that the statement at `position` sets, by its place there, to a
/// `float` or to a `double`; neither where the value may be both.
pub(super) fn set_whole(
    registers: &[RegisterIndex],
    stmts: &[Stmt],
    position: usize,
) -> (u16, u16) {
    let StmtKind::Assign { dest, value } = &stmts[position].kind else {
        return (0, 0);
    };
    let Some(number) = (registers.iter()).position(|register| *register == dest.index) else {
        return (0, 0);
    };
    match made(value, dest.index, &stmts[..position]) {
        Some(Precision::Single) => (1 << number, 0),
        Some(Precision::Double) => (0, 1 << number),
        None => (0, 0),
    }
}

/// As what `value` is made, which goes to `register` after `before`.
fn made(value: &Expr, register: RegisterIndex, before: &[Stmt]) -> Option<Precision> {
    const LOW: u64 = 0xffff_ffff;
    match value {
        Expr::Load { width: 4, .. } => Some(Precision::Single),
        Expr::Load { width: 8, .. } => Some(Precision::Double),
        Expr::Const(0, _) => None,
        // The upper half is zero or, on RISC-V, all ones.
        Expr::Const(bits, _) if matches!(bits >> 32, 0 | LOW) => Some(Precision::Single),
        Expr::Const(..) => Some(Precision::Double),
        Expr::Apply { op, .. } => op.result_precision(),
        Expr::Bin {
            op: BinOp::And,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(LOW, _)) => Some(Precision::Single),
        Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
            ..
        } => {
            let upper = |half: &Expr| match half {
                Expr::Const(bits, _) => *bits == !LOW,
                // The rest of the register stays.
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                    ..
                } => {
                    matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == register)
                        && matches!(rhs.as_ref(), Expr::Const(mask, _) if *mask == !LOW)
                }
                _ => false,
            };
            (upper(lhs) || upper(rhs)).then_some(Precision::Single)
        }
        Expr::Select(select) => {
            made(&select.then, register, before).or_else(|| made(&select.els, register, before))
        }
        Expr::Reg { index, .. } => {
            let (at, value) =
                (before.iter().enumerate().rev()).find_map(|(at, stmt)| match &stmt.kind {
                    StmtKind::Assign { dest, value } if dest.index == *index => Some((at, value)),
                    _ => None,
                })?;
            made(value, *index, &before[..at])
        }
        _ => None,
    }
}
