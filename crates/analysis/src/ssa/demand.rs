use super::{Ssa, build, lower};
use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};

/// A store needs its width, a mask its bits, and the low bits of a sum, product or
/// bitwise operation only the operands' bits up to the highest one needed. Anything
/// else needs every bit.
pub(crate) fn demanded_bits(
    ssa: &Ssa,
    returns: Option<&[u64]>,
    stores: &FxHashMap<(usize, usize), u64>,
) -> FxHashMap<u16, u64> {
    use vlk_ir::ir::BinOp;
    use vlk_ir::ir::semantics::mask;
    fn up_to_highest(bits: u64) -> u64 {
        if bits == 0 {
            0
        } else {
            mask(64 - bits.leading_zeros())
        }
    }
    fn walk(expr: &Expr, needed: u64, demand: &mut FxHashMap<u16, u64>, precise: bool) {
        match expr {
            Expr::Reg { index, width } => {
                *demand.entry(*index).or_insert(0) |= needed & mask(u32::from(*width));
            }
            Expr::Const(_) => {}
            Expr::Bin { op, lhs, rhs } => match op {
                BinOp::And => {
                    let (left, right) = match (lhs.as_ref(), rhs.as_ref()) {
                        (_, Expr::Const(m)) => (needed & m, 0),
                        (Expr::Const(m), _) => (0, needed & m),
                        _ => (needed, needed),
                    };
                    walk(lhs, left, demand, precise);
                    walk(rhs, right, demand, precise);
                }
                BinOp::Or | BinOp::Xor => {
                    walk(lhs, needed, demand, precise);
                    walk(rhs, needed, demand, precise);
                }
                BinOp::Shr if precise && let Expr::Const(count) = rhs.as_ref() => {
                    walk(lhs, needed << (count & 63), demand, precise);
                }
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl => {
                    let low = up_to_highest(needed);
                    walk(lhs, low, demand, precise);
                    // A shift amount is needed whole.
                    walk(
                        rhs,
                        if *op == BinOp::Shl { u64::MAX } else { low },
                        demand,
                        precise,
                    );
                }
                _ => {
                    walk(lhs, u64::MAX, demand, precise);
                    walk(rhs, u64::MAX, demand, precise);
                }
            },
            Expr::SignExtend { value, width } => {
                walk(value, mask(u32::from(*width) * 8), demand, precise);
            }
            Expr::Select {
                lhs,
                rhs,
                then,
                els,
                ..
            } if precise => {
                walk(lhs, u64::MAX, demand, precise);
                walk(rhs, u64::MAX, demand, precise);
                walk(then, needed, demand, precise);
                walk(els, needed, demand, precise);
            }
            Expr::Apply { op, args } if precise && let Some(operands) = op.argument_precision() => {
                for arg in args {
                    walk(arg, mask(u32::from(operands.bits())), demand, precise);
                }
            }
            _ => {
                for child in vlk_ir::ir::visit::children(expr) {
                    walk(child, u64::MAX, demand, precise);
                }
            }
        }
    }
    // What an assignment or a φ needs of its operands is what its own uses
    // need of it, so the needs flow back from the uses until they settle.
    let precise = returns.is_some();
    let mut demand: FxHashMap<u16, u64> = FxHashMap::default();
    loop {
        let mut next: FxHashMap<u16, u64> = FxHashMap::default();
        let positioned_statements = ssa.ir.blocks.iter().enumerate().flat_map(|(block, body)| {
            body.stmts
                .iter()
                .enumerate()
                .map(move |(at, stmt)| ((block, at), stmt))
        });
        for (position, stmt) in positioned_statements {
            match stmt {
                Stmt {
                    kind:
                        StmtKind::Store {
                            addr, value, width, ..
                        },
                    ..
                } => {
                    walk(addr, u64::MAX, &mut next, precise);
                    let needed = stores
                        .get(&position)
                        .copied()
                        .unwrap_or_else(|| mask(u32::from(*width) * 8));
                    walk(value, needed, &mut next, precise);
                }
                Stmt {
                    kind: StmtKind::Assign { dest, value, .. },
                    ..
                } => {
                    let needed = demand.get(&dest.index).copied().unwrap_or(0);
                    walk(
                        value,
                        needed & mask(u32::from(dest.width)),
                        &mut next,
                        precise,
                    );
                }
                Stmt {
                    kind: StmtKind::Ret { value, .. },
                    ..
                } if let Some(masks) = returns
                    && !masks.is_empty() =>
                {
                    let values = match value {
                        Expr::Apply {
                            op: vlk_ir::ir::Operation::Results,
                            args,
                        } => args.as_slice(),
                        value => std::slice::from_ref(value),
                    };
                    for (value, needed) in values.iter().zip(masks) {
                        walk(value, *needed, &mut next, precise);
                    }
                }
                other => {
                    for expr in other.operands() {
                        walk(expr, u64::MAX, &mut next, precise);
                    }
                }
            }
        }
        for phi in ssa.phis.iter().flatten() {
            let needed = demand.get(&phi.value).copied().unwrap_or(0);
            for arg in &phi.args {
                *next.entry(*arg).or_insert(0) |= needed;
            }
        }
        for (&(block, position), reads) in &ssa.implicit_reads {
            let stmt = &ssa.ir.blocks[block].stmts[position];
            let abi = stmt.unnamed_call_reads();
            let sources = stmt.preserved_output_sources();
            for (register, value) in reads {
                let needed = if !matches!(&stmt.kind, StmtKind::Call(_)) || abi.contains(register) {
                    u64::MAX
                } else {
                    sources
                        .iter()
                        .filter(|(_, source)| source == register)
                        .fold(0, |needed, (index, _)| {
                            needed
                                | (demand
                                    .get(&stmt.call_outputs()[*index].dest.index)
                                    .copied()
                                    .unwrap_or(0)
                                    & mask(u32::from(stmt.call_outputs()[*index].dest.width)))
                        })
                };
                *next.entry(*value).or_insert(0) |= needed;
            }
        }
        if next == demand {
            return demand;
        }
        demand = next;
    }
}

fn private_store_demands(ir: &FunctionIr) -> Option<FxHashMap<(usize, usize), u64>> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    if crate::passes::memory::frame_address_escapes(ir, sp)
        || ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            // A call whose arguments are known reads its stack arguments
            // through them; any other may read the frame below its own.
            .any(|stmt| {
                matches!(
                    &stmt.kind,
                    StmtKind::Call(Call { args: None, .. }) | StmtKind::Unsupported { .. }
                )
            })
    {
        return None;
    }
    fn slot(addr: &Expr, frame: i64, sp: u16) -> Option<i64> {
        crate::passes::frame_slots::checked_frame_slot(addr, frame, sp)
    }
    fn range(addr: &Expr, width: u8, frame: i64, sp: u16) -> Option<(i64, i64)> {
        if !(1..=8).contains(&width) {
            return None;
        }
        let Some(start) = slot(addr, frame, sp) else {
            return None;
        };
        let Some(end) = start.checked_add(i64::from(width)) else {
            return None;
        };
        Some((start, end))
    }
    fn loads(expr: &Expr, frame: i64, sp: u16, read: &mut Vec<(i64, i64)>) -> Option<()> {
        if let Expr::Load { addr, width, .. } = expr {
            let Some(range) = range(addr, *width, frame, sp) else {
                return None;
            };
            read.push(range);
        }
        for child in vlk_ir::ir::visit::children(expr) {
            let Some(()) = loads(child, frame, sp, read) else {
                return None;
            };
        }
        Some(())
    }
    let frames = crate::passes::frame_slots::block_entry_frame_offsets(ir, sp);
    let mut read = Vec::new();
    let successors = vlk_ir::ir::cfg::block_successors(&ir.blocks);
    let mut stores = Vec::new();
    for (block, body) in ir.blocks.iter().enumerate() {
        let Some(mut frame) = frames[block] else {
            return None;
        };
        for (at, stmt) in body.stmts.iter().enumerate() {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && dest.index == sp
            {
                if dest.width != 64 {
                    return None;
                }
                let Some(next) = slot(value, frame, sp) else {
                    return None;
                };
                frame = next;
                continue;
            }
            if let StmtKind::Store { addr, width, .. } = &stmt.kind {
                let Some((start, end)) = range(addr, *width, frame, sp) else {
                    return None;
                };
                if start >= -(vlk_arch::arch::STACK_SPAN as i64) && end <= 0 {
                    stores.push(((block, at), start, end));
                }
            }
            for operand in stmt.operands() {
                let Some(()) = loads(operand, frame, sp, &mut read) else {
                    return None;
                };
            }
        }
        for &successor in &successors[block] {
            if frames[successor] != Some(frame) {
                return None;
            }
        }
    }
    Some(
        stores
            .into_iter()
            .map(|(position, start, end)| {
                let mut bits = 0;
                for byte in start..end {
                    if read.iter().any(|(from, to)| *from <= byte && byte < *to) {
                        // Which byte of the stored value the one at this
                        // address is.
                        let place = if ir.big_endian {
                            end - 1 - byte
                        } else {
                            byte - start
                        };
                        bits |= 0xffu64 << (place * 8);
                    }
                }
                (position, bits)
            })
            .collect(),
    )
}

/// Whether every statement and edge of the function is modeled, and it returns
/// as many values as `returns` has masks, if it has any.
fn demands_known(ir: &FunctionIr, returns: &[u64]) -> bool {
    if ir.blocks.is_empty() {
        return false;
    }
    let starts: FxHashSet<_> = ir.blocks.iter().map(|block| block.start).collect();
    if ir.landing_pads.iter().any(|(pad, _)| !starts.contains(pad)) {
        return false;
    }
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Unsupported { .. }
            | StmtKind::BrIndirect { .. }
            | StmtKind::BrifFlags { .. } => return false,
            StmtKind::Br { target, .. } | StmtKind::Brif { target, .. }
                if !starts.contains(target) =>
            {
                return false;
            }
            StmtKind::Switch { cases, default, .. }
                if default.is_none()
                    || cases.iter().any(|(_, target)| !starts.contains(target))
                    || default.is_some_and(|target| !starts.contains(&target)) =>
            {
                return false;
            }
            StmtKind::Ret { value, .. } if !returns.is_empty() => {
                let count = match value {
                    Expr::Apply {
                        op: vlk_ir::ir::Operation::Results,
                        args,
                    } => args.len(),
                    _ => 1,
                };
                if count != returns.len() {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

/// The entry-register bits observed by effects and the requested result pieces.
/// An empty result mask list keeps every returned bit observable.
pub fn entry_demands(ir: &FunctionIr, returns: &[u64]) -> Option<FxHashMap<u16, u64>> {
    if !demands_known(ir, returns) {
        return None;
    }
    let stores = private_store_demands(ir).unwrap_or_default();
    let Some(ssa) = build(ir) else {
        return None;
    };
    let demand = demanded_bits(&ssa, Some(returns), &stores);
    Some(
        ssa.entry
            .iter()
            .map(|(register, value)| (*register, demand.get(value).copied().unwrap_or(0)))
            .collect(),
    )
}

/// The registers of `candidates` no bit of whose entry value is observed;
/// None where [`entry_demands`] knows nothing.
pub fn unobserved_on_entry(
    ir: &FunctionIr,
    returns: &[u64],
    mut candidates: FxHashSet<u16>,
) -> Option<FxHashSet<u16>> {
    if !demands_known(ir, returns) || !super::distinct_outputs(ir) {
        return None;
    }
    // Only a register live where the code starts can be read as it entered,
    // so most functions need no SSA form to tell.
    let reached = vlk_ir::ir::cfg::reach(&vlk_ir::ir::cfg::all_successors(ir));
    let read = vlk_ir::ir::cfg::live_in(ir)
        .into_iter()
        .zip(reached)
        .enumerate()
        .any(|(block, (live, reached))| (block == 0 || !reached) && !live.is_disjoint(&candidates));
    if read {
        let demanded = entry_demands(ir, returns)?;
        candidates.retain(|register| demanded.get(register).copied().unwrap_or(0) == 0);
    }
    Some(candidates)
}

/// A partial write keeps the register's other bits: `v = (r & ~m) | x`.
/// When no read of `v` looks at the kept bits, they never matter and the
/// write is just `v = x`; with nothing written, `v = r & ~m`, it is zero.
pub fn narrow_partial_writes(ir: &mut FunctionIr) {
    crate::passes::checked(
        "ssa::demand::narrow_partial_writes",
        ir,
        narrow_partial_writes_unchecked,
    )
}

fn narrow_partial_writes_unchecked(ir: &mut FunctionIr) {
    if !ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(
            &stmt.kind,
            StmtKind::Assign {
                value: Expr::Bin {
                    op: vlk_ir::ir::BinOp::Or | vlk_ir::ir::BinOp::And,
                    ..
                },
                ..
            }
        )
    }) {
        return;
    }
    // An unmodeled instruction or an unknown jump may read any bit.
    if ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(
            &stmt.kind,
            StmtKind::Unsupported { .. } | StmtKind::BrIndirect { .. }
        )
    }) {
        return;
    }
    let Some(mut ssa) = build(ir) else {
        return;
    };
    let demand = demanded_bits(&ssa, Some(&[]), &FxHashMap::default());
    let mut changed = false;
    for stmt in ssa.ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        let StmtKind::Assign { dest, value, .. } = &mut stmt.kind else {
            continue;
        };
        let needed = demand.get(&dest.index).copied().unwrap_or(0);
        if let Expr::Bin {
            op: vlk_ir::ir::BinOp::And,
            rhs,
            ..
        } = value
            && let Expr::Const(keep) = rhs.as_ref()
            && needed & keep == 0
        {
            *value = Expr::Const(0);
            changed = true;
            continue;
        }
        let Expr::Bin {
            op: vlk_ir::ir::BinOp::Or,
            lhs,
            rhs,
        } = value
        else {
            continue;
        };
        let kept = |expr: &Expr| match expr {
            Expr::Const(keep) => Some(*keep),
            Expr::Bin {
                op: vlk_ir::ir::BinOp::And,
                rhs,
                ..
            } => match rhs.as_ref() {
                Expr::Const(keep) => Some(*keep),
                _ => None,
            },
            _ => None,
        };
        let unread = |kept_side: &Expr| kept(kept_side).is_some_and(|keep| needed & keep == 0);
        let written = if unread(lhs) {
            rhs
        } else if unread(rhs) {
            lhs
        } else {
            continue;
        };
        *value = std::mem::replace(written.as_mut(), Expr::Const(0));
        changed = true;
    }
    if changed {
        *ir = lower(&ssa);
    }
}
