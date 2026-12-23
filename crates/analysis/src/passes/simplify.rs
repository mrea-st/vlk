use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::memory::{NARROW_FRAME, split_offset};
use vlk_ir::ir::{BinOp, Call, Cond, Expr, FunctionIr, Stmt, StmtKind};

mod words;

pub(crate) use words::Layout;
pub use words::join_words;
use words::{Half, record_packed, record_word, rejoin, unpack};

const WORD: u64 = 0xffff_ffff;

pub fn simplify(ir: &mut FunctionIr) {
    crate::passes::checked("passes::simplify::simplify", ir, simplify_unchecked)
}

fn simplify_unchecked(ir: &mut FunctionIr) {
    let jumps = ir.blocks.iter().any(|block| {
        matches!(
            block.stmts.last(),
            Some(Stmt {
                kind: StmtKind::BrIndirect { .. },
                ..
            })
        )
    });
    let starts: FxHashSet<u64> = if jumps {
        ir.blocks.iter().map(|block| block.start).collect()
    } else {
        FxHashSet::default()
    };
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let narrow = vlk_arch::arch::pointer_bytes(ir.isa) == 4;
    for block in &mut ir.blocks {
        let mut constants: FxHashMap<u16, u64> = FxHashMap::default();
        let mut signs: FxHashMap<(u16, u32), Expr> = FxHashMap::default();
        let mut words: FxHashMap<u16, (Half, Expr)> = FxHashMap::default();
        let mut packed: FxHashMap<u16, (Expr, Expr)> = FxHashMap::default();
        for stmt in &mut block.stmts {
            for operand in stmt.operands_mut() {
                unpack(operand, &packed);
                rejoin(operand, &words);
            }
            simplify_stmt(stmt, &mut constants);
            if narrow {
                unmask_frame_addresses(stmt, sp);
            }
            for operand in stmt.operands_mut() {
                narrow_divisions(operand, &signs);
            }
            record_signs(stmt, &mut signs);
            record_word(stmt, &mut words);
            record_packed(stmt, &mut packed);
            if let Stmt {
                at,
                kind:
                    StmtKind::BrIndirect {
                        target: Expr::Const(target),
                    },
            } = stmt
                && starts.contains(&vlk_arch::arch::code_address(ir.isa, *target))
            {
                *stmt = Stmt {
                    at: *at,
                    kind: StmtKind::Br {
                        target: vlk_arch::arch::code_address(ir.isa, *target),
                    },
                };
            }
        }
        block.stmts.retain(|stmt| !stores_what_it_holds(stmt, sp));
    }
}

/// Takes the masks to 32 bits off the addresses in the frame of a 32-bit target. What reads
/// only the low 32 bits of a value finds the same without them, as an access does, whose
/// address space is circular; another use sees the same value where the address is too close
/// to the stack pointer to pass its end.
fn unmask_frame_addresses(stmt: &mut Stmt, sp: u16) {
    for operand in stmt.operands_mut() {
        unmask_loads(operand, sp);
    }
    match &mut stmt.kind {
        StmtKind::Store {
            addr, value, width, ..
        } => {
            unmask_frame_address(addr, sp, true);
            unmask_frame_address(value, sp, *width <= 4);
        }
        StmtKind::Assign { dest, value, .. } => unmask_frame_address(value, sp, dest.width <= 32),
        StmtKind::Call(Call { args, .. }) => {
            for arg in args.iter_mut().flatten() {
                unmask_frame_address(arg, sp, false);
            }
        }
        _ => {}
    }
}

fn unmask_loads(expr: &mut Expr, sp: u16) {
    if let Expr::Load { addr, .. } = expr {
        unmask_frame_address(addr, sp, true);
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        unmask_loads(child, sp);
    }
}

/// `low` is whether only the low 32 bits of `expr` are read, which come from those of the
/// terms of a sum.
fn unmask_frame_address(expr: &mut Expr, sp: u16, low: bool) {
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if **rhs == Expr::Const(WORD) => {
            unmask_frame_address(lhs, sp, true);
            if frame_distance(lhs, sp)
                .is_some_and(|distance| low || distance < NARROW_FRAME.unsigned_abs())
            {
                *expr = taken(lhs);
            }
        }
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
        } => {
            unmask_frame_address(lhs, sp, low);
            unmask_frame_address(rhs, sp, low);
        }
        _ => {}
    }
}

/// How far at most the sum of the stack pointer and other terms is from it.
fn frame_distance(expr: &Expr, sp: u16) -> Option<u64> {
    match expr {
        Expr::Reg { index, .. } => (*index == sp).then_some(0),
        Expr::Bin {
            op: op @ (BinOp::Add | BinOp::Sub),
            lhs,
            rhs,
        } => {
            let (distance, other) = match frame_distance(lhs, sp) {
                Some(distance) => (distance, rhs),
                None if *op == BinOp::Add => (frame_distance(rhs, sp)?, lhs),
                None => return None,
            };
            let further = match other.as_ref() {
                Expr::Const(by) => (*by as i64).unsigned_abs(),
                other => crate::ssa::ranges::of(other).hi,
            };
            Some(distance.saturating_add(further))
        }
        _ => None,
    }
}

/// Divides the low half alone where the high half of a wide dividend only
/// extends it: by zeros for an unsigned division, by copies of its sign for a
/// signed one. The quotient of such a dividend fits unless the divisor is zero
/// or the smallest value is divided by minus one, where the processor faults on
/// the narrow division as it does on the wide one.
fn narrow_divisions(expr: &mut Expr, signs: &FxHashMap<(u16, u32), Expr>) {
    use vlk_ir::ir::Operation;
    for child in vlk_ir::ir::visit::children_mut(expr) {
        narrow_divisions(child, signs);
    }
    let Expr::Apply {
        op:
            Operation::WideDivide {
                signed,
                remainder,
                bits,
            },
        args,
    } = expr
    else {
        return;
    };
    let bits = u32::from(*bits);
    let [high, low, divisor] = args.as_slice() else {
        return;
    };
    let extends = if *signed {
        let of = match low_bits(high, bits) {
            Expr::Reg { index, .. } => signs.get(&(*index, bits)),
            value => sign_copied(value, bits),
        };
        of.is_some_and(|value| low_bits(value, bits) == low_bits(low, bits))
    } else {
        *high == Expr::Const(0)
    };
    if !extends {
        return;
    }
    let op = match (*signed, *remainder) {
        (true, false) => BinOp::DivS,
        (true, true) => BinOp::ModS,
        (false, false) => BinOp::DivU,
        (false, true) => BinOp::ModU,
    };
    *expr = Expr::bin(op, low.clone(), divisor.clone());
}

/// The part of `expr` its low `bits` come from: without a mask that keeps them,
/// and without the bits above that a partial register write keeps.
fn low_bits(expr: &Expr, bits: u32) -> &Expr {
    let low = vlk_ir::ir::semantics::mask(bits);
    let kept = |part: &Expr| match part {
        Expr::Bin {
            op: BinOp::And,
            rhs,
            ..
        } => match rhs.as_ref() {
            Expr::Const(mask) => Some(mask & low),
            _ => None,
        },
        _ => None,
    };
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            ..
        } if kept(expr) == Some(low) => low_bits(lhs, bits),
        Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
        } if kept(lhs) == Some(0) => low_bits(rhs, bits),
        _ => expr,
    }
}

/// The value whose sign fills the low `bits` of `expr`.
fn sign_copied(expr: &Expr, bits: u32) -> Option<&Expr> {
    match low_bits(expr, bits) {
        Expr::Bin {
            op: BinOp::Sar,
            lhs,
            rhs,
        } if **rhs == Expr::Const(u64::from(bits) - 1)
            && vlk_ir::ir::semantics::width(lhs) == bits =>
        {
            Some(lhs)
        }
        _ => None,
    }
}

/// Records a register whose low 16, 32 or 64 bits are copies of the sign of a
/// value of as many bits, until a statement writes it or what the value reads.
fn record_signs(stmt: &Stmt, signs: &mut FxHashMap<(u16, u32), Expr>) {
    let writes = |register: u16| vlk_ir::ir::visit::statement_writes_register(stmt, register);
    signs.retain(|(register, _), value| {
        let mut reads = FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(value, &mut reads);
        !writes(*register) && !reads.into_iter().any(writes)
    });
    let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
        return;
    };
    for bits in [16, 32, 64] {
        let Some(of) = sign_copied(value, bits) else {
            continue;
        };
        if !vlk_ir::ir::visit::reads_register(of, dest.index)
            && !vlk_ir::ir::visit::reads_memory(of)
        {
            signs.insert((dest.index, bits), of.clone());
        }
    }
}

/// Whether `stmt` stores to the stack the bytes it loads from the same
/// place, which leaves memory as it was.
fn stores_what_it_holds(stmt: &Stmt, sp: u16) -> bool {
    matches!(
        &stmt.kind,
        StmtKind::Store {
            addr,
            value: Expr::Load {
                addr: from,
                width: read,
                ..
            },
            width,
            ..
        } if **from == *addr
            && read == width
            && crate::passes::frame_slots::frame_slot(addr, 0, sp).is_some()
    )
}

fn simplify_stmt(stmt: &mut Stmt, constants: &mut FxHashMap<u16, u64>) {
    match &mut stmt.kind {
        StmtKind::Assign { dest, value, .. } => {
            simplify_expr(value, constants);
            if let Expr::Const(value) = value {
                constants.insert(
                    dest.index,
                    *value & vlk_ir::ir::semantics::mask(u32::from(dest.width)),
                );
            } else {
                constants.remove(&dest.index);
            }
        }
        StmtKind::Store {
            addr, value, width, ..
        } => {
            simplify_expr(addr, constants);
            simplify_expr(value, constants);
            let kept = vlk_ir::ir::semantics::mask(u32::from(*width) * 8);
            read_in(value, kept);
        }
        StmtKind::Brif { cond, lhs, rhs, .. } => {
            let before = vlk_ir::ir::semantics::operand_width(lhs, rhs);
            let original = (lhs.clone(), rhs.clone());
            simplify_expr(lhs, constants);
            simplify_expr(rhs, constants);
            if let Some(width) =
                vlk_ir::ir::visit::expr_width(lhs).or_else(|| vlk_ir::ir::visit::expr_width(rhs))
            {
                cancel_round_trip(lhs, width);
                cancel_round_trip(rhs, width);
            }
            // Dropping a mask can change which bit supplies the sign.
            // Keep the comparison unless its result is unchanged or its
            // constant can be extended to match the wider operand.
            if vlk_ir::ir::semantics::operand_width(lhs, rhs) != before
                && !super::copies::comparison_preserved(*cond, before, lhs, rhs)
                && !widen_compared_constant(lhs, rhs, before)
                && !widen_compared_constant(rhs, lhs, before)
            {
                (*lhs, *rhs) = original;
            }
            // A constant compares at the operands' width.
            let bits = vlk_ir::ir::semantics::operand_width(lhs, rhs);
            if bits < 64 {
                for side in [&mut *lhs, &mut *rhs] {
                    if let Expr::Const(value) = side {
                        *value &= vlk_ir::ir::semantics::mask(bits);
                    }
                }
            }
            if matches!(cond, vlk_ir::ir::Cond::Eq | vlk_ir::ir::Cond::Ne) {
                move_offset_across(lhs, rhs);
            }
            if let Some((tested, bits)) = shifted_bits_test(*cond, lhs, rhs) {
                *cond = tested;
                *lhs = bits;
            }
        }
        StmtKind::BrIndirect { target, .. } => {
            simplify_expr(target, constants);
        }
        StmtKind::Switch { index, .. } => {
            simplify_expr(index, constants);
        }
        StmtKind::Ret { value, .. } => {
            simplify_expr(value, constants);
        }
        StmtKind::Call(Call { through, args, .. }) => {
            if let Some(through) = through {
                simplify_expr(through, constants);
            }
            for arg in args.iter_mut().flatten() {
                simplify_expr(arg, constants);
            }
            constants.clear();
        }
        StmtKind::Machine {
            inputs, outputs, ..
        } => {
            for input in inputs {
                simplify_expr(input, constants);
            }
            for output in outputs {
                constants.remove(&output.index);
            }
        }
        StmtKind::Unsupported { .. } => {
            constants.clear();
        }
        StmtKind::Br { .. }
        | StmtKind::BrifFlags { .. }
        | StmtKind::Trap
        | StmtKind::ExceptionReturn => {}
    }
}

/// Drops from `expr`, of which only the bits `kept` are read, a mask that
/// keeps them all and what an `|` puts only outside them, as the bits a
/// partial register write keeps. Each read of memory stays, as it may be
/// volatile.
fn read_in(expr: &mut Expr, kept: u64) {
    let outside = |part: &Expr| {
        crate::ssa::ranges::of(part).possible() & kept == 0
            && !vlk_ir::ir::visit::reads_memory(part)
            && !vlk_ir::ir::visit::faults(part)
    };
    while let Expr::Bin { op, lhs, rhs } = expr {
        let read = match (op, rhs.as_ref()) {
            (BinOp::And, Expr::Const(mask)) if mask & kept == kept => lhs,
            (BinOp::Or, _) if outside(lhs) => rhs,
            (BinOp::Or, _) if outside(rhs) => lhs,
            _ => return,
        };
        *expr = taken(read);
    }
}

/// In a compare at `width` bits, `(a - b) + b` and `(a + b) - b` are `a`; a
/// 32-bit mask on the inner result changes nothing at 32 bits.
fn cancel_round_trip(expr: &mut Expr, width: u8) {
    let Expr::Bin { op, lhs, rhs } = &*expr else {
        return;
    };
    let inverse = match op {
        BinOp::Add => BinOp::Sub,
        BinOp::Sub => BinOp::Add,
        _ => return,
    };
    let mut inner = lhs.as_ref();
    if width <= 32
        && let Expr::Bin {
            op: BinOp::And,
            lhs: masked,
            rhs: mask,
        } = inner
        && matches!(mask.as_ref(), Expr::Const(0xffff_ffff))
    {
        inner = masked;
    }
    if let Expr::Bin {
        op: inner_op,
        lhs: original,
        rhs: offset,
    } = inner
        && *inner_op == inverse
        && offset == rhs
    {
        *expr = original.as_ref().clone();
    }
}

/// `x + c == k` is `x == k - c` at the width of `x`, as is `x - c == k`
/// with `k + c`.
fn move_offset_across(lhs: &mut Expr, rhs: &mut Expr) {
    let (
        Expr::Bin {
            op,
            lhs: inner,
            rhs: offset,
        },
        Expr::Const(k),
    ) = (&*lhs, &*rhs)
    else {
        return;
    };
    let Expr::Const(displacement) = offset.as_ref() else {
        return;
    };
    let moved = match op {
        BinOp::Add => k.wrapping_sub(*displacement),
        BinOp::Sub => k.wrapping_add(*displacement),
        _ => return,
    };
    let Some(width) = vlk_ir::ir::visit::expr_width(inner) else {
        return;
    };
    *rhs = Expr::Const(moved & vlk_ir::ir::semantics::mask(u32::from(width)));
    *lhs = inner.as_ref().clone();
}

fn simplify_expr(expr: &mut Expr, constants: &FxHashMap<u16, u64>) {
    match expr {
        Expr::Reg { index, width } => {
            if let Some(value) = constants.get(index) {
                let read = vlk_ir::ir::semantics::mask(u32::from(*width));
                *expr = Expr::constant(value & read);
            }
        }
        Expr::Const(_) => {}
        Expr::Bin { op, lhs, rhs } => {
            let bits = vlk_ir::ir::semantics::operand_width(lhs, rhs);
            let original = matches!(op, BinOp::Sar | BinOp::DivS | BinOp::ModS)
                .then(|| (lhs.clone(), rhs.clone()));
            simplify_expr(lhs, constants);
            simplify_expr(rhs, constants);
            if let Some(original) = original
                && vlk_ir::ir::semantics::operand_width(lhs, rhs) != bits
            {
                // These operations take their sign from the operands' width.
                (*lhs, *rhs) = original;
            }
            *expr = fold_offsets(algebraic(taken(expr)));
        }
        Expr::Load { addr, .. } => simplify_expr(addr, constants),
        Expr::SignExtend { value, width } => {
            simplify_expr(value, constants);
            read_in(value, vlk_ir::ir::semantics::mask(u32::from(*width) * 8));
        }
        Expr::Select {
            cond,
            lhs,
            rhs,
            then,
            els,
        } => {
            let bits = vlk_ir::ir::semantics::operand_width(lhs, rhs);
            let original = (lhs.clone(), rhs.clone());
            for part in [&mut *lhs, &mut *rhs, &mut *then, &mut *els] {
                simplify_expr(part, constants);
            }
            let known = match (lhs.as_ref(), rhs.as_ref()) {
                (Expr::Const(a), Expr::Const(b)) => {
                    Some(vlk_ir::ir::semantics::holds(*cond, *a, *b, bits))
                }
                (Expr::Reg { .. }, _) if lhs == rhs => {
                    Some(vlk_ir::ir::semantics::holds(*cond, 0, 0, bits))
                }
                _ => None,
            };
            if let Some(holds) = known {
                *expr = taken(if holds { then } else { els });
                return;
            }
            if !super::copies::comparison_preserved(*cond, bits, lhs, rhs)
                && !widen_compared_constant(lhs, rhs, bits)
                && !widen_compared_constant(rhs, lhs, bits)
            {
                (*lhs, *rhs) = original;
            }
            if let Some((tested, bits)) = shifted_bits_test(*cond, lhs, rhs) {
                *cond = tested;
                **lhs = bits;
            }
            for (alternative, holds) in [(then, true), (els, false)] {
                **alternative = decided_alternative(*cond, lhs, rhs, taken(alternative), holds);
            }
        }
        Expr::Apply { args, .. } => {
            for arg in args {
                simplify_expr(arg, constants);
            }
            *expr = applied(taken(expr));
        }
    }
}

/// `expr`, moved out of its place.
fn taken(expr: &mut Expr) -> Expr {
    std::mem::replace(expr, Expr::Const(0))
}

/// An operation on simplified arguments: its result where they are constants,
/// or the simpler operation that gives the same.
fn applied(expr: Expr) -> Expr {
    let Expr::Apply { op, args } = expr else {
        return expr;
    };
    let applied = Expr::apply(op, args);
    let Expr::Apply { op, args } = &applied else {
        return applied;
    };
    let values: Option<Vec<u64>> = args
        .iter()
        .map(|arg| match arg {
            Expr::Const(value) => Some(*value),
            _ => None,
        })
        .collect();
    match values.and_then(|values| vlk_ir::ir::semantics::fold(*op, &values)) {
        Some(value) => Expr::constant(value),
        None => counted_bits(&applied)
            .or_else(|| converted_word(&applied))
            .or_else(|| rounded_back(&applied))
            .or_else(|| crate::passes::x87::on_floats(&applied))
            .unwrap_or(applied),
    }
}

/// Each term of the Or-tree is `x & m` with contiguous `m`, or `((x >> k) & m) << k`;
/// disjoint terms covering bits 0 up to some width make the tree `x` within that width.
fn reassembled(expr: &Expr) -> Option<Expr> {
    let mut terms = Vec::new();
    let mut work = vec![expr];
    while let Some(term) = work.pop() {
        match term {
            Expr::Bin {
                op: BinOp::Or,
                lhs,
                rhs,
            } => work.extend([lhs.as_ref(), rhs.as_ref()]),
            other => terms.push(other),
        }
    }
    if terms.len() < 2 {
        return None;
    }
    let run = |mask: u64| -> Option<(u32, u32)> {
        if mask == 0 {
            return None;
        }
        let low = mask.trailing_zeros();
        let ones = (mask >> low).trailing_ones();
        (ones == 64 || (mask >> low) >> ones == 0).then_some((low, ones))
    };
    let field = |term: &Expr| -> Option<(Expr, u32, u32)> {
        match term {
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
            } => {
                let Expr::Const(mask) = rhs.as_ref() else {
                    return None;
                };
                let Some((low, ones)) = run(*mask) else {
                    return None;
                };
                Some((lhs.as_ref().clone(), low, ones))
            }
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
            } => {
                let (
                    Expr::Const(up),
                    Expr::Bin {
                        op: BinOp::And,
                        lhs: inner,
                        rhs: mask,
                    },
                ) = (rhs.as_ref(), lhs.as_ref())
                else {
                    return None;
                };
                let (
                    Expr::Const(mask),
                    Expr::Bin {
                        op: BinOp::Shr,
                        lhs: source,
                        rhs: down,
                    },
                ) = (mask.as_ref(), inner.as_ref())
                else {
                    return None;
                };
                let Some((0, ones)) = run(*mask) else {
                    return None;
                };
                (matches!(down.as_ref(), Expr::Const(down) if down == up) && *up < 64).then(|| {
                    (
                        source.as_ref().clone(),
                        *up as u32,
                        ones.min(64 - *up as u32),
                    )
                })
            }
            _ => None,
        }
    };
    let Some(fields) = terms
        .into_iter()
        .map(field)
        .collect::<Option<Vec<(Expr, u32, u32)>>>()
    else {
        return None;
    };
    let source = fields[0].0.clone();
    if fields.iter().any(|(value, ..)| *value != source) {
        return None;
    }
    let mut ranges: Vec<(u32, u32)> = fields.iter().map(|(_, low, ones)| (*low, *ones)).collect();
    ranges.sort_unstable();
    let mut covered = 0;
    for (low, ones) in ranges {
        if low != covered {
            return None;
        }
        covered += ones;
    }
    Some(if covered >= 64 {
        source
    } else {
        Expr::bin(BinOp::And, source, Expr::constant((1 << covered) - 1))
    })
}

/// The bit count a vector sums out of per-byte counts, as `AArch64` counts
/// the bits of a general register: `uaddlv(cnt(x))` is `popcount(x)`.
fn counted_bits(expr: &Expr) -> Option<Expr> {
    use vlk_ir::ir::{LaneOp, Operation};
    let Expr::Apply {
        op: Operation::SumLanesLong {
            bits: 8,
            signed: false,
        },
        args,
    } = expr
    else {
        return None;
    };
    let mut counts = Vec::new();
    for half in args {
        match half {
            Expr::Const(0) => {}
            Expr::Apply {
                op: Operation::Lanes(LaneOp::PopCount, 8),
                args,
            } => counts.push(Expr::apply(Operation::PopCount(64), vec![args[0].clone()])),
            _ => return None,
        }
    }
    counts
        .into_iter()
        .reduce(|sum, count| Expr::bin(BinOp::Add, sum, count))
}

/// A float widened to the x87 format and rounded back is itself, a NaN made
/// quiet.
fn rounded_back(expr: &Expr) -> Option<Expr> {
    use vlk_ir::ir::Operation;
    let Expr::Apply {
        op: Operation::RoundExtended(to),
        args,
    } = expr
    else {
        return None;
    };
    match args.as_slice() {
        [
            Expr::Apply {
                op: Operation::ExtendSignificand(from),
                args: value,
            },
            Expr::Apply {
                op: Operation::ExtendTop(other),
                args: same,
            },
        ] if from == to && other == to && value == same => {
            Some(Expr::apply(Operation::FloatQuiet(*to), value.clone()))
        }
        _ => None,
    }
}

/// The conversion of a 32-bit integer to a double that a machine without an
/// instruction for it makes of the double's words: below `0x43300000` a word
/// `w` makes 2^52 + w, and w is left once 2^52 is taken off. A signed integer
/// has its sign bit flipped first, which adds 2^31 to take off too.
fn converted_word(expr: &Expr) -> Option<Expr> {
    use vlk_ir::ir::Operation;
    use vlk_types::types::Precision;
    const TWO_52: u64 = 0x4330_0000_0000_0000;
    const SIGN: u64 = 0x8000_0000;
    let Expr::Apply {
        op: Operation::FloatSub(Precision::Double),
        args,
    } = expr
    else {
        return None;
    };
    let [
        Expr::Bin {
            op: BinOp::Or,
            lhs: word,
            rhs: high,
        },
        Expr::Const(bias),
    ] = args.as_slice()
    else {
        return None;
    };
    if **high != Expr::Const(TWO_52) || !fits32(word) {
        return None;
    }
    let convert = |signed, value: &Expr| {
        let to = Precision::Double;
        let op = Operation::IntToFloat {
            signed,
            bits: 32,
            to,
        };
        Some(Expr::apply(op, vec![value.clone()]))
    };
    if *bias == TWO_52 {
        return convert(false, word);
    }
    if *bias != TWO_52 | SIGN {
        return None;
    }
    let flipped = match word.as_ref() {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if **rhs == Expr::Const(0xffff_ffff) => lhs,
        word => word,
    };
    match flipped {
        Expr::Bin {
            op: BinOp::Xor,
            lhs,
            rhs,
        } if **rhs == Expr::Const(SIGN) => convert(true, lhs),
        // The bit was flipped where the word was set.
        word => convert(
            true,
            &Expr::bin(BinOp::Xor, word.clone(), Expr::Const(SIGN)),
        ),
    }
}

/// `x` without a mask to 32 bits it does not need: a value that already
/// fits.
fn low32(expr: &Expr) -> &Expr {
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) && fits32(lhs) => lhs,
        other => other,
    }
}

fn fits32(expr: &Expr) -> bool {
    crate::ssa::ranges::of(expr).hi <= 0xffff_ffff
}

/// What gives the low 32 bits of `expr`, under masks to them and extensions
/// from them.
fn low_word(mut expr: &Expr) -> &Expr {
    loop {
        expr = match expr {
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
            } if **rhs == Expr::Const(WORD) => lhs,
            Expr::SignExtend { value, width: 4.. } => value,
            _ => return expr,
        }
    }
}

/// Whether `a` and `b` have the same low 32 bits, as a register and its low
/// half do.
fn same_word(a: &Expr, b: &Expr) -> bool {
    match (low_word(a), low_word(b)) {
        (
            Expr::Reg {
                index: a,
                width: 32..,
            },
            Expr::Reg {
                index: b,
                width: 32..,
            },
        ) => a == b,
        (a, b) => a == b,
    }
}

/// The term `expr` is a constant multiple of, and the constant; where only
/// the low 32 bits count, `word`, through masks to them and extensions.
fn multiple(expr: &Expr, word: bool) -> (&Expr, u64) {
    if word {
        let low = low_word(expr);
        if !std::ptr::eq(low, expr) {
            return multiple(low, word);
        }
    } else if !std::ptr::eq(low32(expr), expr) {
        return multiple(low32(expr), word);
    }
    let Expr::Bin { op, lhs, rhs } = expr else {
        return (expr, 1);
    };
    let (value, factor) = match (op, lhs.as_ref(), rhs.as_ref()) {
        (BinOp::Mul, value, Expr::Const(factor)) | (BinOp::Mul, Expr::Const(factor), value) => {
            (value, *factor)
        }
        (BinOp::Shl, value, Expr::Const(amount)) => (value, 1u64 << (amount & 63)),
        _ => return (expr, 1),
    };
    let (term, scale) = multiple(value, word);
    (term, scale.wrapping_mul(factor))
}

/// `(x * 2^k) >> n` as `x >> (n - k)`, where the product loses none of its bits.
fn shifted_back(expr: &Expr) -> Option<Expr> {
    let Expr::Bin {
        op: BinOp::Shr,
        lhs,
        rhs,
    } = expr
    else {
        return None;
    };
    let Expr::Const(amount @ 0..64) = **rhs else {
        return None;
    };
    let (term, scale) = multiple(lhs, false);
    if scale < 2 || !scale.is_power_of_two() {
        return None;
    }
    crate::ssa::ranges::of(term).hi.checked_mul(scale)?;
    let left = amount.checked_sub(u64::from(scale.trailing_zeros()))?;
    Some(Expr::bin(BinOp::Shr, term.clone(), Expr::Const(left)))
}

/// The sum or difference of two multiples of one term as its multiple.
fn combined(op: BinOp, lhs: &Expr, rhs: &Expr, word: bool) -> Option<Expr> {
    let ((term, a), (other, b)) = (multiple(lhs, word), multiple(rhs, word));
    // Each read of memory stays, as it may be volatile.
    if term != other || vlk_ir::ir::visit::reads_memory(term) {
        return None;
    }
    let scale = match op {
        BinOp::Add => a.wrapping_add(b),
        BinOp::Sub => a.wrapping_sub(b),
        _ => return None,
    };
    // No multiple stands for a division that would go.
    if scale == 0 && vlk_ir::ir::visit::faults(term) {
        return None;
    }
    Some(Expr::bin(BinOp::Mul, term.clone(), Expr::Const(scale)))
}

/// `x - (x / d) * d` as `x % d`. The product and the difference wrap alike in a division
/// of 64 bits or, where only the low 32 bits count, `word`, of 32 or more, and so does the
/// quotient of the least value by minus one, which leaves zero. An unsigned product is no
/// more than `x`, so nothing wraps in a division of any width that holds `x`.
fn whole_remainder(op: BinOp, lhs: &Expr, rhs: &Expr, word: bool) -> Option<Expr> {
    let same = |a: &Expr, b: &Expr| {
        if word {
            same_word(a, b)
        } else {
            low32(a) == low32(b) || fits32(a) && fits32(b) && same_word(a, b)
        }
    };
    let (quotient, scale) = multiple(rhs, word);
    let scale = if op == BinOp::Add {
        scale.wrapping_neg()
    } else {
        scale
    };
    let counted = if word { WORD } else { u64::MAX };
    // The quotient, and whether the product is with its divisor.
    let product = match if word { low_word(rhs) } else { low32(rhs) } {
        Expr::Bin {
            op: BinOp::Mul,
            lhs: a,
            rhs: b,
        } if op == BinOp::Sub => [(a, b), (b, a)].into_iter().find_map(|(quotient, by)| {
            let (_, _, divisor) = division(quotient)?;
            same(divisor, by).then_some(quotient.as_ref())
        }),
        _ => None,
    };
    let quotient = product.or_else(|| {
        let (_, _, divisor) = division(quotient)?;
        matches!(divisor, Expr::Const(by) if (by ^ scale) & counted == 0).then_some(quotient)
    })?;
    let (signed, dividend, divisor) = division(quotient)?;
    let width = vlk_ir::ir::semantics::operand_width(dividend, divisor);
    let held =
        |value: &Expr| crate::ssa::ranges::of(value).hi <= vlk_ir::ir::semantics::mask(width);
    let wraps_alike = width >= if word { 32 } else { 64 };
    // Each read of memory stays, as it may be volatile.
    if !(wraps_alike || (!signed && held(lhs) && held(divisor)))
        || matches!(divisor, Expr::Const(by) if by & counted == 0)
        || !same(dividend, lhs)
        || vlk_ir::ir::visit::reads_memory(lhs)
        || vlk_ir::ir::visit::reads_memory(divisor)
    {
        return None;
    }
    let remainder = if signed { BinOp::ModS } else { BinOp::ModU };
    Some(Expr::bin(remainder, dividend.clone(), divisor.clone()))
}

/// Whether the division `expr` is signed, its dividend and its divisor.
fn division(expr: &Expr) -> Option<(bool, &Expr, &Expr)> {
    match expr {
        Expr::Bin {
            op: op @ (BinOp::DivS | BinOp::DivU),
            lhs,
            rhs,
        } => Some((*op == BinOp::DivS, lhs, rhs)),
        _ => None,
    }
}

/// Whether `expr` is zero whatever its registers hold: `x & ~x`, or the lowest bit of
/// `x * (x + odd)`, whose factors are not both odd.
fn cancels(expr: &Expr) -> bool {
    let Expr::Bin { op, lhs, rhs } = expr else {
        return false;
    };
    let gone =
        |value: &Expr| !vlk_ir::ir::visit::reads_memory(value) && !vlk_ir::ir::visit::faults(value);
    let complement = |a: &Expr, b: &Expr| {
        matches!(b, Expr::Bin { op: BinOp::Xor, lhs, rhs }
            if lhs.as_ref() == a
                && matches!(rhs.as_ref(), Expr::Const(mask)
                    if mask & mask.wrapping_add(1) == 0
                        && crate::ssa::ranges::of(a).hi <= *mask))
    };
    let odd_apart = |a: &Expr, b: &Expr| {
        matches!(b, Expr::Bin { op: BinOp::Add | BinOp::Sub, lhs, rhs }
            if lhs.as_ref() == a && matches!(rhs.as_ref(), Expr::Const(odd) if odd & 1 != 0))
    };
    let lowest_bit = matches!(
        (op, rhs.as_ref()),
        (BinOp::And, Expr::Const(1)) | (BinOp::ModU, Expr::Const(2))
    );
    match lhs.as_ref() {
        Expr::Bin {
            op: BinOp::Mul,
            lhs: a,
            rhs: b,
        } if lowest_bit => (odd_apart(a, b) || odd_apart(b, a)) && gone(lhs),
        _ => *op == BinOp::And && (complement(lhs, rhs) || complement(rhs, lhs)) && gone(lhs),
    }
}

/// The sums and differences in `expr`, of which only the low 32 bits count,
/// with those of multiples of one term combined and those that leave a
/// remainder as it.
fn combined_words(expr: &Expr) -> Option<Expr> {
    let Expr::Bin {
        op: op @ (BinOp::Add | BinOp::Sub),
        lhs,
        rhs,
    } = expr
    else {
        return None;
    };
    if let Some(whole) =
        combined(*op, lhs, rhs, true).or_else(|| whole_remainder(*op, lhs, rhs, true))
    {
        return Some(whole);
    }
    let (left, right) = (combined_words(lhs), combined_words(rhs));
    if left.is_none() && right.is_none() {
        return None;
    }
    Some(Expr::bin(
        *op,
        left.unwrap_or_else(|| lhs.as_ref().clone()),
        right.unwrap_or_else(|| rhs.as_ref().clone()),
    ))
}

/// An operation on the undefined value, which may be taken as any value, as
/// zero: masked to its low bits or shifted it stays undefined, and bits put in
/// beside it, as a partial write of a register a call left undefined puts
/// them, are the value. A mask that clears its low bits leaves those bits
/// known: zero.
fn on_undefined(expr: &Expr) -> Option<Expr> {
    let Expr::Bin { op, lhs, rhs } = expr else {
        return None;
    };
    let undefined = |expr: &Expr| {
        matches!(
            expr,
            Expr::Apply {
                op: vlk_ir::ir::Operation::Undefined,
                ..
            }
        )
    };
    match op {
        BinOp::And if undefined(lhs) || undefined(rhs) => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Const(mask), _) | (_, Expr::Const(mask)) if mask & mask.wrapping_add(1) != 0 => {
                Some(Expr::Const(0))
            }
            _ => Some(Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new())),
        },
        BinOp::Shl | BinOp::Shr | BinOp::Sar if undefined(lhs) => Some(lhs.as_ref().clone()),
        BinOp::Or if undefined(lhs) => Some(rhs.as_ref().clone()),
        BinOp::Or if undefined(rhs) => Some(lhs.as_ref().clone()),
        _ => None,
    }
}

pub fn algebraic(expr: Expr) -> Expr {
    let Expr::Bin { op, lhs, rhs } = &expr else {
        return expr;
    };
    let whole = match op {
        BinOp::Add | BinOp::Sub => {
            combined(*op, lhs, rhs, false).or_else(|| whole_remainder(*op, lhs, rhs, false))
        }
        BinOp::And if **rhs == Expr::Const(WORD) => {
            combined_words(lhs).map(|sum| algebraic(Expr::bin(BinOp::And, sum, Expr::Const(WORD))))
        }
        BinOp::Mul | BinOp::Shl => scaled(&expr),
        BinOp::Shr => shifted_back(&expr),
        _ => None,
    };
    if let Some(whole) = whole {
        return whole;
    }
    if cancels(&expr) {
        return Expr::Const(0);
    }
    on_undefined(&expr)
        .or_else(|| match op {
            BinOp::Or => {
                // Only where the operations around it see the same width.
                let same_width = |whole: &Expr| {
                    vlk_ir::ir::semantics::width(whole) == vlk_ir::ir::semantics::width(&expr)
                };
                reassembled(&expr)
                    .filter(same_width)
                    .or_else(|| own_bits(lhs, rhs))
            }
            BinOp::Add | BinOp::Sub if **rhs == Expr::Const(0) => Some(lhs.as_ref().clone()),
            BinOp::Sub if **lhs == Expr::Const(0) => negated_twice(rhs),
            BinOp::Sub => distance(lhs, rhs),
            BinOp::And if let Expr::Const(mask) = **rhs => masked(lhs, mask),
            _ => None,
        })
        .unwrap_or(expr)
}

/// A multiple of a multiple as one.
fn scaled(expr: &Expr) -> Option<Expr> {
    let (Expr::Bin { lhs, .. }, (term, scale)) = (expr, multiple(expr, false)) else {
        return None;
    };
    (multiple(lhs, false).1 != 1 && !std::ptr::eq(term, expr))
        .then(|| Expr::bin(BinOp::Mul, term.clone(), Expr::Const(scale)))
}

/// `0 - (0 - x)`, left behind by the absolute-value and negate shapes.
fn negated_twice(rhs: &Expr) -> Option<Expr> {
    match rhs {
        Expr::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
        } if **lhs == Expr::Const(0) => Some(rhs.as_ref().clone()),
        _ => None,
    }
}

/// The distance between two places counted from one.
fn distance(lhs: &Expr, rhs: &Expr) -> Option<Expr> {
    let ((base, start), (other, end)) = (split_offset(lhs), split_offset(rhs));
    (base == other && !vlk_ir::ir::visit::reads_memory(base))
        .then(|| Expr::Const(start.wrapping_sub(end) as u64))
}

/// `x | ((x >> k) & m) << k` sets only bits of `x` that `x` sets: `x`.
fn own_bits(lhs: &Expr, rhs: &Expr) -> Option<Expr> {
    if let Expr::Bin {
        op: BinOp::Shl,
        lhs: masked,
        rhs: back,
    } = rhs
        && let Expr::Bin {
            op: BinOp::And,
            lhs: shifted,
            rhs: mask,
        } = masked.as_ref()
        && matches!(mask.as_ref(), Expr::Const(_))
        && let Expr::Bin {
            op: BinOp::Shr,
            lhs: value,
            rhs: out,
        } = shifted.as_ref()
        && out == back
        && **value == *lhs
    {
        return Some(lhs.clone());
    }
    None
}

/// `value & mask` without what the mask makes no difference to.
fn masked(value: &Expr, mask: u64) -> Option<Expr> {
    let and = |value, mask| Some(Expr::bin(BinOp::And, value, Expr::Const(mask)));
    // `((r & keep) | v) & mask` with `keep & mask == 0` is `v & mask`: the
    // kept bits of a partial register write fall outside the mask.
    if matches!(value, Expr::Bin { op: BinOp::Or, .. }) {
        let mut read = value.clone();
        read_in(&mut read, mask);
        if read != *value {
            return and(read, mask);
        }
    }
    match value {
        // An unsigned load is already zero above its bytes; a mask of
        // exactly those bytes keeps its width too.
        Expr::Load {
            width,
            signed: false,
            ..
        } if mask == vlk_ir::ir::semantics::mask(u32::from(*width) * 8) => Some(value.clone()),
        Expr::Bin {
            op: BinOp::And,
            lhs: inner,
            rhs: inner_mask,
        } if let Expr::Const(inner_mask) = **inner_mask => {
            and(inner.as_ref().clone(), mask & inner_mask)
        }
        // The low 32 bits of a sum, difference, product or bitwise operation
        // depend only on the low 32 bits of its operands.
        Expr::Bin {
            op: op @ (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor),
            lhs,
            rhs,
        } if mask == WORD => and(Expr::bin(*op, without_word(lhs), without_word(rhs)), WORD),
        _ => None,
    }
}

/// `operand` without a mask to its low 32 bits. A masked register keeps it: it
/// reads as the 32-bit register.
fn without_word(operand: &Expr) -> Expr {
    match operand {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if **rhs == Expr::Const(WORD) && !matches!(lhs.as_ref(), Expr::Reg { .. }) => {
            lhs.as_ref().clone()
        }
        other => other.clone(),
    }
}

/// Reassociates constant offsets so an address reads as one base plus one
/// displacement (`(sp - 0x20) + 8` becomes `sp - 0x18`), and subtracting a
/// negative constant adds its magnitude.
fn fold_offsets(expr: Expr) -> Expr {
    let Expr::Bin { op, lhs, rhs } = expr else {
        return expr;
    };
    let Expr::Const(delta) = rhs.as_ref() else {
        return Expr::Bin { op, lhs, rhs };
    };
    if op == BinOp::Sub && (*delta as i64) < 0 && *delta != i64::MIN as u64 {
        return fold_offsets(Expr::bin(
            BinOp::Add,
            *lhs,
            Expr::constant(delta.wrapping_neg()),
        ));
    }
    let Expr::Bin {
        op: inner_op,
        lhs: base,
        rhs: inner,
    } = lhs.as_ref()
    else {
        return Expr::Bin { op, lhs, rhs };
    };
    let Expr::Const(offset) = inner.as_ref() else {
        return Expr::Bin { op, lhs, rhs };
    };
    // Two flips are one of the bits in which they differ.
    if op == BinOp::Xor && *inner_op == BinOp::Xor {
        return Expr::bin(op, base.as_ref().clone(), Expr::constant(offset ^ delta));
    }
    let outer = match op {
        BinOp::Add => *delta,
        BinOp::Sub => delta.wrapping_neg(),
        _ => return Expr::Bin { op, lhs, rhs },
    };
    let total = match inner_op {
        BinOp::Add => offset.wrapping_add(outer),
        BinOp::Sub => outer.wrapping_sub(*offset),
        _ => return Expr::Bin { op, lhs, rhs },
    };
    Expr::bin(BinOp::Add, base.as_ref().clone(), Expr::constant(total))
}

/// The alternative of a select comparing `lhs` with `rhs` by `cond` that it
/// takes when the comparison is `holds`, with any select there making the
/// same comparison, or its inverse, replaced by the alternative it then takes.
fn decided_alternative(cond: Cond, lhs: &Expr, rhs: &Expr, alternative: Expr, holds: bool) -> Expr {
    match alternative {
        Expr::Select {
            cond: inner,
            lhs: inner_lhs,
            rhs: inner_rhs,
            then,
            els,
        } if *inner_lhs == *lhs
            && *inner_rhs == *rhs
            && (inner == cond || inner == cond.invert()) =>
        {
            let taken = if holds == (inner == cond) { then } else { els };
            decided_alternative(cond, lhs, rhs, *taken, holds)
        }
        other => other,
    }
}

/// A comparison with zero that reads only bits of a shifted value, as the
/// flags of a shift do, as a test of those bits before the shift: at width
/// `w`, `(x << n) < 0` reads bit `w - 1 - n` of `x`, `(x << n & m) == 0` the
/// bits `m >> n`, and `(x >> n & 1 << k) == 0` the bit `n + k`. Returns the
/// condition and the masked `x` it compares with zero.
fn shifted_bits_test(cond: Cond, lhs: &Expr, rhs: &Expr) -> Option<(Cond, Expr)> {
    use vlk_ir::ir::semantics::{mask, operand_width};
    if *rhs != Expr::Const(0) {
        return None;
    }
    let bits = operand_width(lhs, rhs);
    let (shifted, kept) = match lhs {
        Expr::Bin {
            op: BinOp::And,
            lhs: shifted,
            rhs: kept,
        } => match kept.as_ref() {
            Expr::Const(kept) => (shifted.as_ref(), kept & mask(bits)),
            _ => return None,
        },
        _ => (lhs, mask(bits)),
    };
    let Expr::Bin {
        op: op @ (BinOp::Shl | BinOp::Shr),
        lhs: value,
        rhs: count,
    } = shifted
    else {
        return None;
    };
    let Expr::Const(count @ 1..64) = **count else {
        return None;
    };
    let sign = 1 << (bits - 1);
    let (set, tested) = match (cond, op) {
        (Cond::Lt | Cond::Ge, BinOp::Shl) if count < u64::from(bits) && kept & sign != 0 => {
            (cond == Cond::Lt, sign >> count)
        }
        (Cond::Eq | Cond::Ne, BinOp::Shl) => (cond == Cond::Ne, kept >> count),
        (Cond::Eq | Cond::Ne, BinOp::Shr) if (kept & u64::MAX >> count).is_power_of_two() => {
            (cond == Cond::Ne, (kept & u64::MAX >> count) << count)
        }
        _ => return None,
    };
    let masked = Expr::bin(
        BinOp::And,
        narrow_read(value, bits, tested),
        Expr::constant(tested),
    );
    // The comparison must read every tested bit.
    if tested == 0 || tested & !mask(operand_width(&masked, rhs)) != 0 {
        return None;
    }
    Some((if set { Cond::Ne } else { Cond::Eq }, masked))
}

/// `value` where only the bits `tested` of it are read, at no more than the
/// `bits` the comparison read: a mask keeping those bits goes, and a wider
/// register is read at that width.
fn narrow_read(value: &Expr, bits: u32, tested: u64) -> Expr {
    let mut value = value.clone();
    read_in(&mut value, tested);
    match value {
        Expr::Reg { index, width }
            if matches!(bits, 8 | 16 | 32)
                && u32::from(width) > bits
                && tested & !vlk_ir::ir::semantics::mask(bits) == 0 =>
        {
            Expr::reg(index, bits as u8)
        }
        value => value,
    }
}

/// Sign-extends the constant `constant` compares `value` with from `bits`
/// to 64 bits, when `value` is a value of fewer bits read with its sign
/// extended, which compares the same at either width; false otherwise.
fn widen_compared_constant(value: &Expr, constant: &mut Expr, bits: u32) -> bool {
    let narrow = match value {
        Expr::Load {
            width,
            signed: true,
            ..
        }
        | Expr::SignExtend { width, .. } => u32::from(*width) * 8,
        _ => return false,
    };
    let Expr::Const(constant_value) = constant else {
        return false;
    };
    if narrow >= bits || *constant_value & vlk_ir::ir::semantics::mask(bits) != *constant_value {
        return false;
    }
    *constant_value = vlk_ir::ir::semantics::sign_extend(*constant_value, bits) as u64;
    true
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod select_tests {
    use super::*;
    use vlk_ir::ir::Cond;

    fn simplified(mut expr: Expr, constants: &FxHashMap<u16, u64>) -> Expr {
        simplify_expr(&mut expr, constants);
        expr
    }

    #[test]
    fn selects_fold_constant_and_identical_comparisons_at_the_original_width() {
        for cond in [
            Cond::Eq,
            Cond::Ne,
            Cond::Cs,
            Cond::Cc,
            Cond::Hi,
            Cond::Ls,
            Cond::Ge,
            Cond::Lt,
            Cond::Gt,
            Cond::Le,
            Cond::Mi,
            Cond::Pl,
            Cond::Vs,
            Cond::Vc,
        ] {
            for (lhs, rhs, constants, a, b, bits) in [
                (
                    Expr::Const(1),
                    Expr::Const(2),
                    FxHashMap::default(),
                    1,
                    2,
                    64,
                ),
                (
                    Expr::reg(0, 8),
                    Expr::Const(255),
                    FxHashMap::from_iter([(0, 127)]),
                    127,
                    255,
                    8,
                ),
                (
                    Expr::reg(0, 32),
                    Expr::reg(0, 32),
                    FxHashMap::default(),
                    0,
                    0,
                    32,
                ),
            ] {
                let value = Expr::Select {
                    cond,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                    then: Box::new(Expr::Const(11)),
                    els: Box::new(Expr::Const(22)),
                };
                let expected = if vlk_ir::ir::semantics::holds(cond, a, b, bits) {
                    11
                } else {
                    22
                };
                assert_eq!(simplified(value, &constants), Expr::Const(expected));
            }
        }
    }

    #[test]
    fn a_select_decides_selects_on_the_same_comparison_in_its_alternatives() {
        let select = |cond, then, els| Expr::Select {
            cond,
            lhs: Box::new(Expr::reg(0, 32)),
            rhs: Box::new(Expr::reg(1, 32)),
            then: Box::new(then),
            els: Box::new(els),
        };
        let constants = FxHashMap::default();
        for cond in [Cond::Eq, Cond::Lt, Cond::Hi] {
            for inner in [cond, cond.invert()] {
                let taken = |holds: bool| Expr::Const(if holds == (inner == cond) { 1 } else { 2 });
                let nested = || select(inner, Expr::Const(1), Expr::Const(2));
                assert_eq!(
                    simplified(select(cond, Expr::Const(0), nested()), &constants),
                    select(cond, Expr::Const(0), taken(false))
                );
                assert_eq!(
                    simplified(select(cond, nested(), Expr::Const(0)), &constants),
                    select(cond, taken(true), Expr::Const(0))
                );
            }
        }
    }
}
