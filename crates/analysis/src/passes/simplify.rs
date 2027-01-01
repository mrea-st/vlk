use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::memory::{NARROW_FRAME, split_offset};
use vlk_ir::ir::{
    BinOp, Cond, Expr, FunctionIr, MachineInstruction, Operation, Origin, Select, Stmt, StmtKind,
};

mod words;

pub(crate) use words::Layout;
pub use words::join_words;
use words::{Packed, Words, record_packed, record_word, rejoin, unpack};

use super::remembered::Remembered;
use crate::ssa::multiples::{fits32, low32, multiple, shifted_back, word_source};
use vlk_ir::ir::frame::MayBeVolatile;
use vlk_ir::ir::visit::low_bits;

/// The value each register is a copy of the sign of, in its low bits.
type Signs = Remembered<(RegisterIndex, u32), Expr>;

const WORD: u64 = 0xffff_ffff;

pub fn simplify(ir: &mut FunctionIr) {
    crate::observer::checked("passes::simplify::simplify", ir, simplify_unchecked)
}

fn simplify_unchecked(ir: &mut FunctionIr) {
    let jumps = ir.code.blocks.iter().any(|block| {
        matches!(
            block.stmts.last(),
            Some(Stmt {
                kind: StmtKind::BrIndirect { .. },
                ..
            })
        )
    });
    let starts: FxHashSet<u64> = if jumps {
        ir.code.blocks.iter().map(|block| block.start).collect()
    } else {
        FxHashSet::default()
    };
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let volatile = MayBeVolatile::of(ir);
    let narrow = vlk_arch::arch::pointer_bytes(ir.isa) == 4;
    // The conversion to the type of the result reads no more.
    let returned = match ir.declaration.ret_type.integer() {
        Some((bits @ (8 | 16), _)) if !ir.declaration.ret_type.is_bool() => {
            Some(vlk_ir::ir::semantics::mask(bits))
        }
        _ => None,
    };
    for block in &mut ir.code.blocks {
        let made_of = MadeOf::of(&block.stmts);
        let mut constants: FxHashMap<RegisterIndex, Expr> = FxHashMap::default();
        let mut signs = Signs::default();
        let mut words = Words::default();
        let mut packed = Packed::default();
        for stmt in &mut block.stmts {
            if made_of.unions {
                for operand in stmt.operands_mut() {
                    unpack(operand, &packed);
                    rejoin(operand, &words);
                }
            }
            simplify_stmt(stmt, &mut constants);
            if let (Some(kept), StmtKind::Ret { value, .. }) = (returned, &mut stmt.kind) {
                read_in(value, kept);
            }
            if narrow {
                unmask_frame_addresses(stmt, sp);
            }
            if made_of.wide_divisions {
                for operand in stmt.operands_mut() {
                    narrow_divisions(operand, &signs);
                }
                record_signs(stmt, &mut signs);
            }
            if made_of.unions {
                record_word(stmt, &mut words);
                record_packed(stmt, &mut packed);
            }
            if let Stmt {
                at,
                kind:
                    StmtKind::BrIndirect {
                        target: Expr::Const(target, _),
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
        block
            .stmts
            .retain(|stmt| !stores_what_it_holds(stmt, &volatile));
    }
}

/// Which operations the statements of a block have, of those that only some blocks have and
/// that simplifying never makes from others.
#[derive(Default)]
struct MadeOf {
    /// `|`, which alone joins the words of a value.
    unions: bool,
    wide_divisions: bool,
}

impl MadeOf {
    fn of(stmts: &[Stmt]) -> Self {
        let mut found = Self::default();
        for operand in stmts.iter().flat_map(Stmt::operands) {
            found.see(operand);
        }
        found
    }

    fn see(&mut self, expr: &Expr) {
        match expr {
            Expr::Bin { op: BinOp::Or, .. } => self.unions = true,
            Expr::Apply {
                op: Operation::WideDivide { .. },
                ..
            } => self.wide_divisions = true,
            _ => {}
        }
        vlk_ir::ir::visit::for_each_child(expr, |child| self.see(child));
    }
}

/// Takes the masks to 32 bits off the addresses in the frame of a 32-bit target. What reads
/// only the low 32 bits of a value finds the same without them, as an access does, whose
/// address space is circular; another use sees the same value where the address is too close
/// to the stack pointer to pass its end.
fn unmask_frame_addresses(stmt: &mut Stmt, sp: RegisterIndex) {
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
        StmtKind::Call(call) => {
            for arg in call.args.iter_mut().flatten() {
                unmask_frame_address(arg, sp, false);
            }
        }
        _ => {}
    }
}

fn unmask_loads(expr: &mut Expr, sp: RegisterIndex) {
    if let Expr::Load { addr, .. } = expr {
        unmask_frame_address(addr, sp, true);
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        unmask_loads(child, sp);
    }
}

/// `low` is whether only the low 32 bits of `expr` are read, which come from those of the
/// terms of a sum.
fn unmask_frame_address(expr: &mut Expr, sp: RegisterIndex, low: bool) {
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if **rhs == Expr::number(WORD) => {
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
            ..
        } => {
            unmask_frame_address(lhs, sp, low);
            unmask_frame_address(rhs, sp, low);
        }
        _ => {}
    }
}

/// How far at most the sum of the stack pointer and other terms is from it.
fn frame_distance(expr: &Expr, sp: RegisterIndex) -> Option<u64> {
    match expr {
        Expr::Reg { index, .. } => (*index == sp).then_some(0),
        Expr::Bin {
            op: op @ (BinOp::Add | BinOp::Sub),
            lhs,
            rhs,
            ..
        } => {
            let (distance, other) = match frame_distance(lhs, sp) {
                Some(distance) => (distance, rhs),
                None if *op == BinOp::Add => (frame_distance(rhs, sp)?, lhs),
                None => return None,
            };
            let further = match other.as_ref() {
                Expr::Const(by, _) => (*by as i64).unsigned_abs(),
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
fn narrow_divisions(expr: &mut Expr, signs: &Signs) {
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
    let [high, low, divisor] = &args[..] else {
        return;
    };
    let extends = if *signed {
        let of = match low_bits(high, bits) {
            Expr::Reg { index, .. } => signs.get((*index, bits)),
            value => sign_copied(value, bits),
        };
        of.is_some_and(|value| low_bits(value, bits) == low_bits(low, bits))
    } else {
        *high == Expr::number(0)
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
    *expr = Expr::op(op, bits as u8, low.clone(), divisor.clone());
}

/// The value whose sign fills the low `bits` of `expr`.
pub(super) fn sign_copied(expr: &Expr, bits: u32) -> Option<&Expr> {
    match low_bits(expr, bits) {
        Expr::Bin {
            op: BinOp::Sar,
            width,
            lhs,
            rhs,
        } if u32::from(*width) == bits && **rhs == Expr::number(u64::from(bits) - 1) => Some(lhs),
        _ => None,
    }
}

/// Records a register whose low 16, 32 or 64 bits are copies of the sign of a
/// value of as many bits.
fn record_signs(stmt: &Stmt, signs: &mut Signs) {
    signs.step(stmt);
    let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
        return;
    };
    for bits in [16, 32, 64] {
        if let Some(of) = sign_copied(value, bits)
            && !vlk_ir::ir::visit::reads_memory(of)
        {
            signs.insert((dest.index, bits), of.clone(), dest.index, &[of]);
        }
    }
}

/// Whether `stmt` stores to the stack the bytes it loads from the same
/// place, which leaves memory as it was.
fn stores_what_it_holds(stmt: &Stmt, volatile: &MayBeVolatile) -> bool {
    matches!(
        &stmt.kind,
        StmtKind::Store {
            addr,
            value: value @ Expr::Load {
                addr: from,
                width: read,
                ..
            },
            width,
            ..
        } if **from == *addr
            && read == width
            && vlk_ir::ir::frame::frame_slot(addr, 0, volatile.sp).is_some()
            && !volatile.reads(value)
    )
}

fn simplify_stmt(stmt: &mut Stmt, constants: &mut FxHashMap<RegisterIndex, Expr>) {
    for operand in stmt.operands_mut() {
        simplify_expr(operand, constants);
    }
    match &mut stmt.kind {
        StmtKind::Assign { dest, value, .. } => {
            if matches!(value, Expr::Const(..)) {
                constants.insert(dest.index, value.clone().low(dest.width));
            } else {
                constants.remove(&dest.index);
            }
        }
        StmtKind::Store { value, width, .. } => {
            read_in(value, vlk_ir::ir::semantics::mask(u32::from(*width) * 8));
        }
        StmtKind::Brif {
            cond,
            width,
            lhs,
            rhs,
            ..
        } => {
            simplify_comparison(cond, width, lhs, rhs);
        }
        StmtKind::Machine { outputs, .. } => {
            for output in outputs {
                constants.remove(&output.index);
            }
            if let Some(access) = whole_access(&stmt.kind) {
                stmt.kind = access;
            }
        }
        StmtKind::Call(_) | StmtKind::Unsupported { .. } => constants.clear(),
        StmtKind::Br { .. }
        | StmtKind::BrifFlags { .. }
        | StmtKind::BrIndirect { .. }
        | StmtKind::Switch { .. }
        | StmtKind::Ret { .. }
        | StmtKind::Trap(_)
        | StmtKind::ExceptionReturn => {}
    }
}

/// The plain access that one of a single slot is where its mask selects every lane.
fn whole_access(access: &StmtKind) -> Option<StmtKind> {
    let StmtKind::Machine {
        instruction,
        inputs,
        outputs,
        ..
    } = access
    else {
        return None;
    };
    let (MachineInstruction::LoadLanes { lanes, bits }
    | MachineInstruction::StoreLanes { lanes, bits }) = *instruction
    else {
        return None;
    };
    let Expr::Const(selected, _) = inputs.get(1)? else {
        return None;
    };
    let every = vlk_ir::ir::semantics::mask(lanes.into());
    let width = lanes.checked_mul(bits / 8).filter(|width| *width <= 8)?;
    if selected & every != every || !width.is_power_of_two() {
        return None;
    }
    let addr = inputs[0].clone();
    let whole = match outputs[..] {
        [slot] => {
            let addr = Box::new(addr);
            let signed = false;
            Stmt::assign(
                slot,
                Expr::Load {
                    addr,
                    width,
                    signed,
                },
            )
        }
        _ => Stmt::store(addr, inputs.get(2)?.clone(), width),
    };
    Some(whole.kind)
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
    while let Expr::Bin { op, lhs, rhs, .. } = expr {
        let read = match op {
            BinOp::And if rhs.known_bits().is_some_and(|mask| mask & kept == kept) => lhs,
            BinOp::Or if outside(lhs) => rhs,
            BinOp::Or if outside(rhs) => lhs,
            _ => return,
        };
        *expr = taken(read);
    }
}

fn simplify_comparison(cond: &mut Cond, width: &mut u8, lhs: &mut Expr, rhs: &mut Expr) {
    for side in [&mut *lhs, &mut *rhs] {
        cancel_terms(side, *width);
        if *width < 64 && matches!(side, Expr::Const(..)) {
            *side = taken(side).low(*width);
        }
    }
    if let Some(tested) = tests_zero(*cond, lhs, rhs) {
        if matches!(lhs, Expr::Const(0, _)) {
            std::mem::swap(lhs, rhs);
        }
        (*cond, *rhs) = (tested, Expr::number(0));
    }
    if matches!(cond, Cond::Eq | Cond::Ne) {
        move_offset_across(lhs, rhs, *width);
        move_flip_across(lhs, rhs, *width);
    }
    if let Some(chosen) = tests_choice(*cond, *width, lhs, rhs) {
        (*cond, *width, *lhs, *rhs) = chosen;
    }
    if let Some((tested, at, bits)) = shifted_bits_test(*cond, *width, lhs, rhs) {
        (*cond, *width, *lhs) = (tested, at, bits);
    }
}

/// Whether an unsigned comparison is one of a value with zero: `x < 1` is `x == 0`.
fn tests_zero(cond: Cond, lhs: &Expr, rhs: &Expr) -> Option<Cond> {
    if lhs.is_address() || rhs.is_address() {
        return None;
    }
    match (cond, lhs, rhs) {
        (Cond::Cc, _, Expr::Const(1, _))
        | (Cond::Ls, _, Expr::Const(0, _))
        | (Cond::Cs, Expr::Const(0, _), _) => Some(Cond::Eq),
        (Cond::Cs, _, Expr::Const(1, _))
        | (Cond::Hi, _, Expr::Const(0, _))
        | (Cond::Cc, Expr::Const(0, _), _) => Some(Cond::Ne),
        _ => None,
    }
}

/// The comparison that a choice between two constants makes, or its opposite, where which of
/// them it gave is what a comparison with a third tells.
fn tests_choice(cond: Cond, width: u8, lhs: &Expr, rhs: &Expr) -> Option<(Cond, u8, Expr, Expr)> {
    let Select {
        cond: inner,
        width: read,
        lhs,
        rhs: by,
        then,
        els,
    } = vlk_ir::ir::visit::unmasked(lhs, u32::from(width)).as_select()?;
    let holds = |arm: &Expr| match (arm, rhs) {
        (Expr::Const(arm, _), Expr::Const(value, _)) => Some(vlk_ir::ir::semantics::holds(
            cond,
            *arm,
            *value,
            u32::from(width),
        )),
        _ => None,
    };
    let inner = match (holds(then)?, holds(els)?) {
        (true, false) => *inner,
        (false, true) => inner.invert(),
        _ => return None,
    };
    Some((inner, *read, lhs.clone(), by.clone()))
}

/// Drops from both sides of each comparison in `stmt` what they add and take away.
pub(crate) fn cancel_in_comparisons(stmt: &mut Stmt) {
    fn within(expr: &mut Expr) {
        if let Some(Select {
            width, lhs, rhs, ..
        }) = expr.as_select_mut()
        {
            cancel_terms(lhs, *width);
            cancel_terms(rhs, *width);
        }
        for child in vlk_ir::ir::visit::children_mut(expr) {
            within(child);
        }
    }
    if let StmtKind::Brif {
        width, lhs, rhs, ..
    } = &mut stmt.kind
    {
        cancel_terms(lhs, *width);
        cancel_terms(rhs, *width);
    }
    for operand in stmt.operands_mut() {
        within(operand);
    }
}

/// Drops from `expr`, of which a comparison reads the low `width` bits, each term of the
/// sum that is taken away again: `(a - b) + b` is `a` modulo two to the `width`. Each read
/// of memory stays, as it may be volatile.
fn cancel_terms(expr: &mut Expr, width: u8) {
    fn terms<'a>(expr: &'a Expr, width: u8, added: bool, found: &mut Vec<(&'a Expr, bool)>) {
        match vlk_ir::ir::visit::unmasked(expr, u32::from(width)) {
            Expr::Bin {
                op: op @ (BinOp::Add | BinOp::Sub),
                width: computed,
                lhs,
                rhs,
            } if *computed >= width => {
                terms(lhs, width, added, found);
                terms(rhs, width, added == (*op == BinOp::Add), found);
            }
            term => found.push((term, added)),
        }
    }
    let mut found = Vec::new();
    terms(expr, width, true, &mut found);
    let mut kept = vec![true; found.len()];
    // The terms met so far that nothing has cancelled, which all have one sign.
    let mut open: FxHashMap<&Expr, Vec<usize>> = FxHashMap::default();
    for (position, &(term, added)) in found.iter().enumerate() {
        if vlk_ir::ir::visit::reads_memory(term) || vlk_ir::ir::visit::faults(term) {
            continue;
        }
        let alike = open.entry(term).or_default();
        match alike.last() {
            Some(&other) if found[other].1 != added => {
                (kept[other], kept[position]) = (false, false);
                alike.pop();
            }
            _ => alike.push(position),
        }
    }
    drop(open);
    if kept.iter().all(|kept| *kept) {
        return;
    }
    let (added, removed): (Vec<_>, Vec<_>) = found
        .into_iter()
        .zip(kept)
        .filter_map(|(term, kept)| kept.then_some(term))
        .partition(|(_, added)| *added);
    let sum = added
        .into_iter()
        .map(|(term, _)| term.clone())
        .reduce(|sum, term| Expr::bin(BinOp::Add, sum, term));
    *expr = removed
        .into_iter()
        .fold(sum.unwrap_or(Expr::number(0)), |sum, (term, _)| {
            Expr::bin(BinOp::Sub, sum, term.clone())
        });
}

/// `x + c == k` is `x == k - c` at the `width` of the comparison, as is
/// `x - c == k` with `k + c`, also under a mask that keeps what is compared.
fn move_offset_across(lhs: &mut Expr, rhs: &mut Expr, width: u8) {
    let (
        Expr::Bin {
            op,
            lhs: inner,
            rhs: offset,
            ..
        },
        Expr::Const(..),
    ) = (vlk_ir::ir::visit::unmasked(lhs, u32::from(width)), &*rhs)
    else {
        return;
    };
    if !matches!(offset.as_ref(), Expr::Const(..)) {
        return;
    }
    let back = match op {
        BinOp::Add => BinOp::Sub,
        BinOp::Sub => BinOp::Add,
        _ => return,
    };
    *rhs = Expr::bin(back, rhs.clone(), offset.as_ref().clone()).low(width);
    *lhs = inner.as_ref().clone();
}

/// `x ^ y == 0` is `x == y`, and `x ^ c == k` is `x == k ^ c`.
fn move_flip_across(lhs: &mut Expr, rhs: &mut Expr, width: u8) {
    let Expr::Bin {
        op: BinOp::Xor,
        lhs: value,
        rhs: flip,
        ..
    } = vlk_ir::ir::visit::unmasked(lhs, u32::from(width))
    else {
        return;
    };
    let other = match (&*rhs, flip.as_ref()) {
        (Expr::Const(0, _), Expr::Const(..)) => flip.as_ref().clone().low(width),
        (Expr::Const(0, _), _) => flip.as_ref().clone(),
        (Expr::Const(..), Expr::Const(..)) => {
            Expr::bin(BinOp::Xor, rhs.clone(), flip.as_ref().clone()).low(width)
        }
        _ => return,
    };
    (*lhs, *rhs) = (value.as_ref().clone(), other);
}

/// `clz(x) >> 5` of a word, or `>> 6` of 64 bits, which is one for zero alone.
fn counts_only_zeros(expr: &Expr) -> Option<Expr> {
    let Expr::Bin {
        op: BinOp::Shr,
        lhs,
        rhs,
        ..
    } = expr
    else {
        return None;
    };
    let Expr::Apply {
        op: Operation::CountLeadingZeros(bits),
        args,
    } = vlk_ir::ir::visit::unmasked(lhs, 7)
    else {
        return None;
    };
    let [value] = &args[..] else {
        return None;
    };
    if **rhs != Expr::number(u64::from(bits.trailing_zeros())) || !bits.is_power_of_two() {
        return None;
    }
    let (mut cond, mut width) = (Cond::Eq, *bits);
    let (mut lhs, mut rhs) = (value.clone(), Expr::number(0));
    simplify_comparison(&mut cond, &mut width, &mut lhs, &mut rhs);
    Some(Expr::holds(cond, width, lhs, rhs))
}

fn simplify_expr(expr: &mut Expr, constants: &FxHashMap<RegisterIndex, Expr>) {
    match expr {
        Expr::Reg { index, width } => {
            if let Some(value) = constants.get(index) {
                *expr = value.clone().low(*width);
            }
        }
        Expr::Const(..) => {}
        Expr::Bin {
            op,
            width,
            lhs,
            rhs,
        } => {
            simplify_expr(lhs, constants);
            simplify_expr(rhs, constants);
            // The shift takes away the bits an extension of its operand adds.
            if *op == BinOp::Shl
                && let Expr::Const(count @ 0..64, _) = **rhs
                && let Expr::SignExtend { value, width } = lhs.as_mut()
                && count + 8 * u64::from(*width) >= 64
            {
                **lhs = taken(value);
            }
            let operation = Expr::op(*op, *width, taken(lhs), taken(rhs));
            *expr = fold_offsets(algebraic(operation));
        }
        Expr::Load { addr, .. } => simplify_expr(addr, constants),
        Expr::SignExtend { value, width } => {
            simplify_expr(value, constants);
            read_in(value, vlk_ir::ir::semantics::mask(u32::from(*width) * 8));
        }
        Expr::Select(select) => {
            let Select {
                cond,
                width,
                lhs,
                rhs,
                then,
                els,
                ..
            } = &mut **select;
            for part in [&mut *lhs, &mut *rhs, &mut *then, &mut *els] {
                simplify_expr(part, constants);
            }
            simplify_comparison(cond, width, lhs, rhs);
            let bits = u32::from(*width);
            let known = match (&*lhs, &*rhs) {
                (Expr::Const(a, _), Expr::Const(b, _)) => {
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
            for (alternative, holds) in [(then, true), (els, false)] {
                *alternative =
                    decided_alternative(*cond, *width, lhs, rhs, taken(alternative), holds);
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
    std::mem::replace(expr, Expr::number(0))
}

/// An operation on simplified arguments: its result where they are constants,
/// or the simpler operation that gives the same.
fn applied(expr: Expr) -> Expr {
    let Expr::Apply { op, args } = expr else {
        return expr;
    };
    let applied = Expr::apply(op, args.into_vec());
    let Expr::Apply { op, args } = &applied else {
        return applied;
    };
    let values: Option<Vec<u64>> = args
        .iter()
        .map(|arg| match arg {
            Expr::Const(value, _) => Some(*value),
            _ => None,
        })
        .collect();
    match values.and_then(|values| vlk_ir::ir::semantics::fold(*op, &values)) {
        Some(value) => Expr::number(value),
        None => counted_bits(&applied)
            .or_else(|| converted_word(&applied))
            .or_else(|| rounded_back(&applied))
            .or_else(|| crate::passes::x87::on_floats(&applied))
            .unwrap_or(applied),
    }
}

/// Each term of the Or-tree is `x & m` with contiguous `m`, the low part of a register, or
/// `((x >> k) & m) << k`;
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
                ..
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
            Expr::Reg { index, width } if *width < 64 => {
                Some((Expr::reg(*index, 64), 0, u32::from(*width)))
            }
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } => {
                let (low, ones) = run(rhs.known_bits()?)?;
                Some((lhs.as_ref().clone(), low, ones))
            }
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
                ..
            } => {
                let (
                    Expr::Const(up, _),
                    Expr::Bin {
                        op: BinOp::And,
                        lhs: inner,
                        rhs: mask,
                        ..
                    },
                ) = (rhs.as_ref(), lhs.as_ref())
                else {
                    return None;
                };
                let (
                    Expr::Const(mask, _),
                    Expr::Bin {
                        op: BinOp::Shr,
                        lhs: source,
                        rhs: down,
                        ..
                    },
                ) = (mask.as_ref(), inner.as_ref())
                else {
                    return None;
                };
                let Some((0, ones)) = run(*mask) else {
                    return None;
                };
                (matches!(down.as_ref(), Expr::Const(down, _) if down == up) && *up < 64).then(
                    || {
                        (
                            source.as_ref().clone(),
                            *up as u32,
                            ones.min(64 - *up as u32),
                        )
                    },
                )
            }
            _ => None,
        }
    };
    let fields = terms
        .into_iter()
        .map(field)
        .collect::<Option<Vec<(Expr, u32, u32)>>>()?;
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
        Expr::bin(BinOp::And, source, Expr::number((1 << covered) - 1))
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
            Expr::Const(0, _) => {}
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
    match &args[..] {
        [
            Expr::Apply {
                op: Operation::ExtendSignificand { from, quiet: true },
                args: value,
            },
            Expr::Apply {
                op: Operation::ExtendTop(other),
                args: same,
            },
        ] if from == to && other == to && value == same => {
            Some(Expr::apply(Operation::FloatQuiet(*to), value.to_vec()))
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
            ..
        },
        Expr::Const(bias, _),
    ] = &args[..]
    else {
        return None;
    };
    if **high != Expr::number(TWO_52) || !fits32(word) {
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
            ..
        } if **rhs == Expr::number(0xffff_ffff) => lhs,
        word => word,
    };
    match flipped {
        Expr::Bin {
            op: BinOp::Xor,
            lhs,
            rhs,
            ..
        } if **rhs == Expr::number(SIGN) => convert(true, lhs),
        // The bit was flipped where the word was set.
        word => convert(
            true,
            &Expr::bin(BinOp::Xor, word.clone(), Expr::number(SIGN)),
        ),
    }
}

/// Whether `a` and `b` have the same low 32 bits, as a register and its low
/// half do.
fn same_word(a: &Expr, b: &Expr) -> bool {
    match (word_source(a), word_source(b)) {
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
    Some(Expr::bin(BinOp::Mul, term.clone(), Expr::number(scale)))
}

/// `x - (x / d) * d` as `x % d`. The product and the difference wrap alike in a division
/// of 64 bits or, where only the low 32 bits count, `word`, of 32 or more, and so does the
/// quotient of the least value by minus one, which leaves zero.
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
    let product = match if word { word_source(rhs) } else { low32(rhs) } {
        Expr::Bin {
            op: BinOp::Mul,
            lhs: a,
            rhs: b,
            ..
        } if op == BinOp::Sub => [(a, b), (b, a)].into_iter().find_map(|(quotient, by)| {
            let (.., divisor) = division(quotient)?;
            same(divisor, by).then_some(quotient.as_ref())
        }),
        _ => None,
    };
    let quotient = product.or_else(|| {
        let (.., divisor) = division(quotient)?;
        matches!(divisor, Expr::Const(by, _) if (by ^ scale) & counted == 0).then_some(quotient)
    })?;
    let (signed, width, dividend, divisor) = division(quotient)?;
    // Each read of memory stays, as it may be volatile.
    if width < if word { 32 } else { 64 }
        || matches!(divisor, Expr::Const(by, _) if by & counted == 0)
        || !same(dividend, lhs)
        || vlk_ir::ir::visit::reads_memory(lhs)
        || vlk_ir::ir::visit::reads_memory(divisor)
    {
        return None;
    }
    let remainder = if signed { BinOp::ModS } else { BinOp::ModU };
    Some(Expr::op(
        remainder,
        width,
        dividend.clone(),
        divisor.clone(),
    ))
}

/// Whether the division `expr` is signed, its width, its dividend and its divisor.
fn division(expr: &Expr) -> Option<(bool, u8, &Expr, &Expr)> {
    match expr {
        Expr::Bin {
            op: op @ (BinOp::DivS | BinOp::DivU),
            width,
            lhs,
            rhs,
        } => Some((*op == BinOp::DivS, *width, lhs, rhs)),
        _ => None,
    }
}

/// Whether `expr` is zero whatever its registers hold: `x & ~x`, or the lowest bit of
/// `x * (x + odd)`, whose factors are not both odd.
fn cancels(expr: &Expr) -> bool {
    let Expr::Bin { op, lhs, rhs, .. } = expr else {
        return false;
    };
    let gone =
        |value: &Expr| !vlk_ir::ir::visit::reads_memory(value) && !vlk_ir::ir::visit::faults(value);
    let complement = |a: &Expr, b: &Expr| {
        matches!(b, Expr::Bin { op: BinOp::Xor, lhs, rhs, .. }
            if lhs.as_ref() == a
                && matches!(rhs.as_ref(), Expr::Const(mask, _)
                    if mask & mask.wrapping_add(1) == 0
                        && crate::ssa::ranges::of(a).hi <= *mask))
    };
    let odd_apart = |a: &Expr, b: &Expr| {
        matches!(b, Expr::Bin { op: BinOp::Add | BinOp::Sub, lhs, rhs, .. }
            if lhs.as_ref() == a && matches!(rhs.as_ref(), Expr::Const(odd, _) if odd & 1 != 0))
    };
    let lowest_bit = matches!(
        (op, rhs.as_ref()),
        (BinOp::And, Expr::Const(1, _)) | (BinOp::ModU, Expr::Const(2, _))
    );
    match lhs.as_ref() {
        Expr::Bin {
            op: BinOp::Mul,
            lhs: a,
            rhs: b,
            ..
        } if lowest_bit => (odd_apart(a, b) || odd_apart(b, a)) && gone(lhs),
        _ => *op == BinOp::And && (complement(lhs, rhs) || complement(rhs, lhs)) && gone(lhs),
    }
}

/// `(c + x) + k` or `(c + x) - k` as one constant plus `x`. A sum of the constants that leaves
/// the low 32 bits is that of a 32-bit address where only those count, `word`, and else stays.
fn offset_table(op: BinOp, table: &Expr, offset: &Expr, word: bool) -> Option<Expr> {
    let Expr::Bin {
        op: BinOp::Add,
        lhs: start,
        rhs: index,
        ..
    } = table
    else {
        return None;
    };
    let (BinOp::Add | BinOp::Sub, Expr::Const(from, _), Expr::Const(..)) =
        (op, start.as_ref(), offset)
    else {
        return None;
    };
    let mut moved = Expr::bin(op, start.as_ref().clone(), offset.clone());
    if word {
        moved = moved.low(32);
    } else if *from <= WORD && !matches!(moved, Expr::Const(0..=WORD, _)) {
        return None;
    }
    Some(Expr::bin(BinOp::Add, moved, index.as_ref().clone()))
}

/// The sums and differences in `expr`, of which only the low 32 bits count,
/// with those of multiples of one term combined and those that leave a
/// remainder as it.
fn combined_words(expr: &Expr) -> Option<Expr> {
    let Expr::Bin {
        op: op @ (BinOp::Add | BinOp::Sub),
        width,
        lhs,
        rhs,
        ..
    } = expr
    else {
        return None;
    };
    if let Some(whole) = combined(*op, lhs, rhs, true)
        .or_else(|| whole_remainder(*op, lhs, rhs, true))
        .or_else(|| offset_table(*op, lhs, rhs, true))
    {
        return Some(whole);
    }
    let (left, right) = (combined_words(lhs), combined_words(rhs));
    if left.is_none() && right.is_none() {
        return None;
    }
    Some(Expr::op(
        *op,
        *width,
        left.unwrap_or_else(|| lhs.as_ref().clone()),
        right.unwrap_or_else(|| rhs.as_ref().clone()),
    ))
}

/// An operation on the undefined value, which may be taken as any value, as
/// zero: masked to its low bits or shifted it stays undefined, and bits put in
/// beside it, as a partial write of a register a call left undefined puts
/// them, are the value. A mask that clears its low bits leaves those bits
/// known: zero. So does one that is not known, wherever it is zero.
fn on_undefined(expr: &Expr) -> Option<Expr> {
    let Expr::Bin { op, lhs, rhs, .. } = expr else {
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
            (Expr::Const(mask, _), _) | (_, Expr::Const(mask, _))
                if mask & mask.wrapping_add(1) != 0 =>
            {
                Some(Expr::number(0))
            }
            (Expr::Const(..), _) | (_, Expr::Const(..)) => {
                Some(Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new()))
            }
            _ => None,
        },
        BinOp::Shl | BinOp::Shr | BinOp::Sar if undefined(lhs) => Some(lhs.as_ref().clone()),
        BinOp::Or if undefined(lhs) => Some(rhs.as_ref().clone()),
        BinOp::Or if undefined(rhs) => Some(lhs.as_ref().clone()),
        _ => None,
    }
}

pub fn algebraic(expr: Expr) -> Expr {
    let Expr::Bin { op, lhs, rhs, .. } = &expr else {
        return expr;
    };
    let whole = match op {
        BinOp::Add | BinOp::Sub => {
            combined(*op, lhs, rhs, false).or_else(|| whole_remainder(*op, lhs, rhs, false))
        }
        BinOp::And if **rhs == Expr::number(WORD) => {
            combined_words(lhs).map(|sum| algebraic(Expr::bin(BinOp::And, sum, Expr::number(WORD))))
        }
        BinOp::Mul | BinOp::Shl => scaled(&expr),
        BinOp::Shr => counts_only_zeros(&expr)
            .or_else(|| shifted_back(&expr, |term| Some(crate::ssa::ranges::of(term).hi))),
        _ => None,
    };
    if let Some(whole) = whole {
        return whole;
    }
    if cancels(&expr) {
        return Expr::number(0);
    }
    on_undefined(&expr)
        .or_else(|| match op {
            BinOp::Or => reassembled(&expr).or_else(|| own_bits(lhs, rhs)),
            BinOp::Add | BinOp::Sub if matches!(**rhs, Expr::Const(0, Origin::Number)) => {
                Some(lhs.as_ref().clone())
            }
            BinOp::Sub if **lhs == Expr::number(0) => negated_twice(rhs),
            BinOp::Sub => distance(lhs, rhs),
            BinOp::Add => parts_of_one(lhs, rhs),
            BinOp::And => kept_or_none(lhs, rhs)
                .or_else(|| kept_or_none(rhs, lhs))
                .or_else(|| masked(lhs, rhs.known_bits()?)),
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
        .then(|| Expr::bin(BinOp::Mul, term.clone(), Expr::number(scale)))
}

/// `0 - (0 - x)`, left behind by the absolute-value and negate shapes.
fn negated_twice(rhs: &Expr) -> Option<Expr> {
    match rhs {
        Expr::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
            ..
        } if **lhs == Expr::number(0) => Some(rhs.as_ref().clone()),
        _ => None,
    }
}

/// The distance between two places counted from one, the second also less other values: `x - (x - y)`.
fn distance(lhs: &Expr, rhs: &Expr) -> Option<Expr> {
    let ((base, start), (other, end)) = (split_offset(lhs), split_offset(rhs));
    if vlk_ir::ir::visit::reads_memory(base) {
        return None;
    }
    let mut by = start.wrapping_sub(end);
    let (mut other, mut taken) = (other, None);
    while base != other {
        let Expr::Bin {
            op: BinOp::Sub,
            lhs,
            rhs: less,
            ..
        } = other
        else {
            return None;
        };
        let less = less.as_ref().clone();
        taken = Some(match taken {
            Some(taken) => algebraic(Expr::bin(BinOp::Add, less, taken)),
            None => less,
        });
        let (from, further) = split_offset(lhs);
        by = by.wrapping_sub(further);
        other = from;
    }
    let by = Expr::number(by as u64);
    Some(match taken {
        Some(taken) if by == Expr::number(0) => taken,
        Some(taken) => Expr::bin(BinOp::Add, taken, by),
        None => by,
    })
}

/// The sum of two parts of a value that share no bit as one part of it.
fn parts_of_one(lhs: &Expr, rhs: &Expr) -> Option<Expr> {
    fn part(expr: &Expr) -> Option<(&Expr, u64)> {
        let Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } = expr
        else {
            return None;
        };
        let kept = rhs.known_bits()?;
        Some(part(lhs).map_or((lhs, kept), |(value, inner)| (value, inner & kept)))
    }
    let ((value, kept), (other, also)) = (part(lhs)?, part(rhs)?);
    (value == other && kept & also == 0 && !vlk_ir::ir::visit::reads_memory(value)).then(|| {
        algebraic(Expr::bin(
            BinOp::And,
            value.clone(),
            Expr::number(kept | also),
        ))
    })
}

/// `x | ((x >> k) & m) << k` sets only bits of `x` that `x` sets: `x`.
fn own_bits(lhs: &Expr, rhs: &Expr) -> Option<Expr> {
    if let Expr::Bin {
        op: BinOp::Shl,
        lhs: masked,
        rhs: back,
        ..
    } = rhs
        && let Expr::Bin {
            op: BinOp::And,
            lhs: shifted,
            rhs: mask,
            ..
        } = masked.as_ref()
        && matches!(mask.as_ref(), Expr::Const(..))
        && let Expr::Bin {
            op: BinOp::Shr,
            lhs: value,
            rhs: out,
            ..
        } = shifted.as_ref()
        && out == back
        && **value == *lhs
    {
        return Some(lhs.clone());
    }
    None
}

/// `(holds - 1) & value` as `holds ? 0 : value`, `-holds & value` as `holds ? value : 0`, and
/// so for the mask they make.
fn kept_or_none(mask: &Expr, value: &Expr) -> Option<Expr> {
    if *value == Expr::number(WORD)
        || vlk_ir::ir::visit::reads_memory(value)
        || vlk_ir::ir::visit::faults(value)
    {
        return None;
    }
    let bits = if crate::ssa::ranges::of(value).hi <= WORD {
        32
    } else {
        64
    };
    let whole = vlk_ir::ir::visit::unmasked(mask, bits);
    // What each arm of the choice is multiplied by, and what is added to that.
    let (choice, sign, offset) = match whole {
        Expr::Bin { op, lhs, rhs, .. } => match (op, lhs.as_ref(), rhs.as_ref()) {
            (BinOp::Add, choice, Expr::Const(offset, _)) => (choice, 1, *offset),
            (BinOp::Sub, choice, Expr::Const(offset, _)) => (choice, 1, offset.wrapping_neg()),
            (BinOp::Sub, Expr::Const(offset, _), choice) => (choice, u64::MAX, *offset),
            _ => return None,
        },
        choice => (choice, 1, 0),
    };
    let Select {
        cond,
        width,
        lhs,
        rhs,
        then,
        els,
    } = choice.as_select()?;
    let all = vlk_ir::ir::semantics::mask(bits);
    let arm = |arm: &Expr| match arm {
        Expr::Const(arm, _) => match arm.wrapping_mul(sign).wrapping_add(offset) & all {
            0 => Some(Expr::number(0)),
            kept if kept == all => Some(value.clone()),
            _ => None,
        },
        _ => None,
    };
    Some(Expr::select(
        *cond,
        *width,
        lhs.clone(),
        rhs.clone(),
        arm(then)?,
        arm(els)?,
    ))
}

/// `value & mask` without what the mask makes no difference to.
fn masked(value: &Expr, mask: u64) -> Option<Expr> {
    use vlk_ir::ir::{ExtendedOp, Operation};
    let and = |value, mask| Some(Expr::bin(BinOp::And, value, Expr::number(mask)));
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
        // So is the sign and exponent of an x87 value.
        Expr::Apply {
            op:
                Operation::ExtendTop(_)
                | Operation::Extended(ExtendedOp::Top(_) | ExtendedOp::IntegerTop),
            ..
        } if mask == 0xffff => Some(value.clone()),
        Expr::Bin {
            op: BinOp::And,
            lhs: inner,
            rhs: inner_mask,
            ..
        } if let Some(inner_mask) = inner_mask.known_bits() => {
            and(inner.as_ref().clone(), mask & inner_mask)
        }
        // The low 32 bits of a sum, difference, product or bitwise operation
        // depend only on the low 32 bits of its operands.
        Expr::Bin {
            op: op @ (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor),
            lhs,
            rhs,
            ..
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
            ..
        } if **rhs == Expr::number(WORD) && !matches!(lhs.as_ref(), Expr::Reg { .. }) => {
            lhs.as_ref().clone()
        }
        other => other.clone(),
    }
}

/// Reassociates constant offsets so an address reads as one base plus one
/// displacement (`(sp - 0x20) + 8` becomes `sp - 0x18`), and subtracting a
/// negative constant adds its magnitude.
fn fold_offsets(expr: Expr) -> Expr {
    let Expr::Bin {
        op,
        width,
        lhs,
        rhs,
        ..
    } = expr
    else {
        return expr;
    };
    let Expr::Const(delta, _) = rhs.as_ref() else {
        return Expr::op(op, width, *lhs, *rhs);
    };
    if op == BinOp::Sub && !rhs.is_address() && (*delta as i64) < 0 && *delta != i64::MIN as u64 {
        return fold_offsets(Expr::bin(
            BinOp::Add,
            *lhs,
            Expr::number(delta.wrapping_neg()),
        ));
    }
    let Expr::Bin {
        op: inner_op,
        lhs: base,
        rhs: inner,
        ..
    } = lhs.as_ref()
    else {
        return Expr::op(op, width, *lhs, *rhs);
    };
    if let Some(moved) = offset_table(op, &lhs, &rhs, false) {
        return moved;
    }
    let Expr::Const(offset, _) = inner.as_ref() else {
        return Expr::op(op, width, *lhs, *rhs);
    };
    // Two flips are one of the bits in which they differ.
    if op == BinOp::Xor && *inner_op == BinOp::Xor {
        return Expr::op(
            op,
            width,
            base.as_ref().clone(),
            Expr::number(offset ^ delta),
        );
    }
    let (first, second) = (inner.as_ref().clone(), rhs.as_ref().clone());
    // The distance from an address is one from the address the offset moves it to.
    if *inner_op == BinOp::Sub && matches!(op, BinOp::Add | BinOp::Sub) {
        let back = if op == BinOp::Add {
            BinOp::Sub
        } else {
            BinOp::Add
        };
        let from = Expr::bin(back, first.clone(), second.clone());
        if from.is_address() {
            return Expr::bin(BinOp::Sub, base.as_ref().clone(), from);
        }
    }
    let total = match (inner_op, op) {
        (BinOp::Add, BinOp::Add | BinOp::Sub) => Expr::bin(op, first, second),
        (BinOp::Sub, BinOp::Add) => Expr::bin(BinOp::Sub, second, first),
        (BinOp::Sub, BinOp::Sub) => Expr::number(offset.wrapping_add(*delta).wrapping_neg()),
        _ => return Expr::op(op, width, *lhs, *rhs),
    };
    Expr::bin(BinOp::Add, base.as_ref().clone(), total)
}

/// The alternative of a select comparing `lhs` with `rhs` by `cond` that it
/// takes when the comparison is `holds`, with any select there making the
/// same comparison, or its inverse, replaced by the alternative it then takes.
fn decided_alternative(
    cond: Cond,
    width: u8,
    lhs: &Expr,
    rhs: &Expr,
    alternative: Expr,
    holds: bool,
) -> Expr {
    match alternative {
        Expr::Select(select)
            if select.width == width
                && select.lhs == *lhs
                && select.rhs == *rhs
                && (select.cond == cond || select.cond == cond.invert()) =>
        {
            let taken = if holds == (select.cond == cond) {
                select.then
            } else {
                select.els
            };
            decided_alternative(cond, width, lhs, rhs, taken, holds)
        }
        // Where the sides are equal, the one is the constant it was compared with.
        Expr::Reg { width: read, .. }
            if read <= width
                && alternative == *lhs
                && matches!(rhs, Expr::Const(..))
                && cond == if holds { Cond::Eq } else { Cond::Ne } =>
        {
            rhs.clone()
        }
        other => other,
    }
}

/// A comparison with zero that reads only bits of a shifted value, as the
/// flags of a shift do, as a test of those bits before the shift: at width
/// `w`, `(x << n) < 0` reads bit `w - 1 - n` of `x`, `(x << n & m) == 0` the
/// bits `m >> n`, and `(x >> n & 1 << k) == 0` the bit `n + k`. Returns the
/// condition, the width it compares at, which holds that bit, and the masked `x`.
fn shifted_bits_test(cond: Cond, width: u8, lhs: &Expr, rhs: &Expr) -> Option<(Cond, u8, Expr)> {
    use vlk_ir::ir::semantics::mask;
    if *rhs != Expr::number(0) {
        return None;
    }
    let bits = u32::from(width);
    let (shifted, kept) = match lhs {
        Expr::Bin {
            op: BinOp::And,
            lhs: shifted,
            rhs: kept,
            ..
        } => (shifted.as_ref(), kept.known_bits()? & mask(bits)),
        _ => (lhs, mask(bits)),
    };
    let Expr::Bin {
        op: op @ (BinOp::Shl | BinOp::Shr),
        lhs: value,
        rhs: count,
        ..
    } = shifted
    else {
        return None;
    };
    let Expr::Const(count @ 1..64, _) = **count else {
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
    if tested == 0 {
        return None;
    }
    let width = if tested & !mask(bits) == 0 { width } else { 64 };
    let masked = Expr::bin(
        BinOp::And,
        narrow_read(value, u32::from(width), tested),
        Expr::number(tested),
    );
    Some((if set { Cond::Ne } else { Cond::Eq }, width, masked))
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

#[cfg(test)]
mod tests;

#[cfg(test)]
mod select_tests {
    use super::*;
    use vlk_ir::ir::Cond;

    fn simplified(mut expr: Expr, constants: &FxHashMap<RegisterIndex, Expr>) -> Expr {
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
                    Expr::number(1),
                    Expr::number(2),
                    FxHashMap::default(),
                    1,
                    2,
                    64,
                ),
                (
                    Expr::reg(0, 8),
                    Expr::number(255),
                    FxHashMap::from_iter([(0, Expr::number(127))]),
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
                let value = Expr::choice(cond, lhs, rhs, Expr::number(11), Expr::number(22));
                let expected = if vlk_ir::ir::semantics::holds(cond, a, b, bits) {
                    11
                } else {
                    22
                };
                assert_eq!(simplified(value, &constants), Expr::number(expected));
            }
        }
    }

    #[test]
    fn a_select_decides_selects_on_the_same_comparison_in_its_alternatives() {
        let select =
            |cond, then, els| Expr::choice(cond, Expr::reg(0, 32), Expr::reg(1, 32), then, els);
        let constants = FxHashMap::default();
        for cond in [Cond::Eq, Cond::Lt, Cond::Hi] {
            for inner in [cond, cond.invert()] {
                let taken =
                    |holds: bool| Expr::number(if holds == (inner == cond) { 1 } else { 2 });
                let nested = || select(inner, Expr::number(1), Expr::number(2));
                assert_eq!(
                    simplified(select(cond, Expr::number(0), nested()), &constants),
                    select(cond, Expr::number(0), taken(false))
                );
                assert_eq!(
                    simplified(select(cond, nested(), Expr::number(0)), &constants),
                    select(cond, taken(true), Expr::number(0))
                );
            }
        }
    }
}
