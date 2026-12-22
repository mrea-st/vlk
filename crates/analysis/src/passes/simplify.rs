use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::memory::split_offset;
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, Stmt};

const WORD: u64 = 0xffff_ffff;

pub fn simplify(ir: &mut FunctionIr) {
    crate::passes::checked("passes::simplify::simplify", ir, simplify_unchecked)
}

fn simplify_unchecked(ir: &mut FunctionIr) {
    let starts: rustc_hash::FxHashSet<_> = if ir.isa == vlk_base::target::Isa::Arm32 {
        ir.blocks.iter().map(|block| block.start).collect()
    } else {
        rustc_hash::FxHashSet::default()
    };
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    for block in &mut ir.blocks {
        let mut constants: FxHashMap<u16, u64> = FxHashMap::default();
        let mut words: FxHashMap<u16, (Half, Expr)> = FxHashMap::default();
        let mut packed: FxHashMap<u16, (Expr, Expr)> = FxHashMap::default();
        for stmt in &mut block.stmts {
            for operand in stmt.operands_mut() {
                unpack(operand, &packed);
                rejoin(operand, &words);
            }
            simplify_stmt(stmt, &mut constants);
            record_word(stmt, &mut words);
            record_packed(stmt, &mut packed);
            if let Stmt::BrIndirect {
                target: Expr::Const(target),
                at,
            } = stmt
                && starts.contains(&vlk_arch::arch::code_address(ir.isa, *target))
            {
                *stmt = Stmt::Br {
                    target: Some(vlk_arch::arch::code_address(ir.isa, *target)),
                    at: *at,
                };
            }
        }
        block.stmts.retain(|stmt| !stores_what_it_holds(stmt, sp));
    }
}

/// Whether `stmt` stores to the stack the bytes it loads from the same
/// place, which leaves memory as it was.
fn stores_what_it_holds(stmt: &Stmt, sp: u16) -> bool {
    matches!(
        stmt,
        Stmt::Store {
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Half {
    Low,
    High,
}

/// The half of a 64-bit value that `expr` is: its low word masked or
/// truncated, its high word shifted down, or a register holding either.
fn half_of(expr: &Expr, words: &FxHashMap<u16, (Half, Expr)>) -> Option<(Half, Expr)> {
    match expr {
        Expr::Reg { index, width: 32 } => words.get(index).cloned(),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) => {
            half_of(lhs, words).or_else(|| Some((Half::Low, lhs.as_ref().clone())))
        }
        Expr::Bin {
            op: BinOp::Shr,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(32)) => Some((Half::High, lhs.as_ref().clone())),
        _ => None,
    }
    .filter(|(_, whole)| vlk_ir::ir::visit::expr_width(whole) == Some(64))
}

/// The low and high word of `low | high << 32`.
fn words_of(expr: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Bin {
        op: BinOp::Or,
        lhs,
        rhs,
    } = expr
    else {
        return None;
    };
    let Expr::Bin {
        op: BinOp::Shl,
        lhs: high,
        rhs: shift,
    } = rhs.as_ref()
    else {
        return None;
    };
    matches!(shift.as_ref(), Expr::Const(32)).then_some((lhs, high))
}

/// Reads a word of a register that holds two words joined, `low | high <<
/// 32`, as that word.
fn unpack(expr: &mut Expr, packed: &FxHashMap<u16, (Expr, Expr)>) {
    let word = match expr {
        Expr::Reg { index, width: 32 } => packed.get(index).map(|(low, _)| low),
        Expr::Bin { op, lhs, rhs } => match (op, lhs.as_ref(), rhs.as_ref()) {
            (BinOp::And, Expr::Reg { index, width: 64 }, Expr::Const(0xffff_ffff)) => {
                packed.get(index).map(|(low, _)| low)
            }
            (BinOp::Shr, Expr::Reg { index, width: 64 }, Expr::Const(32)) => {
                packed.get(index).map(|(_, high)| high)
            }
            _ => None,
        },
        _ => None,
    };
    if let Some(word) = word {
        *expr = word.clone();
        return;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        unpack(child, packed);
    }
}

/// The low and high word of a value joined by `|` and masked by constants
/// from parts of at most 32 bits, parts shifted up by 32 and constants.
fn joined_words(expr: &Expr) -> Option<(Expr, Expr)> {
    let or = |left: Expr, right: Expr| Expr::bin(BinOp::Or, left, right);
    match expr {
        _ if crate::analysis::value_width::value_width_in(expr, &FxHashMap::default()) <= 32 => {
            Some((expr.clone(), Expr::constant(0)))
        }
        Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
        } => {
            let (left, right) = (joined_words(lhs)?, joined_words(rhs)?);
            Some((or(left.0, right.0), or(left.1, right.1)))
        }
        Expr::Bin {
            op: BinOp::Shl,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(32)) => {
            Some((Expr::constant(0), lhs.as_ref().clone()))
        }
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if let Expr::Const(mask) = rhs.as_ref() => {
            let (low, high) = joined_words(lhs)?;
            Some((
                Expr::bin(BinOp::And, low, Expr::constant(mask & 0xffff_ffff)),
                Expr::bin(BinOp::And, high, Expr::constant(mask >> 32)),
            ))
        }
        Expr::Const(value) => Some((
            Expr::constant(value & 0xffff_ffff),
            Expr::constant(value >> 32),
        )),
        _ => None,
    }
}

/// Records a register assigned two words joined, as [`joined_words`] reads
/// them, with each word as the simplifier reads it, where both are small
/// enough to copy, until a statement writes the register, what a word
/// reads, or memory a word loads.
fn record_packed(stmt: &Stmt, packed: &mut FxHashMap<u16, (Expr, Expr)>) {
    let writes = |register: u16| vlk_ir::ir::visit::statement_writes_register(stmt, register);
    // Only an assignment leaves memory as it was.
    let assigns = matches!(stmt, Stmt::Assign { .. });
    packed.retain(|register, (low, high)| {
        let mut reads = rustc_hash::FxHashSet::default();
        vlk_ir::ir::visit::expr_reads(low, &mut reads);
        vlk_ir::ir::visit::expr_reads(high, &mut reads);
        !writes(*register)
            && !reads.iter().any(|read| writes(*read))
            && (assigns
                || !(vlk_ir::ir::visit::reads_memory(low) || vlk_ir::ir::visit::reads_memory(high)))
    });
    let Stmt::Assign { dest, value, .. } = stmt else {
        return;
    };
    let mut reads = rustc_hash::FxHashSet::default();
    vlk_ir::ir::visit::expr_reads(value, &mut reads);
    if dest.width != 64
        || !matches!(value, Expr::Bin { op: BinOp::Or, .. })
        || reads.contains(&dest.index)
    {
        return;
    }
    let Some((low, high)) = joined_words(value) else {
        return;
    };
    let constants = FxHashMap::default();
    let word = |word: Expr| {
        simplify_expr(
            Expr::bin(BinOp::And, word, Expr::constant(0xffff_ffff)),
            &constants,
        )
    };
    let (low, high) = (word(low), word(high));
    let size = crate::passes::copies::expr_size;
    if size(&low) <= 8 && size(&high) <= 8 {
        packed.insert(dest.index, (low, high));
    }
}

/// Joins the two halves of one 64-bit value back into it.
fn rejoin(expr: &mut Expr, words: &FxHashMap<u16, (Half, Expr)>) {
    for child in vlk_ir::ir::visit::children_mut(expr) {
        rejoin(child, words);
    }
    let Some((lhs, high)) = words_of(expr) else {
        return;
    };
    if let (Some((Half::Low, low)), Some((Half::High, whole))) =
        (half_of(lhs, words), half_of(high, words))
        && low == whole
    {
        *expr = whole;
    }
}

/// Joins accesses to the two adjacent words of a 64-bit value into one
/// access on a little-endian target, once stored values have been forwarded
/// to their loads. Words that the function also loads or stores alone keep
/// their accesses: adjacent stores of the halves of one value join, then of
/// constant words where the function also stores the 64-bit value, then
/// loads of the two words of one value. The printed
/// C reads memory in its host's byte order, so on a big-endian target, where
/// the high word comes first, only words on the stack and of a result
/// returned in memory join: the printed C keeps those in variables, while
/// elsewhere a wide access among narrow ones to the same bytes would read
/// them differently.
pub fn join_words(ir: &mut FunctionIr) -> bool {
    crate::passes::checked("passes::simplify::join_words", ir, |ir| {
        let result = result_addresses(ir);
        let layout = Layout {
            result: &result,
            ..Layout::new(ir, vlk_arch::arch::stack_pointer(ir.isa))
        };
        let loads = word_loads(ir, layout);
        let mut wide = FxHashSet::default();
        let mut joined = false;
        for _ in 0..2 {
            for block in &mut ir.blocks {
                joined |= join_stores(block, &wide, &loads, layout);
            }
            wide = ir
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .filter_map(|stmt| match stmt {
                    Stmt::Store { addr, width: 8, .. } => Some(addr.clone()),
                    _ => None,
                })
                .collect();
        }
        let stores = word_stores(ir);
        for block in &mut ir.blocks {
            for stmt in &mut block.stmts {
                for operand in stmt.operands_mut() {
                    join_loads(operand, &stores, layout);
                }
            }
        }
        joined
    })
}

#[derive(Clone, Copy)]
pub(crate) struct Layout<'a> {
    big: bool,
    /// Whether addresses wrap at 32 bits.
    narrow: bool,
    stack: u16,
    /// The registers that hold the address of the result.
    result: &'a [u16],
}

/// The register a declared result returned in memory takes its address in,
/// and those set once, to that address.
fn result_addresses(ir: &FunctionIr) -> Vec<u16> {
    use vlk_types::types::{AbiLocation, Passing};
    let Some(Ok(binding)) = ir
        .declared_signature
        .as_ref()
        .map(|signature| &signature.abi)
    else {
        return Vec::new();
    };
    let Some(Passing::Indirect {
        pointer: AbiLocation::Register(address),
        ..
    }) = binding.result.as_ref().map(|result| &result.passing)
    else {
        return Vec::new();
    };
    let written = |register: u16| {
        ir.blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register))
            .count()
    };
    let mut found: Vec<u16> = ir
        .blocks
        .first()
        .into_iter()
        .flat_map(|block| &block.stmts)
        .take_while(|stmt| !vlk_ir::ir::visit::statement_writes_register(stmt, *address))
        .filter_map(|stmt| match stmt {
            Stmt::Assign {
                dest,
                value: Expr::Reg { index, .. },
                ..
            } if index == address && written(dest.index) == 1 => Some(dest.index),
            _ => None,
        })
        .collect();
    if written(*address) == 0 {
        found.push(*address);
    }
    found
}

impl Layout<'_> {
    /// The layout of `ir`, whose stack pointer is the register `stack`.
    pub(crate) fn new(ir: &FunctionIr, stack: u16) -> Self {
        Self {
            big: ir.big_endian,
            narrow: vlk_arch::arch::register_pairs(ir.isa),
            stack,
            result: &[],
        }
    }

    /// The address of the 64-bit value whose low word is at `low` and high
    /// word at `high`, where the two are its words.
    pub(crate) fn whole<'a>(self, low: &'a Expr, high: &'a Expr) -> Option<&'a Expr> {
        let ((base, offset), (next, next_offset)) = (self.place(low), self.place(high));
        if base != next {
            return None;
        }
        if !self.big {
            return (next_offset.wrapping_sub(offset) == 4).then_some(low);
        }
        let kept = matches!(base, Expr::Reg { index, .. }
            if *index == self.stack || self.result.contains(index));
        (kept && offset.wrapping_sub(next_offset) == 4).then_some(high)
    }

    /// The base `addr` is an offset from, and the offset. Where addresses
    /// wrap at 32 bits, a base and its low 32 bits are the same place.
    pub(crate) fn place(self, addr: &Expr) -> (&Expr, i64) {
        let (mut base, mut offset) = split_offset(addr);
        while self.narrow
            && let Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
            } = base
            && **rhs == Expr::Const(WORD)
        {
            let (inner, more) = split_offset(lhs);
            base = inner;
            offset = offset.wrapping_add(more);
        }
        (base, offset)
    }
}

enum Word {
    Part(Half, Expr),
    Const(u64),
}

/// A store of one word of a 64-bit value, or of a constant word, that reads
/// no memory, to an address that reads none.
fn stored_word(stmt: &Stmt, words: &FxHashMap<u16, (Half, Expr)>) -> Option<(Word, Expr)> {
    let Stmt::Store {
        addr,
        value,
        width: 4,
        ..
    } = stmt
    else {
        return None;
    };
    let word = match value {
        Expr::Const(word) => Word::Const(word & 0xffff_ffff),
        _ => {
            let (half, whole) = half_of(value, words).or_else(|| {
                (vlk_ir::ir::visit::expr_width(value) == Some(64))
                    .then(|| (Half::Low, value.clone()))
            })?;
            if vlk_ir::ir::visit::reads_memory(&whole) {
                return None;
            }
            Word::Part(half, whole)
        }
    };
    (!vlk_ir::ir::visit::reads_memory(addr)).then(|| (word, addr.clone()))
}

/// Replaces adjacent stores of the two words of one value, or of two
/// constant words at an address in `wide`, with one store where the later
/// one was, unless the function loads either word alone.
fn join_stores(
    block: &mut vlk_ir::ir::Block,
    wide: &FxHashSet<Expr>,
    word_loads: &FxHashSet<Expr>,
    layout: Layout<'_>,
) -> bool {
    let mut words = FxHashMap::default();
    let mut previous: Option<(Word, Expr)> = None;
    let mut joined = Vec::new();
    for (index, stmt) in block.stmts.iter_mut().enumerate() {
        let word = stored_word(stmt, &words);
        record_word(stmt, &mut words);
        let (Some(earlier), Some(later), Stmt::Store { at, .. }) = (&previous, &word, &*stmt)
        else {
            previous = word;
            continue;
        };
        let store = [(earlier, later), (later, earlier)].into_iter().find_map(
            |((low, low_addr), (high, high_addr))| {
                let value = match (low, high) {
                    (Word::Part(Half::Low, whole), Word::Part(Half::High, other))
                        if whole == other =>
                    {
                        whole.clone()
                    }
                    (Word::Const(low), Word::Const(high))
                        if layout
                            .whole(low_addr, high_addr)
                            .is_some_and(|whole| wide.contains(whole)) =>
                    {
                        Expr::Const(low | high << 32)
                    }
                    _ => return None,
                };
                let whole = layout.whole(low_addr, high_addr)?;
                (!word_loads.contains(low_addr) && !word_loads.contains(high_addr)).then(|| {
                    Stmt::Store {
                        at: *at,
                        addr: whole.clone(),
                        value,
                        width: 8,
                    }
                })
            },
        );
        match store {
            Some(store) => {
                *stmt = store;
                joined.push(index - 1);
                previous = None;
            }
            None => previous = word,
        }
    }
    let mut index = 0;
    block.stmts.retain(|_| {
        index += 1;
        !joined.contains(&(index - 1))
    });
    !joined.is_empty()
}

/// The addresses that the function stores single words to.
fn word_stores(ir: &FunctionIr) -> FxHashSet<Expr> {
    ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match stmt {
            Stmt::Store { addr, width: 4, .. } => Some(addr.clone()),
            _ => None,
        })
        .collect()
}

/// A load of words that the function stores one at a time stays one load
/// per word, the shape of those stores.
fn join_loads(expr: &mut Expr, word_stores: &FxHashSet<Expr>, layout: Layout<'_>) {
    for child in vlk_ir::ir::visit::children_mut(expr) {
        join_loads(child, word_stores, layout);
    }
    if let Some((_, _, whole)) = loaded_words(expr, layout)
        .filter(|(low, high, _)| !word_stores.contains(low) && !word_stores.contains(high))
    {
        let addr = Box::new(whole.clone());
        *expr = Expr::Load {
            addr,
            width: 8,
            signed: false,
        };
    }
}

/// The addresses of the low and high word that `expr` loads as one 64-bit
/// value, and of the value.
fn loaded_words<'a>(expr: &'a Expr, layout: Layout<'_>) -> Option<(&'a Expr, &'a Expr, &'a Expr)> {
    let Some((
        Expr::Load {
            addr: low,
            width: 4,
            signed: false,
        },
        Expr::Load {
            addr: high,
            width: 4,
            signed: false,
        },
    )) = words_of(expr)
    else {
        return None;
    };
    layout
        .whole(low, high)
        .map(|whole| (low.as_ref(), high.as_ref(), whole))
}

/// The addresses that the function loads single words from, apart from the
/// loads of the two words of one value.
fn word_loads(ir: &FunctionIr, layout: Layout<'_>) -> FxHashSet<Expr> {
    fn visit(expr: &Expr, loads: &mut FxHashSet<Expr>, layout: Layout<'_>) {
        if let Some((low, high, _)) = loaded_words(expr, layout) {
            visit(low, loads, layout);
            visit(high, loads, layout);
            return;
        }
        if let Expr::Load { addr, width: 4, .. } = expr {
            loads.insert(addr.as_ref().clone());
        }
        for child in vlk_ir::ir::visit::children(expr) {
            visit(child, loads, layout);
        }
    }
    let mut loads = FxHashSet::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        for operand in stmt.operands() {
            visit(operand, &mut loads, layout);
        }
    }
    loads
}

/// Records the half of a value a 32-bit register takes, and forgets the
/// halves of values whose registers a statement writes.
fn record_word(stmt: &Stmt, words: &mut FxHashMap<u16, (Half, Expr)>) {
    let writes = |register: u16| vlk_ir::ir::visit::statement_writes_register(stmt, register);
    words.retain(|register, (_, whole)| {
        let mut reads = rustc_hash::FxHashSet::default();
        vlk_ir::ir::visit::expr_reads(whole, &mut reads);
        !writes(*register) && !reads.iter().any(|read| writes(*read))
    });
    if let Stmt::Assign { dest, value, .. } = stmt {
        let half = match value {
            Expr::Reg { width: 64, .. } if dest.width == 32 => Some((Half::Low, value.clone())),
            _ => half_of(value, words),
        };
        let mut reads = rustc_hash::FxHashSet::default();
        if let Some((half, whole)) = half {
            vlk_ir::ir::visit::expr_reads(&whole, &mut reads);
            if !reads.contains(&dest.index) {
                words.insert(dest.index, (half, whole));
            }
        }
    }
}

fn simplify_stmt(stmt: &mut Stmt, constants: &mut FxHashMap<u16, u64>) {
    match stmt {
        Stmt::Assign { dest, value, .. } => {
            let simplified = simplify_expr(value.clone(), constants);
            if let Expr::Const(value) = simplified {
                constants.insert(
                    dest.index,
                    value & vlk_ir::ir::semantics::mask(u32::from(dest.width)),
                );
            } else {
                constants.remove(&dest.index);
            }
            *value = simplified;
        }
        Stmt::Store {
            addr, value, width, ..
        } => {
            *addr = simplify_expr(addr.clone(), constants);
            *value = simplify_expr(value.clone(), constants);
            let kept = vlk_ir::ir::semantics::mask(u32::from(*width) * 8);
            // A partial register write merges the bits it keeps of the
            // register, and a pair of words the upper one shifted up; none of
            // them lies in the stored bytes.
            if let Expr::Bin {
                op: BinOp::Or,
                lhs,
                rhs,
            } = value
            {
                let unstored = |part: &Expr| {
                    matches!(part,
                    Expr::Bin { op: BinOp::And, lhs, rhs }
                        if matches!(lhs.as_ref(), Expr::Reg { .. })
                            && matches!(rhs.as_ref(), Expr::Const(_)))
                        || matches!(part, Expr::Bin { op: BinOp::Shl, .. })
                };
                if let Some(low) = outside_mask(lhs, rhs, kept)
                    .filter(|_| unstored(lhs))
                    .or_else(|| outside_mask(rhs, lhs, kept).filter(|_| unstored(rhs)))
                    .cloned()
                {
                    *value = low;
                }
            }
            // A store keeps only its low bytes, which a mask covering them
            // does not change.
            while let Expr::Bin {
                op: vlk_ir::ir::BinOp::And,
                lhs,
                rhs,
            } = value
                && let Expr::Const(mask) = rhs.as_ref()
                && mask & kept == kept
            {
                *value = lhs.as_ref().clone();
            }
        }
        Stmt::Brif { cond, lhs, rhs, .. } => {
            let before = vlk_ir::ir::semantics::operand_width(lhs, rhs);
            let original = (lhs.clone(), rhs.clone());
            *lhs = simplify_expr(lhs.clone(), constants);
            *rhs = simplify_expr(rhs.clone(), constants);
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
        Stmt::BrIndirect { target, .. } => {
            *target = simplify_expr(target.clone(), constants);
        }
        Stmt::Switch { index, .. } => {
            *index = simplify_expr(index.clone(), constants);
        }
        Stmt::Ret { value, .. } => {
            *value = simplify_expr(value.clone(), constants);
        }
        Stmt::Call { through, args, .. } => {
            if let Some(through) = through {
                *through = simplify_expr(through.clone(), constants);
            }
            for arg in args.iter_mut().flatten() {
                *arg = simplify_expr(arg.clone(), constants);
            }
            constants.clear();
        }
        Stmt::Machine {
            inputs, outputs, ..
        } => {
            for input in inputs {
                *input = simplify_expr(input.clone(), constants);
            }
            for output in outputs {
                constants.remove(&output.index);
            }
        }
        Stmt::Unsupported { .. } => {
            constants.clear();
        }
        Stmt::Br { .. }
        | Stmt::BrifFlags { .. }
        | Stmt::Trap { .. }
        | Stmt::ExceptionReturn { .. } => {}
    }
}

/// `other` when `kept` is `r & keep` and `keep` shares no bit with `mask`.
fn outside_mask<'e>(kept: &Expr, other: &'e Expr, mask: u64) -> Option<&'e Expr> {
    (crate::ssa::ranges::of(kept).possible() & mask == 0).then_some(other)
}

/// In a compare at `width` bits, `(a - b) + b` and `(a + b) - b` are `a`; a
/// 32-bit mask on the inner result changes nothing at 32 bits.
fn cancel_round_trip(expr: &mut Expr, width: u8) {
    use vlk_ir::ir::BinOp;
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
        vlk_ir::ir::BinOp::Add => k.wrapping_sub(*displacement),
        vlk_ir::ir::BinOp::Sub => k.wrapping_add(*displacement),
        _ => return,
    };
    let Some(width) = vlk_ir::ir::visit::expr_width(inner) else {
        return;
    };
    let mask = if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    };
    *rhs = Expr::Const(moved & mask);
    *lhs = inner.as_ref().clone();
}

fn simplify_expr(expr: Expr, constants: &FxHashMap<u16, u64>) -> Expr {
    match expr {
        Expr::Reg { index, width } => match constants.get(&index) {
            Some(value) if width >= 64 => Expr::constant(*value),
            Some(value) => Expr::constant(*value & ((1u64 << width) - 1)),
            None => Expr::Reg { index, width },
        },
        Expr::Const(_) => expr,
        Expr::Bin { op, lhs, rhs } => {
            let bits = vlk_ir::ir::semantics::operand_width(&lhs, &rhs);
            let original = matches!(op, BinOp::Sar | BinOp::DivS | BinOp::ModS)
                .then(|| (lhs.clone(), rhs.clone()));
            let mut simplified_lhs = simplify_expr(*lhs, constants);
            let mut simplified_rhs = simplify_expr(*rhs, constants);
            if let Some((lhs, rhs)) = original
                && vlk_ir::ir::semantics::operand_width(&simplified_lhs, &simplified_rhs) != bits
            {
                // These operations take their sign from the operands' width.
                (simplified_lhs, simplified_rhs) = (*lhs, *rhs);
            }
            fold_offsets(algebraic(Expr::bin(op, simplified_lhs, simplified_rhs)))
        }
        Expr::Load {
            addr,
            width,
            signed,
        } => Expr::Load {
            addr: Box::new(simplify_expr(*addr, constants)),
            width,
            signed,
        },
        Expr::SignExtend { value, width } => {
            let value = simplify_expr(*value, constants);
            // The extension reads only its low bytes, which the kept bits of
            // a partial register write do not reach.
            let low = vlk_ir::ir::semantics::mask(u32::from(width) * 8);
            let value = match &value {
                Expr::Bin {
                    op: vlk_ir::ir::BinOp::Or,
                    lhs: a,
                    rhs: b,
                } => outside_mask(a, b, low)
                    .or_else(|| outside_mask(b, a, low))
                    .cloned()
                    .unwrap_or(value),
                _ => value,
            };
            // In `(int8_t)(x & 0xff)` the mask repeats the extension's truncation.
            let value = match value {
                Expr::Bin {
                    op: vlk_ir::ir::BinOp::And,
                    lhs,
                    rhs,
                } => match rhs.as_ref() {
                    Expr::Const(mask)
                        if *mask == vlk_ir::ir::semantics::mask(u32::from(width) * 8) =>
                    {
                        lhs.as_ref().clone()
                    }
                    _ => Expr::Bin {
                        op: vlk_ir::ir::BinOp::And,
                        lhs,
                        rhs,
                    },
                },
                other => other,
            };
            Expr::SignExtend {
                value: Box::new(value),
                width,
            }
        }
        Expr::Select {
            cond,
            lhs,
            rhs,
            then,
            els,
        } => {
            let bits = vlk_ir::ir::semantics::operand_width(&lhs, &rhs);
            let original = (*lhs.clone(), *rhs.clone());
            let mut lhs = simplify_expr(*lhs, constants);
            let mut rhs = simplify_expr(*rhs, constants);
            let then = simplify_expr(*then, constants);
            let els = simplify_expr(*els, constants);
            let known = match (&lhs, &rhs) {
                (Expr::Const(a), Expr::Const(b)) => {
                    Some(vlk_ir::ir::semantics::holds(cond, *a, *b, bits))
                }
                _ if lhs == rhs && matches!(lhs, Expr::Reg { .. }) => {
                    Some(vlk_ir::ir::semantics::holds(cond, 0, 0, bits))
                }
                _ => None,
            };
            if known.is_none()
                && !super::copies::comparison_preserved(cond, bits, &lhs, &rhs)
                && !widen_compared_constant(&lhs, &mut rhs, bits)
                && !widen_compared_constant(&rhs, &mut lhs, bits)
            {
                (lhs, rhs) = original;
            }
            let cond = match shifted_bits_test(cond, &lhs, &rhs) {
                Some((tested, bits)) if known.is_none() => {
                    lhs = bits;
                    tested
                }
                _ => cond,
            };
            match known {
                Some(true) => then,
                Some(false) => els,
                None => Expr::Select {
                    then: Box::new(decided_alternative(cond, &lhs, &rhs, then, true)),
                    els: Box::new(decided_alternative(cond, &lhs, &rhs, els, false)),
                    cond,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
            }
        }
        Expr::Apply { op, args } => {
            let args: Vec<Expr> = args
                .into_iter()
                .map(|arg| simplify_expr(arg, constants))
                .collect();
            // Comparing or subtracting a value's lanes with themselves, as
            // `pcmpeqd x, x` does to set every bit, reads nothing of them.
            if let (vlk_ir::ir::Operation::Lanes(lane, _), [a, b]) = (op, args.as_slice())
                && a == b
                && !vlk_ir::ir::visit::reads_memory(a)
                && !vlk_ir::ir::visit::faults(a)
            {
                use vlk_ir::ir::LaneOp;
                match lane {
                    LaneOp::Equal | LaneOp::GreaterEqualSigned | LaneOp::GreaterEqualUnsigned => {
                        return Expr::constant(u64::MAX);
                    }
                    LaneOp::Sub | LaneOp::GreaterSigned | LaneOp::GreaterUnsigned => {
                        return Expr::constant(0);
                    }
                    _ => {}
                }
            }
            let values: Option<Vec<u64>> = args
                .iter()
                .map(|arg| match arg {
                    Expr::Const(value) => Some(*value),
                    _ => None,
                })
                .collect();
            match values.and_then(|values| vlk_ir::ir::semantics::fold(op, &values)) {
                Some(value) => Expr::constant(value),
                None => {
                    let applied = Expr::Apply { op, args };
                    counted_bits(&applied)
                        .or_else(|| converted_word(&applied))
                        .or_else(|| rounded_back(&applied))
                        .or_else(|| crate::passes::x87::on_floats(&applied))
                        .unwrap_or(applied)
                }
            }
        }
    }
}

/// Each term of the Or-tree is `x & m` with contiguous `m`, or `((x >> k) & m) << k`;
/// disjoint terms covering bits 0 up to some width make the tree `x` within that width.
fn reassembled(expr: &Expr) -> Option<Expr> {
    use vlk_ir::ir::BinOp;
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
        .reduce(|sum, count| Expr::bin(vlk_ir::ir::BinOp::Add, sum, count))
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

/// `x - (x / d) * d` as `x % d`, for a division of 64 bits or, where only
/// the low 32 bits count, `word`, of 32 or more: the product and the
/// difference wrap alike, and so does the quotient of the least value by
/// minus one, which leaves zero.
fn whole_remainder(op: BinOp, lhs: &Expr, rhs: &Expr, word: bool) -> Option<Expr> {
    let (quotient, scale) = multiple(rhs, word);
    let scale = if op == BinOp::Add {
        scale.wrapping_neg()
    } else {
        scale
    };
    let Expr::Bin {
        op: divides @ (BinOp::DivS | BinOp::DivU),
        lhs: dividend,
        rhs: divisor,
    } = quotient
    else {
        return None;
    };
    let Expr::Const(by) = divisor.as_ref() else {
        return None;
    };
    let (counted, narrowest, same) = if word {
        (WORD, 32, same_word(dividend, lhs))
    } else {
        (u64::MAX, 64, dividend.as_ref() == lhs)
    };
    // Each read of memory stays, as it may be volatile.
    if (by ^ scale) & counted != 0
        || by & counted == 0
        || vlk_ir::ir::semantics::operand_width(dividend, divisor) < narrowest
        || !same
        || vlk_ir::ir::visit::reads_memory(lhs)
    {
        return None;
    }
    let remainder = if *divides == BinOp::DivS {
        BinOp::ModS
    } else {
        BinOp::ModU
    };
    Some(Expr::bin(
        remainder,
        dividend.as_ref().clone(),
        divisor.as_ref().clone(),
    ))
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

pub fn algebraic(expr: Expr) -> Expr {
    if let Expr::Bin {
        op: op @ (BinOp::Add | BinOp::Sub),
        lhs,
        rhs,
    } = &expr
        && let Some(whole) =
            combined(*op, lhs, rhs, false).or_else(|| whole_remainder(*op, lhs, rhs, false))
    {
        return whole;
    }
    if let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
    } = &expr
        && **rhs == Expr::Const(WORD)
        && let Some(sum) = combined_words(lhs)
    {
        return algebraic(Expr::bin(BinOp::And, sum, Expr::Const(WORD)));
    }
    if let Expr::Bin {
        op: BinOp::Mul | BinOp::Shl,
        lhs,
        ..
    } = &expr
        && !std::ptr::eq(multiple(lhs, false).0, lhs.as_ref())
        && let (term, scale) = multiple(&expr, false)
        && !std::ptr::eq(term, &raw const expr)
    {
        return Expr::bin(BinOp::Mul, term.clone(), Expr::Const(scale));
    }
    // The undefined value may be taken as any value, as zero: masked to its
    // low bits or shifted it stays undefined, and bits put in beside it, as
    // a partial write of a register a call left undefined puts them, are the
    // value. A mask that clears its low bits leaves those bits known: zero.
    if let Expr::Bin { op, lhs, rhs } = &expr {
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
            BinOp::And if undefined(lhs) || undefined(rhs) => {
                return match (lhs.as_ref(), rhs.as_ref()) {
                    (Expr::Const(mask), _) | (_, Expr::Const(mask))
                        if mask & mask.wrapping_add(1) != 0 =>
                    {
                        Expr::Const(0)
                    }
                    _ => Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new()),
                };
            }
            BinOp::Shl | BinOp::Shr | BinOp::Sar if undefined(lhs) => return lhs.as_ref().clone(),
            BinOp::Or if undefined(lhs) => return rhs.as_ref().clone(),
            BinOp::Or if undefined(rhs) => return lhs.as_ref().clone(),
            _ => {}
        }
    }
    // A multiply by a magic number and a shift, as compilers divide a
    // 32-bit value by a constant.
    if let Expr::Bin {
        op: BinOp::Shr,
        lhs,
        rhs,
    } = &expr
        && let (
            Expr::Bin {
                op: BinOp::Mul,
                lhs: a,
                rhs: b,
            },
            Expr::Const(shift),
        ) = (lhs.as_ref(), rhs.as_ref())
        && let (value, Expr::Const(magic)) | (Expr::Const(magic), value) = (a.as_ref(), b.as_ref())
        && fits32(value)
        // The 64-bit product of a 32-bit value and magic cannot wrap.
        && *magic <= 0xffff_ffff
        && *shift < 64
        && let Some(divisor) = super::division::divisor::magic_divisor(*magic, *shift, 32)
    {
        return Expr::bin(BinOp::DivU, value.clone(), Expr::Const(divisor));
    }
    // `q + (q << k)` is `q * (2^k + 1)`, for a quotient whose remainder
    // this leads to.
    if let Expr::Bin {
        op: BinOp::Add,
        lhs,
        rhs,
    } = &expr
        && let Expr::Bin {
            op: BinOp::Shl,
            lhs: shifted,
            rhs: amount,
        } = rhs.as_ref()
        && let Expr::Const(amount @ 1..=31) = amount.as_ref()
        && low32(shifted) == low32(lhs)
        && matches!(
            low32(lhs),
            Expr::Bin {
                op: BinOp::DivU,
                ..
            }
        )
        && fits32(low32(lhs))
    {
        return Expr::bin(
            BinOp::Mul,
            low32(lhs).clone(),
            Expr::Const((1 << amount) + 1),
        );
    }
    // `x - (x / d) * d` is `x % d`.
    if let Expr::Bin {
        op: BinOp::Sub,
        lhs,
        rhs,
    } = &expr
        && let Expr::Bin {
            op: BinOp::Mul,
            lhs: quotient,
            rhs: times,
        } = low32(rhs)
        && let Expr::Bin {
            op: BinOp::DivU,
            lhs: dividend,
            rhs: divisor,
        } = low32(quotient)
        && times == divisor
        && low32(dividend) == low32(lhs)
    {
        return Expr::bin(BinOp::ModU, low32(lhs).clone(), divisor.as_ref().clone());
    }
    // So it is at the full width, signed or not: the product wraps as the
    // quotient of the least value by minus one does, and leaves zero.
    if let Expr::Bin {
        op: BinOp::Sub,
        lhs,
        rhs,
    } = &expr
        && let Expr::Bin {
            op: BinOp::Mul,
            lhs: quotient,
            rhs: times,
        } = rhs.as_ref()
        && let Expr::Bin {
            op: op @ (BinOp::DivS | BinOp::DivU),
            lhs: dividend,
            rhs: divisor,
        } = quotient.as_ref()
        && times == divisor
        && dividend == lhs
        && vlk_ir::ir::semantics::width(lhs) == 64
    {
        let remainder = if *op == BinOp::DivS {
            BinOp::ModS
        } else {
            BinOp::ModU
        };
        return Expr::bin(remainder, lhs.as_ref().clone(), divisor.as_ref().clone());
    }
    // Only where the operations around it see the same width.
    if let Some(whole) = reassembled(&expr)
        && vlk_ir::ir::semantics::width(&whole) == vlk_ir::ir::semantics::width(&expr)
    {
        return whole;
    }
    // `x | ((x >> k) & m) << k` sets only bits of `x` that `x` sets: `x`;
    // so is `(x & low) | ((x >> k) & m) << k` when the two cover every bit.
    if let Expr::Bin {
        op: BinOp::Or,
        lhs,
        rhs,
    } = &expr
        && let Expr::Bin {
            op: BinOp::Shl,
            lhs: masked,
            rhs: back,
        } = rhs.as_ref()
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
    {
        if value == lhs {
            return lhs.as_ref().clone();
        }
        if let (
            Expr::Bin {
                op: BinOp::And,
                lhs: low_value,
                rhs: low,
            },
            Expr::Const(shift),
            Expr::Const(high),
        ) = (lhs.as_ref(), back.as_ref(), mask.as_ref())
            && let Expr::Const(low) = low.as_ref()
            && *shift > 0
            && *shift < 64
            && low_value == value
            && *low == (1u64 << shift) - 1
            && (high << shift) | low == u64::MAX
        {
            return value.as_ref().clone();
        }
    }
    let Expr::Bin { op, lhs, rhs } = &expr else {
        return expr;
    };
    let zero = |value: &Expr| matches!(value, Expr::Const(0));
    match op {
        // `0 - (0 - x)`, left behind by the absolute-value and negate shapes.
        vlk_ir::ir::BinOp::Sub if zero(lhs) => {
            if let Expr::Bin {
                op: vlk_ir::ir::BinOp::Sub,
                lhs: inner,
                rhs: inner_rhs,
            } = rhs.as_ref()
                && zero(inner)
            {
                return inner_rhs.as_ref().clone();
            }
            expr
        }
        vlk_ir::ir::BinOp::Sub if zero(rhs) => lhs.as_ref().clone(),
        vlk_ir::ir::BinOp::Add if zero(rhs) => lhs.as_ref().clone(),
        // An unsigned load is already zero above its bytes; a mask of
        // exactly those bytes keeps its width too.
        vlk_ir::ir::BinOp::And
            if let (
                Expr::Load {
                    width,
                    signed: false,
                    ..
                },
                Expr::Const(mask),
            ) = (lhs.as_ref(), rhs.as_ref())
                && *mask == vlk_ir::ir::semantics::mask(u32::from(*width) * 8) =>
        {
            lhs.as_ref().clone()
        }
        vlk_ir::ir::BinOp::And
            if let (
                Expr::Const(outer),
                Expr::Bin {
                    op: vlk_ir::ir::BinOp::And,
                    lhs: inner,
                    rhs: inner_mask,
                },
            ) = (rhs.as_ref(), lhs.as_ref())
                && let Expr::Const(inner_mask) = inner_mask.as_ref() =>
        {
            Expr::bin(
                vlk_ir::ir::BinOp::And,
                inner.as_ref().clone(),
                Expr::Const(outer & inner_mask),
            )
        }
        // `((r & keep) | v) & mask` with `keep & mask == 0` is `v & mask`:
        // the kept bits of a partial register write fall outside the mask.
        vlk_ir::ir::BinOp::And
            if let Expr::Const(mask) = rhs.as_ref()
                && let Expr::Bin {
                    op: vlk_ir::ir::BinOp::Or,
                    lhs: a,
                    rhs: b,
                } = lhs.as_ref()
                && let Some(value) =
                    outside_mask(a, b, *mask).or_else(|| outside_mask(b, a, *mask)) =>
        {
            Expr::bin(vlk_ir::ir::BinOp::And, value.clone(), Expr::Const(*mask))
        }
        // The low 32 bits of a sum, difference, product or bitwise operation
        // depend only on the low 32 bits of its operands.
        vlk_ir::ir::BinOp::And if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) => {
            let Expr::Bin {
                op: inner,
                lhs: a,
                rhs: b,
            } = lhs.as_ref()
            else {
                return expr;
            };
            use vlk_ir::ir::BinOp;
            if !matches!(
                inner,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor
            ) {
                return expr;
            }
            // A masked register stays: it reads as the 32-bit register.
            let low = |operand: &Expr| match operand {
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff))
                    && !matches!(lhs.as_ref(), Expr::Reg { .. }) =>
                {
                    lhs.as_ref().clone()
                }
                other => other.clone(),
            };
            Expr::bin(
                BinOp::And,
                Expr::bin(*inner, low(a), low(b)),
                Expr::Const(0xffff_ffff),
            )
        }
        _ => expr,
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
    if op == vlk_ir::ir::BinOp::Sub && (*delta as i64) < 0 && *delta != i64::MIN as u64 {
        return fold_offsets(Expr::bin(
            vlk_ir::ir::BinOp::Add,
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
        vlk_ir::ir::BinOp::Add => *delta,
        vlk_ir::ir::BinOp::Sub => delta.wrapping_neg(),
        _ => return Expr::Bin { op, lhs, rhs },
    };
    let total = match inner_op {
        vlk_ir::ir::BinOp::Add => offset.wrapping_add(outer),
        vlk_ir::ir::BinOp::Sub => outer.wrapping_sub(*offset),
        _ => return Expr::Bin { op, lhs, rhs },
    };
    Expr::bin(
        vlk_ir::ir::BinOp::Add,
        base.as_ref().clone(),
        Expr::constant(total),
    )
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
    let mut value = value;
    while let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
    } = value
        && let Expr::Const(kept) = rhs.as_ref()
        && tested & !kept == 0
    {
        value = lhs;
    }
    match value {
        Expr::Reg { index, width }
            if matches!(bits, 8 | 16 | 32)
                && u32::from(*width) > bits
                && tested & !vlk_ir::ir::semantics::mask(bits) == 0 =>
        {
            Expr::reg(*index, bits as u8)
        }
        _ => value.clone(),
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
                assert_eq!(simplify_expr(value, &constants), Expr::Const(expected));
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
                    simplify_expr(select(cond, Expr::Const(0), nested()), &constants),
                    select(cond, Expr::Const(0), taken(false))
                );
                assert_eq!(
                    simplify_expr(select(cond, nested(), Expr::Const(0)), &constants),
                    select(cond, taken(true), Expr::Const(0))
                );
            }
        }
    }
}
