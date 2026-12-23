//! The two words of a 64-bit value on a 32-bit target: what registers hold of
//! one, and the accesses to its words that are one access.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::memory::split_offset;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind};

use super::{WORD, simplify_expr};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Half {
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
            ..
        } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => {
            half_of(lhs, words).or_else(|| Some((Half::Low, lhs.as_ref().clone())))
        }
        Expr::Bin {
            op: BinOp::Shr,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(32, _)) => Some((Half::High, lhs.as_ref().clone())),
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
        ..
    } = expr
    else {
        return None;
    };
    let Expr::Bin {
        op: BinOp::Shl,
        lhs: high,
        rhs: shift,
        ..
    } = rhs.as_ref()
    else {
        return None;
    };
    matches!(shift.as_ref(), Expr::Const(32, _)).then_some((lhs, high))
}

/// Reads a word of a register that holds two words joined, `low | high <<
/// 32`, as that word.
pub(super) fn unpack(expr: &mut Expr, packed: &FxHashMap<u16, (Expr, Expr)>) {
    let word = match expr {
        Expr::Reg { index, width: 32 } => packed.get(index).map(|(low, _)| low),
        Expr::Bin { op, lhs, rhs, .. } => match (op, lhs.as_ref(), rhs.as_ref()) {
            (BinOp::And, Expr::Reg { index, width: 64 }, Expr::Const(0xffff_ffff, _)) => {
                packed.get(index).map(|(low, _)| low)
            }
            (BinOp::Shr, Expr::Reg { index, width: 64 }, Expr::Const(32, _)) => {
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
            Some((expr.clone(), Expr::number(0)))
        }
        Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
            ..
        } => {
            let (left, right) = (joined_words(lhs)?, joined_words(rhs)?);
            Some((or(left.0, right.0), or(left.1, right.1)))
        }
        Expr::Bin {
            op: BinOp::Shl,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(32, _)) => {
            Some((Expr::number(0), lhs.as_ref().clone()))
        }
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if let Expr::Const(mask, _) = rhs.as_ref() => {
            let (low, high) = joined_words(lhs)?;
            Some((
                Expr::bin(BinOp::And, low, Expr::number(mask & 0xffff_ffff)),
                Expr::bin(BinOp::And, high, Expr::number(mask >> 32)),
            ))
        }
        Expr::Const(value, _) => {
            Some((Expr::number(value & 0xffff_ffff), Expr::number(value >> 32)))
        }
        _ => None,
    }
}

/// Records a register assigned two words joined, as [`joined_words`] reads
/// them, with each word as the simplifier reads it, where both are small
/// enough to copy, until a statement writes the register, what a word
/// reads, or memory a word loads.
pub(super) fn record_packed(stmt: &Stmt, packed: &mut FxHashMap<u16, (Expr, Expr)>) {
    let writes = |register: u16| vlk_ir::ir::visit::statement_writes_register(stmt, register);
    // Only an assignment leaves memory as it was.
    let assigns = matches!(&stmt.kind, StmtKind::Assign { .. });
    packed.retain(|register, (low, high)| {
        let mut reads = FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(low, &mut reads);
        vlk_ir::ir::visit::collect_reads(high, &mut reads);
        !writes(*register)
            && !reads.iter().any(|read| writes(*read))
            && (assigns
                || !(vlk_ir::ir::visit::reads_memory(low) || vlk_ir::ir::visit::reads_memory(high)))
    });
    let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
        return;
    };
    let mut reads = FxHashSet::default();
    vlk_ir::ir::visit::collect_reads(value, &mut reads);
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
        let mut word = Expr::bin(BinOp::And, word, Expr::number(WORD));
        simplify_expr(&mut word, &constants);
        word
    };
    let (low, high) = (word(low), word(high));
    let size = crate::passes::copies::expr_size;
    if size(&low) <= 8 && size(&high) <= 8 {
        packed.insert(dest.index, (low, high));
    }
}

/// Joins the two halves of one 64-bit value back into it.
pub(super) fn rejoin(expr: &mut Expr, words: &FxHashMap<u16, (Half, Expr)>) {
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
                .filter_map(|stmt| match &stmt.kind {
                    StmtKind::Store { addr, width: 8, .. } => Some(addr.clone()),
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
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign {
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
                ..
            } = base
            && **rhs == Expr::number(WORD)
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
    let StmtKind::Store {
        addr,
        value,
        width: 4,
        ..
    } = &stmt.kind
    else {
        return None;
    };
    let word = match value {
        Expr::Const(word, _) => Word::Const(word & 0xffff_ffff),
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
        let (
            Some(earlier),
            Some(later),
            Stmt {
                at,
                kind: StmtKind::Store { .. },
            },
        ) = (&previous, &word, &*stmt)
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
                        Expr::number(low | high << 32)
                    }
                    _ => return None,
                };
                let whole = layout.whole(low_addr, high_addr)?;
                (!word_loads.contains(low_addr) && !word_loads.contains(high_addr)).then(|| Stmt {
                    at: *at,
                    kind: StmtKind::Store {
                        addr: whole.clone(),
                        value,
                        width: 8,
                    },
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
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Store { addr, width: 4, .. } => Some(addr.clone()),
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
pub(super) fn record_word(stmt: &Stmt, words: &mut FxHashMap<u16, (Half, Expr)>) {
    let writes = |register: u16| vlk_ir::ir::visit::statement_writes_register(stmt, register);
    words.retain(|register, (_, whole)| {
        let mut reads = FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(whole, &mut reads);
        !writes(*register) && !reads.iter().any(|read| writes(*read))
    });
    if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
        let half = match value {
            Expr::Reg { width: 64, .. } if dest.width == 32 => Some((Half::Low, value.clone())),
            _ => half_of(value, words),
        };
        let mut reads = FxHashSet::default();
        if let Some((half, whole)) = half {
            vlk_ir::ir::visit::collect_reads(&whole, &mut reads);
            if !reads.contains(&dest.index) {
                words.insert(dest.index, (half, whole));
            }
        }
    }
}
