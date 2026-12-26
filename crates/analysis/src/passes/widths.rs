use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;

use crate::types::value_width::address;
use vlk_ir::ir::semantics::value_width_in;
use vlk_ir::ir::visit::children_mut;
use vlk_ir::ir::{Expr, FunctionIr, Select, StmtKind};

pub type NarrowReturn<'a> = &'a dyn Fn(u64) -> bool;

/// Whether no write of each register sets a bit above its low word: a value that has
/// none there, or the result of a function returning 32 bits.
fn narrow_writes(
    ir: &FunctionIr,
    narrow_return: NarrowReturn<'_>,
) -> FxHashMap<RegisterIndex, bool> {
    let fits = |value: &Expr| {
        !address(value, &ir.code.addresses) && value_width_in(value, &FxHashMap::default()) <= 32
    };
    let mut narrow: FxHashMap<RegisterIndex, bool> = FxHashMap::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let result = match &stmt.kind {
            StmtKind::Assign { dest, value } if dest.width <= 32 || fits(value) => Some(dest.index),
            StmtKind::Call(call)
                if let Some(target) = &call.target
                    && narrow_return(*target) =>
            {
                stmt.primary_call_output().map(|output| output.dest.index)
            }
            _ => None,
        };
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            *narrow.entry(register).or_insert(true) &= Some(register) == result;
        });
    }
    narrow
}

/// The registers some path returns as they came in, all 64 bits of which may count.
fn returned_unwritten(ir: &FunctionIr) -> rustc_hash::FxHashSet<RegisterIndex> {
    use vlk_ir::ir::cfg::{Cfg, analysis, common, forward, visit};
    let mut unwritten = rustc_hash::FxHashSet::default();
    if vlk_arch::arch::pointer_bytes(ir.isa) == 4 {
        return unwritten;
    }
    let mut written = analysis(
        |written: &mut rustc_hash::FxHashSet<RegisterIndex>, _, stmt| {
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                written.insert(register);
            });
        },
        common,
    );
    let start = [(0, rustc_hash::FxHashSet::default())];
    let entries = forward(&mut written, &ir.code.blocks, &Cfg::of(ir), start);
    visit(
        &mut written,
        &ir.code.blocks,
        &entries,
        |written, _, stmt| {
            if let StmtKind::Ret {
                value: Expr::Reg { index, .. },
                ..
            } = &stmt.kind
                && !written.contains(index)
            {
                unwritten.insert(*index);
            }
        },
    );
    unwritten
}

/// The registers a call leaves a word in that its convention has it extend by its sign,
/// which a caller that reads all 64 bits finds there.
fn sign_extended_results(ir: &FunctionIr) -> rustc_hash::FxHashSet<RegisterIndex> {
    let signed = |extension: vlk_types::types::Extension| extension.signed && extension.width == 64;
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| {
            let call = stmt.call()?;
            ir.calls
                .result_extensions
                .of(stmt)
                .or_else(|| {
                    call.convention
                        .result_extension(&vlk_types::types::CType::I32)
                })
                .filter(|extension| signed(*extension))?;
            Some(stmt.primary_call_output()?.dest.index)
        })
        .collect()
}

/// Registers read and written only as 32-bit values become 32-bit variables
/// without the lifter's zero-extension masks; returns those registers.
pub fn specialize_widths(
    ir: &mut FunctionIr,
    narrow_return: NarrowReturn<'_>,
) -> rustc_hash::FxHashSet<RegisterIndex> {
    use vlk_ir::ir::BinOp;

    let writes = narrow_writes(ir, narrow_return);

    // A returned register that every path writes, and only at 32 bits, returns
    // its 32-bit view. The type of the result tells how a call extends its own.
    let mut whole = returned_unwritten(ir);
    whole.extend(sign_extended_results(ir));
    for block in &mut ir.code.blocks {
        for stmt in &mut block.stmts {
            let StmtKind::Ret { value, .. } = &mut stmt.kind else {
                continue;
            };
            let Expr::Reg { index, width: 64 } = value else {
                continue;
            };
            if writes.get(index) == Some(&true) && !whole.contains(index) {
                *value = Expr::Reg {
                    index: *index,
                    width: 32,
                };
            }
        }
    }

    let needed = crate::ssa::needed(ir.code.blocks.iter().flat_map(|block| &block.stmts));
    let words: rustc_hash::FxHashSet<RegisterIndex> = needed
        .iter()
        .map(|(index, _)| index)
        .chain(writes.keys().copied())
        .filter(|index| {
            *index != RegisterIndex::MAX
                && needed.get(*index).is_none_or(|bits| bits >> 32 == 0)
                && writes.get(index) != Some(&false)
        })
        .collect();

    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for operand in stmt.operands_mut() {
            drop_read_masks(operand, &words);
            read_at_words(operand, &words);
        }
        for dest in vlk_ir::ir::visit::statement_destinations_mut(stmt) {
            if words.contains(&dest.index) {
                dest.width = dest.width.min(32);
            }
        }
        if let StmtKind::Assign { dest, value } = &mut stmt.kind
            && dest.width == 32
            && words.contains(&dest.index)
            && let Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } = value
            && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _))
        {
            *value = taken(lhs);
        }
    }

    words
}

/// Reads a variable of a 32-bit target that never holds more than a word as
/// that word, without the mask that cuts it to one.
pub fn read_words(ir: &mut FunctionIr) {
    if vlk_arch::arch::pointer_bytes(ir.isa) != 4 {
        return;
    }
    let words: rustc_hash::FxHashSet<RegisterIndex> = crate::types::value_width::value_bits(ir)
        .into_iter()
        .filter(|(variable, bits)| *variable >= vlk_ir::ir::VARIABLE_BASE && *bits <= 32)
        .map(|(variable, _)| variable)
        .collect();
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for operand in stmt.operands_mut() {
            drop_read_masks(operand, &words);
        }
    }
}

/// Whether `value` always is the sign extension of its low 32 bits, given
/// the variables in `words` are.
fn extended_word(value: &Expr, words: &rustc_hash::FxHashSet<RegisterIndex>) -> bool {
    use vlk_ir::ir::{BinOp, Operation};
    match value {
        Expr::SignExtend { width, .. } => *width <= 4,
        Expr::Const(value, _) => *value as i64 == i64::from(*value as i32),
        Expr::Load { width, signed, .. } => (*signed && *width <= 4) || *width <= 2,
        Expr::Reg { index, width: 64 } => words.contains(index),
        Expr::Select(select) => {
            extended_word(&select.then, words) && extended_word(&select.els, words)
        }
        Expr::Bin {
            op: BinOp::And,
            rhs,
            ..
        } if rhs.known_bits().is_some_and(|mask| mask <= 0x7fff_ffff) => true,
        Expr::Bin {
            op: BinOp::And | BinOp::Or | BinOp::Xor,
            lhs,
            rhs,
            ..
        } => extended_word(lhs, words) && extended_word(rhs, words),
        Expr::Apply { op, .. } => matches!(
            op,
            Operation::FloatEqual(_)
                | Operation::FloatLess(_)
                | Operation::FloatLessEqual(_)
                | Operation::FloatUnordered(_)
        ),
        _ => false,
    }
}

fn taken(expr: &mut Expr) -> Expr {
    std::mem::replace(expr, Expr::number(0))
}

/// Drops the sign extensions from 32 bits that the low 32 bits of `value` do not depend
/// on: under sums, products, bitwise operations and the shifted operand of a left shift.
fn drop_extensions(value: &mut Expr) {
    use vlk_ir::ir::BinOp;
    match value {
        Expr::SignExtend {
            value: word,
            width: 4,
        } => {
            *value = taken(word);
            drop_extensions(value);
        }
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor,
            lhs,
            rhs,
            ..
        } => {
            drop_extensions(lhs);
            drop_extensions(rhs);
        }
        Expr::Bin {
            op: BinOp::Shl,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(count, _) if *count < 32) => drop_extensions(lhs),
        Expr::Select(select) => {
            drop_extensions(&mut select.then);
            drop_extensions(&mut select.els);
        }
        _ => {}
    }
}

/// Leaves of `value` what its low 32 bits need.
fn cut_to_word(value: &mut Expr) {
    if matches!(value, Expr::Const(..)) {
        *value = taken(value).low(32);
    } else {
        drop_extensions(value);
    }
}

/// Whether `value` is the sign extension of its low 32 bits.
fn extends_word(value: &Expr) -> bool {
    match value {
        Expr::SignExtend { width: 4, .. } => true,
        Expr::Const(value, _) => *value as i64 == i64::from(*value as i32),
        Expr::Bin {
            op: vlk_ir::ir::BinOp::And | vlk_ir::ir::BinOp::Or | vlk_ir::ir::BinOp::Xor,
            lhs,
            rhs,
            ..
        } => extends_word(lhs) && extends_word(rhs),
        _ => false,
    }
}

/// Compares two sign-extended words as the words: that orders them as their extensions
/// are ordered, though their difference may not have the sign it has at 64 bits.
fn compare_words(cond: vlk_ir::ir::Cond, width: &mut u8, lhs: &mut Expr, rhs: &mut Expr) {
    use vlk_ir::ir::Cond;
    let differs = matches!(cond, Cond::Mi | Cond::Pl | Cond::Vs | Cond::Vc);
    if *width == 64 && !differs && extends_word(lhs) && extends_word(rhs) {
        *width = 32;
    }
    if *width == 32 {
        cut_to_word(lhs);
        cut_to_word(rhs);
    }
}

fn rewrite_words(expr: &mut Expr, words: &rustc_hash::FxHashSet<RegisterIndex>) {
    for child in children_mut(expr) {
        rewrite_words(child, words);
    }
    match expr {
        Expr::Reg { index, width: 64 } if words.contains(index) => {
            *expr = Expr::SignExtend {
                value: Box::new(Expr::reg(*index, 32)),
                width: 4,
            };
        }
        Expr::SignExtend { value, width: 4 } => drop_extensions(value),
        Expr::Select(select) => {
            let Select {
                cond,
                width,
                lhs,
                rhs,
                ..
            } = &mut **select;
            compare_words(*cond, width, lhs, rhs)
        }
        _ => {}
    }
}

/// Where a processor keeps a 32-bit value sign-extended in its 64-bit register, the
/// variables only ever given such a value become 32-bit: assignments lose the
/// extension, reads gain it. An address low enough to be one stays whole: the image may
/// be loaded elsewhere.
pub fn narrow_extended_words(ir: &mut FunctionIr) -> rustc_hash::FxHashSet<RegisterIndex> {
    use rustc_hash::FxHashSet;

    // A variable a statement other than an assignment writes or reads in
    // a way this does not rewrite stays as it is.
    let mut excluded: FxHashSet<RegisterIndex> = FxHashSet::default();
    let mut words: FxHashSet<RegisterIndex> = FxHashSet::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Assign { dest, .. }
                if dest.width == 64 && vlk_ir::ir::is_temp(dest.index) =>
            {
                words.insert(dest.index);
            }
            _ => excluded.extend(vlk_ir::ir::visit::statement_writes(stmt)),
        }
        if let StmtKind::Machine { inputs, .. } = &stmt.kind {
            for value in inputs {
                vlk_ir::ir::visit::collect_reads(value, &mut excluded);
            }
        }
    }
    words.retain(|index| !excluded.contains(index));
    loop {
        let before = words.len();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            if let StmtKind::Assign { dest, value } = &stmt.kind
                && words.contains(&dest.index)
                && (address(value, &ir.code.addresses) || !extended_word(value, &words))
            {
                words.remove(&dest.index);
            }
        }
        if words.len() == before {
            break;
        }
    }
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for operand in stmt.operands_mut() {
            rewrite_words(operand, &words);
        }
        match &mut stmt.kind {
            StmtKind::Assign { dest, value, .. } if words.contains(&dest.index) => {
                dest.width = 32;
                cut_to_word(value);
            }
            StmtKind::Store { value, width, .. } if *width <= 4 => {
                drop_extensions(value);
            }
            StmtKind::Brif {
                cond,
                width,
                lhs,
                rhs,
                ..
            } => compare_words(*cond, width, lhs, rhs),
            _ => {}
        }
    }
    words
}

/// Reads each of `words` without the mask that keeps its low word.
fn drop_read_masks(expr: &mut Expr, words: &rustc_hash::FxHashSet<RegisterIndex>) {
    if let Expr::Bin {
        op: vlk_ir::ir::BinOp::And,
        lhs,
        rhs,
        ..
    } = expr
        && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _))
        && let Expr::Reg { index, width } = lhs.as_ref()
        && words.contains(index)
    {
        *expr = Expr::reg(*index, (*width).min(32));
        return;
    }
    for child in children_mut(expr) {
        drop_read_masks(child, words);
    }
}

fn read_at_words(expr: &mut Expr, words: &rustc_hash::FxHashSet<RegisterIndex>) {
    if let Expr::Reg { index, width } = expr
        && words.contains(index)
    {
        *width = (*width).min(32);
    }
    for child in children_mut(expr) {
        read_at_words(child, words);
    }
}

#[cfg(test)]
mod tests;
