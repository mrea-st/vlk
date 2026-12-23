use rustc_hash::FxHashMap;

use vlk_ir::ir::{Block, Call, Expr, FunctionIr, Stmt, StmtKind};

pub type NarrowReturn<'a> = &'a dyn Fn(u64) -> bool;

/// A write is 32-bit when the lifter wrapped it in a zero-extension mask or it is a
/// call to a function returning 32 bits; a constant that fits 32 bits is width 0, as
/// wide as whatever else the register holds. A write of the low byte or two of a
/// register written narrow before it in the same block is width 8. With `only`, just
/// the writes of those registers.
fn register_writes(
    blocks: &[Block],
    narrow_return: NarrowReturn<'_>,
    only: Option<&[u16]>,
) -> FxHashMap<u16, Vec<u8>> {
    use vlk_ir::ir::BinOp;

    let written_by = |stmt: &Stmt| match only {
        Some(registers) => registers
            .iter()
            .copied()
            .filter(|register| vlk_ir::ir::visit::statement_writes_register(stmt, *register))
            .collect(),
        None => vlk_ir::ir::visit::statement_writes(stmt),
    };
    let mut writes: FxHashMap<u16, Vec<u8>> = FxHashMap::default();
    for block in blocks {
        let mut narrow = rustc_hash::FxHashSet::default();
        for stmt in &block.stmts {
            match &stmt.kind {
                StmtKind::Assign { dest, .. }
                    if only.is_some_and(|registers| !registers.contains(&dest.index)) => {}
                StmtKind::Assign { dest, value, .. } => {
                    let width = match value {
                        Expr::Bin {
                            op: BinOp::And,
                            rhs,
                            ..
                        } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) => 32,
                        Expr::Const(value) if *value <= 0xffff_ffff => 0,
                        Expr::Bin {
                            op: BinOp::Or, lhs, ..
                        } if narrow.contains(&dest.index)
                            && matches!(lhs.as_ref(), Expr::Bin { op: BinOp::And, lhs: kept, rhs: keep }
                                if matches!(kept.as_ref(), Expr::Reg { index, width: 64 } if *index == dest.index)
                                    && matches!(keep.as_ref(), Expr::Const(0xffff_ffff_ffff_ff00 | 0xffff_ffff_ffff_0000))) =>
                        {
                            8
                        }
                        _ => 64,
                    };
                    if width == 64 {
                        narrow.remove(&dest.index);
                    } else {
                        narrow.insert(dest.index);
                    }
                    writes.entry(dest.index).or_default().push(width);
                }
                StmtKind::Call(Call { target, .. }) => {
                    let narrow_call = target.is_some_and(narrow_return);
                    let returned = stmt.primary_call_output().map(|output| output.dest.index);
                    for written in written_by(stmt) {
                        narrow.remove(&written);
                        let width = if narrow_call && Some(written) == returned {
                            32
                        } else {
                            64
                        };
                        writes.entry(written).or_default().push(width);
                    }
                }
                _ => {
                    for written in written_by(stmt) {
                        narrow.remove(&written);
                        writes.entry(written).or_default().push(64);
                    }
                }
            }
        }
    }
    writes
}

fn only_32_bit_writes(writes: &FxHashMap<u16, Vec<u8>>, register: u16) -> bool {
    writes
        .get(&register)
        .is_some_and(|widths| !widths.is_empty() && widths.iter().all(|width| *width == 32))
}

/// Whether every return of the lifted `blocks` returns a register written
/// at 32 bits, and otherwise only with constants that fit, so the function
/// returns 32-bit values.
pub fn returns_32(blocks: &[Block], narrow_return: NarrowReturn<'_>) -> bool {
    let mut returned = Vec::new();
    for block in blocks {
        if let Some(Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        }) = block.stmts.last()
        {
            let Expr::Reg { index, width: 64 } = value else {
                return false;
            };
            if !returned.contains(index) {
                returned.push(*index);
            }
        }
    }
    if returned.is_empty() {
        return false;
    }
    let writes = register_writes(blocks, narrow_return, Some(&returned));
    returned.iter().all(|index| {
        writes.get(index).is_some_and(|widths| {
            widths.iter().any(|width| matches!(width, 8 | 32))
                && widths.iter().all(|width| *width <= 32)
        })
    })
}

/// Registers read and written only as 32-bit values become 32-bit variables
/// without the lifter's zero-extension masks; returns those registers.
pub fn specialize_widths(
    ir: &mut FunctionIr,
    narrow_return: NarrowReturn<'_>,
) -> rustc_hash::FxHashSet<u16> {
    use rustc_hash::FxHashSet;
    use vlk_ir::ir::BinOp;

    let writes = register_writes(&ir.blocks, narrow_return, None);

    // A returned register that is only ever written at 32 bits returns its
    // 32-bit view.
    for block in &mut ir.blocks {
        for stmt in &mut block.stmts {
            let StmtKind::Ret { value, .. } = &mut stmt.kind else {
                continue;
            };
            let Expr::Reg { index, width: 64 } = value else {
                continue;
            };
            if only_32_bit_writes(&writes, *index) {
                *value = Expr::Reg {
                    index: *index,
                    width: 32,
                };
            }
        }
    }

    // A register under a `& 0xffffffff` mask is a 32-bit read; any other
    // reference reads at its own width.
    let mut reads: FxHashMap<u16, Vec<u8>> = FxHashMap::default();
    for block in &mut ir.blocks {
        for stmt in &mut block.stmts {
            map_stmt(stmt, &mut |expr| {
                let expr = expr.clone();
                fn visit(expr: &Expr, reads: &mut FxHashMap<u16, Vec<u8>>) {
                    match expr {
                        Expr::Const(_) => {}
                        Expr::Reg { index, width } => {
                            reads.entry(*index).or_default().push(*width);
                        }
                        Expr::Bin {
                            op: BinOp::And,
                            lhs,
                            rhs,
                            ..
                        } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) => match lhs.as_ref()
                        {
                            Expr::Reg { index, .. } => {
                                reads.entry(*index).or_default().push(32);
                            }
                            other => visit(other, reads),
                        },
                        Expr::Bin { lhs, rhs, .. } => {
                            visit(lhs, reads);
                            visit(rhs, reads);
                        }
                        Expr::Load { addr, .. } => visit(addr, reads),
                        Expr::SignExtend { value, .. } => visit(value, reads),
                        Expr::Select {
                            lhs,
                            rhs,
                            then,
                            els,
                            ..
                        } => {
                            visit(lhs, reads);
                            visit(rhs, reads);
                            visit(then, reads);
                            visit(els, reads);
                        }
                        Expr::Apply { args, .. } => {
                            for arg in args {
                                visit(arg, reads);
                            }
                        }
                    }
                }
                visit(&expr, &mut reads);
                expr
            });
        }
    }

    let registers_used_only_at_32_bits: FxHashSet<u16> = reads
        .keys()
        .chain(writes.keys())
        .copied()
        .filter(|index| {
            let read_all_32 = reads
                .get(index)
                .is_none_or(|widths| widths.iter().all(|width| *width == 32));
            let write_all_32 = writes
                .get(index)
                .is_none_or(|widths| widths.iter().all(|width| *width == 32));
            *index != u16::MAX && read_all_32 && write_all_32
        })
        .collect();

    for block in &mut ir.blocks {
        for stmt in &mut block.stmts {
            map_stmt(stmt, &mut |expr| {
                rewrite_read_masks(expr, &registers_used_only_at_32_bits)
            });
            for dest in vlk_ir::ir::visit::statement_destinations_mut(stmt) {
                if registers_used_only_at_32_bits.contains(&dest.index) {
                    dest.width = 32;
                }
            }
            if let StmtKind::Assign { dest, value, .. } = &mut stmt.kind
                && registers_used_only_at_32_bits.contains(&dest.index)
                && let Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                } = value
                && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff))
            {
                *value = (**lhs).clone();
            }
        }
    }

    registers_used_only_at_32_bits
}

/// Reads a variable of a 32-bit target that never holds more than a word as
/// that word, without the mask that cuts it to one.
pub fn read_words(ir: &mut FunctionIr) {
    if vlk_arch::arch::pointer_bytes(ir.isa) != 4 {
        return;
    }
    let mut words: rustc_hash::FxHashSet<u16> = crate::analysis::value_width::value_bits(ir)
        .into_iter()
        .filter(|(variable, bits)| *variable >= vlk_ir::ir::VARIABLE_BASE && *bits <= 32)
        .map(|(variable, _)| variable)
        .collect();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if !matches!(&stmt.kind, StmtKind::Assign { .. } | StmtKind::Call(_)) {
            vlk_ir::ir::visit::for_each_write(stmt, |variable| {
                words.remove(&variable);
            });
        }
    }
    for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        map_stmt(stmt, &mut |expr| rewrite_read_masks(expr, &words));
    }
}

/// Whether `value` always is the sign extension of its low 32 bits, given
/// the variables in `words` are.
fn extended_word(value: &Expr, words: &rustc_hash::FxHashSet<u16>) -> bool {
    use vlk_ir::ir::{BinOp, Operation};
    match value {
        Expr::SignExtend { width, .. } => *width <= 4,
        Expr::Const(value) => *value as i64 == i64::from(*value as i32),
        Expr::Load { width, signed, .. } => (*signed && *width <= 4) || *width <= 2,
        Expr::Reg { index, width: 64 } => words.contains(index),
        Expr::Select { then, els, .. } => extended_word(then, words) && extended_word(els, words),
        Expr::Bin {
            op: BinOp::And,
            rhs,
            ..
        } => matches!(rhs.as_ref(), Expr::Const(mask) if *mask <= 0x7fff_ffff),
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

/// `value` with the sign extensions from 32 bits dropped that its low 32
/// bits do not depend on: under sums, products, bitwise operations and the
/// shifted operand of a left shift.
fn low_word(value: Expr) -> Expr {
    use vlk_ir::ir::BinOp;
    match value {
        Expr::SignExtend { value, width: 4 } => low_word(*value),
        Expr::Bin { op, lhs, rhs }
            if matches!(
                op,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor
            ) =>
        {
            Expr::Bin {
                op,
                lhs: Box::new(low_word(*lhs)),
                rhs: Box::new(low_word(*rhs)),
            }
        }
        Expr::Bin {
            op: BinOp::Shl,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(count) if *count < 32) => Expr::Bin {
            op: BinOp::Shl,
            lhs: Box::new(low_word(*lhs)),
            rhs,
        },
        Expr::Select {
            cond,
            lhs,
            rhs,
            then,
            els,
        } => Expr::Select {
            cond,
            lhs,
            rhs,
            then: Box::new(low_word(*then)),
            els: Box::new(low_word(*els)),
        },
        other => other,
    }
}

/// The operand of a comparison of sign-extended words, as a 32-bit value:
/// comparing the words gives what comparing their extensions gives.
fn compared_word(value: &Expr) -> Option<Expr> {
    use vlk_ir::ir::BinOp;
    match value {
        Expr::SignExtend { value, width: 4 } => Some(match value.as_ref() {
            Expr::Reg { width: 32, .. } => (**value).clone(),
            other => Expr::Bin {
                op: BinOp::And,
                lhs: Box::new(low_word(other.clone())),
                rhs: Box::new(Expr::Const(0xffff_ffff)),
            },
        }),
        Expr::Const(value) if *value as i64 == i64::from(*value as i32) => {
            Some(Expr::Const(value & 0xffff_ffff))
        }
        _ => None,
    }
}

fn compare_words(cond: vlk_ir::ir::Cond, lhs: &mut Expr, rhs: &mut Expr) {
    use vlk_ir::ir::Cond;
    if !matches!(
        cond,
        Cond::Eq
            | Cond::Ne
            | Cond::Lt
            | Cond::Ge
            | Cond::Gt
            | Cond::Le
            | Cond::Cc
            | Cond::Cs
            | Cond::Hi
            | Cond::Ls
    ) || !(matches!(lhs, Expr::SignExtend { .. }) || matches!(rhs, Expr::SignExtend { .. }))
    {
        return;
    }
    if let (Some(left), Some(right)) = (compared_word(lhs), compared_word(rhs)) {
        *lhs = left;
        *rhs = right;
    }
}

fn rewrite_words(expr: &Expr, words: &rustc_hash::FxHashSet<u16>) -> Expr {
    let again = |expr: &Expr| rewrite_words(expr, words);
    match expr {
        Expr::Reg { index, width: 64 } if words.contains(index) => Expr::SignExtend {
            value: Box::new(Expr::Reg {
                index: *index,
                width: 32,
            }),
            width: 4,
        },
        Expr::Reg { .. } | Expr::Const(_) => expr.clone(),
        Expr::Bin { op, lhs, rhs } => Expr::Bin {
            op: *op,
            lhs: Box::new(again(lhs)),
            rhs: Box::new(again(rhs)),
        },
        Expr::Load {
            addr,
            width,
            signed,
        } => Expr::Load {
            addr: Box::new(again(addr)),
            width: *width,
            signed: *signed,
        },
        Expr::SignExtend { value, width } => {
            let value = again(value);
            Expr::SignExtend {
                value: Box::new(if *width == 4 { low_word(value) } else { value }),
                width: *width,
            }
        }
        Expr::Select {
            cond,
            lhs,
            rhs,
            then,
            els,
        } => {
            let (mut lhs, mut rhs) = (again(lhs), again(rhs));
            compare_words(*cond, &mut lhs, &mut rhs);
            Expr::Select {
                cond: *cond,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                then: Box::new(again(then)),
                els: Box::new(again(els)),
            }
        }
        Expr::Apply { op, args } => Expr::Apply {
            op: *op,
            args: args.iter().map(again).collect(),
        },
    }
}

/// Where a processor keeps a 32-bit value sign-extended in its 64-bit register, the
/// variables only ever given such a value become 32-bit: assignments lose the
/// extension, reads gain it.
pub fn narrow_extended_words(ir: &mut FunctionIr) -> rustc_hash::FxHashSet<u16> {
    use rustc_hash::FxHashSet;

    // A variable a statement other than an assignment writes or reads in
    // a way this does not rewrite stays as it is.
    let mut excluded: FxHashSet<u16> = FxHashSet::default();
    let mut words: FxHashSet<u16> = FxHashSet::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        match stmt {
            Stmt {
                kind: StmtKind::Assign { dest, .. },
                ..
            } if dest.width == 64 && vlk_ir::ir::is_temp(dest.index) => {
                words.insert(dest.index);
            }
            Stmt {
                kind: StmtKind::Assign { dest, .. },
                ..
            } => {
                excluded.insert(dest.index);
            }
            Stmt {
                kind: StmtKind::Store { .. },
                ..
            }
            | Stmt {
                kind: StmtKind::Brif { .. },
                ..
            }
            | Stmt {
                kind: StmtKind::Ret { .. },
                ..
            }
            | Stmt {
                kind: StmtKind::BrIndirect { .. },
                ..
            }
            | Stmt {
                kind: StmtKind::Switch { .. },
                ..
            } => {}
            Stmt {
                kind: StmtKind::Call(_),
                ..
            } => {
                excluded.extend(vlk_ir::ir::visit::statement_writes(stmt));
            }
            other => {
                excluded.extend(vlk_ir::ir::visit::statement_writes(other));
                for value in other.operands() {
                    vlk_ir::ir::visit::collect_reads(value, &mut excluded);
                }
            }
        }
    }
    words.retain(|index| !excluded.contains(index));
    loop {
        let unfit: Vec<u16> = ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::Assign { dest, value, .. }
                    if words.contains(&dest.index) && !extended_word(value, &words) =>
                {
                    Some(dest.index)
                }
                _ => None,
            })
            .collect();
        if unfit.is_empty() {
            break;
        }
        for index in unfit {
            words.remove(&index);
        }
    }
    for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        map_stmt(stmt, &mut |expr| rewrite_words(expr, &words));
        match &mut stmt.kind {
            StmtKind::Assign { dest, value, .. } if words.contains(&dest.index) => {
                dest.width = 32;
                *value = match low_word(std::mem::replace(value, Expr::Const(0))) {
                    Expr::Const(value) => Expr::Const(value & 0xffff_ffff),
                    other => other,
                };
            }
            StmtKind::Store { value, width, .. } if *width <= 4 => {
                *value = low_word(std::mem::replace(value, Expr::Const(0)));
            }
            StmtKind::Brif { cond, lhs, rhs, .. } => compare_words(*cond, lhs, rhs),
            _ => {}
        }
    }
    words
}

fn rewrite_read_masks(
    expr: &Expr,
    registers_used_only_at_32_bits: &rustc_hash::FxHashSet<u16>,
) -> Expr {
    use vlk_ir::ir::BinOp;

    if let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
    } = expr
        && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff))
        && let Expr::Reg { index, .. } = lhs.as_ref()
        && registers_used_only_at_32_bits.contains(index)
    {
        return Expr::Reg {
            index: *index,
            width: 32,
        };
    }
    match expr {
        Expr::Bin { op, lhs, rhs } => Expr::bin(
            *op,
            rewrite_read_masks(lhs, registers_used_only_at_32_bits),
            rewrite_read_masks(rhs, registers_used_only_at_32_bits),
        ),
        Expr::Load {
            addr,
            width,
            signed,
        } => Expr::Load {
            addr: Box::new(rewrite_read_masks(addr, registers_used_only_at_32_bits)),
            width: *width,
            signed: *signed,
        },
        Expr::SignExtend { value, width } => Expr::SignExtend {
            value: Box::new(rewrite_read_masks(value, registers_used_only_at_32_bits)),
            width: *width,
        },
        Expr::Select {
            cond,
            lhs,
            rhs,
            then,
            els,
        } => Expr::Select {
            cond: *cond,
            lhs: Box::new(rewrite_read_masks(lhs, registers_used_only_at_32_bits)),
            rhs: Box::new(rewrite_read_masks(rhs, registers_used_only_at_32_bits)),
            then: Box::new(rewrite_read_masks(then, registers_used_only_at_32_bits)),
            els: Box::new(rewrite_read_masks(els, registers_used_only_at_32_bits)),
        },
        Expr::Apply { op, args } => Expr::Apply {
            op: *op,
            args: args
                .iter()
                .map(|arg| rewrite_read_masks(arg, registers_used_only_at_32_bits))
                .collect(),
        },
        other => other.clone(),
    }
}

fn map_stmt(stmt: &mut Stmt, map: &mut dyn FnMut(&Expr) -> Expr) {
    for operand in stmt.operands_mut() {
        *operand = map(operand);
    }
}

#[cfg(test)]
mod tests;
