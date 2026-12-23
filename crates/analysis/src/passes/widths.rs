use rustc_hash::FxHashMap;

use vlk_ir::ir::{Block, Call, Expr, FunctionIr, Stmt, StmtKind};

pub type NarrowReturn<'a> = &'a dyn Fn(u64) -> bool;

/// Whether every write of each register is 32-bit: one the lifter wrapped in a
/// zero-extension mask, or a call to a function returning 32 bits.
fn narrow_writes(blocks: &[Block], narrow_return: NarrowReturn<'_>) -> FxHashMap<u16, bool> {
    use vlk_ir::ir::BinOp;

    let mut narrow: FxHashMap<u16, bool> = FxHashMap::default();
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        let result = match &stmt.kind {
            StmtKind::Assign {
                dest,
                value:
                    Expr::Bin {
                        op: BinOp::And,
                        rhs,
                        ..
                    },
                ..
            } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => Some(dest.index),
            StmtKind::Call(Call {
                target: Some(target),
                ..
            }) if narrow_return(*target) => {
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
fn returned_unwritten(ir: &FunctionIr) -> rustc_hash::FxHashSet<u16> {
    use vlk_ir::ir::cfg::{Cfg, analysis, common, forward, visit};
    let mut unwritten = rustc_hash::FxHashSet::default();
    if vlk_arch::arch::pointer_bytes(ir.isa) == 4 {
        return unwritten;
    }
    let mut written = analysis(
        |written: &mut rustc_hash::FxHashSet<u16>, _, stmt| {
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                written.insert(register);
            });
        },
        common,
    );
    let start = [(0, rustc_hash::FxHashSet::default())];
    let entries = forward(&mut written, &ir.blocks, &Cfg::of(ir), start);
    visit(&mut written, &ir.blocks, &entries, |written, _, stmt| {
        if let StmtKind::Ret {
            value: Expr::Reg { index, .. },
            ..
        } = &stmt.kind
            && !written.contains(index)
        {
            unwritten.insert(*index);
        }
    });
    unwritten
}

/// Registers read and written only as 32-bit values become 32-bit variables
/// without the lifter's zero-extension masks; returns those registers.
pub fn specialize_widths(
    ir: &mut FunctionIr,
    narrow_return: NarrowReturn<'_>,
) -> rustc_hash::FxHashSet<u16> {
    use rustc_hash::FxHashSet;
    use vlk_ir::ir::BinOp;

    let writes = narrow_writes(&ir.blocks, narrow_return);

    // A returned register that every path writes, and only at 32 bits, returns
    // its 32-bit view.
    let unwritten = returned_unwritten(ir);
    for block in &mut ir.blocks {
        for stmt in &mut block.stmts {
            let StmtKind::Ret { value, .. } = &mut stmt.kind else {
                continue;
            };
            let Expr::Reg { index, width: 64 } = value else {
                continue;
            };
            if writes.get(index) == Some(&true) && !unwritten.contains(index) {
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
                        Expr::Const(..) => {}
                        Expr::Reg { index, width } => {
                            reads.entry(*index).or_default().push(*width);
                        }
                        Expr::Bin {
                            op: BinOp::And,
                            lhs,
                            rhs,
                            ..
                        } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => {
                            match lhs.as_ref() {
                                Expr::Reg { index, .. } => {
                                    reads.entry(*index).or_default().push(32);
                                }
                                other => visit(other, reads),
                            }
                        }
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
            let write_all_32 = writes.get(index).is_none_or(|narrow| *narrow);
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
                    ..
                } = value
                && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _))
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
        Expr::Const(value, _) => *value as i64 == i64::from(*value as i32),
        Expr::Load { width, signed, .. } => (*signed && *width <= 4) || *width <= 2,
        Expr::Reg { index, width: 64 } => words.contains(index),
        Expr::Select { then, els, .. } => extended_word(then, words) && extended_word(els, words),
        Expr::Bin {
            op: BinOp::And,
            rhs,
            ..
        } => matches!(rhs.as_ref(), Expr::Const(mask, _) if *mask <= 0x7fff_ffff),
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
fn without_extensions(value: Expr) -> Expr {
    use vlk_ir::ir::BinOp;
    match value {
        Expr::SignExtend { value, width: 4 } => without_extensions(*value),
        Expr::Bin {
            op,
            width,
            lhs,
            rhs,
            ..
        } if matches!(
            op,
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor
        ) =>
        {
            Expr::op(
                op,
                width,
                without_extensions(*lhs),
                without_extensions(*rhs),
            )
        }
        Expr::Bin {
            op: BinOp::Shl,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(count, _) if *count < 32) => {
            Expr::bin(BinOp::Shl, without_extensions(*lhs), *rhs)
        }
        Expr::Select {
            cond,
            width,
            lhs,
            rhs,
            then,
            els,
            ..
        } => Expr::select(
            cond,
            width,
            *lhs,
            *rhs,
            without_extensions(*then),
            without_extensions(*els),
        ),
        other => other,
    }
}

/// Whether `value` is the sign extension of its low 32 bits.
fn extends_word(value: &Expr) -> bool {
    match value {
        Expr::SignExtend { width: 4, .. } => true,
        Expr::Const(value, _) => *value as i64 == i64::from(*value as i32),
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
        for side in [lhs, rhs] {
            *side = match std::mem::replace(side, Expr::number(0)) {
                constant @ Expr::Const(..) => constant.low(32),
                other => without_extensions(other),
            };
        }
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
        Expr::Reg { .. } | Expr::Const(..) => expr.clone(),
        Expr::Bin {
            op,
            width,
            lhs,
            rhs,
            ..
        } => Expr::op(*op, *width, again(lhs), again(rhs)),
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
                value: Box::new(if *width == 4 {
                    without_extensions(value)
                } else {
                    value
                }),
                width: *width,
            }
        }
        Expr::Select {
            cond,
            width,
            lhs,
            rhs,
            then,
            els,
            ..
        } => {
            let (mut width, mut lhs, mut rhs) = (*width, again(lhs), again(rhs));
            compare_words(*cond, &mut width, &mut lhs, &mut rhs);
            Expr::select(*cond, width, lhs, rhs, again(then), again(els))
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
                *value = match without_extensions(std::mem::replace(value, Expr::number(0))) {
                    Expr::Const(value, _) => Expr::number(value & 0xffff_ffff),
                    other => other,
                };
            }
            StmtKind::Store { value, width, .. } if *width <= 4 => {
                *value = without_extensions(std::mem::replace(value, Expr::number(0)));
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

fn rewrite_read_masks(
    expr: &Expr,
    registers_used_only_at_32_bits: &rustc_hash::FxHashSet<u16>,
) -> Expr {
    use vlk_ir::ir::BinOp;

    if let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
        ..
    } = expr
        && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _))
        && let Expr::Reg { index, .. } = lhs.as_ref()
        && registers_used_only_at_32_bits.contains(index)
    {
        return Expr::Reg {
            index: *index,
            width: 32,
        };
    }
    match expr {
        Expr::Bin {
            op,
            width,
            lhs,
            rhs,
            ..
        } => Expr::op(
            *op,
            *width,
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
            width,
            lhs,
            rhs,
            then,
            els,
            ..
        } => Expr::select(
            *cond,
            *width,
            rewrite_read_masks(lhs, registers_used_only_at_32_bits),
            rewrite_read_masks(rhs, registers_used_only_at_32_bits),
            rewrite_read_masks(then, registers_used_only_at_32_bits),
            rewrite_read_masks(els, registers_used_only_at_32_bits),
        ),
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
