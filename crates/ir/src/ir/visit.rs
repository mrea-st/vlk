use rustc_hash::FxHashSet;

use crate::ir::{BinOp, Expr, Stmt};

/// The ordered terms of a sum, splitting subtraction only of constants.
pub fn sum_terms<'e>(expr: &'e Expr, negative: bool, out: &mut Vec<(&'e Expr, bool)>) {
    match expr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            sum_terms(lhs, negative, out);
            sum_terms(rhs, negative, out);
        }
        Expr::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(_)) => {
            sum_terms(lhs, negative, out);
            sum_terms(rhs, !negative, out);
        }
        other => out.push((other, negative)),
    }
}

pub fn children(expr: &Expr) -> impl IntoIterator<Item = &Expr> {
    // Unused places of the array.
    let none = &Expr::Const(0);
    let (operands, count, args): ([&Expr; 4], usize, &[Expr]) = match expr {
        Expr::Bin { lhs, rhs, .. } => ([lhs, rhs, none, none], 2, &[]),
        Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } => ([lhs, rhs, then, els], 4, &[]),
        Expr::Load { addr: value, .. } | Expr::SignExtend { value, .. } => {
            ([value, none, none, none], 1, &[])
        }
        Expr::Apply { args, .. } => ([none; 4], 0, args),
        Expr::Reg { .. } | Expr::Const(_) => ([none; 4], 0, &[]),
    };
    operands.into_iter().take(count).chain(args)
}

pub fn count_register(expr: &Expr, register: u16) -> usize {
    match expr {
        Expr::Reg { index, .. } => usize::from(*index == register),
        _ => children(expr)
            .into_iter()
            .map(|child| count_register(child, register))
            .sum(),
    }
}

/// Renames register indices without changing read widths or simplifying expressions.
pub fn rename_registers(expr: &mut Expr, renamed: &rustc_hash::FxHashMap<u16, u16>) {
    if let Expr::Reg { index, .. } = expr
        && let Some(joined) = renamed.get(index)
    {
        *index = *joined;
    }
    for child in crate::ir::visit::children_mut(expr) {
        rename_registers(child, renamed);
    }
}

pub fn children_mut(expr: &mut Expr) -> impl IntoIterator<Item = &mut Expr> {
    let (operands, args): ([Option<&mut Expr>; 4], &mut [Expr]) = match expr {
        Expr::Bin { lhs, rhs, .. } => ([Some(lhs), Some(rhs), None, None], &mut []),
        Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } => ([Some(lhs), Some(rhs), Some(then), Some(els)], &mut []),
        Expr::Load { addr: value, .. } | Expr::SignExtend { value, .. } => {
            ([Some(value), None, None, None], &mut [])
        }
        Expr::Apply { args, .. } => ([None, None, None, None], args),
        Expr::Reg { .. } | Expr::Const(_) => ([None, None, None, None], &mut []),
    };
    operands.into_iter().flatten().chain(args)
}

/// The width an expression computes at. `None` for a constant, a sign
/// extension or mixed operand widths.
pub fn expr_width(expr: &Expr) -> Option<u8> {
    match expr {
        Expr::Reg { width, .. } => Some(*width),
        Expr::Const(_) => None,
        Expr::SignExtend { .. } => None,
        Expr::Load { width, .. } => Some(width.saturating_mul(8)),
        Expr::Bin {
            op: crate::ir::BinOp::And,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) => Some(32),
        Expr::Bin { lhs, rhs, .. } => match (expr_width(lhs), expr_width(rhs)) {
            (Some(left), Some(right)) if left == right => Some(left),
            (Some(width), None) | (None, Some(width)) => Some(width),
            _ => None,
        },
        Expr::Select { then, els, .. } => match (expr_width(then), expr_width(els)) {
            (Some(left), Some(right)) if left == right => Some(left),
            (Some(width), None) | (None, Some(width)) => Some(width),
            _ => None,
        },
        Expr::Apply { .. } => Some(crate::ir::semantics::width(expr) as u8),
    }
}

pub fn collect_reads(expr: &Expr, out: &mut rustc_hash::FxHashSet<u16>) {
    for_each_expr_read(expr, &mut |register| {
        out.insert(register);
    });
}

/// Calls `read` with each register `expr` reads, once for each time it
/// names the register.
pub fn for_each_expr_read(expr: &Expr, read: &mut impl FnMut(u16)) {
    match expr {
        Expr::Reg { index, .. } => read(*index),
        Expr::Const(_) => {}
        Expr::Bin { lhs, rhs, .. } => {
            for_each_expr_read(lhs, read);
            for_each_expr_read(rhs, read);
        }
        Expr::Load { addr, .. } => for_each_expr_read(addr, read),
        Expr::SignExtend { value, .. } => for_each_expr_read(value, read),
        Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } => {
            for_each_expr_read(lhs, read);
            for_each_expr_read(rhs, read);
            for_each_expr_read(then, read);
            for_each_expr_read(els, read);
        }
        Expr::Apply { args, .. } => {
            for arg in args {
                for_each_expr_read(arg, read);
            }
        }
    }
}

pub fn replace_reads(stmt: &mut Stmt, values: &[(u16, Expr)]) {
    let replace = |expr: &mut Expr| *expr = substitute_values(expr.clone(), values);
    match stmt {
        Stmt::Machine { inputs, .. } => {
            for input in inputs {
                replace(input);
            }
        }
        Stmt::Assign { value, .. } | Stmt::Ret { value, .. } => replace(value),
        Stmt::Store { addr, value, .. } => {
            replace(addr);
            replace(value);
        }
        Stmt::Brif { lhs, rhs, .. } => {
            replace(lhs);
            replace(rhs);
        }
        Stmt::BrIndirect { target, .. } => replace(target),
        Stmt::Switch { index, .. } => replace(index),
        Stmt::Call { through, args, .. } => {
            if let Some(through) = through {
                replace(through);
            }
            for arg in args.iter_mut().flatten() {
                replace(arg);
            }
        }
        _ => {}
    }
}

#[must_use]
pub fn substitute_values(expr: Expr, values: &[(u16, Expr)]) -> Expr {
    match expr {
        Expr::Reg { index, width } => match values.iter().find(|(reg, _)| *reg == index) {
            Some((_, value)) => value.clone(),
            None => Expr::Reg { index, width },
        },
        Expr::Const(value) => Expr::Const(value),
        Expr::Bin { op, lhs, rhs } => Expr::bin(
            op,
            substitute_values(*lhs, values),
            substitute_values(*rhs, values),
        ),
        Expr::Load {
            addr,
            width,
            signed,
        } => Expr::Load {
            addr: Box::new(substitute_values(*addr, values)),
            width,
            signed,
        },
        Expr::SignExtend { value, width } => Expr::SignExtend {
            value: Box::new(substitute_values(*value, values)),
            width,
        },
        Expr::Select {
            cond,
            lhs,
            rhs,
            then,
            els,
        } => Expr::Select {
            cond,
            lhs: Box::new(substitute_values(*lhs, values)),
            rhs: Box::new(substitute_values(*rhs, values)),
            then: Box::new(substitute_values(*then, values)),
            els: Box::new(substitute_values(*els, values)),
        },
        Expr::Apply { op, args } => Expr::Apply {
            op,
            args: args
                .into_iter()
                .map(|arg| substitute_values(arg, values))
                .collect(),
        },
    }
}

#[must_use]
pub fn statement_reads(stmt: &Stmt) -> FxHashSet<u16> {
    let mut reads = FxHashSet::default();
    collect_statement_reads(stmt, &mut reads);
    reads
}

pub fn statement_destinations_mut(stmt: &mut Stmt) -> Vec<&mut super::RegRef> {
    match stmt {
        Stmt::Machine { outputs, .. } => outputs.iter_mut().collect(),
        Stmt::Assign { dest, .. } => vec![dest],
        Stmt::Call { outputs, .. } => outputs.iter_mut().map(|output| &mut output.dest).collect(),
        _ => Vec::new(),
    }
}

/// The registers `stmt` writes, ascending and each once.
pub fn statement_writes(stmt: &Stmt) -> Vec<u16> {
    if let Stmt::Assign { dest, .. } = stmt {
        return vec![dest.index];
    }
    use vlk_types::types::Registers;
    let mut machine = Registers::default();
    let mut others = Vec::new();
    for_each_write(stmt, |register| {
        if register < Registers::LIMIT {
            machine.insert(register);
        } else {
            others.push(register);
        }
    });
    others.sort_unstable();
    others.dedup();
    if machine.is_empty() {
        return others;
    }
    machine.iter().chain(others).collect()
}

/// Calls `write` with each register `stmt` writes; one it writes in two
/// ways comes twice.
pub fn for_each_write(stmt: &Stmt, mut write: impl FnMut(u16)) {
    match stmt {
        Stmt::Machine { outputs, .. } => outputs.iter().for_each(|dest| write(dest.index)),
        Stmt::Assign { dest, .. } => write(dest.index),
        Stmt::Call {
            outputs,
            convention,
            clobbers,
            ..
        } => {
            for output in outputs {
                write(output.dest.index);
            }
            let mut clobber = |register: u16| {
                if !outputs.iter().any(|output| output.register == register) {
                    write(register);
                }
            };
            match clobbers {
                Some(known) => known.iter().for_each(&mut clobber),
                None => convention
                    .clobbered()
                    .iter()
                    .copied()
                    .for_each(&mut clobber),
            }
        }
        // An unmodeled instruction may leave changed the registers it names,
        // or any machine register when they are not known.
        Stmt::Unsupported { writes: named, .. } => match named {
            Some(named) => named.iter().copied().for_each(write),
            None => vlk_arch::arch::machine_registers().for_each(write),
        },
        _ => {}
    }
}

/// Whether `stmt` writes `register`: what [`statement_writes`] holds, asked
/// of one register without building the set.
pub fn statement_writes_register(stmt: &Stmt, register: u16) -> bool {
    match stmt {
        Stmt::Machine { outputs, .. } => outputs.iter().any(|dest| dest.index == register),
        Stmt::Assign { dest, .. } => dest.index == register,
        Stmt::Call {
            outputs,
            convention,
            clobbers,
            ..
        } => {
            outputs.iter().any(|output| output.dest.index == register)
                || (!outputs.iter().any(|output| output.register == register)
                    && match clobbers {
                        Some(known) => known.contains(register),
                        None => convention.clobbered().contains(&register),
                    })
        }
        Stmt::Unsupported { writes: named, .. } => match named {
            Some(named) => named.contains(&register),
            None => vlk_arch::arch::machine_registers().contains(&register),
        },
        _ => false,
    }
}

/// The registers some statement of `stmts` writes or reads.
pub fn statements_registers<'a>(stmts: impl IntoIterator<Item = &'a Stmt>) -> FxHashSet<u16> {
    let mut registers = FxHashSet::default();
    for stmt in stmts {
        for_each_write(stmt, |register| {
            registers.insert(register);
        });
        collect_statement_reads(stmt, &mut registers);
    }
    registers
}

pub fn statement_registers(stmt: &Stmt) -> (Vec<u16>, FxHashSet<u16>) {
    let writes = statement_writes(stmt);
    let mut reads = FxHashSet::default();
    collect_statement_reads(stmt, &mut reads);
    (writes, reads)
}

/// The x86-64 slots past the ymm registers (the upper zmm bits, zmm16 to
/// zmm31 and the mask registers) that `stmts` name, leaving out what calls
/// and unmodeled instructions may change.
pub fn named_wide_x86_registers<'a>(
    stmts: impl Iterator<Item = &'a Stmt>,
) -> std::collections::BTreeSet<u16> {
    let wide = vlk_arch::arch::x86::ZMM_UPPER..vlk_arch::arch::x86::ST0;
    let mut named = std::collections::BTreeSet::new();
    let mut reads = FxHashSet::default();
    for stmt in stmts {
        if !matches!(
            stmt,
            Stmt::Call { .. } | Stmt::Unsupported { writes: None, .. }
        ) {
            for_each_write(stmt, |register| {
                if wide.contains(&register) {
                    named.insert(register);
                }
            });
        }
        reads.clear();
        collect_statement_reads(stmt, &mut reads);
        named.extend(
            reads
                .iter()
                .copied()
                .filter(|register| wide.contains(register)),
        );
    }
    named
}

pub fn collect_statement_reads(stmt: &Stmt, reads: &mut rustc_hash::FxHashSet<u16>) {
    for_each_operand_read(stmt, &mut |register| {
        reads.insert(register);
    });
    if let Stmt::Call { .. } = stmt {
        reads.extend(stmt.unnamed_call_reads());
        reads.extend(
            stmt.preserved_output_sources()
                .into_iter()
                .map(|(_, register)| register),
        );
    }
}

/// Calls `read` with each register [`collect_statement_reads`] gathers for
/// `stmt`; one the statement reads in more than one way comes more than once.
pub fn for_each_read(stmt: &Stmt, mut read: impl FnMut(u16)) {
    for_each_operand_read(stmt, &mut read);
    if let Stmt::Call { .. } = stmt {
        for register in stmt.unnamed_call_reads() {
            read(register);
        }
        for (_, register) in stmt.preserved_output_sources() {
            read(register);
        }
    }
}

/// Whether `stmt` reads `register`: what [`statement_reads`] holds, asked of
/// one register without building the set.
pub fn statement_reads_register(stmt: &Stmt, register: u16) -> bool {
    let mut found = false;
    for_each_read(stmt, |read| found |= read == register);
    found
}

/// The registers the expressions of `stmt` read, without what a call reads
/// unnamed.
fn for_each_operand_read(stmt: &Stmt, read: &mut impl FnMut(u16)) {
    match stmt {
        Stmt::Machine { inputs, .. } => {
            for input in inputs {
                for_each_expr_read(input, read);
            }
        }
        Stmt::Assign { value, .. } | Stmt::Ret { value, .. } => for_each_expr_read(value, read),
        Stmt::Store { addr, value, .. } => {
            for_each_expr_read(addr, read);
            for_each_expr_read(value, read);
        }
        Stmt::Brif { lhs, rhs, .. } => {
            for_each_expr_read(lhs, read);
            for_each_expr_read(rhs, read);
        }
        Stmt::BrIndirect { target, .. } => for_each_expr_read(target, read),
        Stmt::Switch { index, .. } => for_each_expr_read(index, read),
        Stmt::Call { through, args, .. } => {
            if let Some(through) = through {
                for_each_expr_read(through, read);
            }
            for arg in args.iter().flatten() {
                for_each_expr_read(arg, read);
            }
        }
        _ => {}
    }
}

/// The temporaries no statement and no annotation of the function names,
/// nor any with a fixed role, in ascending order.
pub fn unused_temporaries(ir: &super::FunctionIr) -> Vec<u16> {
    let mut used = FxHashSet::default();
    used.extend(super::FLAG_OPERANDS);
    used.extend(super::FLAG_CARRIED);
    used.extend([
        super::EXCHANGE,
        super::SWITCH_INDEX,
        super::EXCEPTION,
        super::SELECTOR,
    ]);
    used.extend(ir.params.iter().map(|param| param.index));
    used.extend(ir.signed_params.iter().copied());
    used.extend(ir.pointer_values.iter().copied());
    used.extend(ir.value_types.keys().copied());
    used.extend(ir.variable_registers.keys().copied());
    used.extend(ir.variable_registers.values().copied());
    used.extend(ir.accesses.iter().map(|access| access.register));
    used.extend(
        ir.structures
            .iter()
            .flat_map(|structure| structure.elements.iter().copied()),
    );
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let (writes, reads) = statement_registers(stmt);
        used.extend(writes);
        used.extend(reads);
        used.extend(stmt.call_outputs().iter().map(|output| output.register));
    }
    (super::TEMP_BASE..super::VARIABLE_BASE)
        .filter(|register| !used.contains(register))
        .collect()
}

pub fn expr_reads(expr: &Expr, reads: &mut rustc_hash::FxHashSet<u16>) {
    collect_reads(expr, reads);
}

pub fn assignment_at(statements: &[Stmt], position: usize) -> Option<(crate::ir::RegRef, &Expr)> {
    statements.get(position).and_then(assignment)
}

pub fn assignment(stmt: &Stmt) -> Option<(crate::ir::RegRef, &Expr)> {
    match stmt {
        Stmt::Assign { dest, value, .. } => Some((*dest, value)),
        _ => None,
    }
}

pub fn reads_memory(expr: &Expr) -> bool {
    matches!(expr, Expr::Load { .. }) || children(expr).into_iter().any(reads_memory)
}

pub fn faults(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Bin {
            op: BinOp::DivS | BinOp::DivU | BinOp::ModS | BinOp::ModU,
            ..
        } | Expr::Apply {
            op: crate::ir::Operation::WideDivide { .. },
            ..
        }
    ) || children(expr).into_iter().any(faults)
}

#[cfg(test)]
mod tests;
