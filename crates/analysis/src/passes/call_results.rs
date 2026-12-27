//! What calls leave in registers: results that move on into variables, and registers a call
//! changes without returning anything in them.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::cfg::{Liveness, holds_nothing};
use vlk_ir::ir::visit::{self, statement_registers};
use vlk_ir::ir::{Expr, FunctionIr, RegRef, Stmt, StmtKind};

/// A read of what a call leaves in a register it clobbers but returns nothing in, or of a
/// register that is left without a value, reads the undefined value. A value a φ joins
/// with others is left as it is.
pub fn undefine_unset_reads(ir: &mut FunctionIr) {
    crate::observer::checked(
        "passes::call_results::undefine_unset_reads",
        ir,
        undefine_unset_reads_unchecked,
    )
}

fn undefine_unset_reads_unchecked(ir: &mut FunctionIr) {
    // The registers of further results that arrive holding nothing. Go
    // returns in the registers of its arguments and is left alone, as is
    // the ARM standard's VFP variant, which passes floats in d0 to d7 and
    // returns them in d0 to d3.
    let mut unset: FxHashSet<RegisterIndex> = FxHashSet::default();
    let vfp = ir.isa == vlk_base::target::Isa::Arm32 && ir.float_abi.in_registers(8);
    if !ir.declaration.convention.go_registers() && !vfp {
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            if let StmtKind::Ret {
                value:
                    Expr::Apply {
                        op: vlk_ir::ir::Operation::Results,
                        args,
                    },
                ..
            } = &stmt.kind
            {
                unset.extend(args.iter().skip(1).filter_map(|value| {
                    match value {
                        Expr::Reg { index, .. }
                            if !ir
                                .declaration
                                .params
                                .iter()
                                .any(|param| param.index == *index) =>
                        {
                            Some(*index)
                        }
                        _ => None,
                    }
                }));
            }
        }
    }
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    if unset.is_empty() && !stmts.any(holds_nothing) && !reads_after_calls(ir) {
        return;
    }
    let Some(mut ssa) = crate::ssa::take(ir) else {
        return;
    };
    let mut undefined: FxHashSet<RegisterIndex> = unset
        .iter()
        .filter_map(|register| ssa.entry.get(register).copied())
        .collect();
    // A variadic function saves the float arguments it may have.
    let floats = ir.declaration.convention.float_arguments();
    let saved: FxHashSet<RegisterIndex> = (floats.iter())
        .filter_map(|register| ssa.entry.get(register).copied())
        .collect();
    for (&(block, position), defined) in &ssa.implicit_writes {
        let stmt = &ssa.ir.code.blocks[block].stmts[position];
        let left = defined
            .iter()
            .filter(|(register, _)| leaves(stmt, *register));
        undefined.extend(left.map(|(_, value)| *value));
    }
    for stmt in ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Assign { dest, .. } = &stmt.kind
            && dest.width >= vlk_arch::arch::pointer_bits(ssa.ir.isa)
            && holds_nothing(stmt)
        {
            undefined.insert(dest.index);
        }
    }
    fn undefine(expr: &mut Expr, undefined: &FxHashSet<RegisterIndex>) {
        if let Expr::Reg { index, .. } = expr {
            if undefined.contains(index) {
                *expr = Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
            }
            return;
        }
        for child in visit::children_mut(expr) {
            undefine(child, undefined);
        }
    }
    if !undefined.is_empty() {
        for stmt in (ssa.ir.code.blocks.iter_mut()).flat_map(|block| &mut block.stmts) {
            if matches!(&stmt.kind, StmtKind::Store { value: Expr::Reg { index, .. }, .. }
                if saved.contains(index))
            {
                continue;
            }
            for operand in stmt.operands_mut() {
                undefine(operand, &undefined);
            }
        }
    }
    *ir = crate::ssa::lower(ssa);
}

/// Whether `stmt` is a call that returns nothing in `register`, one of the machine's.
fn leaves(stmt: &Stmt, register: RegisterIndex) -> bool {
    matches!(&stmt.kind, StmtKind::Call(_))
        && vlk_arch::arch::machine_registers().contains(&register)
        && !(stmt.call_outputs().iter()).any(|output| output.register == register)
}

/// Whether something may read what a call leaves in a register it returns nothing in.
fn reads_after_calls(ir: &FunctionIr) -> bool {
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    if !stmts.any(|stmt| matches!(&stmt.kind, StmtKind::Call(_))) {
        return false;
    }
    let liveness = Liveness::of(ir);
    ir.code.blocks.iter().enumerate().any(|(index, block)| {
        let mut live = liveness.at_end(index);
        let mut stmts = block.stmts.iter().enumerate().rev();
        stmts.any(|(position, stmt)| {
            let read = |register| {
                live.contains(register) || liveness.unwound(index, 0..block.stmts.len(), register)
            };
            let mut written = visit::statement_writes(stmt).into_iter();
            let found = written.any(|register| leaves(stmt, register) && read(register));
            live.before(position, stmt);
            found
        })
    })
}

/// A call's result that only moves on into another variable right after the
/// call goes there directly: `v1 = f(); v2 = v1;` becomes `v2 = f();`, and
/// every other output retains its own destination.
pub fn take_results_directly(ir: &mut FunctionIr) {
    crate::observer::checked(
        "passes::call_results::take_results_directly",
        ir,
        take_results_directly_unchecked,
    )
}

fn take_results_directly_unchecked(ir: &mut FunctionIr) {
    let moves = |stmts: &[Stmt]| {
        matches!(&stmts[0].kind, StmtKind::Call(_))
            && matches!(
                &stmts[1].kind,
                StmtKind::Assign {
                    value: Expr::Reg { width: 64, .. },
                    ..
                }
            )
    };
    let mut blocks = ir.code.blocks.iter();
    if !blocks.any(|block| block.stmts.windows(2).any(moves)) {
        return;
    }
    let mut reads: FxHashMap<RegisterIndex, usize> = FxHashMap::default();
    let mut definitions: FxHashMap<RegisterIndex, usize> = FxHashMap::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let (written, read) = statement_registers(stmt);
        for register in read {
            *reads.entry(register).or_default() += 1;
        }
        for register in written {
            *definitions.entry(register).or_default() += 1;
        }
    }
    let variable = |index: RegisterIndex| index >= vlk_ir::ir::VARIABLE_BASE;
    for block in 0..ir.code.blocks.len() {
        let mut position = 0;
        while position < ir.code.blocks[block].stmts.len() {
            position += 1;
            if ir.code.blocks[block].stmts[position - 1].call().is_none() {
                continue;
            }
            let position = position - 1;
            let mut next = position + 1;
            while let Some(Stmt {
                kind:
                    StmtKind::Assign {
                        dest,
                        value: Expr::Reg { index, width: 64 },
                        ..
                    },
                ..
            }) = ir.code.blocks[block].stmts.get(next)
            {
                let stmts = &ir.code.blocks[block].stmts;
                let (dest, taken) = (*dest, *index);
                let written = |stmt: &Stmt| visit::statement_writes(stmt);
                if !(variable(dest.index)
                    && dest.width == 64
                    && reads.get(&taken) == Some(&1)
                    && definitions.get(&taken) == Some(&1)
                    && !stmts[position..next]
                        .iter()
                        .any(|stmt| written(stmt).contains(&dest.index))
                    && !stmts[position + 1..next]
                        .iter()
                        .any(|stmt| visit::statement_reads_register(stmt, dest.index)))
                {
                    next += 1;
                    continue;
                }
                let defines = |dest: &RegRef| dest.index == taken && dest.width == 64;
                let defining = |at: &usize| {
                    visit::statement_destinations(&stmts[*at]).any(|dest| defines(&dest))
                };
                let Some(definition) = (position..next).find(defining) else {
                    next += 1;
                    continue;
                };
                let stmts = &mut ir.code.blocks[block].stmts;
                *visit::statement_destinations_mut(&mut stmts[definition])
                    .into_iter()
                    .find(|dest| defines(dest))
                    .expect("the statement defines it") = dest;
                stmts.remove(next);
            }
        }
    }
}
