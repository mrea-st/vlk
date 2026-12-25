//! What calls leave in registers: results that move on into variables, and registers a call
//! changes without returning anything in them.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::cfg::holds_nothing;
use vlk_ir::ir::visit::{self, statement_registers};
use vlk_ir::ir::{Expr, FunctionIr, Stmt, StmtKind};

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
    if unset.is_empty()
        && !ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_)) || holds_nothing(stmt))
    {
        return;
    }
    let Some(ssa) = crate::ssa::build(ir) else {
        return;
    };
    let mut undefined: FxHashSet<RegisterIndex> = unset
        .iter()
        .filter_map(|register| ssa.entry.get(register).copied())
        .collect();
    for (&(block, position), defined) in &ssa.implicit_writes {
        let stmt = &ssa.ir.code.blocks[block].stmts[position];
        let StmtKind::Call(_) = &stmt.kind else {
            continue;
        };
        let results: Vec<RegisterIndex> = stmt
            .call_outputs()
            .iter()
            .map(|output| output.register)
            .collect();
        undefined.extend(
            defined
                .iter()
                .filter(|(register, _)| {
                    vlk_arch::arch::machine_registers().contains(register)
                        && !results.contains(register)
                })
                .map(|(_, value)| *value),
        );
    }
    for stmt in ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Assign { dest, .. } = &stmt.kind
            && dest.width >= vlk_arch::arch::pointer_bits(ir.isa)
            && holds_nothing(stmt)
        {
            undefined.insert(dest.index);
        }
    }
    if undefined.is_empty() {
        return;
    }
    fn undefine(original: &mut Expr, renamed: &Expr, undefined: &FxHashSet<RegisterIndex>) {
        if let Expr::Reg { index, .. } = renamed
            && undefined.contains(index)
        {
            *original = Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
            return;
        }
        let children = visit::children(renamed);
        for (original, renamed) in visit::children_mut(original).into_iter().zip(children) {
            undefine(original, renamed, undefined);
        }
    }
    for (contents, renamed) in ir.code.blocks.iter_mut().zip(&ssa.ir.code.blocks) {
        for (stmt, renamed) in contents.stmts.iter_mut().zip(&renamed.stmts) {
            for (original, renamed) in stmt.operands_mut().into_iter().zip(renamed.operands()) {
                undefine(original, renamed, &undefined);
            }
        }
    }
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
    for block in &mut ir.code.blocks {
        let mut position = 0;
        while position < block.stmts.len() {
            position += 1;
            if !matches!(block.stmts[position - 1].kind, StmtKind::Call(_)) {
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
            }) = block.stmts.get(next)
            {
                let (dest, taken) = (*dest, *index);
                let written = |stmt: &Stmt| visit::statement_writes(stmt);
                if !(variable(dest.index)
                    && dest.width == 64
                    && reads.get(&taken) == Some(&1)
                    && definitions.get(&taken) == Some(&1)
                    && !block.stmts[position..next]
                        .iter()
                        .any(|stmt| written(stmt).contains(&dest.index))
                    && !block.stmts[position + 1..next]
                        .iter()
                        .any(|stmt| visit::statement_reads_register(stmt, dest.index)))
                {
                    next += 1;
                    continue;
                }
                let Some(definition) = block.stmts[position..next].iter_mut().find_map(|stmt| {
                    visit::statement_destinations_mut(stmt)
                        .into_iter()
                        .find(|dest| dest.index == taken && dest.width == 64)
                }) else {
                    next += 1;
                    continue;
                };
                *definition = dest;
                block.stmts.remove(next);
            }
        }
    }
}
