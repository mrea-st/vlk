//! What calls leave in registers: results that move on into variables, and registers a call
//! changes without returning anything in them.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::cfg::{Liveness, holds_nothing};
use vlk_ir::ir::visit::{self, statement_registers};
use vlk_ir::ir::{Expr, FunctionIr, RegRef, Stmt, StmtKind};

/// A read of what a call leaves in a register it clobbers but returns nothing in, or of a
/// register that is left without a value, reads the undefined value, also where a φ joins
/// only such values. A φ that joins one with others reads what is left in the register.
pub fn undefine_unset_reads(ir: &mut FunctionIr) {
    let mut handed = handed_on_unset(ir);
    let mut returned = returned_unset(ir);
    crate::observer::checked("passes::call_results::undefine_unset_reads", ir, |ir| {
        undefine_unset_reads_unchecked(ir, &mut handed, &returned)
    });
    if handed.is_empty() && returned.is_empty() {
        return;
    }
    // What is still read of them a φ joins with other values, or the body computes with.
    let liveness = Liveness::of(ir);
    returned.retain(|register| !handed.contains(register));
    handed.extend(returned);
    for register in (handed.into_iter()).filter(|index| liveness.enters(0, *index)) {
        crate::observer::checked("passes::call_results::assign_on_entry", ir, |ir| {
            let itself = Stmt::assign(RegRef::new(register, 64), Expr::reg(register, 64));
            ir.code.blocks[0].stmts.insert(0, itself);
        });
        crate::observer::checked("passes::call_results::undefine_on_entry", ir, |ir| {
            if let StmtKind::Assign { value, .. } = &mut ir.code.blocks[0].stmts[0].kind {
                *value = Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
            }
        });
    }
}

/// Keeps in `handed` the registers whose value on entry nothing but calls read. That of the
/// registers `returned` stays where the body computes with it: it is one value, however often
/// it is read.
fn undefine_unset_reads_unchecked(
    ir: &mut FunctionIr,
    handed: &mut Vec<RegisterIndex>,
    returned: &[RegisterIndex],
) {
    // The registers of further results that arrive holding nothing.
    let mut unset: FxHashSet<RegisterIndex> = further_results(ir).into_iter().collect();
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    if unset.is_empty() && handed.is_empty() && !stmts.any(holds_nothing) && !reads_after_calls(ir)
    {
        return;
    }
    let Some(mut ssa) = crate::ssa::take(ir) else {
        handed.clear();
        return;
    };
    handed.retain(|register| only_handed_on(&ssa, *register));
    unset.extend(handed.iter().copied());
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
    let spread = |undefined: &mut FxHashSet<RegisterIndex>| {
        if undefined.is_empty() {
            return;
        }
        let mut joined: FxHashMap<RegisterIndex, &[RegisterIndex]> = (ssa.phis.iter().flatten())
            .map(|phi| (phi.value, &phi.args[..]))
            .collect();
        loop {
            let known = joined.len();
            let nothing: FxHashSet<RegisterIndex> =
                undefined.iter().chain(joined.keys()).copied().collect();
            joined.retain(|_, args| args.iter().all(|arg| nothing.contains(arg)));
            if joined.len() == known {
                break;
            }
        }
        undefined.extend(joined.into_keys());
    };
    let mut computed = undefined.clone();
    for register in returned {
        if let Some(entered) = ssa.entry.get(register) {
            computed.remove(entered);
        }
    }
    spread(&mut undefined);
    spread(&mut computed);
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
            if let StmtKind::Ret {
                value:
                    Expr::Apply {
                        op: vlk_ir::ir::Operation::Results,
                        args,
                    },
                ..
            } = &mut stmt.kind
            {
                for value in args.iter_mut() {
                    if matches!(value, Expr::Reg { .. }) {
                        undefine(value, &undefined);
                    }
                }
            }
            for operand in stmt.operands_mut() {
                undefine(operand, &computed);
            }
        }
    }
    *ir = crate::ssa::lower(ssa);
}

/// The registers the function returns after the first that are no parameters. Go returns in the
/// registers of its arguments and is left alone, as is the ARM standard's VFP variant, which
/// passes floats in d0 to d7 and returns them in d0 to d3.
fn further_results(ir: &FunctionIr) -> Vec<RegisterIndex> {
    let mut found = Vec::new();
    let vfp = ir.isa == vlk_base::target::Isa::Arm32 && ir.float_abi.in_registers(8);
    if ir.declaration.convention.go_registers() || vfp {
        return found;
    }
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let StmtKind::Ret {
            value:
                Expr::Apply {
                    op: vlk_ir::ir::Operation::Results,
                    args,
                },
            ..
        } = &stmt.kind
        else {
            continue;
        };
        for value in args.iter().skip(1) {
            if let Expr::Reg { index, .. } = value
                && !is_parameter(ir, *index)
                && !found.contains(index)
            {
                found.push(*index);
            }
        }
    }
    found
}

/// Those of [`further_results`] that the callers show to hold nothing on entry.
fn returned_unset(ir: &FunctionIr) -> Vec<RegisterIndex> {
    if ir.declaration.unset.is_empty() {
        return Vec::new();
    }
    let mut found = further_results(ir);
    // A variadic function saves the float arguments it may have, which tells it from others.
    let floats = ir.declaration.convention.float_arguments();
    let saved = |register| {
        let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        floats.contains(&register)
            && stmts.any(|stmt| {
                matches!(&stmt.kind, StmtKind::Store { value: Expr::Reg { index, .. }, .. }
                    if *index == register)
            })
    };
    found.retain(|register| ir.declaration.unset.contains(register) && !saved(*register));
    // In a loop the entry block would leave the register unset again.
    if !found.is_empty() && vlk_ir::ir::cfg::Cfg::of(ir).entries(ir.code.blocks[0].start) != 0 {
        found.clear();
    }
    found
}

fn is_parameter(ir: &FunctionIr, register: RegisterIndex) -> bool {
    let mut params = ir.declaration.params.iter();
    params.any(|param| param.index == register)
}

/// Whether each read of what `register` held on entry, also where a φ joined it with other
/// values, is an argument of a call.
fn only_handed_on(ssa: &crate::ssa::Ssa, register: RegisterIndex) -> bool {
    let Some(entered) = ssa.entry.get(&register) else {
        return false;
    };
    let mut held = FxHashSet::from_iter([*entered]);
    loop {
        let known = held.len();
        let joins = ssa.phis.iter().flatten();
        let joined: Vec<_> = joins
            .filter(|phi| phi.args.iter().any(|arg| held.contains(arg)))
            .map(|phi| phi.value)
            .collect();
        held.extend(joined);
        if held.len() == known {
            break;
        }
    }
    let itself = |expr: &Expr| matches!(expr, Expr::Reg { index, .. } if held.contains(index));
    let stmts = ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let mut reads = FxHashSet::default();
    for stmt in stmts {
        let args = stmt.call().and_then(|call| call.args.as_deref());
        let args = args.unwrap_or_default();
        for operand in stmt.operands() {
            if !(itself(operand) && args.iter().any(|arg| std::ptr::eq(arg, operand))) {
                visit::collect_reads(operand, &mut reads);
            }
        }
    }
    reads.is_disjoint(&held)
}

/// The argument registers known to hold nothing on entry that the function names as arguments
/// of its calls with what they held then.
fn handed_on_unset(ir: &FunctionIr) -> Vec<RegisterIndex> {
    let arguments = ir.declaration.convention.arguments();
    let mut passed = Vec::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let args = stmt.call().and_then(|call| call.args.as_deref());
        for arg in args.unwrap_or_default() {
            if let Expr::Reg { index, .. } = arg
                && arguments.contains(index)
                && ir.declaration.unset.contains(index)
                && !passed.contains(index)
                && !is_parameter(ir, *index)
            {
                passed.push(*index);
            }
        }
    }
    // In a loop the entry block would leave the register unset again.
    let once = || vlk_ir::ir::cfg::Cfg::of(ir).entries(ir.code.blocks[0].start) == 0;
    if passed.is_empty() || ir.declaration.variadic || !once() {
        return Vec::new();
    }
    let liveness = Liveness::of(ir);
    passed.retain(|register| liveness.enters(0, *register));
    passed.sort_unstable_by_key(|register| arguments.iter().position(|each| each == register));
    passed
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
