//! What a function's signature and the values it passes say of their
//! types: the parameters of `main`, float parameters the function reads as
//! whole registers, and values used only as pointers a callee takes.

use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::{CType, Param, Precision};

use crate::types::value_width;

/// The parameter and result types the program's symbols give the functions
/// a function calls, by address.
#[derive(Debug, Default)]
pub struct Prototypes {
    pub parameters: FxHashMap<u64, Vec<CType>>,
    /// The parameters recovered for the program's own functions, in the
    /// order a call passes them.
    pub recovered: FxHashMap<u64, Vec<CType>>,
    pub returns: FxHashMap<u64, CType>,
}

/// Gives `main` the parameters and result the C standard names: `name` is
/// what the program calls the function, and `apple` whether its loader
/// passes the fourth, `apple`. False where it is another function.
pub fn standard_main(ir: &mut FunctionIr, name: Option<&str>, apple: bool) -> bool {
    let name = name.or(ir.name.as_deref());
    if !matches!(name, Some("main" | "_main")) {
        return false;
    }
    crate::observer::checked("passes::signature::standard_main", ir, |ir| {
        name_main_parameters(ir, apple)
    })
}

fn name_main_parameters(ir: &mut FunctionIr, apple: bool) -> bool {
    let arguments = ir.declaration.convention.arguments();
    let register_count = ir
        .declaration
        .params
        .iter()
        .filter_map(|param| {
            arguments
                .iter()
                .position(|index| *index == param.index)
                .map(|position| position + 1)
        })
        .max()
        .unwrap_or(0);
    let stack_count = ir
        .declaration
        .stack_params
        .iter()
        .map(|param| param.position.saturating_add(1))
        .max()
        .unwrap_or(0);
    let count = register_count.max(stack_count);
    let max_count = if apple { 4 } else { 3 };
    if count > max_count {
        return false;
    }
    let count = if count == 1 { 2 } else { count };
    for (position, name) in ["argc", "argv", "envp", "apple"]
        .into_iter()
        .enumerate()
        .take(count)
    {
        let ty = if position == 0 {
            vlk_types::types::CType::Named("int".into())
        } else {
            vlk_types::types::CType::pointer_to(vlk_types::types::CType::pointer_to(
                vlk_types::types::CType::Named("char".into()),
            ))
        };
        if let Some(param) = ir
            .declaration
            .stack_params
            .iter_mut()
            .find(|param| param.position == position)
        {
            // A project may have named one that has the type already.
            if param.ty != ty {
                param.name = name.into();
                param.ty = ty;
            }
        } else if let Some(index) = arguments.get(position) {
            if let Some(param) = ir
                .declaration
                .params
                .iter_mut()
                .find(|param| param.index == *index)
            {
                param.name = name.into();
                param.ty = ty;
            } else {
                ir.declaration.params.push(vlk_types::types::Param {
                    index: *index,
                    name: name.into(),
                    ty,
                });
            }
        } else if let Some(base) = ir.declaration.convention.stack_arguments() {
            let size = u64::from(vlk_arch::arch::pointer_bytes(ir.isa));
            let offset = base.saturating_add(
                (position.saturating_sub(arguments.len()) as i64).saturating_mul(size as i64),
            );
            ir.declaration
                .stack_params
                .push(vlk_types::types::StackParam {
                    offset,
                    size,
                    name: name.into(),
                    ty,
                    position,
                });
        }
    }
    ir.declaration
        .params
        .sort_by_key(|param| arguments.iter().position(|index| *index == param.index));
    ir.declaration
        .stack_params
        .sort_by_key(|param| param.position);
    ir.declaration.ret_type = vlk_types::types::CType::Named("int".into());
    ir.declaration.signature = None;
    ir.declaration.variadic = false;
    true
}

/// Reads a parameter through a variable of its own where the body assigns its register
/// what the parameter's type has no room for: a double for a `float`, or an integer past
/// a type narrower than `int`.
pub(super) fn keep_whole_values(ir: &mut FunctionIr) {
    let widened: Vec<_> = ir
        .declaration
        .params
        .iter()
        .filter_map(|param| {
            if ir.widened(param) {
                super::parameters::assigned(ir, param.index)
                    .then(|| (param.index, Some(param.ty.held(ir.isa, ir.float_abi))))
            } else {
                outgrown(ir, param).then_some((param.index, None))
            }
        })
        .collect();
    for (register, ty) in widened {
        let Some(variable) = ir.unused_variable() else {
            return;
        };
        crate::observer::checked("passes::signature::keep_whole_values", ir, |ir| {
            let renamed = FxHashMap::from_iter([(register, variable)]);
            for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                super::coalesce::rename(stmt, &renamed);
            }
            let whole = |index| vlk_ir::ir::RegRef { index, width: 64 };
            let entry = vlk_ir::ir::Stmt::assign(whole(variable), Expr::reg(register, 64));
            ir.entry_statements().insert(0, entry);
            ir.types.value_types.extend(ty.map(|ty| (variable, ty)));
        });
    }
}

/// Whether the register of `param`, of a type narrower than `int`, is assigned a value the
/// type does not have and read past the bits of the type.
fn outgrown(ir: &FunctionIr, param: &Param) -> bool {
    let Some((bits, signed)) = param.ty.integer().filter(|(bits, _)| *bits < 32) else {
        return false;
    };
    let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let assigned = stmts().any(|stmt| {
        matches!(&stmt.kind, StmtKind::Assign { dest, value }
            if dest.index == param.index && !fits(value, param.index, bits, signed))
    });
    assigned
        && stmts()
            .flat_map(Stmt::operands)
            .any(|operand| reads_past(operand, param.index, bits))
}

/// Whether an integer of `bits` has the value of `expr`, where `register` holds one.
fn fits(expr: &Expr, register: RegisterIndex, bits: u32, signed: bool) -> bool {
    match expr {
        Expr::Reg { index, .. } if *index == register => true,
        Expr::Select(select) => {
            fits(&select.then, register, bits, signed) && fits(&select.els, register, bits, signed)
        }
        _ => {
            let width = vlk_ir::ir::semantics::value_width_in(expr, &FxHashMap::default());
            if signed {
                width < bits || value_width::sign_bits(expr).is_some_and(|held| held <= bits)
            } else {
                width <= bits
            }
        }
    }
}

fn reads_past(expr: &Expr, register: RegisterIndex, bits: u32) -> bool {
    matches!(expr, Expr::Reg { index, width } if *index == register && u32::from(*width) > bits)
        || vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|child| reads_past(child, register, bits))
}

/// Types as whole registers the float parameters in vector registers that
/// the function reads past their float bits, and gives the ones it reads
/// only as floats.
pub fn physical_float_parameters(
    ir: &mut FunctionIr,
    prototypes: &Prototypes,
) -> FxHashSet<RegisterIndex> {
    let callees = crate::observer::Callees {
        single_arguments: single_arguments(ir, prototypes),
        ..Default::default()
    };
    crate::observer::checked_assuming(
        "passes::signature::physical_float_parameters",
        ir,
        |_| callees.clone(),
        |ir| float_parameters(ir, &callees.single_arguments),
    )
}

/// The positions of [`single_argument`] of each callee. A callee some call passes another number of arguments than it
/// has parameters is left out.
fn single_arguments(ir: &FunctionIr, prototypes: &Prototypes) -> BTreeMap<u64, Vec<usize>> {
    let mut found: BTreeMap<u64, Vec<usize>> = BTreeMap::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let Some(Call {
            target: Some(target),
            through: None,
            args: Some(args),
            ..
        }) = stmt.call()
        else {
            continue;
        };
        let Some(parameters) = prototypes
            .recovered
            .get(target)
            .or_else(|| prototypes.parameters.get(target))
        else {
            continue;
        };
        let singles = found.entry(*target).or_insert_with(|| {
            (0..parameters.len())
                .filter(|position| single_argument(parameters, *position))
                .collect()
        });
        if parameters.len() != args.len() {
            singles.clear();
        }
    }
    found.retain(|_, singles| !singles.is_empty());
    found
}

/// Whether the argument at `position` of a call taking `parameters` holds a
/// single-precision float, if it is passed in a vector register.
fn single_argument(parameters: &[CType], position: usize) -> bool {
    let precision = |ty: &CType| ty.precision();
    let single = |ty: &CType| precision(ty) == Some(Precision::Single);
    if parameters
        .iter()
        .filter_map(precision)
        .all(|p| p == Precision::Single)
    {
        return parameters.iter().any(single);
    }
    // The arguments list the integers first, and the declaration may not.
    parameters.is_sorted_by_key(|ty| precision(ty).is_some())
        && parameters.get(position).is_some_and(single)
}

/// Passes only the low half of a register to a callee that takes a
/// single-precision float in it, also where it is a copy of a parameter, or where the float
/// was written there and the rest is left of one, as `cvtsi2ss xmm0, eax` leaves it.
fn narrow_single_arguments(ir: &mut FunctionIr, singles: &BTreeMap<u64, Vec<usize>>) {
    let isa = ir.isa;
    let mut floats: FxHashSet<RegisterIndex> = ir
        .declaration
        .params
        .iter()
        .filter(|param| param.ty.precision() == Some(Precision::Single) && !ir.widened(param))
        .map(|param| param.index)
        .filter(|index| vlk_arch::arch::vector_half(isa, *index).is_some())
        .collect();
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if let StmtKind::Assign {
            dest,
            value: Expr::Reg { index, width: 64 },
            ..
        } = &stmt.kind
            && dest.width == 64
            && floats.contains(index)
        {
            floats.insert(dest.index);
        }
        let Some(Call {
            target: Some(target),
            through: None,
            args: Some(args),
            ..
        }) = stmt.call_mut()
        else {
            continue;
        };
        for position in singles.get(target).into_iter().flatten() {
            let Some(arg) = args.get_mut(*position) else {
                continue;
            };
            let whole = |expr: &Expr| matches!(expr, Expr::Reg { index, width: 64 } if floats.contains(index));
            let low = match &*arg {
                Expr::Bin {
                    op: BinOp::Or,
                    lhs,
                    rhs,
                    ..
                } if matches!(lhs.as_ref(), Expr::Bin { op: BinOp::And, lhs, rhs, .. }
                    if whole(lhs) && **rhs == Expr::number(0xffff_ffff_0000_0000)) =>
                {
                    rhs.as_ref()
                }
                arg if whole(arg) => arg,
                _ => continue,
            };
            *arg = low.clone().low(32);
        }
    }
}

fn float_parameters(
    ir: &mut FunctionIr,
    singles: &BTreeMap<u64, Vec<usize>>,
) -> FxHashSet<RegisterIndex> {
    let mut captured = FxHashSet::default();
    if !ir.declaration.params.iter().any(|param| {
        param.ty.is_sse_float() && vlk_arch::arch::vector_half(ir.isa, param.index).is_some()
    }) {
        return captured;
    }
    narrow_single_arguments(ir, singles);
    // A float register the convention may pass to a call that names no float
    // argument is not printed, so the body does not read it.
    let mut printed = ir.clone();
    for stmt in printed
        .code
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.stmts)
    {
        if let Some(Call {
            args: Some(_),
            floats_named,
            ..
        }) = stmt.call_mut()
        {
            *floats_named = true;
        }
    }
    let reads = crate::ssa::entry_demands(&printed, &[]);
    // Where the ways through the code are not all known, its statements still name what
    // they read.
    let stmts = || printed.code.blocks.iter().flat_map(|block| &block.stmts);
    let unknown = |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. });
    let named = (reads.is_none() && !stmts().any(unknown))
        .then(|| crate::ssa::needed(stmts()).into_entries().collect());
    let (isa, abi) = (ir.isa, ir.float_abi);
    for param in &mut ir.declaration.params {
        if vlk_arch::arch::vector_half(ir.isa, param.index).is_none() {
            continue;
        }
        let Some(precision) = param.ty.held(isa, abi).precision() else {
            continue;
        };
        let supplied = vlk_ir::ir::semantics::mask(u32::from(precision.bits()));
        let read = reads.as_ref().or(named.as_ref());
        if read.is_none_or(|read| read.get(&param.index).copied().unwrap_or(0) & !supplied != 0) {
            param.ty = CType::U64;
        } else if read.is_some_and(|read| read.contains_key(&param.index)) {
            captured.insert(param.index);
        }
    }
    captured
}

/// Types values used exclusively as matching pointer arguments.
pub fn call_pointer_types(ir: &mut FunctionIr, prototypes: &Prototypes) {
    crate::observer::checked("passes::signature::call_pointer_types", ir, |ir| {
        pointer_types(ir, prototypes);
    });
}

fn pointer_types(ir: &mut FunctionIr, prototypes: &Prototypes) {
    let mut types = std::collections::BTreeMap::<RegisterIndex, CType>::new();
    let mut rejected = FxHashSet::default();
    let mut copies = Vec::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let mut accepted = FxHashSet::default();
        if let StmtKind::Assign {
            dest,
            value: Expr::Reg { index, width: 64 },
            ..
        } = &stmt.kind
            && dest.width == 64
            && vlk_ir::ir::is_temp(dest.index)
            && vlk_ir::ir::is_temp(*index)
        {
            copies.push((dest.index, *index));
            accepted.insert(*index);
        }
        if let Some(Call {
            target: Some(target),
            through: None,
            args: Some(args),
            ..
        }) = stmt.call()
        {
            let parameters: Option<Vec<&CType>> = match ir.callee_signature(*target) {
                Some(signature) => Some(signature.params.iter().map(|(_, ty)| ty).collect()),
                None => prototypes
                    .parameters
                    .get(target)
                    .map(|types| types.iter().collect()),
            };
            if let Some(parameters) = parameters
                && parameters.len() <= args.len()
            {
                for (arg, ty) in args.iter().zip(parameters) {
                    if let Expr::Reg { index, width: 64 } = arg
                        && vlk_ir::ir::is_temp(*index)
                        && ty.is_pointer()
                    {
                        accepted.insert(*index);
                        pointer_constraint(&mut types, &mut rejected, *index, ty);
                    } else {
                        vlk_ir::ir::visit::collect_reads(arg, &mut rejected);
                    }
                }
            }
        }
        if let Some(Call {
            target: Some(target),
            through: None,
            ..
        }) = stmt.call()
            && let Some(output) = stmt.primary_call_output()
            && output.dest.width == 64
            && let Some(ty) = ir
                .callee_signature(*target)
                .map(|signature| &signature.ret)
                .or_else(|| prototypes.returns.get(target))
            && ty.is_pointer()
        {
            pointer_constraint(&mut types, &mut rejected, output.dest.index, ty);
        }
        if let StmtKind::Ret {
            value: Expr::Reg { index, width: 64 },
            ..
        } = &stmt.kind
            && ir.declaration.ret_type.is_pointer()
        {
            accepted.insert(*index);
            pointer_constraint(&mut types, &mut rejected, *index, &ir.declaration.ret_type);
        }
        if let StmtKind::Brif {
            cond: vlk_ir::ir::Cond::Eq | vlk_ir::ir::Cond::Ne,
            lhs,
            rhs,
            ..
        } = &stmt.kind
        {
            for (value, other) in [(lhs, rhs), (rhs, lhs)] {
                // A test against null reads a pointer as well as an integer.
                if other == &Expr::number(0)
                    && let Expr::Reg { index, width: 64 } = value
                {
                    accepted.insert(*index);
                }
            }
        }
        for value in stmt.operands() {
            if let Expr::Reg { index, width: 64 } = value
                && accepted.contains(index)
            {
                continue;
            }
            vlk_ir::ir::visit::collect_reads(value, &mut rejected);
        }
        if let StmtKind::Assign { dest, .. } = &stmt.kind
            && dest.width != 64
        {
            rejected.insert(dest.index);
        }
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind
            && crate::types::variables::base(value) == Some(vlk_arch::arch::stack_pointer(ir.isa))
        {
            rejected.insert(dest.index);
        }
        if let StmtKind::Machine { outputs, .. } = &stmt.kind {
            rejected.extend(outputs.iter().map(|output| output.index));
        }
        for output in stmt.call_outputs() {
            if output.dest.width != 64 {
                rejected.insert(output.dest.index);
            }
        }
    }
    loop {
        let mut changed = false;
        for &(dest, source) in &copies {
            for (from, to) in [(dest, source), (source, dest)] {
                if rejected.contains(&from) {
                    changed |= rejected.insert(to);
                }
                if let Some(ty) = types.get(&from).cloned() {
                    changed |= pointer_constraint(&mut types, &mut rejected, to, &ty);
                }
            }
        }
        if !changed {
            break;
        }
    }
    for (index, ty) in types {
        if rejected.contains(&index)
            || ir
                .types
                .value_types
                .get(&index)
                .is_some_and(|given| !matches!(given, CType::Int { bytes: 8, .. }))
        {
            continue;
        }
        if !ir.types.pointer_values.contains(&index) {
            ir.types.pointer_values.push(index);
        }
        ir.types.value_types.insert(index, ty);
    }
}

fn pointer_constraint(
    types: &mut std::collections::BTreeMap<RegisterIndex, CType>,
    rejected: &mut FxHashSet<RegisterIndex>,
    index: RegisterIndex,
    ty: &CType,
) -> bool {
    match types.get(&index) {
        Some(previous) if previous == ty => false,
        Some(previous)
            if vlk_prototypes::prototypes::void_pointer(ty)
                && !matches!(previous, CType::Pointer(target) if matches!(target.as_ref(), CType::Function { .. })) =>
        {
            false
        }
        Some(previous) if !vlk_prototypes::prototypes::void_pointer(previous) => {
            rejected.insert(index)
        }
        _ => {
            types.insert(index, ty.clone());
            true
        }
    }
}

#[cfg(test)]
mod tests;
