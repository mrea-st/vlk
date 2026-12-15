//! The 64-bit ABIs of MIPS, RISC-V and PowerPC have the caller extend an
//! integer argument narrower than its register, and the callee its result,
//! as the declared type says ([`vlk_types::types::Convention::extension`]).
//! Where the debug information or a library prototype declares such a type,
//! the function enters with the register extended, and a call to a function
//! declared to return one leaves its result extended: the interpreter and
//! the whole-function check start from these facts. [`assume`] reads the
//! registers so for the passes that reason about ranges, and [`forget`]
//! reads them back as declared once they are done.
//!
//! A type inferred from what the code does with a value gives nothing: it
//! describes the value, and no caller extended a register because of it.

use std::collections::BTreeMap;

use rustc_hash::FxHashMap;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt};
use vlk_loader::loader::Image;
use vlk_types::types::Extension;

/// The argument registers the debug information's declaration of the
/// function in `ir` gives integer types its convention extends.
pub(super) fn entry(image: &Image, ir: &FunctionIr) -> BTreeMap<u16, Extension> {
    if !extends(ir.convention) {
        return BTreeMap::new();
    }
    let Some(types) = vlk_loader::loader::dwarf::function_types(image, ir.addr) else {
        return BTreeMap::new();
    };
    super::typing::declared_parameters(&types, ir)
        .into_iter()
        .filter(|param| ir.convention.arguments().contains(&param.index))
        .filter_map(|param| Some((param.index, ir.convention.extension(&param.ty)?)))
        .collect()
}

/// The functions `blocks` call directly whose declarations, in the debug
/// information or else a library prototype, return integers the call's
/// convention extends.
pub(super) fn results(image: &Image, blocks: &[vlk_ir::ir::Block]) -> BTreeMap<u64, Extension> {
    let mut found = BTreeMap::new();
    let mut seen = rustc_hash::FxHashSet::default();
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        let Stmt::Call {
            target: Some(target),
            through: None,
            convention,
            ..
        } = stmt
        else {
            continue;
        };
        if !extends(*convention) || !seen.insert(*target) {
            continue;
        }
        let declared = match vlk_loader::loader::dwarf::function_types(image, *target) {
            Some(types) => types.ret,
            None => vlk_prototypes::prototypes::called(image, stmt)
                .map(|prototype| prototype.ret.clone()),
        };
        if let Some(extension) = declared.and_then(|ret| convention.extension(&ret)) {
            found.insert(*target, extension);
        }
    }
    found
}

/// Reads what the ABI promises of a declared narrow signed integer where its
/// upper bits matter: each read of the value the function enters with, or a
/// call to a function declared to return one leaves, becomes the sign
/// extension of its low bits. A read whose upper bits nothing depends on,
/// through the copies and sums made of it, is left as it is.
///
/// The IR has no zero extension of a full-width read: a read of the low bits
/// alone is as narrow as they are, and would change the width of what it is
/// compared or combined with.
pub(crate) fn assume(ir: &mut FunctionIr) {
    let signed = |extension: &Extension| extension.signed;
    if !ir.entry_extensions.values().any(signed) && !ir.result_extensions.values().any(signed) {
        return;
    }
    crate::passes::checked("analysis::extensions::assume", ir, |ir| {
        let Some(mut ssa) = crate::ssa::build(ir) else {
            return;
        };
        let extended = extended_values(ir, &ssa);
        if extended.is_empty() {
            return;
        }
        let assigned = crate::ssa::demanded_bits(&ssa, Some(&[]), &FxHashMap::default());
        let mut changed = false;
        for stmt in ssa.ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            let demands: Vec<u32> = match stmt {
                Stmt::Assign { dest, .. } => {
                    let needed = assigned.get(&dest.index).copied().unwrap_or(0);
                    vec![(64 - needed.leading_zeros()).min(u32::from(dest.width))]
                }
                Stmt::Store { width, .. } => vec![64, u32::from(*width) * 8],
                _ => Vec::new(),
            };
            for (position, operand) in stmt.operands_mut().into_iter().enumerate() {
                let demanded = demands.get(position).copied().unwrap_or(64);
                changed |= extend_reads(operand, demanded, &extended);
            }
        }
        if changed {
            *ir = crate::ssa::lower(&ssa);
        }
    });
}

/// Reads each sign extension [`assume`] wrote, or the code made, of a value
/// the ABI extends as the value itself, once the passes that reason about
/// its range are done: the same fact read back, so that the code shows the
/// parameter or the result as it is declared.
pub(crate) fn forget(ir: &mut FunctionIr) {
    let signed = |extension: &Extension| extension.signed;
    if !ir.entry_extensions.values().any(signed) && !ir.result_extensions.values().any(signed) {
        return;
    }
    crate::passes::checked("analysis::extensions::forget", ir, |ir| {
        let Some(mut ssa) = crate::ssa::build(ir) else {
            return;
        };
        let extended = extended_values(ir, &ssa);
        if extended.is_empty() {
            return;
        }
        let mut changed = false;
        for stmt in ssa.ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            for operand in stmt.operands_mut() {
                changed |= plain_reads(operand, &extended);
            }
        }
        if changed {
            *ir = crate::ssa::lower(&ssa);
        }
    });
}

/// The values of `ssa` the ABI extends: each signed argument as the function
/// enters, and each signed result of a direct call.
fn extended_values(ir: &FunctionIr, ssa: &crate::ssa::Ssa) -> FxHashMap<u16, Extension> {
    let mut extended: FxHashMap<u16, Extension> = ir
        .entry_extensions
        .iter()
        .filter(|(_, extension)| extension.signed)
        .filter_map(|(register, extension)| Some((*ssa.entry.get(register)?, *extension)))
        .collect();
    for stmt in ssa.ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let Stmt::Call {
            target: Some(target),
            through: None,
            ..
        } = stmt
            && let Some(extension) = ir.result_extensions.get(target).filter(|e| e.signed)
            && let Some(output) = stmt.primary_call_output()
        {
            extended.insert(output.dest.index, *extension);
        }
    }
    extended
}

/// Rewrites each sign extension in `expr` of the low bits of a value in
/// `extended`, as many as the ABI extends, to a read of the value, and the
/// low bits of one under a mask to a read as narrow.
fn plain_reads(expr: &mut Expr, extended: &FxHashMap<u16, Extension>) -> bool {
    let extension_of = |expr: &Expr| match expr {
        Expr::SignExtend { value, width } => match value.as_ref() {
            Expr::Reg { index, width: read }
                if extended.get(index).is_some_and(|extension| {
                    extension.bits == *read && u32::from(*width) * 8 == u32::from(*read)
                }) =>
            {
                Some(*index)
            }
            _ => None,
        },
        _ => None,
    };
    if let Some(index) = extension_of(expr) {
        *expr = Expr::reg(index, 64);
        return true;
    }
    if let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
    } = expr
        && let Some(index) = extension_of(lhs)
        && let Expr::Const(low) = rhs.as_ref()
        && let Some(width) = [8u8, 16, 32]
            .into_iter()
            .find(|width| *low == vlk_ir::ir::semantics::mask(u32::from(*width)))
        && extended[&index].bits <= width
    {
        *expr = Expr::reg(index, width);
        return true;
    }
    let mut changed = false;
    for child in vlk_ir::ir::visit::children_mut(expr) {
        changed |= plain_reads(child, extended);
    }
    changed
}

/// Rewrites each read in `expr` of a value in `extended` whose bits above
/// the extended ones the low `demanded` bits of `expr` depend on.
fn extend_reads(expr: &mut Expr, demanded: u32, extended: &FxHashMap<u16, Extension>) -> bool {
    match expr {
        Expr::Reg { index, width } => {
            let Some(extension) = extended.get(index) else {
                return false;
            };
            let (bits, width) = (u32::from(extension.bits), u32::from(*width));
            if demanded.min(width) <= bits {
                return false;
            }
            let wide = Expr::SignExtend {
                value: Box::new(Expr::reg(*index, extension.bits)),
                width: extension.bits / 8,
            };
            // A mask as wide as the read keeps the read's width.
            *expr = if width >= 64 {
                wide
            } else {
                Expr::Bin {
                    op: BinOp::And,
                    lhs: Box::new(wide),
                    rhs: Box::new(Expr::Const(vlk_ir::ir::semantics::mask(width))),
                }
            };
            true
        }
        Expr::Const(_) => false,
        // The low bits of these depend on the low bits of their operands
        // alone.
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Or | BinOp::Xor,
            lhs,
            rhs,
        } => extend_reads(lhs, demanded, extended) | extend_reads(rhs, demanded, extended),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            let kept = |other: &Expr| match other {
                Expr::Const(mask) => demanded.min(64 - mask.leading_zeros()),
                _ => demanded,
            };
            let (left, right) = (kept(rhs), kept(lhs));
            extend_reads(lhs, left, extended) | extend_reads(rhs, right, extended)
        }
        Expr::Bin {
            op: BinOp::Shl,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(count) if *count < 64) => {
            let Expr::Const(count) = rhs.as_ref() else {
                unreachable!()
            };
            extend_reads(lhs, demanded.saturating_sub(*count as u32), extended)
        }
        Expr::SignExtend { value, width } => {
            extend_reads(value, demanded.min(u32::from(*width) * 8), extended)
        }
        Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } => {
            extend_reads(lhs, 64, extended)
                | extend_reads(rhs, 64, extended)
                | extend_reads(then, demanded, extended)
                | extend_reads(els, demanded, extended)
        }
        _ => {
            let mut changed = false;
            for child in vlk_ir::ir::visit::children_mut(expr) {
                changed |= extend_reads(child, 64, extended);
            }
            changed
        }
    }
}

/// Whether `convention` extends any narrow integer: each that does extends
/// an `int`.
fn extends(convention: vlk_types::types::Convention) -> bool {
    convention
        .extension(&vlk_types::types::CType::I32)
        .is_some()
}

#[cfg(test)]
mod tests;
