//! Most ABIs other than x86's and the standard `AArch64` one have the caller
//! extend an integer argument narrower than its register, and many the
//! callee its result, as the declared type says
//! ([`vlk_types::types::Convention::argument_extension`] and
//! [`vlk_types::types::Convention::result_extension`]).
//! Where the debug information or a library prototype declares such a type,
//! the function enters with the register extended, and a call to a function
//! declared to return one leaves its result extended: the interpreter and
//! the whole-function check start from these facts. [`assume`] reads the
//! registers so for the passes that reason about ranges, and [`forget`]
//! reads them back as declared once they are done.
//!
//! A caller extends an argument it passes on the stack to the whole slot in
//! the same way, and [`narrow_stack_reads`] has the code read the declared
//! type's bytes of it.
//!
//! A type inferred from what the code does with a value gives nothing: it
//! describes the value, and no caller extended a register because of it.

use std::collections::BTreeMap;

use rustc_hash::FxHashMap;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, ResultExtensions, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_types::types::Extension;

/// The argument registers the debug information's declaration of the
/// function in `ir` gives integer types its convention extends.
pub(super) fn entry(image: &Image, ir: &FunctionIr) -> BTreeMap<u16, Extension> {
    if ir.convention.argument_extension(&SHORT).is_none() {
        return BTreeMap::new();
    }
    let Some(types) = vlk_loader::loader::dwarf::function_types(image, ir.addr) else {
        return BTreeMap::new();
    };
    super::typing::declared_parameters(&types, ir)
        .into_iter()
        .filter(|(_, param)| ir.convention.arguments().contains(&param.index))
        .filter_map(|(_, param)| {
            let extension = ir.convention.argument_extension(&param.ty)?;
            Some((param.index, extension))
        })
        .collect()
}

/// Has each read of more of a stack argument's slot than its declared
/// integer type read that many bytes and extend them, as the caller did or
/// as any code may take the slot to be where the ABI does not say. An
/// argument whose slot the function writes, or whose address it hands out,
/// is left as it is.
pub(super) fn narrow_stack_reads(image: &Image, ir: &mut FunctionIr) {
    let Some(types) = vlk_loader::loader::dwarf::function_types(image, ir.addr) else {
        return;
    };
    let slots: Vec<Slot> = super::typing::declared_stack_slots(&types, ir)
        .into_iter()
        .filter_map(|(offset, size, ty)| {
            let width = u8::try_from(size.checked_mul(8)?).ok()?;
            let extension = ir.convention.slot_extension(&ty, width)?;
            Some(Slot {
                offset,
                size: size as i64,
                extension,
            })
        })
        .collect();
    if slots.is_empty() {
        return;
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let narrow = pointer_bits(ir) == 32;
    let Some(entries) = vlk_ir::ir::memory::frame_addresses(&ir.blocks, sp, narrow) else {
        return;
    };
    let mut kept = vec![true; slots.len()];
    each_statement(&mut ir.blocks, &entries, sp, |stmt, frame| {
        let (written, handed_out): (Option<(i64, i64)>, Vec<&Expr>) = match &*stmt {
            Stmt {
                kind: StmtKind::Store {
                    addr, width, value, ..
                },
                ..
            } => (
                frame.offset(addr).map(|at| (at, i64::from(*width))),
                vec![value],
            ),
            Stmt {
                kind: StmtKind::Assign { .. },
                ..
            } => (None, Vec::new()),
            other => (None, other.operands().into_iter().collect()),
        };
        let handed_out = handed_out
            .into_iter()
            .filter_map(|value| frame.offset(value))
            .map(|at| (at, 1));
        for (start, bytes) in written.into_iter().chain(handed_out) {
            for (slot, kept) in slots.iter().zip(&mut kept) {
                *kept &=
                    start.saturating_add(bytes) <= slot.offset || slot.offset + slot.size <= start;
            }
        }
    });
    let slots: Vec<Slot> = slots
        .into_iter()
        .zip(kept)
        .filter_map(|(slot, kept)| kept.then_some(slot))
        .collect();
    let big_endian = ir.big_endian;
    each_statement(&mut ir.blocks, &entries, sp, |stmt, frame| {
        for operand in stmt.operands_mut() {
            narrow_reads(operand, frame, &slots, big_endian);
        }
    });
}

/// An argument's place on the stack, from the stack pointer on entry, and
/// what its caller did to fill it.
struct Slot {
    offset: i64,
    size: i64,
    extension: Extension,
}

fn each_statement(
    blocks: &mut [vlk_ir::ir::Block],
    entries: &[vlk_ir::ir::memory::FrameAddresses],
    sp: u16,
    mut visit: impl FnMut(&mut Stmt, &vlk_ir::ir::memory::FrameAddresses),
) {
    for (block, entry) in blocks.iter_mut().zip(entries) {
        let mut frame = entry.clone();
        for stmt in &mut block.stmts {
            let before = frame.clone();
            // The entries were found by following every statement.
            let _ = frame.step(stmt, sp);
            visit(stmt, &before);
        }
    }
}

fn narrow_reads(
    expr: &mut Expr,
    frame: &vlk_ir::ir::memory::FrameAddresses,
    slots: &[Slot],
    big_endian: bool,
) {
    for child in vlk_ir::ir::visit::children_mut(expr) {
        narrow_reads(child, frame, slots, big_endian);
    }
    let Expr::Load {
        addr,
        width,
        signed,
    } = expr
    else {
        return;
    };
    let Some(at) = frame.offset(addr) else {
        return;
    };
    let read = i64::from(*width);
    // The low end of the slot, where the value is.
    let low = |slot: &&Slot| {
        let start = if big_endian {
            slot.offset + slot.size - read
        } else {
            slot.offset
        };
        at == start && read <= slot.size
    };
    let Some(slot) = slots.iter().find(low) else {
        return;
    };
    let extension = slot.extension;
    let bits = u8::saturating_mul(*width, 8);
    if bits <= extension.bits || bits > extension.width {
        return;
    }
    let skipped = if big_endian {
        u64::from(*width - extension.bits / 8)
    } else {
        0
    };
    let addr = if skipped == 0 {
        addr.as_ref().clone()
    } else {
        Expr::bin(BinOp::Add, addr.as_ref().clone(), Expr::Const(skipped))
    };
    let value = Expr::Load {
        addr: Box::new(addr),
        width: extension.bits / 8,
        signed: extension.signed,
    };
    // The bits above the read ones are zero unless it extends their sign.
    *expr = if extension.signed && !*signed && bits < 64 {
        Expr::bin(
            BinOp::And,
            value,
            Expr::Const(vlk_ir::ir::semantics::mask(u32::from(bits))),
        )
    } else {
        value
    };
}

/// The calls in `ir` whose callees are declared to return integers the
/// call's convention extends: a function called directly, by its debug
/// information or else a library prototype; a library function called
/// through the slot that holds its address, by its prototype; and a
/// function called through a parameter the debug information declares a
/// pointer to a function, by that declaration.
pub(super) fn results(image: &Image, ir: &FunctionIr) -> ResultExtensions {
    let mut found = ResultExtensions::default();
    let mut seen = rustc_hash::FxHashSet::default();
    let mut through_registers = Vec::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let Stmt {
            at,
            kind:
                StmtKind::Call(Call {
                    target,
                    through,
                    convention,
                    ..
                }),
        } = stmt
        else {
            continue;
        };
        if convention.result_extension(&SHORT).is_none() {
            continue;
        }
        match (target, through, at) {
            (Some(target), None, _) if seen.insert(*target) => {
                let declared = match vlk_loader::loader::dwarf::function_types(image, *target) {
                    Some(types) => types.ret,
                    None => vlk_prototypes::prototypes::called(image, stmt)
                        .map(|prototype| prototype.ret.clone()),
                };
                if let Some(extension) = declared.and_then(|ret| convention.result_extension(&ret))
                {
                    found.callees.insert(*target, extension);
                }
            }
            (None, Some(through), Some(at)) => {
                if let Some(prototype) = vlk_prototypes::prototypes::called(image, stmt) {
                    if let Some(extension) = convention.result_extension(&prototype.ret) {
                        found.sites.insert(*at, extension);
                    }
                } else if matches!(through, Expr::Reg { .. }) {
                    through_registers.push(*at);
                }
            }
            _ => {}
        }
    }
    if !through_registers.is_empty() {
        found
            .sites
            .extend(through_parameters(image, ir, &through_registers));
    }
    found
}

/// The calls of `ir` at `sites` made through a parameter, unchanged since
/// the function was entered, that the debug information declares a pointer
/// to a function returning an integer the call's convention extends.
fn through_parameters(image: &Image, ir: &FunctionIr, sites: &[u64]) -> BTreeMap<u64, Extension> {
    let Some(types) = vlk_loader::loader::dwarf::function_types(image, ir.addr) else {
        return BTreeMap::new();
    };
    let pointers: FxHashMap<u16, vlk_types::types::CType> =
        super::typing::declared_parameters(&types, ir)
            .into_iter()
            .filter_map(|(position, param)| {
                let result = types.param_function_results.get(position)?.clone()?;
                Some((param.index, result))
            })
            .collect();
    if pointers.is_empty() {
        return BTreeMap::new();
    }
    let Some(ssa) = crate::ssa::build(ir) else {
        return BTreeMap::new();
    };
    let entered: FxHashMap<u16, &vlk_types::types::CType> = pointers
        .iter()
        .filter_map(|(register, result)| Some((*ssa.entry.get(register)?, result)))
        .collect();
    let copies: FxHashMap<u16, u16> = ssa
        .ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign {
                dest,
                value: Expr::Reg { index, width },
                ..
            } if dest.width >= *width && *width >= pointer_bits(ir) => Some((dest.index, *index)),
            _ => None,
        })
        .collect();
    let mut found = BTreeMap::new();
    for stmt in ssa.ir.blocks.iter().flat_map(|block| &block.stmts) {
        let Stmt {
            at: Some(at),
            kind:
                StmtKind::Call(Call {
                    through: Some(Expr::Reg { index, width }),
                    convention,
                    ..
                }),
        } = stmt
        else {
            continue;
        };
        if !sites.contains(at) || *width < pointer_bits(ir) {
            continue;
        }
        let mut value = *index;
        for _ in 0..copies.len() {
            match copies.get(&value) {
                Some(copied) => value = *copied,
                None => break,
            }
        }
        if let Some(extension) = entered
            .get(&value)
            .and_then(|result| convention.result_extension(result))
        {
            found.insert(*at, extension);
        }
    }
    found
}

fn pointer_bits(ir: &FunctionIr) -> u8 {
    vlk_arch::arch::pointer_bytes(ir.isa) * 8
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
    if !ir
        .entry_extensions
        .values()
        .any(|extension| extension.signed)
        && !ir.result_extensions.any_signed()
    {
        return;
    }
    crate::passes::checked("analysis::extensions::assume", ir, |ir| {
        let Some(mut ssa) = crate::ssa::build(ir) else {
            return;
        };
        let extended = extended_values(&ssa);
        if extended.is_empty() {
            return;
        }
        let assigned = crate::ssa::demanded_bits(&ssa, Some(&[]), &FxHashMap::default());
        let mut changed = false;
        for stmt in ssa.ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            let demands: Vec<u32> = match &mut stmt.kind {
                StmtKind::Assign { dest, .. } => {
                    let needed = assigned.get(&dest.index).copied().unwrap_or(0);
                    vec![(64 - needed.leading_zeros()).min(u32::from(dest.width))]
                }
                StmtKind::Store { width, .. } => vec![64, u32::from(*width) * 8],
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
    if !ir
        .entry_extensions
        .values()
        .any(|extension| extension.signed)
        && !ir.result_extensions.any_signed()
    {
        return;
    }
    crate::passes::checked("analysis::extensions::forget", ir, |ir| {
        let Some(mut ssa) = crate::ssa::build(ir) else {
            return;
        };
        let extended = extended_values(&ssa);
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

/// The values of `ssa` the ABI sign-extends.
fn extended_values(ssa: &crate::ssa::Ssa) -> FxHashMap<u16, Extension> {
    let mut extended = crate::ssa::extended_values(ssa);
    extended.retain(|_, extension| extension.signed);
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
    if let Some(index) = extension_of(expr).filter(|index| extended[index].width == 64) {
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
        && (extended[&index].bits..=extended[&index].width).contains(&width)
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
            // Past its width, the extension leaves the bits unknown.
            if !(bits + 1..=u32::from(extension.width)).contains(&demanded.min(width)) {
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
        } if let Expr::Const(count @ ..64) = rhs.as_ref() => {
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

/// A type each convention that extends any narrow integer extends.
const SHORT: vlk_types::types::CType = vlk_types::types::CType::Int {
    bytes: 2,
    signed: true,
};

#[cfg(test)]
mod tests;
