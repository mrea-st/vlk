//! Checks the objects a function's frame is printed as against what the function
//! does: C lets an access to an object reach no other, so each access the frame
//! addresses place at a constant offset must lie inside the one object it reaches,
//! and so must the bytes a callee reaches through such an address. Taken as given:
//! a callee reaches as many bytes through an argument as its declaration says.

use vlk_ir::ir::memory::{FrameAddresses, unwound_frame_addresses};
use vlk_ir::ir::{Expr, FrameObjects, FunctionIr, Stmt};

use super::expressions;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Holds,
    /// An access or a callee's reach outside the object it starts in, or across
    /// two.
    Refuted(String),
    /// The frame addresses are not followed through the function.
    Unchecked(&'static str),
}

/// Whether the accesses of `ir` keep to its frame objects.
#[must_use]
pub fn check(ir: &FunctionIr) -> Outcome {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let narrow = vlk_arch::arch::pointer_bytes(ir.isa) == 4;
    let Some(entries) = unwound_frame_addresses(&ir.blocks, sp, narrow, &ir.landing_pads) else {
        return Outcome::Unchecked("the frame addresses are not followed");
    };
    let objects = &ir.frame_objects;
    for (block, mut state) in ir.blocks.iter().zip(entries) {
        for stmt in &block.stmts {
            if let Some(what) = outside(objects, &state, stmt) {
                return Outcome::Refuted(format!("{what} in {stmt:?}"));
            }
            if state.step(stmt, sp).is_none() {
                return Outcome::Unchecked("the frame addresses are not followed");
            }
        }
    }
    Outcome::Holds
}

/// What of `stmt` reaches past the object it starts in, with the frame as `state`
/// holds it before it.
fn outside(objects: &FrameObjects, state: &FrameAddresses, stmt: &Stmt) -> Option<String> {
    let mut reached: Vec<(&Expr, u64)> = Vec::new();
    if let Stmt::Store { addr, width, .. } = stmt {
        reached.push((addr, u64::from(*width)));
    }
    for expr in expressions(stmt) {
        loads(expr, &mut reached);
    }
    if let Stmt::Call {
        at: Some(at),
        args: Some(args),
        ..
    } = stmt
    {
        for reach in objects.reaches.iter().filter(|reach| reach.at == *at) {
            if let Some(arg) = args.get(reach.argument) {
                reached.push((arg, reach.bytes));
            }
        }
    }
    reached.into_iter().find_map(|(addr, bytes)| {
        let offset = state.offset(addr)?;
        (!within(&objects.objects, offset, bytes))
            .then(|| format!("{bytes} bytes at frame offset {offset}"))
    })
}

fn loads<'e>(expr: &'e Expr, found: &mut Vec<(&'e Expr, u64)>) {
    if let Expr::Load { addr, width, .. } = expr {
        found.push((addr, u64::from(*width)));
    }
    for child in vlk_ir::ir::visit::children(expr) {
        loads(child, found);
    }
}

/// Whether the `bytes` at `offset` reach no object, or lie inside one.
fn within(objects: &[(i64, u64)], offset: i64, bytes: u64) -> bool {
    let end = i128::from(offset) + i128::from(bytes.max(1));
    let mut touched = objects.iter().filter(|(start, size)| {
        i128::from(*start) < end && i128::from(offset) < i128::from(*start) + i128::from(*size)
    });
    match (touched.next(), touched.next()) {
        (None, _) => true,
        (Some((start, size)), None) => {
            i128::from(*start) <= i128::from(offset)
                && end <= i128::from(*start) + i128::from(*size)
        }
        (Some(_), Some(_)) => false,
    }
}

#[cfg(test)]
mod tests;
