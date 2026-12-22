//! Lifts used for navigation, before rendering passes discard machine accesses.

use rustc_hash::FxHashMap;
use vlk_base::error::LiftError;
use vlk_ir::ir::{Block, Expr};
use vlk_loader::loader::{Function, Image, Summary};
use vlk_program::program::Program;

pub fn blocks(program: &Program, function: &Function) -> Result<Vec<Block>, LiftError> {
    let image = &program.image;
    let size = function.size.unwrap_or(super::UNKNOWN_SIZE);
    let extent = function.addr..function.addr.saturating_add(size);
    let pads = image.landing_pads_of(extent.clone());
    let targets = super::exceptions::exception_starts(&pads, extent.clone());
    // Navigation needs no inferred argument or return types from other functions.
    let summaries = |_| Summary::default();
    let (mut blocks, tables) =
        match super::lifted::lift_with_tables(program, extent, targets, |targets| {
            crate::lift::lift_shared_with_targets(program, function.addr, size, targets, &summaries)
                .map(|blocks| (*blocks).clone())
        }) {
            Ok(lifted) => lifted,
            Err(error) => return Err(error),
        };
    let switched = tables.iter().map(|table| table.block_start).collect();
    super::lifted::tail_calls_through_pointers(&mut blocks, &switched, image, function.addr);
    super::indirect::resolve(&mut blocks, &pads, program);
    super::jump_table::apply(&mut blocks, &tables);
    Ok(blocks)
}

pub fn resolve(expr: &Expr, values: &rustc_hash::FxHashMap<u16, Expr>) -> Expr {
    let mut resolved = expr.clone();
    resolve_in_place(&mut resolved, values);
    resolved
}

fn resolve_in_place(expr: &mut Expr, values: &rustc_hash::FxHashMap<u16, Expr>) {
    if let Expr::Reg { index, width } = expr {
        if let Some(Expr::Const(value)) = values.get(index) {
            *expr = Expr::Const(if *width >= 64 {
                *value
            } else {
                *value & ((1u64 << *width) - 1)
            });
        }
        return;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        resolve_in_place(child, values);
    }
    if let Expr::Bin { .. } = expr
        && let Expr::Bin { op, lhs, rhs } = std::mem::replace(expr, Expr::Const(0))
    {
        *expr = Expr::bin(op, *lhs, *rhs);
    }
}

pub fn advance(stmt: &vlk_ir::ir::Stmt, values: &mut FxHashMap<u16, Expr>) {
    let assigned = match stmt {
        vlk_ir::ir::Stmt::Assign { dest, value, .. } if dest.width >= 32 => {
            let mut value = resolve(value, values);
            if dest.width == 32 {
                value = Expr::bin(vlk_ir::ir::BinOp::And, value, Expr::Const(u32::MAX as u64));
            }
            Some((dest.index, value))
        }
        _ => None,
    };
    vlk_ir::ir::visit::for_each_write(stmt, |register| {
        values.remove(&register);
    });
    // Propagating a load could invent another read, or reuse stale memory.
    if let Some((register, value @ Expr::Const(_))) = assigned {
        values.insert(register, value);
    }
}

/// Only constants that agree on every incoming path reach a block. Exception
/// entries receive unknown registers, independently of their normal predecessors.
pub fn constants(blocks: &[Block], image: &Image) -> Vec<FxHashMap<u16, Expr>> {
    let mut successors = vlk_ir::ir::cfg::block_successors(blocks);
    for (block, next) in blocks.iter().zip(&mut successors) {
        if matches!(
            block.stmts.last(),
            Some(vlk_ir::ir::Stmt::Call {
                kind: vlk_types::types::CallKind::Tail,
                ..
            })
        ) {
            next.clear();
        }
    }
    let starts = blocks
        .iter()
        .enumerate()
        .filter(|(at, block)| *at == 0 || image.landing_pads.contains_key(&block.start))
        .map(|(at, _)| (at, FxHashMap::default()));
    vlk_ir::ir::cfg::forward_meet(blocks, &successors, starts, |_, _, stmt, values| {
        advance(stmt, values)
    })
    .into_iter()
    .map(Option::unwrap_or_default)
    .collect()
}
