//! The variables of structured code, which the printer lays out as blocks: one for each
//! web of values, typed, with the copies between them coalesced.

use std::collections::BTreeMap;

use rustc_hash::FxHashSet;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, cfg, visit};
use vlk_types::types::{CType, Precision};

use super::signature::Prototypes;

#[cfg(test)]
mod tests;

/// Whether the variables of `ir` can be split once it is structured: every jump
/// names where it goes.
#[must_use]
pub fn splits(ir: &FunctionIr) -> bool {
    !ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(
            stmt,
            Stmt::BrIndirect { .. } | Stmt::Br { target: None, .. }
        )
    })
}

/// Splits the variables of `lowered`, the structured code of `original` as blocks, one
/// for each web of values; `locations` are the positions of the statements the printer
/// reads back, which follow the blocks kept. Returns the statement at each location.
pub fn split(
    original: &FunctionIr,
    lowered: &mut FunctionIr,
    locations: &mut [(usize, usize)],
) -> Vec<(Stmt, bool)> {
    exception_edges(original, lowered);
    drop_empty_paths(lowered, locations);
    let fixed: FxHashSet<u16> = lowered
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(Stmt::call_outputs)
        .map(|output| output.register)
        .collect();
    let general = match original.isa {
        vlk_base::target::Isa::AArch64 => 0..31,
        vlk_base::target::Isa::X86_64 => 0..16,
        vlk_base::target::Isa::I386 => 0..8,
        vlk_base::target::Isa::Arm32 => 0..13,
        vlk_base::target::Isa::RiscV32 | vlk_base::target::Isa::RiscV64 => 0..27,
        vlk_base::target::Isa::Mips32 | vlk_base::target::Isa::Mips64 => 0..33,
        vlk_base::target::Isa::PowerPc | vlk_base::target::Isa::PowerPc64 => 0..36,
        vlk_base::target::Isa::Wasm32 => 0..vlk_arch::arch::wasm::LOCAL_END,
        vlk_base::target::Isa::Unsupported => 0..0,
    };
    let general: Vec<u16> = general
        .filter(|register| {
            original.declared_signature.is_none()
                && *register != vlk_arch::arch::stack_pointer(original.isa)
                && *register != vlk_arch::arch::frame_pointer(original.isa)
                && !fixed.contains(register)
        })
        .collect();
    let registers: Vec<u16> = lowered
        .variable_registers
        .keys()
        .copied()
        .chain(general.iter().copied())
        .collect();
    crate::ssa::split_render_variables(lowered, &registers);
    located(lowered, locations, None)
}

/// The types of the variables of `ir`, whose result has the precision `ret` where it
/// is a float: a variable passed only where callees take a pointer, or holding only
/// a pointer field or member, takes the pointer's type.
pub fn types(
    ir: &mut FunctionIr,
    prototypes: &Prototypes,
    ret: Option<Precision>,
) -> BTreeMap<u16, CType> {
    drop_counter_types(ir);
    super::signature::call_pointer_types(ir, prototypes);
    crate::analysis::structures::declare_split_variables(ir);
    let typed = |ir: &FunctionIr| {
        crate::analysis::variables::variable_types(
            ir,
            &crate::analysis::widths::narrow_registers(ir),
            ret,
            crate::analysis::variables::MixedAccess::Bytes,
        )
    };
    let mut types = typed(ir);
    let fields = crate::analysis::variables::field_value_types(ir, &types);
    if crate::analysis::structures::declare_scalar_pointers(ir, &types) || fields {
        types = typed(ir);
    }
    types
}

/// Takes the pointer types from the variables that only count: a variable split into
/// its webs leaves its name to the first of them, with a type that another one gave it.
fn drop_counter_types(ir: &mut FunctionIr) {
    let mut started = FxHashSet::default();
    let mut other = FxHashSet::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        match stmt {
            Stmt::Assign { dest, value, .. } => match value {
                Expr::Const(value) if *value != 0 && !ir.addresses.contains(value) => {
                    started.insert(dest.index);
                }
                Expr::Bin {
                    op: BinOp::Add | BinOp::Sub,
                    lhs,
                    rhs,
                } if matches!((lhs.as_ref(), rhs.as_ref()),
                    (Expr::Reg { index, .. }, Expr::Const(_)) if *index == dest.index) => {}
                _ => {
                    other.insert(dest.index);
                    visit::expr_reads(value, &mut other);
                }
            },
            Stmt::Brif { lhs, rhs, .. }
                if matches!((lhs, rhs), (Expr::Reg { .. }, Expr::Const(_))) => {}
            _ => {
                let (writes, reads) = visit::statement_registers(stmt);
                other.extend(writes.into_iter().chain(reads));
            }
        }
    }
    let counts = |variable: &u16| started.contains(variable) && !other.contains(variable);
    ir.value_types
        .retain(|variable, ty| !ty.is_pointer() || !counts(variable));
    ir.pointer_values.retain(|variable| !counts(variable));
}

/// Coalesces the copies between the variables of `lowered` that `types` lets one
/// variable hold. Returns the statement at each of `locations` and whether it is gone,
/// or None where nothing changes.
pub fn coalesce(
    lowered: &mut FunctionIr,
    locations: &[(usize, usize)],
    types: &BTreeMap<u16, CType>,
) -> Option<Vec<(Stmt, bool)>> {
    let removable = super::coalesce::coalesce_render_copies(lowered, types)?;
    let statements = located(lowered, locations, Some(&removable));
    for (block, remove) in lowered.blocks.iter_mut().zip(removable) {
        let mut at = 0;
        block.stmts.retain(|_| {
            let keep = !remove[at];
            at += 1;
            keep
        });
    }
    Some(statements)
}

fn located(
    ir: &FunctionIr,
    locations: &[(usize, usize)],
    removable: Option<&[Vec<bool>]>,
) -> Vec<(Stmt, bool)> {
    locations
        .iter()
        .map(|(block, position)| {
            (
                ir.blocks[*block].stmts[*position].clone(),
                removable.is_some_and(|removable| removable[*block][*position]),
            )
        })
        .collect()
}

fn drop_empty_paths(ir: &mut FunctionIr, locations: &mut [(usize, usize)]) {
    let mut kept = vec![false; ir.blocks.len()];
    let mut pending: Vec<usize> = locations.iter().map(|(block, _)| *block).collect();
    pending.push(0);
    for (address, _) in &ir.landing_pads {
        if let Some(block) = ir.blocks.iter().position(|block| block.start == *address) {
            pending.push(block);
        }
    }
    let successors = cfg::all_successors(ir);
    while let Some(block) = pending.pop() {
        if kept[block] {
            continue;
        }
        kept[block] = true;
        pending.extend(successors[block].iter().copied());
    }
    let mut positions = vec![0; kept.len()];
    let mut next = 0;
    for (block, keep) in kept.iter().enumerate() {
        if *keep {
            positions[block] = next;
            next += 1;
        }
    }
    for (block, _) in locations {
        *block = positions[*block];
    }
    let mut position = 0;
    ir.blocks.retain(|_| {
        let keep = kept[position];
        position += 1;
        keep
    });
}

fn exception_statement(stmt: &Stmt) -> String {
    let mut stmt = stmt.clone();
    stmt.set_origin(None);
    format!("{stmt:?}")
}

fn exception_edges(original: &FunctionIr, lowered: &mut FunctionIr) {
    if original.landing_pads.is_empty() {
        return;
    }
    // Structured order is not address order. Give the analysis blocks ordered
    // addresses and translate the protected calls along with their handlers.
    let addresses: rustc_hash::FxHashMap<u64, u64> = lowered
        .blocks
        .iter()
        .enumerate()
        .map(|(index, block)| (block.start, index as u64))
        .collect();
    let mut lowered_sites: rustc_hash::FxHashMap<String, Vec<usize>> =
        rustc_hash::FxHashMap::default();
    for (position, block) in lowered.blocks.iter().enumerate() {
        for stmt in &block.stmts {
            if matches!(stmt, Stmt::Call { .. } | Stmt::Unsupported { .. }) {
                let positions = lowered_sites.entry(exception_statement(stmt)).or_default();
                if positions.last() != Some(&position) {
                    positions.push(position);
                }
            }
        }
    }
    let mut sites: std::collections::BTreeMap<u64, std::collections::BTreeSet<(u64, u64)>> =
        std::collections::BTreeMap::new();
    let all_edges = cfg::all_edges(&original.blocks, &original.landing_pads);
    for (block, edges) in original.blocks.iter().zip(all_edges) {
        if edges.exceptional.is_empty() {
            continue;
        }
        let mut positions: Vec<usize> = block
            .stmts
            .iter()
            .filter(|stmt| matches!(stmt, Stmt::Call { .. } | Stmt::Unsupported { .. }))
            .filter_map(|stmt| lowered_sites.get(&exception_statement(stmt)))
            .flatten()
            .copied()
            .collect();
        positions.sort_unstable();
        positions.dedup();
        for handler in edges.exceptional {
            let Some(pad) = addresses.get(&original.blocks[handler].start) else {
                continue;
            };
            sites.entry(*pad).or_default().extend(
                positions
                    .iter()
                    .map(|position| (*position as u64, position.saturating_add(1) as u64)),
            );
        }
    }
    for block in &mut lowered.blocks {
        block.start = addresses[&block.start];
        for stmt in &mut block.stmts {
            match stmt {
                Stmt::Br {
                    target: Some(target),
                    ..
                }
                | Stmt::Brif { target, .. }
                | Stmt::BrifFlags { target, .. } => {
                    if let Some(address) = addresses.get(target) {
                        *target = *address;
                    }
                }
                Stmt::Switch { cases, default, .. } => {
                    for (_, target) in cases {
                        if let Some(address) = addresses.get(target) {
                            *target = *address;
                        }
                    }
                    if let Some(target) = default
                        && let Some(address) = addresses.get(target)
                    {
                        *target = *address;
                    }
                }
                _ => {}
            }
        }
    }
    lowered.landing_pads = sites
        .into_iter()
        .map(|(pad, sites)| (pad, sites.into_iter().collect()))
        .collect();
}
