//! The variables of structured code, which the printer lays out as blocks: one for each
//! web of values, typed, with the copies between them coalesced.

use std::collections::BTreeMap;

use rustc_hash::FxHashSet;
use vlk_ir::ir::{FunctionIr, Stmt, StmtKind, cfg};
use vlk_types::types::{CType, Precision};

use super::signature::Prototypes;

#[cfg(test)]
mod tests;

/// Whether the variables of `ir` can be split once it is structured: every jump
/// names where it goes.
#[must_use]
pub fn splits(ir: &FunctionIr) -> bool {
    !ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| matches!(&stmt.kind, StmtKind::BrIndirect { .. }))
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
    super::signature::call_pointer_types(ir, prototypes);
    crate::analysis::structures::declare_split_variables(ir);
    let typed = |ir: &FunctionIr| {
        crate::analysis::variables::variable_types(
            ir,
            &crate::analysis::widths::registers_read_narrow(ir),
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
    let successors = cfg::Cfg::of(ir).successors;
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

/// Leads the landing pads of `original` from the calls of `lowered`, its structured code.
/// A call is found by its address; one that stands for several has none and is found by
/// what it calls.
pub fn exception_edges(original: &FunctionIr, lowered: &mut FunctionIr) {
    if original.landing_pads.is_empty() {
        return;
    }
    let throws =
        |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Call(_) | StmtKind::Unsupported { .. });
    // Structured order is not address order, and a call without an address unwinds by the
    // place of its block, so the blocks are ordered past every address the code names.
    let starts: FxHashSet<u64> = lowered.blocks.iter().map(|block| block.start).collect();
    let named = lowered
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(|stmt| stmt.origin().into_iter().chain(stmt.targets().copied()))
        .filter(|address| !starts.contains(address));
    let protected = original.landing_pads.iter().flat_map(|(_, sites)| sites);
    let first = named
        .chain(protected.map(|(_, end)| *end))
        .max()
        .map_or(0, |last| last + 1);
    let addresses: rustc_hash::FxHashMap<u64, u64> = lowered
        .blocks
        .iter()
        .zip(first..)
        .map(|(block, address)| (block.start, address))
        .collect();
    let mut shared: rustc_hash::FxHashMap<String, Vec<u64>> = rustc_hash::FxHashMap::default();
    for block in &lowered.blocks {
        for stmt in block.stmts.iter().filter(|stmt| throws(stmt)) {
            if stmt.origin().is_none() {
                shared
                    .entry(format!("{:?}", stmt.kind))
                    .or_default()
                    .push(addresses[&block.start]);
            }
        }
    }
    let mut landing_pads = Vec::new();
    for (pad, sites) in &original.landing_pads {
        let Some(address) = addresses.get(pad) else {
            continue;
        };
        let mut from: std::collections::BTreeSet<(u64, u64)> = sites.iter().copied().collect();
        for (index, block) in original.blocks.iter().enumerate() {
            for stmt in block.stmts.iter().filter(|stmt| throws(stmt)) {
                if cfg::unwinds_into(&original.blocks, index, stmt.origin(), sites)
                    && let Some(blocks) = shared.get(&format!("{:?}", stmt.kind))
                {
                    from.extend(blocks.iter().map(|block| (*block, block + 1)));
                }
            }
        }
        landing_pads.push((*address, from.into_iter().collect()));
    }
    landing_pads.sort_unstable();
    for block in &mut lowered.blocks {
        block.start = addresses[&block.start];
        for stmt in &mut block.stmts {
            match &mut stmt.kind {
                StmtKind::Br { target, .. }
                | StmtKind::Brif { target, .. }
                | StmtKind::BrifFlags { target, .. } => {
                    if let Some(address) = addresses.get(target) {
                        *target = *address;
                    }
                }
                StmtKind::Switch { cases, default, .. } => {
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
    lowered.landing_pads = landing_pads;
}
