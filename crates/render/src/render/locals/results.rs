use super::{FrameAccess, Local, frame_after, scalar_storage_size};
use rustc_hash::FxHashMap;
use vlk_analysis::passes::frame_slots::frame_slot;
use vlk_ir::ir::{Call, FunctionIr, Stmt, StmtKind};
use vlk_types::types::{AbiLocation, CType, Passing, Structure};

/// Types as the structure a callee returns in memory each frame local that
/// holds nothing else: the calls given its address as their result address
/// are all that write it.
pub(super) fn apply(
    ir: &FunctionIr,
    sp: u16,
    frames: &[Option<i64>],
    slots: &mut FxHashMap<i64, Local>,
    accesses: &[FrameAccess],
) {
    let mut results: FxHashMap<i64, Option<&Structure>> = FxHashMap::default();
    let mut written = Vec::new();
    for (position, block) in ir.blocks.iter().enumerate() {
        let mut frame = frames.get(position).copied().flatten();
        for stmt in &block.stmts {
            if let Some(frame) = frame {
                match &stmt.kind {
                    StmtKind::Call(Call { args, .. }) => {
                        let result = returned(ir, stmt);
                        let args = args.as_deref().unwrap_or_default();
                        for (index, arg) in args.iter().enumerate() {
                            let Some(slot) = frame_slot(arg, frame, sp) else {
                                continue;
                            };
                            if index + 1 == args.len()
                                && let Some(structure) = result
                            {
                                let known = results.entry(slot).or_insert(Some(structure));
                                if known.is_some_and(|known| known.name != structure.name) {
                                    *known = None;
                                }
                            } else {
                                written.push(slot);
                            }
                        }
                    }
                    StmtKind::Store { addr, .. } => {
                        if let Some(slot) = frame_slot(addr, frame, sp) {
                            written.push(slot);
                        }
                    }
                    _ => {}
                }
            }
            frame = frame_after(stmt, frame, sp);
        }
    }
    for (slot, structure) in results {
        let Some(structure) = structure else {
            continue;
        };
        let Some(local) = slots.get_mut(&slot) else {
            continue;
        };
        let size = structure_size(structure, ir.isa);
        let Some(end) = local.slot.checked_add(local.size) else {
            continue;
        };
        if local.slot != slot
            || local.ty.is_some()
            || local.size <= 0
            || local.size > size
            || written.iter().any(|at| (slot..end).contains(at))
        {
            continue;
        }
        // The members as the definition prints them: a cell of one field read
        // at its width is that field, other reads are of the bytes of one
        // cell, and a read across cells leaves the local untyped.
        let cells = vlk_types::types::unions::cells(
            &structure.fields,
            vlk_arch::arch::pointer_bytes(ir.isa),
        );
        let mut fields = Vec::new();
        let mut within = true;
        for (at, _, width, _) in accesses {
            let Some(at) = *at else { continue };
            if !(slot..end).contains(&at) || *width == 0 {
                continue;
            }
            let (Ok(offset), true) = (u64::try_from(at - slot), within) else {
                continue;
            };
            let Some((start, size, cell)) = cells.iter().find(|(start, size, _)| {
                *start <= offset && offset + u64::from(*width) <= start + size
            }) else {
                within = false;
                continue;
            };
            let [(_, ty)] = cell.as_slice() else {
                continue;
            };
            if *start != offset
                || *size != u64::from(*width)
                || fields.iter().any(|field: &Local| field.slot == at)
            {
                continue;
            }
            fields.push(Local {
                name: format!("f_{offset:x}"),
                slot: at,
                width: *width,
                size: 0,
                signed: ty.integer().is_some_and(|(_, signed)| signed),
                ty: Some(ty.clone()),
                fields: Vec::new(),
                views: Vec::new(),
            });
        }
        if !within {
            continue;
        }
        fields.sort_by_key(|field| field.slot);
        local.ty = Some(CType::Named(format!("struct {}", structure.name)));
        local.fields = fields;
    }
}

/// The structure a call returns in the memory it passes last, if it calls
/// a function the program declares so.
fn returned<'a>(ir: &'a FunctionIr, stmt: &Stmt) -> Option<&'a Structure> {
    let StmtKind::Call(Call {
        target: Some(target),
        through: None,
        convention,
        ..
    }) = &stmt.kind
    else {
        return None;
    };
    let signature = ir.callee_composites.get(target)?;
    let result = signature.abi.as_ref().ok()?.result.as_ref()?;
    let Passing::Indirect {
        pointer: AbiLocation::Register(register),
        ..
    } = result.passing
    else {
        return None;
    };
    if convention.indirect_result() != Some(register) {
        return None;
    }
    let CType::Named(name) = &signature.ret else {
        return None;
    };
    let name = name.strip_prefix("struct ")?;
    ir.structures
        .iter()
        .find(|structure| structure.name == name)
}

fn structure_size(structure: &Structure, isa: vlk_base::target::Isa) -> i64 {
    let end = structure
        .fields
        .iter()
        .map(|(offset, ty)| offset + scalar_storage_size(ty, isa).map_or(8, u64::from))
        .max()
        .unwrap_or(0);
    i64::try_from(structure.size.unwrap_or(end).max(end)).unwrap_or(i64::MAX)
}
