use super::{FrameAccess, Local, frame_after, scalar_storage_size};
use rustc_hash::FxHashMap;
use vlk_analysis::passes::frame_slots::frame_slot;
use vlk_ir::ir::{FunctionIr, Stmt};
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
                match stmt {
                    Stmt::Call { args, .. } => {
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
                    Stmt::Store { addr, .. } => {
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
        let size = structure_size(structure);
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
        // The fields read at their own width; other reads are of its bytes.
        let mut fields = Vec::new();
        for (at, _, width, _) in accesses {
            let Some(at) = *at else { continue };
            if !(slot..end).contains(&at) || *width == 0 {
                continue;
            }
            let offset = at - slot;
            let Some(ty) = structure
                .fields
                .iter()
                .find(|(field, ty)| {
                    i64::try_from(*field) == Ok(offset)
                        && scalar_storage_size(ty) == Some(*width)
                        && structure
                            .fields
                            .iter()
                            .filter(|(other, _)| other == field)
                            .count()
                            == 1
                })
                .map(|(_, ty)| ty.clone())
            else {
                continue;
            };
            if !fields.iter().any(|field: &Local| field.slot == at) {
                fields.push(Local {
                    name: format!("f_{offset:x}"),
                    slot: at,
                    width: *width,
                    size: 0,
                    signed: ty.integer().is_some_and(|(_, signed)| signed),
                    ty: Some(ty),
                    fields: Vec::new(),
                    views: Vec::new(),
                });
            }
        }
        fields.sort_by_key(|field| field.slot);
        local.ty = Some(CType::Named(format!("struct {}", structure.name)));
        local.fields = fields;
    }
}

/// The structure a call returns in the memory it passes last, if it calls
/// a function the program declares so.
fn returned<'a>(ir: &'a FunctionIr, stmt: &Stmt) -> Option<&'a Structure> {
    let Stmt::Call {
        target: Some(target),
        through: None,
        convention,
        ..
    } = stmt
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

fn structure_size(structure: &Structure) -> i64 {
    let end = structure
        .fields
        .iter()
        .map(|(offset, ty)| offset + scalar_storage_size(ty).map_or(8, u64::from))
        .max()
        .unwrap_or(0);
    i64::try_from(structure.size.unwrap_or(end).max(end)).unwrap_or(i64::MAX)
}
