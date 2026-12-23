use rustc_hash::FxHashSet;
use vlk_ir::ir::visit::collect_reads;
use vlk_ir::ir::{Expr, FunctionIr, Stmt, StmtKind, VARIABLE_BASE};

/// Uses an integer stack variable in place of the register copied into it,
/// only when every read sees the same complete value in the slot. The
/// registers in `declared` stay: the printed declarations give their values.
pub fn fold_stack_locals(ir: &mut FunctionIr, declared: &FxHashSet<u16>) -> bool {
    crate::passes::checked("passes::copies::fold_stack_locals", ir, |ir| {
        fold_stack_locals_unchecked(ir, declared)
    })
}

fn fold_stack_locals_unchecked(ir: &mut FunctionIr, declared: &FxHashSet<u16>) -> bool {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    if !crate::passes::memory::fixed_private_frame(ir, sp) {
        return false;
    }
    let types = crate::analysis::variables::types(ir);
    let edges = vlk_ir::ir::cfg::all_edges(&ir.blocks, &ir.landing_pads);
    if ir.blocks.iter().zip(&edges).any(|(block, edges)| {
        vlk_ir::ir::cfg::opaque(block)
            || edges.unknown_normal
            || edges.unknown_exceptional
            || !edges.exceptional.is_empty()
    }) {
        return false;
    }
    let normal: Vec<_> = edges.into_iter().map(|edges| edges.normal).collect();
    let predecessors = vlk_ir::ir::cfg::predecessors(&normal);
    let definitions = vlk_ir::ir::def_use::Definitions::new(&ir.blocks);
    let mut changed = false;
    for block in 0..ir.blocks.len() {
        let mut index = 0;
        while index + 1 < ir.blocks[block].stmts.len() {
            let StmtKind::Assign { dest, value, .. } = &ir.blocks[block].stmts[index].kind else {
                index += 1;
                continue;
            };
            let dest = *dest;
            let value = value.clone();
            let StmtKind::Store {
                addr,
                value: stored,
                width,
                ..
            } = &ir.blocks[block].stmts[index + 1].kind
            else {
                index += 1;
                continue;
            };
            let (addr, width) = (addr.clone(), *width);
            let slot = crate::passes::frame_slots::frame_slot(&addr, 0, sp);
            let integer = (ir.debug_locals.is_empty()
                && matches!(
                    types.get(&dest.index),
                    Some(vlk_types::types::CType::Int { .. })
                )
                && !crate::passes::read_once::floats(&value))
                || ir.debug_locals.iter().any(|local| {
                    Some(local.slot) == slot
                        && local.size == u64::from(width)
                        && local
                            .ty
                            .integer()
                            .is_some_and(|(bits, _)| bits == u32::from(width) * 8)
                        && !local.ty.is_bool()
                        && !local.ty.is_volatile()
                        && !ir.debug_locals.iter().any(|other| {
                            !std::ptr::eq(local, other)
                                && i128::from(other.slot)
                                    < i128::from(local.slot) + i128::from(local.size)
                                && i128::from(local.slot)
                                    < i128::from(other.slot) + i128::from(other.size)
                        })
                });
            let mut sources = FxHashSet::default();
            collect_reads(&value, &mut sources);
            if !integer
                || declared.contains(&dest.index)
                || !matches!(width, 1 | 2 | 4 | 8)
                || dest.index < VARIABLE_BASE
                || u32::from(width) * 8 > u32::from(dest.width)
                || crate::ssa::ranges::of(&super::truncated(&value, dest.width)).hi
                    > vlk_ir::ir::semantics::mask(u32::from(width) * 8)
                || !matches!(stored, Expr::Reg { index, width: read } if *index == dest.index && u32::from(*read) >= u32::from(width) * 8)
                || sources.contains(&dest.index)
                || definitions.of(dest.index).len() != 1
                || !crate::passes::memory::private_address(&addr, width, sp)
            {
                index += 1;
                continue;
            }
            let load = Expr::Load {
                addr: Box::new(addr.clone()),
                width,
                signed: false,
            };
            let store_at = (block, index + 1);
            let transfer = |block: usize, mut valid: bool| {
                for (position, stmt) in ir.blocks[block].stmts.iter().enumerate() {
                    if (block, position) == store_at {
                        valid = true;
                    } else if invalidates(stmt, dest.index, &load) {
                        valid = false;
                    }
                }
                valid
            };
            let incoming = |block: usize, outgoing: &[bool]| {
                block != 0
                    && !predecessors[block].is_empty()
                    && predecessors[block].iter().all(|from| outgoing[*from])
            };
            let mut outgoing = vec![false; ir.blocks.len()];
            loop {
                let mut progress = false;
                for block in 0..ir.blocks.len() {
                    let next = transfer(block, incoming(block, &outgoing));
                    progress |= outgoing[block] != next;
                    outgoing[block] = next;
                }
                if !progress {
                    break;
                }
            }
            let mut replacements = Vec::new();
            let mut safe = true;
            for (block, body) in ir.blocks.iter().enumerate() {
                let mut valid = incoming(block, &outgoing);
                for (position, stmt) in body.stmts.iter().enumerate() {
                    if (block, position) == store_at {
                        valid = true;
                        continue;
                    }
                    if vlk_ir::ir::visit::statement_reads_register(stmt, dest.index) {
                        let mut replacement = stmt.clone();
                        if !valid
                            || !crate::passes::copies::substitute(&mut replacement, dest, &load)
                        {
                            safe = false;
                            break;
                        }
                        replacements.push((block, position, replacement));
                    }
                    if invalidates(stmt, dest.index, &load) {
                        valid = false;
                    }
                }
                if !safe {
                    break;
                }
            }
            if !safe {
                index += 1;
                continue;
            }
            for (block, position, replacement) in replacements {
                ir.blocks[block].stmts[position] = replacement;
            }
            ir.blocks[block].stmts[index] = Stmt {
                at: ir.blocks[block].stmts[index + 1].origin(),
                kind: StmtKind::Store {
                    addr,
                    value: super::truncated(&value, dest.width),
                    width,
                },
            };
            ir.blocks[block].stmts.remove(index + 1);
            changed = true;
            index += 1;
        }
    }
    changed
}

fn invalidates(stmt: &Stmt, register: u16, load: &Expr) -> bool {
    vlk_ir::ir::visit::statement_writes_register(stmt, register)
        || match &stmt.kind {
            StmtKind::Store { addr, width, .. } => {
                crate::passes::memory::split_offset(addr)
                    .1
                    .checked_add(i64::from(*width))
                    .is_none()
                    || !crate::passes::memory::loads_avoid(load, addr, *width, None)
            }
            StmtKind::Call(_) | StmtKind::Machine { .. } | StmtKind::Unsupported { .. } => true,
            _ => false,
        }
}
