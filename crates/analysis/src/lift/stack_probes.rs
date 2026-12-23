use rustc_hash::FxHashMap;

use vlk_arch::arch::aarch64::LR;
use vlk_base::target::{Format, Isa};
use vlk_ir::ir::semantics;
use vlk_ir::ir::visit::for_each_write;
use vlk_ir::ir::{Block, Call, Expr, Operation, RegRef, Stmt, StmtKind};
use vlk_loader::loader::Image;

/// The functions that probe the stack for a large frame, by platform.
const STACK_PROBES: [(Format, Isa, &str); 3] = [
    (Format::MachO, Isa::X86_64, "____chkstk_darwin"),
    (Format::MachO, Isa::AArch64, "___chkstk_darwin"),
    (Format::Pe, Isa::X86_64, "__chkstk"),
];

/// The stack probe touches each page the frame will cover and keeps the registers around
/// it, the arguments included, which a call would leave unknown.
pub(super) fn drop_stack_probes(blocks: &mut [Block], image: &Image) {
    if !matches!(image.format, Format::MachO | Format::Pe) {
        return;
    }
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    for block in blocks {
        let mut slots: FxHashMap<u16, u64> = FxHashMap::default();
        let mut addresses: FxHashMap<u16, semantics::Constant> = FxHashMap::default();
        let mut probes = Vec::new();
        for (position, stmt) in block.stmts.iter().enumerate() {
            let name = match &stmt.kind {
                StmtKind::Call(Call {
                    through: Some(Expr::Reg { index, width: 64 }),
                    ..
                }) => slots
                    .get(index)
                    .filter(|slot| {
                        image
                            .import_addends
                            .get(slot)
                            .is_none_or(|addend| *addend == 0)
                    })
                    .and_then(|slot| image.imports.get(slot))
                    .map(String::as_str),
                StmtKind::Call(Call {
                    through: Some(through),
                    ..
                }) => vlk_prototypes::prototypes::import_name(image, through),
                StmtKind::Call(Call {
                    target: Some(target),
                    through: None,
                    ..
                }) => image
                    .functions
                    .get(target)
                    .filter(|function| function.is_import_stub())
                    .and_then(|function| function.name.as_deref()),
                _ => None,
            };
            let probe = STACK_PROBES.iter().any(|probe| {
                (image.format, image.isa) == (probe.0, probe.1) && name == Some(probe.2)
            });
            if probe {
                probes.push(position);
            }
            let known = |expr: &Expr| {
                let register = |index| addresses.get(&index).copied();
                semantics::constant(expr, &register, &|_| None)
            };
            let mut slot = None;
            let mut address = None;
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && dest.width == 64
            {
                match value {
                    Expr::Load { addr, width: 8, .. } => {
                        slot = known(addr)
                            .map(|(slot, _)| slot)
                            .filter(|slot| image.imports.contains_key(slot))
                            .map(|slot| (dest.index, slot));
                    }
                    value => {
                        address = known(value).map(|value| (dest.index, value));
                    }
                }
            }
            for_each_write(stmt, |register| {
                slots.remove(&register);
                addresses.remove(&register);
            });
            if let Some((register, slot)) = slot {
                slots.insert(register, slot);
            }
            if let Some((register, value)) = address {
                addresses.insert(register, value);
            }
        }
        let mut dropped = Vec::new();
        for position in probes {
            dropped.push(position);
            // AArch64 code saves the link register on the stack around the
            // call; the save would read as a store into the frame.
            if image.isa == Isa::AArch64
                && let Some(restore) = link_restore(&block.stmts, position, sp)
                && let Some(save) = link_save(&block.stmts, position, sp)
            {
                dropped.push(restore);
                dropped.push(save);
            }
        }
        dropped.sort_unstable();
        dropped.dedup();
        for position in dropped.into_iter().rev() {
            if image.format == Format::Pe {
                // The Windows helper may clobber these scratch registers.
                block.stmts.splice(
                    position..=position,
                    [10, 11].map(|index| {
                        Stmt::assign(
                            RegRef { index, width: 64 },
                            Expr::apply(Operation::Undefined, Vec::new()),
                        )
                    }),
                );
            } else {
                block.stmts.remove(position);
            }
        }
    }
}

fn link_restore(stmts: &[Stmt], call: usize, sp: u16) -> Option<usize> {
    let position = call.checked_add(1)?;
    match &stmts.get(position)?.kind {
        StmtKind::Assign {
            dest,
            value: Expr::Load { addr, width: 8, .. },
            ..
        } if dest.index == LR
            && matches!(addr.as_ref(), Expr::Reg { index, width: 64 } if *index == sp) =>
        {
            Some(position)
        }
        _ => None,
    }
}

fn link_save(stmts: &[Stmt], call: usize, sp: u16) -> Option<usize> {
    let position = stmts[..call].iter().rposition(|stmt| {
        matches!(&stmt.kind, StmtKind::Store { value: Expr::Reg { index, width: 64 }, width: 8, .. }
            if *index == LR)
    })?;
    let StmtKind::Store { addr, .. } = &stmts[position].kind else {
        return None;
    };
    let from_sp = match addr {
        Expr::Reg { index, width: 64 } => *index == sp,
        Expr::Bin { lhs, rhs, .. } => {
            matches!(lhs.as_ref(), Expr::Reg { index, width: 64 } if *index == sp)
                && matches!(rhs.as_ref(), Expr::Const(..))
        }
        _ => false,
    };
    from_sp.then_some(position)
}
