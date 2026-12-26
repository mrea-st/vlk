use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_arch::arch::aarch64::LR;
use vlk_base::target::{Format, Isa};
use vlk_ir::ir::visit::for_each_write;
use vlk_ir::ir::{Block, Call, Expr, Operation, RegRef, Stmt, StmtKind, semantics};
use vlk_loader::loader::Image;
use vlk_program::program::Program;

/// The functions that probe the stack for a large frame, by platform.
const STACK_PROBES: [(Format, Isa, &str); 3] = [
    (Format::MachO, Isa::X86_64, "____chkstk_darwin"),
    (Format::MachO, Isa::AArch64, "___chkstk_darwin"),
    (Format::Pe, Isa::X86_64, "__chkstk"),
];

/// Where the image has the probe of its platform.
fn probes_of(image: &Image) -> FxHashSet<u64> {
    let probe = |address: &u64| {
        crate::conventions::runtime::callee_name(image, *address).is_some_and(|(name, outside)| {
            outside && STACK_PROBES.contains(&(image.format, image.isa, name))
        })
    };
    let entries = image.functions.keys().chain(image.imports.keys());
    entries.copied().filter(probe).collect()
}

/// The stack probe touches each page the frame will cover and keeps the registers around
/// it, the arguments included, which a call would leave unknown.
pub(crate) fn drop_stack_probes(blocks: &mut [Block], program: &Program) {
    let image = program.image();
    let known = &program.facts().stack_probes;
    let known = known.get_or_init(|| probes_of(image));
    if known.is_empty() {
        return;
    }
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    for block in blocks {
        let may_probe = |stmt: &Stmt| {
            stmt.call().is_some_and(|call| {
                matches!(call.through, Some(Expr::Reg { .. }))
                    || super::called(image, stmt).is_some_and(|callee| known.contains(&callee))
            })
        };
        if !block.stmts.iter().any(may_probe) {
            continue;
        }
        let mut slots: FxHashMap<RegisterIndex, u64> = FxHashMap::default();
        let mut addresses: FxHashMap<RegisterIndex, semantics::Constant> = FxHashMap::default();
        let mut probes = Vec::new();
        for (position, stmt) in block.stmts.iter().enumerate() {
            let callee = match &stmt.kind {
                StmtKind::Call(call)
                    if let Call {
                        through: Some(Expr::Reg { index, width: 64 }),
                        ..
                    } = &**call =>
                {
                    slots.get(index).copied()
                }
                _ => super::called(image, stmt),
            };
            if callee.is_some_and(|callee| known.contains(&callee)) {
                probes.push(position);
            }
            let constant = |expr: &Expr| {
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
                        slot = constant(addr)
                            .map(|(slot, _)| slot)
                            .filter(|slot| image.imports.contains_key(slot))
                            .map(|slot| (dest.index, slot));
                    }
                    value => {
                        address = constant(value).map(|value| (dest.index, value));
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

fn link_restore(stmts: &[Stmt], call: usize, sp: RegisterIndex) -> Option<usize> {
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

fn link_save(stmts: &[Stmt], call: usize, sp: RegisterIndex) -> Option<usize> {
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
