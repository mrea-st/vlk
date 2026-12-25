use rustc_hash::FxHashSet;

use vlk_ir::ir::{Call, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::Image;

/// Drops the stack protector's guard copy on entry and its check before each return,
/// with the blocks only that check reached.
pub(super) fn drop_stack_protector(ir: &mut FunctionIr, image: &Image) {
    use vlk_ir::ir::{BinOp, Expr};
    let fails = |block: &vlk_ir::ir::Block| {
        block.stmts.iter().any(|stmt| {
            matches!(&stmt.kind, StmtKind::Call(Call { target: Some(target), .. })
                if image.functions.get(target).and_then(|function| function.name.as_deref())
                    .is_some_and(|name| matches!(name.trim_start_matches('_'),
                        "stack_chk_fail" | "stack_chk_fail_local")))
        })
    };
    let failing: FxHashSet<u64> = ir
        .code
        .blocks
        .iter()
        .filter(|block| fails(block))
        .map(|block| block.start)
        .collect();
    if failing.is_empty() {
        return;
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let in_frame = |expr: &Expr| match expr {
        Expr::Load { addr, .. } => {
            let mut read = FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(addr, &mut read);
            read.contains(&sp)
        }
        _ => false,
    };
    // What a register that is set once holds.
    let held = |ir: &FunctionIr, expr: &Expr| {
        let Expr::Reg { index, .. } = expr else {
            return None;
        };
        let mut definitions = ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, *index));
        match (
            definitions.next().map(|stmt| &stmt.kind),
            definitions.next(),
        ) {
            (Some(StmtKind::Assign { value, .. }), None) => Some(value.clone()),
            _ => None,
        }
    };
    let before = vlk_ir::ir::cfg::Cfg::of(ir);
    let mut guarded: Vec<(Expr, Expr)> = Vec::new();
    for index in 0..ir.code.blocks.len() {
        let next = ir.code.blocks.get(index + 1).map(|block| block.start);
        let Some(Stmt {
            kind:
                StmtKind::Brif {
                    cond,
                    lhs,
                    rhs,
                    target,
                    width,
                },
            ..
        }) = ir.code.blocks[index].stmts.last()
        else {
            continue;
        };
        // Code that subtracts the two compares the difference with what it took away: the
        // sum of both is the other, whatever reads them.
        let whole = |side: &Expr| {
            let Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } = vlk_ir::ir::visit::unmasked(side, u32::from(*width))
            else {
                return None;
            };
            match held(ir, lhs).unwrap_or_else(|| lhs.as_ref().clone()) {
                Expr::Bin {
                    op: BinOp::Sub,
                    lhs: whole,
                    rhs: taken,
                    ..
                } if taken == *rhs => Some(*whole),
                _ => None,
            }
        };
        let compared = |side: &Expr| {
            let side = whole(side).unwrap_or_else(|| side.clone());
            held(ir, &side).unwrap_or(side)
        };
        let (lhs, rhs) = (compared(lhs), compared(rhs));
        // The slot of the copy, or the guard itself where the copy stayed in a register.
        let kept = matches!(lhs, Expr::Load { .. }) && lhs == rhs;
        let (copy, guard) = if kept || in_frame(&lhs) && !in_frame(&rhs) {
            (lhs, rhs)
        } else if in_frame(&rhs) && !in_frame(&lhs) {
            (rhs, lhs)
        } else {
            continue;
        };
        let continues = match cond {
            vlk_ir::ir::Cond::Ne if failing.contains(target) => next,
            vlk_ir::ir::Cond::Eq if next.is_some_and(|next| failing.contains(&next)) => {
                Some(*target)
            }
            _ => continue,
        };
        let Some(continues) = continues else {
            continue;
        };
        *ir.code.blocks[index].stmts.last_mut().expect("a branch") = Stmt::branch(continues);
        guarded.push((copy, guard));
    }
    if guarded.is_empty() {
        return;
    }
    for block in &mut ir.code.blocks {
        block.stmts.retain(|stmt| {
            !matches!(&stmt.kind, StmtKind::Store { addr, value, .. }
            if guarded.iter().any(|(copy, guard)| {
                matches!(copy, Expr::Load { addr: slot, .. } if slot.as_ref() == addr)
                    && guard == value
            }))
        });
    }
    super::dead_code::drop_folded_away(ir, image, &before);
    // What only the check read of the two.
    super::dead_code::drop_dead(ir, &mut |_, value| {
        vlk_ir::ir::visit::loads(value).iter().all(|(addr, _)| {
            guarded.iter().any(|(copy, guard)| {
                [copy, guard]
                    .iter()
                    .any(|read| matches!(read, Expr::Load { addr: of, .. } if of.as_ref() == *addr))
            })
        })
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_ir::ir::{BinOp, Cond, Expr};
    use vlk_loader::loader::Function;
    use vlk_types::types::{CallKind, Convention};

    fn load(addr: Expr, width: u8) -> Expr {
        Expr::Load {
            addr: Box::new(addr),
            width,
            signed: false,
        }
    }

    #[test]
    fn a_guard_checked_by_position_independent_code_is_dropped() {
        let isa = Isa::I386;
        let sp = vlk_arch::arch::stack_pointer(isa);
        let slot = || Expr::bin(BinOp::Sub, Expr::reg(sp, 32), Expr::number(16));
        let guard = || load(Expr::address(0x3000), 4);
        assert_dropped(
            isa,
            vec![
                Stmt::store(slot(), guard(), 4),
                Stmt::brif(Cond::Ne, load(slot(), 4), guard(), 0x20),
            ],
        );
    }

    #[test]
    fn a_guard_checked_by_the_difference_from_its_copy_is_dropped() {
        let isa = Isa::AArch64;
        let sp = vlk_arch::arch::stack_pointer(isa);
        let slot = || Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(16));
        let guard = || load(Expr::address(0x3000), 8);
        let held = vlk_ir::ir::RegRef {
            index: vlk_ir::ir::VARIABLE_BASE,
            width: 64,
        };
        let copy = || Expr::reg(held.index, 64);
        let read = vlk_ir::ir::RegRef {
            index: held.index + 1,
            ..held
        };
        let difference = vlk_ir::ir::RegRef {
            index: held.index + 2,
            ..held
        };
        assert_dropped(
            isa,
            vec![
                Stmt::store(slot(), guard(), 8),
                Stmt::assign(held, load(slot(), 8)),
                Stmt::assign(read, guard()),
                Stmt::assign(
                    difference,
                    Expr::unfolded(BinOp::Sub, Expr::reg(read.index, 64), copy()),
                ),
                Stmt::brif(
                    Cond::Ne,
                    Expr::unfolded(BinOp::Add, Expr::reg(difference.index, 64), copy()),
                    copy(),
                    0x20,
                ),
            ],
        );
    }

    #[test]
    fn a_guard_subtracted_from_its_copy_in_memory_is_dropped() {
        let isa = Isa::X86_64;
        let sp = vlk_arch::arch::stack_pointer(isa);
        let slot = || Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(16));
        let guard = || load(Expr::address(0x3000), 8);
        let difference = vlk_ir::ir::RegRef {
            index: vlk_ir::ir::VARIABLE_BASE,
            width: 64,
        };
        assert_dropped(
            isa,
            vec![
                Stmt::store(slot(), guard(), 8),
                Stmt::assign(
                    difference,
                    Expr::unfolded(BinOp::Sub, load(slot(), 8), guard()),
                ),
                Stmt::brif(
                    Cond::Ne,
                    Expr::unfolded(BinOp::Add, Expr::reg(difference.index, 64), guard()),
                    guard(),
                    0x20,
                ),
            ],
        );
    }

    /// That neither what stores and reads the guard nor the call for a changed one is left
    /// of a function that begins with `entry`.
    fn assert_dropped(isa: Isa, entry: Vec<Stmt>) {
        let failure = Stmt {
            at: None,
            kind: StmtKind::Call(Call {
                target: Some(0x1000),
                ..Call::new(CallKind::Invoke, Convention::Cdecl)
            }),
        };
        let returned = Stmt {
            at: None,
            kind: StmtKind::Ret {
                value: Expr::number(0),
                instruction: None,
            },
        };
        let mut ir = crate::testing::function(isa, vec![entry, vec![returned], vec![failure]]);
        let mut image = Image::from_code(isa, 0, Vec::new());
        image.functions.insert(
            0x1000,
            Function {
                addr: 0x1000,
                size: None,
                size_estimated: false,
                name: Some("__stack_chk_fail_local".to_owned()),
                aliases: Vec::new(),
                sources: Vec::new(),
                library: None,
            },
        );
        drop_stack_protector(&mut ir, &image);
        let left: Vec<&StmtKind> = ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .map(|stmt| &stmt.kind)
            .collect();
        assert!(
            !left.iter().any(|kind| matches!(
                kind,
                StmtKind::Store { .. } | StmtKind::Assign { .. } | StmtKind::Call(_)
            )),
            "{left:?}"
        );
    }
}
