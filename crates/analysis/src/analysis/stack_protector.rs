use rustc_hash::FxHashSet;

use vlk_arch::arch::RegisterIndex;
use vlk_base::target::{Format, Isa};
use vlk_ir::ir::cfg::Place;
use vlk_ir::ir::frame::{Address, Frame, State, Value};
use vlk_ir::ir::{BinOp, Block, Call, Cond, Expr, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::{Function, Image};

/// Whether `function` reports a changed guard.
fn reports(function: &Function) -> bool {
    (function.name.as_deref()).is_some_and(|name| {
        matches!(
            name.trim_start_matches('_'),
            "stack_chk_fail" | "stack_chk_fail_local"
        )
    })
}

/// Whether `stmt` calls the function that reports a changed guard, which reads nothing and never
/// returns.
pub(crate) fn fails(image: &Image, stmt: &Stmt) -> bool {
    matches!(stmt.call(), Some(Call { target: Some(target), .. })
        if image.functions.get(target).is_some_and(reports))
}

/// The starts of the blocks that report a changed guard, or do nothing but jump to one that does.
fn failing(image: &Image, blocks: &[Block]) -> FxHashSet<u64> {
    let mut failing: FxHashSet<u64> = blocks
        .iter()
        .filter(|block| block.stmts.iter().any(|stmt| fails(image, stmt)))
        .map(|block| block.start)
        .collect();
    let leads = |block: &&Block| {
        matches!(&block.stmts[..], [Stmt { kind: StmtKind::Br { target, .. }, .. }]
            if failing.contains(target))
    };
    let leading: Vec<u64> = blocks
        .iter()
        .filter(leads)
        .map(|block| block.start)
        .collect();
    failing.extend(leading);
    failing
}

/// Where `block`, with `next` after it, goes on if it ends in a check of the guard that leads
/// to one of `failing`.
fn passes_to(block: &Block, next: Option<u64>, failing: &FxHashSet<u64>) -> Option<u64> {
    match &block.stmts.last()?.kind {
        StmtKind::Brif { cond, target, .. } => match cond {
            Cond::Ne if failing.contains(target) => next,
            Cond::Eq if next.is_some_and(|next| failing.contains(&next)) => Some(*target),
            _ => None,
        },
        _ => None,
    }
}

/// Leaves no value in the result registers a check of the guard compares, as no function
/// returns the guard, its copy or their difference.
pub(crate) fn forget_compared(image: &Image, addr: u64, blocks: &mut [Block]) {
    let failing = failing(image, blocks);
    if failing.is_empty() {
        return;
    }
    let cfg = vlk_ir::ir::cfg::Cfg::normal(blocks);
    let convention = crate::lift::language_convention(image, addr);
    for index in 0..blocks.len() {
        let next = blocks.get(index + 1).map(|block| block.start);
        let Some(after) = passes_to(&blocks[index], next, &failing)
            .and_then(|start| blocks.iter().position(|block| block.start == start))
            .filter(|after| cfg.predecessors[*after] == [index])
        else {
            continue;
        };
        let compared = compared(&blocks[index].stmts);
        for register in convention.integer_results() {
            if compared.contains(register) {
                super::results::forget_unread(
                    image,
                    blocks,
                    &cfg.successors,
                    (after, 0),
                    *register,
                );
            }
        }
    }
}

/// The registers that hold at the end of `stmts` what went into the comparison they end in.
fn compared(stmts: &[Stmt]) -> FxHashSet<RegisterIndex> {
    let mut found = FxHashSet::default();
    let mut written = FxHashSet::default();
    let mut needed = FxHashSet::default();
    let Some((branch, before)) = stmts.split_last() else {
        return found;
    };
    vlk_ir::ir::visit::for_each_read(branch, |register| {
        needed.insert(register);
    });
    for stmt in before.iter().rev() {
        match &stmt.kind {
            StmtKind::Call(_) => break,
            StmtKind::Assign { dest, .. } => {
                let feeds = needed.remove(&dest.index);
                if written.insert(dest.index) && feeds {
                    found.insert(dest.index);
                }
                if feeds {
                    vlk_ir::ir::visit::for_each_read(stmt, |register| {
                        needed.insert(register);
                    });
                }
            }
            _ => {}
        }
    }
    found
}

/// What a register holds before the statement at `place`, where one assignment alone reaches it.
fn held(blocks: &[Block], cfg: &vlk_ir::ir::cfg::Cfg, place: Place, expr: &Expr) -> Option<Expr> {
    let Expr::Reg {
        index: register, ..
    } = expr
    else {
        return None;
    };
    let mut found: Option<&Stmt> = None;
    let mut seen = FxHashSet::default();
    let mut pending = vec![(place.block, &blocks[place.block].stmts[..place.position])];
    while let Some((index, stmts)) = pending.pop() {
        let writes = |stmt: &&Stmt| vlk_ir::ir::visit::statement_writes_register(stmt, *register);
        let Some(stmt) = stmts.iter().rev().find(writes) else {
            if index == 0 {
                return None;
            }
            let before = cfg.predecessors[index].iter().copied();
            pending.extend(
                before
                    .filter(|block| seen.insert(*block))
                    .map(|block| (block, &blocks[block].stmts[..])),
            );
            continue;
        };
        if found.is_some_and(|found| !std::ptr::eq(found, stmt)) {
            return None;
        }
        found = Some(stmt);
    }
    match &found?.kind {
        StmtKind::Assign { value, .. } => Some(value.clone()),
        _ => None,
    }
}

/// A comparison of the guard with its copy that leads to a report where they differ.
struct Check {
    block: usize,
    /// Where the function goes on when both are the same.
    continues: u64,
    /// The slot of the copy, or the guard itself where the copy is known to be it.
    copy: Expr,
    guard: Expr,
}

fn checks(ir: &FunctionIr, cfg: &vlk_ir::ir::cfg::Cfg, failing: &FxHashSet<u64>) -> Vec<Check> {
    let blocks = &ir.code.blocks;
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let frame = Frame::of(ir);
    let mut found = Vec::new();
    for (index, block) in blocks.iter().enumerate() {
        let next = blocks.get(index + 1).map(|block| block.start);
        let Some(continues) = passes_to(block, next, failing) else {
            continue;
        };
        let Some((
            Stmt {
                kind: StmtKind::Brif {
                    lhs, rhs, width, ..
                },
                ..
            },
            before,
        )) = block.stmts.split_last()
        else {
            continue;
        };
        let state = frame.entry(index).map(|entry| {
            let mut state = entry.clone();
            for (position, stmt) in before.iter().enumerate() {
                let block = index;
                state.step(Place { block, position }, stmt);
            }
            state
        });
        // Where the stack pointer moves by an unknown amount, another register leads to the slot.
        let in_frame = |expr: &Expr| match expr {
            Expr::Load { addr, .. } => {
                let mut read = FxHashSet::default();
                vlk_ir::ir::visit::collect_reads(addr, &mut read);
                read.contains(&sp)
                    || (state.as_ref()).is_some_and(|state| state.value(addr).in_frame().is_some())
            }
            _ => false,
        };
        let end = Place {
            block: index,
            position: before.len(),
        };
        let held = |expr: &Expr| held(blocks, cfg, end, expr);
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
            match held(lhs).unwrap_or_else(|| lhs.as_ref().clone()) {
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
            held(&side).unwrap_or(side)
        };
        let (lhs, rhs) = (compared(lhs), compared(rhs));
        let same = matches!(lhs, Expr::Load { .. }) && lhs == rhs;
        let (copy, guard) = if same || in_frame(&lhs) && !in_frame(&rhs) {
            (lhs, rhs)
        } else if in_frame(&rhs) && !in_frame(&lhs) {
            (rhs, lhs)
        } else {
            continue;
        };
        found.push(Check {
            block: index,
            continues,
            copy,
            guard,
        });
    }
    found
}

/// Whether `expr` reads the guard from where the platform keeps it.
pub(super) fn reads_guard(image: &Image, expr: &Expr) -> bool {
    use vlk_arch::arch::x86::{FS_BASE, GS_BASE};
    let Expr::Load { addr, .. } = expr else {
        return false;
    };
    match addr.as_ref() {
        Expr::Const(at, _) => image.stack_guards().contains(at),
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => {
            image.format == Format::Elf
                && matches!(
                    (image.isa, lhs.as_ref(), rhs.as_ref()),
                    (
                        Isa::X86_64,
                        Expr::Reg { index: FS_BASE, .. },
                        Expr::Const(0x28, _)
                    ) | (
                        Isa::I386,
                        Expr::Reg { index: GS_BASE, .. },
                        Expr::Const(0x14, _)
                    )
                )
        }
        _ => false,
    }
}

/// Where `ir` stores the guard, which `is_guard` tells, in its frame, if that is one slot and
/// nothing else uses it.
fn unread_copies(ir: &FunctionIr, is_guard: impl Fn(Place, &Expr) -> bool) -> Vec<Place> {
    fn uses(state: &State, expr: &Expr, slot: Address, bytes: u8) -> bool {
        state.value(expr) == Value::At(slot)
            || matches!(expr, Expr::Load { addr, width, .. }
                if state.value(addr).in_frame().is_some_and(|at| !at.apart(*width, slot, bytes)))
            || vlk_ir::ir::visit::children(expr)
                .into_iter()
                .any(|child| uses(state, child, slot, bytes))
    }
    let frame = Frame::of(ir);
    let mut slots = FxHashSet::default();
    let mut stores = Vec::new();
    frame.visit(&ir.code.blocks, |state, at, stmt| {
        if let StmtKind::Store {
            addr, value, width, ..
        } = &stmt.kind
            && is_guard(at, value)
            && let Some(slot) = state.value(addr).in_frame()
        {
            slots.insert((slot, *width));
            stores.push(at);
        }
    });
    let mut slots = slots.into_iter();
    let (Some((slot, bytes)), None) = (slots.next(), slots.next()) else {
        return Vec::new();
    };
    let mut used = false;
    frame.visit(&ir.code.blocks, |state, at, stmt| {
        used |= !stores.contains(&at)
            && (stmt.operands().into_iter()).any(|operand| uses(state, operand, slot, bytes));
    });
    if used { Vec::new() } else { stores }
}

/// Whether `ir` is of a function with a stack protector that checks nothing, as it never
/// returns.
fn never_checks(ir: &FunctionIr, image: &Image) -> bool {
    let stores_guard = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Store { value, .. } => reads_guard(image, value),
        _ => false,
    };
    (ir.code.blocks.iter().flat_map(|block| &block.stmts)).any(stores_guard)
        && !super::summary::can_return(&ir.code.blocks)
        && image.functions.values().any(reports)
}

/// Drops the stack protector's guard copy on entry and its check before each return,
/// with the blocks only that check reached.
pub(super) fn drop_stack_protector(ir: &mut FunctionIr, image: &Image) {
    let failing = failing(image, &ir.code.blocks);
    if failing.is_empty() {
        if never_checks(ir, image) {
            let copies = unread_copies(ir, |_, value| reads_guard(image, value));
            remove(&mut ir.code.blocks, &copies);
        }
        return;
    }
    let before = vlk_ir::ir::cfg::Cfg::of(ir);
    let checks = checks(ir, &before, &failing);
    if checks.is_empty() {
        return;
    }
    // Where the copy is known to be the guard, the check does not name its slot.
    let known: Vec<&Expr> = (checks.iter())
        .filter(|check| check.copy == check.guard)
        .map(|check| &check.guard)
        .collect();
    let blocks = &ir.code.blocks;
    // A register holds the guard where a check reads it from there too.
    let is = |guard: &Expr, at: Place, value: &Expr| {
        value == guard || held(blocks, &before, at, value).as_ref() == Some(guard)
    };
    let mut copies: Vec<Place> = Vec::new();
    for (block, code) in blocks.iter().enumerate() {
        for (position, stmt) in code.stmts.iter().enumerate() {
            let at = Place { block, position };
            if let StmtKind::Store { addr, value, .. } = &stmt.kind
                && checks.iter().any(|Check { copy, guard, .. }| {
                    matches!(copy, Expr::Load { addr: slot, .. } if slot.as_ref() == addr)
                        && is(guard, at, value)
                })
            {
                copies.push(at);
            }
        }
    }
    if copies.is_empty() && !known.is_empty() {
        copies = unread_copies(ir, |at, value| {
            known.iter().any(|guard| is(guard, at, value))
        });
    }
    for check in &checks {
        *ir.code.blocks[check.block]
            .stmts
            .last_mut()
            .expect("a branch") = Stmt::branch(check.continues);
    }
    remove(&mut ir.code.blocks, &copies);
    // No case that a switch does not show leads to a report.
    let checked = |block: &usize| checks.iter().any(|check| check.block == *block);
    let from =
        |start: u64| (before.index.get(&start)).map_or(&[][..], |at| &before.predecessors[*at]);
    let reported: FxHashSet<u64> = (failing.iter().copied())
        .filter(|start| {
            let leads = |block: &usize| {
                let start = ir.code.blocks[*block].start;
                failing.contains(&start)
                    && !from(start).is_empty()
                    && from(start).iter().all(checked)
            };
            let from = from(*start);
            !from.is_empty() && from.iter().all(|block| checked(block) || leads(block))
        })
        .collect();
    ir.code
        .blocks
        .retain(|block| !reported.contains(&block.start));
    super::dead_code::drop_folded_away(ir, image, &before);
    // What only the check read of the two.
    super::dead_code::drop_dead(ir, &mut |_, value| {
        vlk_ir::ir::visit::loads(value).iter().all(|(addr, _)| {
            checks.iter().any(|Check { copy, guard, .. }| {
                [copy, guard]
                    .iter()
                    .any(|read| matches!(read, Expr::Load { addr: of, .. } if of.as_ref() == *addr))
            })
        })
    });
}

fn remove(blocks: &mut [Block], places: &[Place]) {
    for place in places.iter().rev() {
        blocks[place.block].stmts.remove(place.position);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_types::types::Convention;

    fn load(addr: Expr, width: u8) -> Expr {
        Expr::load(addr, width)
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
        let held = vlk_ir::ir::RegRef::new(vlk_ir::ir::VARIABLE_BASE, 64);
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
        let difference = vlk_ir::ir::RegRef::new(vlk_ir::ir::VARIABLE_BASE, 64);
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

    #[test]
    fn a_guard_checked_in_a_register_of_other_values_is_dropped() {
        let isa = Isa::X86_64;
        let sp = vlk_arch::arch::stack_pointer(isa);
        let slot = || Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(16));
        let guard = || load(Expr::address(0x3000), 8);
        let shared = vlk_ir::ir::RegRef::new(vlk_ir::ir::VARIABLE_BASE, 64);
        assert_dropped(
            isa,
            vec![
                Stmt::store(slot(), guard(), 8),
                Stmt::assign(shared, Expr::number(7)),
                Stmt::assign(shared, load(slot(), 8)),
                Stmt::brif(Cond::Ne, Expr::reg(shared.index, 64), guard(), 0x20),
            ],
        );
    }

    #[test]
    fn only_what_goes_into_the_comparison_is_compared() {
        let isa = Isa::X86_64;
        let sp = vlk_arch::arch::stack_pointer(isa);
        let (rax, rdx) = (vlk_arch::arch::RETURN, 2);
        let set = |index, value| Stmt::assign(vlk_ir::ir::RegRef::new(index, 64), value);
        let branch = |index| Stmt::brif(Cond::Ne, Expr::reg(index, 64), Expr::number(0), 0x20);
        let guard = || load(Expr::address(0x3000), 8);
        let difference = |index| Expr::bin(BinOp::Sub, Expr::reg(index, 64), guard());
        let copy = || load(Expr::reg(sp, 64), 8);
        let beside = [
            set(rax, Expr::number(1)),
            set(rdx, copy()),
            set(rdx, difference(rdx)),
            branch(rdx),
        ];
        assert_eq!(compared(&beside), FxHashSet::from_iter([rdx]));
        // The register held the copy before it got the result.
        let after = [
            set(rax, copy()),
            set(rdx, difference(rax)),
            set(rax, Expr::number(1)),
            branch(rdx),
        ];
        assert_eq!(compared(&after), FxHashSet::from_iter([rdx]));
    }

    #[test]
    fn a_guard_kept_through_the_frame_pointer_is_dropped() {
        let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
        let frame = vlk_arch::arch::x86::RBP;
        let word = |index| vlk_ir::ir::RegRef::new(index, 64);
        let slot = || Expr::bin(BinOp::Sub, Expr::reg(frame, 64), Expr::number(16));
        let guard = || load(Expr::address(0x3000), 8);
        let size = load(Expr::address(0x4000), 8);
        let entry = vec![
            Stmt::assign(word(frame), Expr::reg(sp, 64)),
            Stmt::store(slot(), guard(), 8),
            Stmt::assign(word(sp), Expr::bin(BinOp::Sub, Expr::reg(sp, 64), size)),
            Stmt::brif(Cond::Ne, load(slot(), 8), guard(), 0x20),
        ];
        let left = without_guard(Isa::X86_64, entry);
        assert_eq!((stores(&left), calls(&left)), (0, 0), "{left:?}");
    }

    #[test]
    fn a_copy_known_to_be_the_guard_is_dropped_where_nothing_else_uses_its_slot() {
        let isa = Isa::X86_64;
        let sp = vlk_arch::arch::stack_pointer(isa);
        let slot = |below| Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(below));
        let guard = || load(Expr::address(0x3000), 8);
        let left = |between: Stmt| {
            let check = Stmt::brif(Cond::Ne, guard(), guard(), 0x20);
            let entry = vec![Stmt::store(slot(16), guard(), 8), between, check];
            stores(&without_guard(isa, entry))
        };
        let passes = |address| {
            let mut call = Call::to(0x2000, Convention::SysV);
            call.args = Some(vec![address]);
            Stmt::from(call)
        };
        let reads = |address| {
            Stmt::assign(
                vlk_ir::ir::RegRef::new(vlk_ir::ir::VARIABLE_BASE, 64),
                load(address, 8),
            )
        };
        assert_eq!(left(passes(slot(64))), 0);
        assert_eq!(left(passes(slot(16))), 1);
        assert_eq!(left(reads(slot(20))), 1);
        // Which of two is the copy is not known.
        assert_eq!(left(Stmt::store(slot(32), guard(), 8)), 2);
    }

    #[test]
    fn a_copy_that_one_check_reads_and_another_is_known_to_hold_is_dropped() {
        let isa = Isa::X86_64;
        let sp = vlk_arch::arch::stack_pointer(isa);
        let slot = || Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(16));
        let guard = || load(Expr::address(0x3000), 8);
        let held = vlk_ir::ir::RegRef::new(vlk_ir::ir::VARIABLE_BASE, 64);
        let left = |stored: Expr| {
            let mut ir = crate::testing::function(
                isa,
                vec![
                    vec![
                        Stmt::assign(held, stored),
                        Stmt::store(slot(), Expr::reg(held.index, 64), 8),
                        Stmt::brif(
                            Cond::Eq,
                            load(Expr::address(0x4000), 4),
                            Expr::number(0),
                            0x20,
                        ),
                    ],
                    vec![Stmt::brif(Cond::Ne, load(slot(), 8), guard(), 0x40)],
                    vec![Stmt::brif(
                        Cond::Ne,
                        Expr::reg(held.index, 64),
                        guard(),
                        0x40,
                    )],
                    vec![Stmt::ret(Expr::number(0))],
                    vec![Stmt::from(Call::to(0x1000, Convention::Cdecl))],
                ],
            );
            drop_stack_protector(&mut ir, &protected(isa));
            (stores(&ir), calls(&ir))
        };
        assert_eq!(left(guard()), (0, 0));
        assert_eq!(left(load(Expr::address(0x5000), 8)).0, 1);
    }

    #[test]
    fn a_report_only_checks_lead_to_is_dropped_beside_a_switch_with_unknown_cases() {
        let isa = Isa::X86_64;
        let sp = vlk_arch::arch::stack_pointer(isa);
        let slot = || Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(16));
        let guard = || load(Expr::address(0x3000), 8);
        let left = |case| {
            let mut ir = crate::testing::function(
                isa,
                vec![
                    vec![
                        Stmt::store(slot(), guard(), 8),
                        Stmt::from(StmtKind::Switch {
                            width: 64,
                            index: load(Expr::address(0x4000), 8),
                            cases: vec![(0, 0x10), (1, case)],
                            default: None,
                            open: true,
                        }),
                    ],
                    vec![Stmt::brif(Cond::Ne, load(slot(), 8), guard(), 0x30)],
                    vec![Stmt::ret(Expr::number(0))],
                    vec![Stmt::from(Call::to(0x1000, Convention::Cdecl))],
                ],
            );
            drop_stack_protector(&mut ir, &protected(isa));
            calls(&ir)
        };
        assert_eq!(left(0x20), 0);
        assert_eq!(left(0x30), 1);
    }

    #[test]
    fn a_guard_never_checked_is_dropped_only_where_the_function_never_returns() {
        let isa = Isa::X86_64;
        let sp = vlk_arch::arch::stack_pointer(isa);
        let segment = Expr::reg(vlk_arch::arch::x86::FS_BASE, 64);
        let place = |at| Expr::bin(BinOp::Add, segment.clone(), Expr::number(at));
        let slot = || Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(16));
        let left = |at, end: Stmt, image: &Image| {
            let entry = vec![Stmt::store(slot(), load(place(at), 8), 8), end];
            let mut ir = crate::testing::function(isa, vec![entry]);
            drop_stack_protector(&mut ir, image);
            stores(&ir)
        };
        let mut image = protected(isa);
        image.format = Format::Elf;
        let returned = || Stmt::ret(Expr::number(0));
        assert_eq!(left(0x28, Stmt::trap(), &image), 0);
        assert_eq!(left(0x28, returned(), &image), 1);
        assert_eq!(left(0x30, Stmt::trap(), &image), 1);
        image.functions.clear();
        assert_eq!(left(0x28, Stmt::trap(), &image), 1);
    }

    /// An image with the function that reports a changed guard at 0x1000.
    fn protected(isa: Isa) -> Image {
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
        image
    }

    /// What is left of a function that begins with `entry`, returns in its second block and
    /// reports a changed guard in its third.
    fn without_guard(isa: Isa, entry: Vec<Stmt>) -> FunctionIr {
        let failure = Stmt::from(Call::to(0x1000, Convention::Cdecl));
        let returned = Stmt::ret(Expr::number(0));
        let mut ir = crate::testing::function(isa, vec![entry, vec![returned], vec![failure]]);
        drop_stack_protector(&mut ir, &protected(isa));
        ir
    }

    fn count(ir: &FunctionIr, counted: impl Fn(&StmtKind) -> bool) -> usize {
        let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        stmts.filter(|stmt| counted(&stmt.kind)).count()
    }

    fn stores(ir: &FunctionIr) -> usize {
        count(ir, |kind| matches!(kind, StmtKind::Store { .. }))
    }

    fn calls(ir: &FunctionIr) -> usize {
        count(ir, |kind| matches!(kind, StmtKind::Call(_)))
    }

    /// That neither what stores and reads the guard nor the call for a changed one is left
    /// of a function that begins with `entry`.
    fn assert_dropped(isa: Isa, entry: Vec<Stmt>) {
        let left = without_guard(isa, entry);
        let assigned = count(&left, |kind| matches!(kind, StmtKind::Assign { .. }));
        assert_eq!(
            (stores(&left), calls(&left), assigned),
            (0, 0, 0),
            "{left:?}"
        );
    }
}
