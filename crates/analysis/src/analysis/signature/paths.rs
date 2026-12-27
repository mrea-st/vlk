use std::collections::{BTreeMap, VecDeque};
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashSet;
use vlk_types::types::Registers;

use vlk_ir::ir::cfg::Cfg;
use vlk_ir::ir::visit::{for_each_expr_read, for_each_write};
use vlk_ir::ir::{Block, Expr, Stmt, StmtKind};

use crate::analysis::sorted::Sorted;
use crate::registers::RegisterSet;

type Constants = Sorted<RegisterIndex, u64>;
type Entries = BTreeMap<Vec<(RegisterIndex, u64)>, Registers>;

/// The registers written on every path to each block, none for a block no path leads to.
///
/// Keeps boolean assignments separate at joins so a guarded read does not
/// require an entry value when every path enabling it first writes it.
/// Exceeding the state budget leaves the ordinary analysis in use.
/// `writes` gives what each statement of each block writes.
pub(super) fn definite_writes(
    blocks: &[Block],
    cfg: &Cfg,
    writes: &[Vec<Registers>],
) -> Option<Vec<Option<Registers>>> {
    let mut guards = FxHashSet::default();
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Assign {
            dest,
            value: Expr::Const(0 | 1, _),
            ..
        } = &stmt.kind
        {
            guards.insert(dest.index);
        }
    }
    if guards.is_empty() || guards.len() > 6 || blocks.is_empty() {
        return None;
    }
    let deciding: Vec<Vec<usize>> = blocks
        .iter()
        .zip(writes)
        .map(|(block, writes)| deciding(&block.stmts, writes, &guards))
        .collect();
    let within: Vec<Registers> = writes
        .iter()
        .map(|writes| {
            writes
                .iter()
                .copied()
                .fold(Registers::default(), Registers::union)
        })
        .collect();
    let mut entering: Vec<Entries> = vec![BTreeMap::new(); blocks.len()];
    entering[0].insert(Vec::new(), Registers::default());
    let mut pending = VecDeque::from([(0, Vec::new())]);
    let mut visits = 0usize;
    while let Some((index, key)) = pending.pop_front() {
        visits = visits.saturating_add(1);
        if visits > blocks.len().saturating_mul(64) {
            return None;
        }
        let written = entering[index][&key].union(within[index]);
        let mut constants: Constants = key.into_iter().collect();
        let mut branch = None;
        for &position in &deciding[index] {
            let known =
                |value| vlk_ir::ir::semantics::evaluate(value, &|register| constants.get(register));
            match &blocks[index].stmts[position].kind {
                StmtKind::Assign { dest, value, .. } => {
                    let value = known(value);
                    constants.remove(dest.index);
                    if let Some(value) = value {
                        let mask = vlk_ir::ir::semantics::mask(u32::from(dest.width));
                        constants.insert(dest.index, value & mask);
                    }
                }
                StmtKind::Brif {
                    cond,
                    width,
                    lhs,
                    rhs,
                    ..
                } => {
                    if let (Some(a), Some(b)) = (known(lhs), known(rhs)) {
                        branch = Some(vlk_ir::ir::semantics::holds(*cond, a, b, u32::from(*width)));
                    }
                }
                _ => {
                    constants.retain(|register, _| !writes[index][position].contains(register));
                    for_each_write(&blocks[index].stmts[position], |register| {
                        constants.remove(register);
                    });
                }
            }
        }
        let key: Vec<_> = constants
            .iter()
            .filter(|(register, _)| guards.contains(register))
            .collect();
        let branch = branch.zip(match blocks[index].stmts.last() {
            Some(Stmt {
                kind: StmtKind::Brif { target, .. },
                ..
            }) => Some(*target),
            _ => None,
        });
        for &next in &cfg.successors[index] {
            let leads = match branch {
                Some((true, target)) => blocks[next].start == target,
                Some((false, _)) => next == index + 1,
                None => true,
            };
            if !leads {
                continue;
            }
            let changed = match entering[next].get_mut(&key) {
                Some(before) => {
                    let kept = before.intersection(written);
                    vlk_ir::ir::cfg::replace(before, kept)
                }
                None => {
                    if entering[next].len() >= 16 {
                        return None;
                    }
                    entering[next].insert(key.clone(), written);
                    true
                }
            };
            if changed {
                pending.push_back((next, key.clone()));
            }
        }
    }
    let every = |ways: Entries| ways.into_values().reduce(Registers::intersection);
    Some(entering.into_iter().map(every).collect())
}

/// The statements of a block, ascending, that can tell what `guards` hold after it or which
/// way it branches. `writes` gives what each of them writes.
fn deciding(stmts: &[Stmt], writes: &[Registers], guards: &FxHashSet<RegisterIndex>) -> Vec<usize> {
    let mut asked: RegisterSet = guards.iter().copied().collect();
    let mut machine: Registers = guards.iter().copied().collect();
    let mut found = Vec::new();
    for (position, stmt) in stmts.iter().enumerate().rev() {
        let read = match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if asked.contains(dest.index) => {
                [Some(value), None]
            }
            StmtKind::Brif { lhs, rhs, .. } => [Some(lhs), Some(rhs)],
            _ if !writes[position].intersection(machine).is_empty() => [None, None],
            _ => {
                // The sets hold no temporaries.
                let mut changes = false;
                for_each_write(stmt, |register| changes |= asked.contains(register));
                if !changes {
                    continue;
                }
                [None, None]
            }
        };
        found.push(position);
        for value in read.into_iter().flatten() {
            for_each_expr_read(value, &mut |register| {
                asked.insert(register);
                machine.insert(register);
            });
        }
    }
    found.reverse();
    found
}
