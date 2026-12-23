//! Where 64-bit registers point in the frame: each register's offset from the stack
//! pointer on entry, or `None` once that is not one known constant.

use std::collections::{BTreeMap, VecDeque};

use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind};

pub type Origins = BTreeMap<u16, Option<i64>>;

pub fn origin(expr: &Expr, state: &Origins) -> Option<Option<i64>> {
    match expr {
        Expr::Reg { index, width: 64 } => state.get(index).copied(),
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (value, Expr::Const(delta)) | (Expr::Const(delta), value) => origin(value, state)
                .map(|base| base.and_then(|base| base.checked_add(*delta as i64))),
            _ => None,
        },
        Expr::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            let Expr::Const(delta) = rhs.as_ref() else {
                return None;
            };
            origin(lhs, state).map(|base| base.and_then(|base| base.checked_sub(*delta as i64)))
        }
        _ => None,
    }
}

pub fn contains_origin<Origin>(expr: &Expr, state: &BTreeMap<u16, Origin>) -> bool {
    match expr {
        Expr::Reg { index, .. } => state.contains_key(index),
        _ => vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|child| contains_origin(child, state)),
    }
}

pub fn transfer(stmt: &Stmt, state: &mut Origins) {
    let assigned = match &stmt.kind {
        StmtKind::Assign { dest, value, .. } if dest.width == 64 => origin(value, state),
        StmtKind::Assign { value, .. } if contains_origin(value, state) => Some(None),
        _ => None,
    };
    for register in vlk_ir::ir::visit::statement_writes(stmt) {
        if let Some(origin) = state.get_mut(&register) {
            *origin = None;
        }
    }
    if let StmtKind::Assign { dest, .. } = &stmt.kind {
        if let Some(value) = assigned {
            state.insert(dest.index, value);
        } else {
            state.remove(&dest.index);
        }
    }
}

pub fn origins(ir: &FunctionIr, entry: &Origins) -> Option<Vec<Option<Origins>>> {
    let mut entries = vec![None; ir.blocks.len()];
    entries[0] = Some(entry.clone());
    let successors = vlk_ir::ir::cfg::Cfg::of(ir).successors;
    let mut pending = VecDeque::from([0]);
    while let Some(block) = pending.pop_front() {
        let Some(mut state) = entries[block].clone() else {
            return None;
        };
        for stmt in &ir.blocks[block].stmts {
            transfer(stmt, &mut state);
        }
        for &next in &successors[block] {
            let changed = match &mut entries[next] {
                None => {
                    entries[next] = Some(state.clone());
                    true
                }
                Some(previous) => {
                    let mut changed = false;
                    for (register, origin) in previous.iter_mut() {
                        if origin.is_some() && state.get(register) != Some(origin) {
                            *origin = None;
                            changed = true;
                        }
                    }
                    for register in state.keys() {
                        if !previous.contains_key(register) {
                            previous.insert(*register, None);
                            changed = true;
                        }
                    }
                    changed
                }
            };
            if changed && !pending.contains(&next) {
                pending.push_back(next);
            }
        }
    }
    Some(entries)
}

pub fn address(register: u16, offset: i64) -> Expr {
    if offset == 0 {
        Expr::reg(register, 64)
    } else {
        Expr::bin(
            BinOp::Add,
            Expr::reg(register, 64),
            Expr::Const(offset as u64),
        )
    }
}
