//! What a function itself needs of the registers it is entered with, apart from those it hands
//! on whole.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::semantics::{evaluate, mask};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind};

use super::demand::demands_known;
use super::{Ssa, demanded_bits, operand_demand, own, statement_demand};
use crate::registers::RegisterMap;

/// What a function does with the registers it is entered with.
pub(crate) struct OwnDemands {
    /// The bits of each that its own code observes.
    pub entry: FxHashMap<RegisterIndex, u64>,
    /// Those direct calls take whole, with the callee and the position of the argument.
    pub handed: Vec<(RegisterIndex, u64, usize)>,
}

/// The [`OwnDemands`] of `ir`, whose results count for nothing, nor does a register a call
/// takes whole, unless `declared` tells whether the callee needs its upper half. Where it
/// `spills` registers whole, whatever they hold, one stored on the stack is needed as far as
/// it is loaded again.
pub(crate) fn own_demands(
    ir: FunctionIr,
    spills: bool,
    declared: &dyn Fn(&Stmt, usize) -> Option<bool>,
) -> Option<OwnDemands> {
    if !demands_known(&ir, &[]) {
        return None;
    }
    let mut ssa = own(ir)?;
    let places = if spills {
        stack_places(&ssa)
    } else {
        StackPlaces::default()
    };
    let mut constants: FxHashMap<RegisterIndex, u64> = FxHashMap::default();
    for stmt in ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Assign { dest, value } = &stmt.kind
            && let Some(value) = evaluate(value, &|register| constants.get(&register).copied())
        {
            constants.insert(dest.index, value & mask(u32::from(dest.width)));
        }
    }
    let mut taken = Vec::new();
    for (block, body) in ssa.ir.code.blocks.iter_mut().enumerate() {
        for (position, stmt) in body.stmts.iter_mut().enumerate() {
            if let StmtKind::Ret { value, .. } = &mut stmt.kind {
                *value = Expr::number(0);
                ssa.implicit_reads.remove(&(block, position));
            }
            let known = declared_needs(stmt, &constants, declared);
            let Some(call) = stmt.call_mut() else {
                continue;
            };
            let target = call.target.filter(|_| call.through.is_none());
            let args = call.args.get_or_insert_default();
            for (at, (arg, known)) in args.iter_mut().zip(known).enumerate() {
                match arg {
                    _ if known == Some(true) => {}
                    Expr::Reg { index, width: 64 } => {
                        if known.is_none()
                            && let Some(target) = target
                        {
                            taken.push((*index, target, at));
                        }
                        *arg = Expr::reg(*index, 32);
                    }
                    // An argument on the stack is a word there, whatever it holds.
                    Expr::Load { addr, .. } if place(addr, &places).is_some() => {
                        *arg = Expr::number(0);
                    }
                    _ => {}
                }
            }
        }
    }
    let mut stores = stack_store_demands(&ssa, &places, &FxHashSet::default());
    let demand = loop {
        let demand = demanded_bits(&ssa, &[], &stores);
        let read = stack_bytes_needed(&ssa, &places, &stores, &demand);
        let needed = stack_store_demands(&ssa, &places, &read);
        if needed == stores {
            break demand;
        }
        stores = needed;
    };
    let handed = handed(&ssa, &places, taken);
    let of = |value| demand.get(value).copied().unwrap_or(0);
    let entry = (ssa.entry.iter()).map(|(register, value)| (*register, of(*value)));
    Some(OwnDemands {
        entry: entry.collect(),
        handed,
    })
}

/// What `declared` tells of each argument of `stmt`, a format among them known by `constants`.
fn declared_needs(
    stmt: &Stmt,
    constants: &FxHashMap<RegisterIndex, u64>,
    declared: &dyn Fn(&Stmt, usize) -> Option<bool>,
) -> Vec<Option<bool>> {
    let count = stmt
        .call()
        .and_then(|call| call.args.as_ref())
        .map_or(0, Vec::len);
    if count == 0 {
        return Vec::new();
    }
    let mut stmt = stmt.clone();
    for operand in stmt.operands_mut() {
        if let Expr::Reg { index, .. } = operand
            && let Some(value) = constants.get(index)
        {
            *operand = Expr::number(*value);
        }
    }
    (0..count).map(|at| declared(&stmt, at)).collect()
}

/// The registers on entry that the values `taken` may be copies of.
fn handed(
    ssa: &Ssa,
    places: &StackPlaces,
    taken: Vec<(RegisterIndex, u64, usize)>,
) -> Vec<(RegisterIndex, u64, usize)> {
    if taken.is_empty() {
        return Vec::new();
    }
    let stmts = || ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let mut stored: FxHashMap<i64, Vec<RegisterIndex>> = FxHashMap::default();
    for stmt in stmts() {
        if let StmtKind::Store {
            addr,
            value: Expr::Reg { index, width: 64 },
            width: 8,
        } = &stmt.kind
            && let Some(Some(at)) = place(addr, places)
        {
            stored.entry(at).or_default().push(*index);
        }
    }
    let phis = ssa.phis.iter().flatten();
    let mut copies: FxHashMap<RegisterIndex, &[RegisterIndex]> =
        phis.map(|phi| (phi.value, &phi.args[..])).collect();
    for stmt in stmts() {
        let StmtKind::Assign { dest, value } = &stmt.kind else {
            continue;
        };
        let from = match value {
            Expr::Reg { index, width: 64 } => std::slice::from_ref(index),
            Expr::Load { addr, width: 8, .. }
                if let Some(Some(at)) = place(addr, places)
                    && let Some(stored) = stored.get(&at) =>
            {
                stored
            }
            _ => continue,
        };
        copies.insert(dest.index, from);
    }
    let entered: FxHashMap<RegisterIndex, RegisterIndex> = ssa
        .entry
        .iter()
        .map(|(register, value)| (*value, *register))
        .collect();
    let mut handed = Vec::new();
    for (value, target, at) in taken {
        let mut seen = FxHashSet::default();
        let mut pending = vec![value];
        while let Some(value) = pending.pop() {
            if seen.insert(value) {
                handed.extend(entered.get(&value).map(|register| (*register, target, at)));
                pending.extend(copies.get(&value).copied().into_iter().flatten());
            }
        }
    }
    handed
}

/// How far from the stack pointer on entry each value that is an address on the stack is,
/// where that is known.
type StackPlaces = FxHashMap<RegisterIndex, Option<i64>>;

fn place(address: &Expr, known: &StackPlaces) -> Option<Option<i64>> {
    match address {
        Expr::Reg { index, width: 64 } => known.get(index).copied(),
        Expr::Bin { op, lhs, rhs, .. } => {
            let base = place(lhs, known)?;
            let by = match (op, rhs.as_ref()) {
                (BinOp::Add, Expr::Const(by, _)) => Some(*by as i64),
                (BinOp::Sub, Expr::Const(by, _)) => Some((*by as i64).wrapping_neg()),
                _ => None,
            };
            Some(base.zip(by).map(|(base, by)| base.wrapping_add(by)))
        }
        _ => None,
    }
}

fn stack_places(ssa: &Ssa) -> StackPlaces {
    let sp = vlk_arch::arch::stack_pointer(ssa.ir.isa);
    let entry = ssa.entry.get(&sp).map(|value| (*value, Some(0)));
    let mut known: StackPlaces = entry.into_iter().collect();
    loop {
        let mut changed = false;
        let mut learn = |value, place: Option<i64>, known: &mut StackPlaces| {
            let before = known.get(&value).copied();
            let joined = before.map_or(place, |before| before.filter(|_| before == place));
            changed |= before != Some(joined);
            known.insert(value, joined);
        };
        for (block, phis) in ssa.ir.code.blocks.iter().zip(&ssa.phis) {
            for phi in phis {
                for arg in &phi.args {
                    if let Some(place) = known.get(arg).copied() {
                        learn(phi.value, place, &mut known);
                    }
                }
            }
            for stmt in &block.stmts {
                if let StmtKind::Assign { dest, value } = &stmt.kind
                    && dest.width == 64
                    && let Some(place) = place(value, &known)
                {
                    learn(dest.index, place, &mut known);
                }
            }
        }
        if !changed {
            return known;
        }
    }
}

/// The bytes on the stack that what is loaded from there is needed for, where `stores` are
/// needed of what is stored there and `demand` of each value.
fn stack_bytes_needed(
    ssa: &Ssa,
    places: &StackPlaces,
    stores: &FxHashMap<(usize, usize), u64>,
    demand: &RegisterMap<u64>,
) -> FxHashSet<i64> {
    let mut bytes = FxHashSet::default();
    let mut loads = |expr: &Expr, needed: u64| {
        let Expr::Load {
            addr,
            width,
            signed,
        } = expr
        else {
            return;
        };
        let Some(Some(start)) = place(addr, places) else {
            return;
        };
        let width = i64::from(*width);
        for byte in 0..width.min(8) {
            let above = needed >> (byte * 8);
            let extended = *signed && byte == width - 1;
            if above & 0xff != 0 || extended && above != 0 {
                let place = if ssa.ir.big_endian {
                    width - 1 - byte
                } else {
                    byte
                };
                bytes.insert(start.wrapping_add(place));
            }
        }
    };
    for (block, body) in ssa.ir.code.blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            let set = |register| demand.get(register).copied().unwrap_or(0);
            let needs = statement_demand(stmt, set).enumerate().map(|(at, needed)| {
                let stored = stores.get(&(block, position)).filter(|_| at == 1);
                stored.copied().unwrap_or(needed)
            });
            let mut pending: Vec<(&Expr, u64)> = stmt.operands().into_iter().zip(needs).collect();
            while let Some((expr, needed)) = pending.pop() {
                loads(expr, needed);
                let below = operand_demand(expr, needed);
                pending.extend(vlk_ir::ir::visit::children(expr).into_iter().zip(below));
            }
        }
    }
    bytes
}

/// The bits needed of each register stored whole on the stack where `bytes` are needed there.
fn stack_store_demands(
    ssa: &Ssa,
    places: &StackPlaces,
    bytes: &FxHashSet<i64>,
) -> FxHashMap<(usize, usize), u64> {
    let mut demands = FxHashMap::default();
    for (block, body) in ssa.ir.code.blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            let StmtKind::Store { addr, width: 8, .. } = &stmt.kind else {
                continue;
            };
            let Some(start) = place(addr, places) else {
                continue;
            };
            let needed =
                |byte: &i64| start.is_some_and(|start| bytes.contains(&start.wrapping_add(*byte)));
            let bits = (0..8)
                .filter(needed)
                .map(|byte| if ssa.ir.big_endian { 7 - byte } else { byte })
                .fold(0, |bits, byte| bits | 0xffu64 << (byte * 8));
            demands.insert((block, position), bits);
        }
    }
    demands
}
