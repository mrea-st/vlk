//! Leaving SSA form names each value apart and connects them with copies, as
//! `v4 = v1; ... v1 = v4;` around a loop; variables whose lives do not overlap are joined.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::cfg::{Liveness, opaque};
use vlk_ir::ir::visit::{statement_registers, statement_writes};
use vlk_ir::ir::{Expr, FunctionIr, Stmt, StmtKind, VARIABLE_BASE};

use crate::passes::memory::Moves;

mod pointers;
pub(crate) use pointers::reuse_pointers;

#[derive(Clone, Copy)]
enum CoalesceMode {
    Analysis,
    Rendering,
}

pub fn coalesce_copies(ir: &mut FunctionIr) {
    crate::observer::checked(
        "passes::coalesce::coalesce_copies",
        ir,
        coalesce_copies_unchecked,
    )
}

fn coalesce_copies_unchecked(ir: &mut FunctionIr) {
    let _ = coalesce(ir, CoalesceMode::Analysis, None);
}

/// Joins renderer-created values without moving or removing statements, whose
/// positions still identify the structured nodes that came from them.
pub fn coalesce_render_copies(
    ir: &mut FunctionIr,
    types: &std::collections::BTreeMap<RegisterIndex, vlk_types::types::CType>,
) -> Option<Vec<Vec<bool>>> {
    if ir.code.blocks.iter().any(opaque) || !has_compatible_copy_candidate(ir, types) {
        return None;
    }
    let removable = coalesce(ir, CoalesceMode::Rendering, Some(types));
    removable
        .iter()
        .any(|block| block.iter().any(|remove| *remove))
        .then_some(removable)
}

fn has_compatible_copy_candidate(
    ir: &FunctionIr,
    types: &std::collections::BTreeMap<RegisterIndex, vlk_types::types::CType>,
) -> bool {
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
            continue;
        };
        if dest.index < VARIABLE_BASE {
            continue;
        }
        let source = match value {
            Expr::Reg { index, .. } => Some(*index),
            Expr::Bin {
                op: vlk_ir::ir::BinOp::And,
                lhs,
                rhs,
                ..
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (Expr::Reg { index, .. }, Expr::Const(..))
                | (Expr::Const(..), Expr::Reg { index, .. }) => Some(*index),
                _ => None,
            },
            _ => None,
        };
        let Some(source) = source else {
            continue;
        };
        if source < VARIABLE_BASE
            || source == dest.index
            || !types
                .get(&dest.index)
                .is_some_and(|ty| types.get(&source) == Some(ty))
        {
            continue;
        }
        return true;
    }
    false
}

fn coalesce(
    ir: &mut FunctionIr,
    mode: CoalesceMode,
    types: Option<&std::collections::BTreeMap<RegisterIndex, vlk_types::types::CType>>,
) -> Vec<Vec<bool>> {
    if ir.code.blocks.iter().any(opaque) {
        return no_copies(ir);
    }
    // How many low bits each variable's values can have: a read of fewer
    // bits of another variable holds the same value only when it covers
    // them all.
    let held = |stmt: &Stmt, width: u8| match &stmt.kind {
        StmtKind::Assign { value, .. } => {
            u32::from(width).min(64 - crate::ssa::ranges::of(value).hi.leading_zeros())
        }
        _ => u32::from(width),
    };
    let mut bits: FxHashMap<RegisterIndex, u32> = FxHashMap::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        for dest in vlk_ir::ir::visit::statement_destinations(stmt) {
            let most = bits.entry(dest.index).or_default();
            *most = (*most).max(held(stmt, dest.width));
        }
    }
    let same_value = |stmt: &Stmt| {
        let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
            return None;
        };
        let (index, read) = match value {
            Expr::Reg { index, width } => (*index, u32::from(*width)),
            Expr::Bin {
                op: vlk_ir::ir::BinOp::And,
                lhs,
                rhs,
                ..
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (Expr::Reg { index, width }, Expr::Const(mask, _))
                    if mask.wrapping_add(1) & mask == 0 =>
                {
                    (*index, u32::from(*width).min(mask.count_ones()))
                }
                _ => return None,
            },
            _ => return None,
        };
        (dest.index >= VARIABLE_BASE
            && index >= VARIABLE_BASE
            && index != dest.index
            && read.min(u32::from(dest.width)) >= bits.get(&index).copied().unwrap_or(64))
        .then_some((dest.index, index))
    };

    if matches!(mode, CoalesceMode::Analysis) {
        let moves = Moves::of(ir);
        let liveness = (!ir.code.landing_pads.is_empty()).then(|| Liveness::of(ir));
        for index in 0..ir.code.blocks.len() {
            let calls = 0..ir.code.blocks[index].stmts.len();
            let unwound = |register| {
                liveness
                    .as_ref()
                    .is_some_and(|liveness| liveness.unwound(index, calls.clone(), register))
            };
            sink_copied_definitions(ir, index, &same_value, &moves, &unwound);
        }
    }

    let (interferes, copies, entry) = interference(ir, &same_value);
    let same_type = |a: RegisterIndex, b: RegisterIndex| {
        types.is_none_or(|types| types.get(&a).is_some_and(|ty| types.get(&b) == Some(ty)))
    };

    let mut groups = Groups::new(interferes, entry);
    let mut joined = false;
    for (dest, source) in copies {
        if same_type(dest, source) {
            joined |= groups.join(dest, source);
        }
    }
    // Values a register held one after another, of one width, are one
    // variable too where their lives do not overlap, as the register is
    // in the machine code: a counter reused for a second loop.
    let mut addresses = FxHashSet::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Store { addr, .. } = &stmt.kind {
            vlk_ir::ir::visit::collect_reads(addr, &mut addresses);
        }
        for operand in stmt.operands() {
            address_reads(operand, &mut addresses);
        }
    }
    // Only plain values: one that takes part in an address, as a base or
    // an index, would give its pointer type to the other's values.
    if matches!(mode, CoalesceMode::Analysis) {
        let mut kinds: FxHashMap<(RegisterIndex, bool), Vec<RegisterIndex>> = FxHashMap::default();
        for (variable, register) in &ir.code.variable_registers {
            if !bits.contains_key(variable) || addresses.contains(variable) {
                continue;
            }
            let wide = bits[variable] > 32;
            kinds.entry((*register, wide)).or_default().push(*variable);
        }
        let mut kinds: Vec<Vec<RegisterIndex>> = kinds.into_values().collect();
        kinds.sort();
        // None of these groups is joined below.
        let addressed: FxHashSet<RegisterIndex> =
            (addresses.iter().map(|variable| groups.find(*variable))).collect();
        for kind in kinds {
            let mut heads: Vec<RegisterIndex> = Vec::new();
            for variable in kind {
                let head = groups.find(variable);
                if addressed.contains(&head) {
                    continue;
                }
                let earlier = heads.iter().position(|other| groups.join(*other, head));
                match earlier {
                    Some(at) => {
                        joined = true;
                        heads[at] = groups.find(head);
                    }
                    None if heads.contains(&head) => {}
                    None => heads.push(head),
                }
            }
        }
    }
    if !joined {
        return no_copies(ir);
    }
    let renamed: FxHashMap<RegisterIndex, RegisterIndex> = groups
        .leader
        .keys()
        .map(|variable| (*variable, groups.find(*variable)))
        .collect();
    let class = |variable: RegisterIndex| renamed.get(&variable).copied().unwrap_or(variable);
    let removable: Vec<Vec<bool>> = ir
        .code
        .blocks
        .iter()
        .map(|block| {
            block
                .stmts
                .iter()
                .map(|stmt| {
                    same_value(stmt).is_some_and(|(dest, source)| class(dest) == class(source))
                })
                .collect()
        })
        .collect();
    if matches!(mode, CoalesceMode::Analysis) {
        // An integer type given to one of the joined variables stays where it holds what
        // the others are set to.
        let mut widest: FxHashMap<RegisterIndex, u32> = FxHashMap::default();
        for (stmt, removed) in ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .zip(removable.iter().flatten())
        {
            if *removed {
                continue;
            }
            let extended = match &stmt.kind {
                StmtKind::Assign { value, .. } => crate::types::value_width::sign_bits(value),
                _ => None,
            };
            for dest in vlk_ir::ir::visit::statement_destinations(stmt) {
                let given = ir
                    .types
                    .value_types
                    .get(&dest.index)
                    .and_then(|ty| ty.integer());
                let needed = given
                    .map(|(bits, _)| bits)
                    .or(extended)
                    .unwrap_or_else(|| held(stmt, dest.width));
                let most = widest.entry(class(dest.index)).or_default();
                *most = (*most).max(needed);
            }
        }
        ir.types.value_types.retain(|variable, ty| {
            ty.integer().is_none_or(|(bits, _)| {
                widest
                    .get(&class(*variable))
                    .is_none_or(|needed| *needed <= bits)
            })
        });
    }
    for (index, block) in ir.code.blocks.iter_mut().enumerate() {
        if matches!(mode, CoalesceMode::Analysis) {
            let mut at = 0;
            block.stmts.retain(|_| {
                let keep = !removable[index][at];
                at += 1;
                keep
            });
        }
        for stmt in &mut block.stmts {
            rename(stmt, &renamed);
        }
    }
    removable
}

fn no_copies(ir: &FunctionIr) -> Vec<Vec<bool>> {
    ir.code
        .blocks
        .iter()
        .map(|block| vec![false; block.stmts.len()])
        .collect()
}

type Interference = FxHashMap<RegisterIndex, FxHashSet<RegisterIndex>>;

fn interference(
    ir: &FunctionIr,
    same_value: &impl Fn(&Stmt) -> Option<(RegisterIndex, RegisterIndex)>,
) -> (
    Interference,
    Vec<(RegisterIndex, RegisterIndex)>,
    FxHashSet<RegisterIndex>,
) {
    let liveness = Liveness::of(ir);
    let mut interferes: Interference = FxHashMap::default();
    let mut copies = Vec::new();
    for (index, block) in ir.code.blocks.iter().enumerate() {
        let mut live = liveness.at_end(index);
        for (position, stmt) in block.stmts.iter().enumerate().rev() {
            let writes = statement_writes(stmt);
            let copy = same_value(stmt);
            if let Some(copy) = copy {
                copies.push(copy);
            }
            for written in writes.iter().filter(|written| *written >= VARIABLE_BASE) {
                for other in live.registers().filter(|other| *other >= VARIABLE_BASE) {
                    if other != written && copy.is_none_or(|(_, source)| source != other) {
                        interferes.entry(written).or_default().insert(other);
                        interferes.entry(other).or_default().insert(written);
                    }
                }
            }
            live.before(position, stmt);
        }
    }
    let entry = if ir.code.blocks.is_empty() {
        FxHashSet::default()
    } else {
        liveness.entering(0).collect()
    };
    (interferes, copies, entry)
}

/// Variables that are to be one.
struct Groups {
    /// What each variable that is not its group's first is renamed to.
    leader: FxHashMap<RegisterIndex, RegisterIndex>,
    members: FxHashMap<RegisterIndex, Vec<RegisterIndex>>,
    /// What the members of each group interfere with, by the group's first.
    interferes: Interference,
    /// The first of each group that holds what the caller left.
    entry: FxHashSet<RegisterIndex>,
}

impl Groups {
    /// Each variable alone. `entry` holds what the caller left.
    fn new(interferes: Interference, entry: FxHashSet<RegisterIndex>) -> Self {
        Self {
            leader: FxHashMap::default(),
            members: FxHashMap::default(),
            interferes,
            entry,
        }
    }

    /// The variables of the group `leader` leads.
    fn group<'a>(&'a self, leader: &'a RegisterIndex) -> &'a [RegisterIndex] {
        self.members
            .get(leader)
            .map_or(std::slice::from_ref(leader), Vec::as_slice)
    }

    fn find(&self, variable: RegisterIndex) -> RegisterIndex {
        self.leader.get(&variable).copied().unwrap_or(variable)
    }

    /// Joins the groups of `a` and `b` unless a member of one interferes
    /// with a member of the other, or both hold what the caller left.
    fn join(&mut self, a: RegisterIndex, b: RegisterIndex) -> bool {
        let (a, b) = (self.find(a), self.find(b));
        if a == b || self.entry.contains(&a) && self.entry.contains(&b) {
            return false;
        }
        let (few, many) = if self.group(&a).len() < self.group(&b).len() {
            (a, b)
        } else {
            (b, a)
        };
        if let Some(others) = self.interferes.get(&many)
            && self.group(&few).iter().any(|one| others.contains(one))
        {
            return false;
        }
        let (keep, drop) = if a < b { (a, b) } else { (b, a) };
        let dropped = self.members.remove(&drop).unwrap_or_else(|| vec![drop]);
        self.leader
            .extend(dropped.iter().map(|member| (*member, keep)));
        self.members
            .entry(keep)
            .or_insert_with(|| vec![keep])
            .extend(dropped);
        if let Some(mut less) = self.interferes.remove(&drop) {
            let all = self.interferes.entry(keep).or_default();
            if all.len() < less.len() {
                std::mem::swap(all, &mut less);
            }
            all.extend(less);
        }
        if self.entry.remove(&drop) {
            self.entry.insert(keep);
        }
        true
    }
}

fn address_reads(expr: &Expr, out: &mut FxHashSet<RegisterIndex>) {
    if let Expr::Load { addr, .. } = expr {
        vlk_ir::ir::visit::collect_reads(addr, out);
    }
    for child in vlk_ir::ir::visit::children(expr) {
        address_reads(child, out);
    }
}

/// A loop computes its next value early, as `v4 = v4 >> 4; v5 = v1 & 0xf; ... v1 = v4;`,
/// so old and new overlap; moved just before the copy they can be one variable.
fn sink_copied_definitions(
    ir: &mut FunctionIr,
    block: usize,
    same_value: &impl Fn(&Stmt) -> Option<(RegisterIndex, RegisterIndex)>,
    moves: &Moves,
    unwound: &impl Fn(RegisterIndex) -> bool,
) {
    let mut copy = 0;
    while copy < ir.code.blocks[block].stmts.len() {
        let stmts = &ir.code.blocks[block].stmts;
        let Some((_, source)) = same_value(&stmts[copy]) else {
            copy += 1;
            continue;
        };
        let defines = |stmt: &Stmt| vlk_ir::ir::visit::statement_writes_register(stmt, source);
        let Some(definition) = stmts[..copy].iter().rposition(defines) else {
            copy += 1;
            continue;
        };
        let StmtKind::Assign { value, .. } = &stmts[definition].kind else {
            copy += 1;
            continue;
        };
        let mut reads = FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(value, &mut reads);
        let kept = unwound(source);
        let movable = stmts[definition + 1..copy].iter().all(|stmt| {
            let (writes, read) = statement_registers(stmt);
            !read.contains(&source)
                && writes.iter().all(|register| !reads.contains(&register))
                && !(kept && matches!(&stmt.kind, StmtKind::Call(_) | StmtKind::Unsupported { .. }))
                && moves.past(value, stmt)
        });
        if movable && definition + 1 < copy {
            let stmts = &mut ir.code.blocks[block].stmts;
            let moved = stmts.remove(definition);
            stmts.insert(copy - 1, moved);
        }
        copy += 1;
    }
}

pub fn rename(stmt: &mut Stmt, renamed: &FxHashMap<RegisterIndex, RegisterIndex>) {
    for dest in vlk_ir::ir::visit::statement_destinations_mut(stmt) {
        if let Some(joined) = renamed.get(&dest.index) {
            dest.index = *joined;
        }
    }
    for expr in stmt.operands_mut() {
        vlk_ir::ir::visit::rename_registers(expr, renamed);
    }
}

#[cfg(test)]
mod tests;
