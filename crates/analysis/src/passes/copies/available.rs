use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::cfg::{self, Cfg, Forward, Place, common, forward};
use vlk_ir::ir::{Expr, FunctionIr, Stmt, StmtKind, VARIABLE_BASE, visit};
use vlk_types::types::CType;

pub fn redundant_copy_renames(ir: &FunctionIr) -> Option<FxHashMap<RegisterIndex, RegisterIndex>> {
    if ir.code.blocks.is_empty()
        || !ir.code.landing_pads.is_empty()
        || ir.code.blocks.iter().any(vlk_ir::ir::cfg::opaque)
    {
        return None;
    }
    let copied = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Assign {
            dest,
            value: Expr::Reg { index, width: 64 },
        } if dest.width == 64 && dest.index >= VARIABLE_BASE && dest.index != *index => {
            Some((dest.index, *index))
        }
        _ => None,
    };
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    if !stmts.any(|stmt| copied(stmt).is_some()) {
        return None;
    }
    let types = crate::types::variables::types(ir);
    let mut copies = FxHashMap::default();
    let mut excluded = FxHashSet::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let (writes, reads) = visit::statement_registers(stmt);
        let copy = copied(stmt).filter(|(dest, source)| {
            let source = types.get(source);
            source == types.get(dest)
                && source.is_some_and(|ty| matches!(ty, CType::Int { .. } | CType::Pointer(_)))
        });
        for written in writes {
            if let Some((dest, source)) = copy
                && dest == written
            {
                if copies.insert(dest, source).is_some_and(|old| old != source) {
                    excluded.insert(dest);
                }
            } else {
                excluded.insert(written);
            }
        }
        excluded.extend(stmt.unnamed_call_reads());
        if matches!(&stmt.kind, StmtKind::Call(_)) {
            excluded.extend(reads);
        }
        excluded.extend(
            stmt.preserved_output_sources()
                .iter()
                .map(|(_, source)| *source),
        );
    }
    copies.retain(|dest, _| !excluded.contains(dest));
    if copies.is_empty() {
        return None;
    }
    let mut available = Available { copies: &copies };
    let entries = forward(
        &mut available,
        &ir.code.blocks,
        &Cfg::of(ir),
        [(0, FxHashSet::default())],
    );
    let mut invalid: FxHashSet<RegisterIndex> = FxHashSet::default();
    cfg::visit(
        &mut available,
        &ir.code.blocks,
        &entries,
        |available, _, stmt| {
            visit::for_each_read(stmt, |register| {
                if copies.contains_key(&register) && !available.contains(&register) {
                    invalid.insert(register);
                }
            });
        },
    );
    // Unreachable code can have an entry outside the modeled graph.
    let mut disconnected: FxHashSet<RegisterIndex> = FxHashSet::default();
    for (block, _) in ir
        .code
        .blocks
        .iter()
        .zip(&entries)
        .filter(|(_, entry)| entry.is_none())
    {
        for stmt in &block.stmts {
            let (writes, reads) = visit::statement_registers(stmt);
            disconnected.extend(writes);
            disconnected.extend(reads);
        }
    }
    copies.retain(|dest, source| {
        !invalid.contains(dest) && !disconnected.contains(dest) && !disconnected.contains(source)
    });
    if copies.is_empty() {
        return None;
    }
    // Keep dependent copies: removing them together could introduce source reads
    // after the source's own copy stopped being available.
    let destinations: FxHashSet<RegisterIndex> = copies.keys().copied().collect();
    copies.retain(|_, source| !destinations.contains(source));
    (!copies.is_empty()).then_some(copies)
}

/// The copies whose source and destination hold the same value.
struct Available<'a> {
    copies: &'a FxHashMap<RegisterIndex, RegisterIndex>,
}

impl Forward for Available<'_> {
    type State = FxHashSet<RegisterIndex>;

    fn step(&mut self, available: &mut FxHashSet<RegisterIndex>, _: Place, stmt: &Stmt) {
        visit::for_each_write(stmt, |written| {
            available.retain(|dest| *dest != written && self.copies[dest] != written);
        });
        if let StmtKind::Assign {
            dest,
            value: Expr::Reg { index, width: 64 },
        } = &stmt.kind
            && dest.width == 64
            && self.copies.get(&dest.index) == Some(index)
        {
            available.insert(dest.index);
        }
    }

    fn join(
        &self,
        available: &mut FxHashSet<RegisterIndex>,
        other: &FxHashSet<RegisterIndex>,
        _: usize,
    ) -> bool {
        common(available, other)
    }
}

#[cfg(test)]
mod tests;
