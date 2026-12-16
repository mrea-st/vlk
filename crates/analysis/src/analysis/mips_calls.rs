use rustc_hash::FxHashSet;

/// Compiled code reads an argument or temporary register after a call only where the
/// compiler knows the callee keeps it, which the callee's summary may not show.
pub(super) fn keep_registers_read_after_calls(blocks: &mut [vlk_ir::ir::Block]) {
    use vlk_ir::ir::Stmt;
    use vlk_types::types::{CallKind, Convention, Registers};
    // The argument and temporary registers, and at.
    let candidates: Registers = (2..=15).chain([24]).collect();
    let unknown = |stmt: &Stmt| {
        matches!(
            stmt,
            Stmt::Call {
                kind: CallKind::Invoke,
                convention: Convention::O32 | Convention::N64,
                ..
            }
        )
    };
    if !blocks.iter().flat_map(|block| &block.stmts).any(unknown) {
        return;
    }
    let reads = |stmt: &Stmt| -> Registers {
        if matches!(stmt, Stmt::Call { .. } | Stmt::Ret { .. }) {
            return Registers::default();
        }
        let mut read = FxHashSet::default();
        for operand in stmt.operands() {
            vlk_ir::ir::visit::collect_reads(operand, &mut read);
        }
        read.into_iter()
            .filter(|register| candidates.contains(*register))
            .collect()
    };
    let writes = |stmt: &Stmt| -> Registers {
        vlk_ir::ir::visit::statement_writes(stmt)
            .into_iter()
            .filter(|register| candidates.contains(*register))
            .collect()
    };
    let live_from = |block: &vlk_ir::ir::Block, position: usize, after: Registers| {
        let mut live = after;
        for stmt in block.stmts[position..].iter().rev() {
            live = live.difference(writes(stmt)).union(reads(stmt));
        }
        live
    };
    let successors: Vec<Vec<usize>> = (0..blocks.len())
        .map(|index| vlk_ir::ir::cfg::block_successors(blocks, index))
        .collect();
    // A call that keeps a register lets a read after it reach the calls
    // before it: once more for each call found to keep one.
    while {
        let mut entering = vec![Registers::default(); blocks.len()];
        loop {
            let mut changed = false;
            for index in (0..blocks.len()).rev() {
                let after = successors[index]
                    .iter()
                    .fold(Registers::default(), |all, next| all.union(entering[*next]));
                let live = live_from(&blocks[index], 0, after);
                if live != entering[index] {
                    entering[index] = live;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut found = false;
        for index in 0..blocks.len() {
            let after = successors[index]
                .iter()
                .fold(Registers::default(), |all, next| all.union(entering[*next]));
            for position in 0..blocks[index].stmts.len() {
                if !unknown(&blocks[index].stmts[position]) {
                    continue;
                }
                let kept = live_from(&blocks[index], position + 1, after);
                if kept.is_empty() {
                    continue;
                }
                if let Stmt::Call {
                    convention,
                    clobbers,
                    ..
                } = &mut blocks[index].stmts[position]
                {
                    let changed: Registers =
                        convention.clobbered_by(*clobbers).into_iter().collect();
                    if !changed.intersection(kept).is_empty() {
                        *clobbers = Some(changed.difference(kept));
                        found = true;
                    }
                }
            }
        }
        found
    } {}
}
