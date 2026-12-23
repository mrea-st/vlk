use rustc_hash::FxHashSet;

/// Compiled code reads an argument or temporary register after a call only where the
/// compiler knows the callee keeps it, which the callee's summary may not show.
pub(super) fn keep_registers_read_after_calls(blocks: &mut [vlk_ir::ir::Block]) {
    use vlk_ir::ir::{Call, Stmt, StmtKind};
    use vlk_types::types::{CallKind, Convention, Registers};
    let candidates: Registers = Convention::N64
        .clobbered()
        .iter()
        .copied()
        .filter(|register| {
            *register < vlk_arch::arch::mips64::RA
                && !Convention::N64.integer_results().contains(register)
        })
        .collect();
    let unknown = |stmt: &Stmt| {
        matches!(
            &stmt.kind,
            StmtKind::Call(Call {
                kind: CallKind::Invoke,
                convention: Convention::O32 | Convention::N64,
                ..
            })
        )
    };
    if !blocks.iter().flat_map(|block| &block.stmts).any(unknown) {
        return;
    }
    let reads = |stmt: &Stmt| -> Registers {
        if matches!(&stmt.kind, StmtKind::Call(_) | StmtKind::Ret { .. }) {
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
    let cfg = vlk_ir::ir::cfg::Cfg::normal(blocks);
    // A call that keeps a register lets a read after it reach the calls
    // before it: once more for each call found to keep one.
    while {
        // What each block reads before writing it, and what it writes.
        let (reading, writing): (Vec<Registers>, Vec<Registers>) = blocks
            .iter()
            .map(|block| {
                block.stmts.iter().rev().fold(
                    (Registers::default(), Registers::default()),
                    |(read, written), stmt| {
                        (
                            read.difference(writes(stmt)).union(reads(stmt)),
                            written.union(writes(stmt)),
                        )
                    },
                )
            })
            .collect();
        let leaving = |index: usize, entering: &[Registers]| {
            cfg.successors[index]
                .iter()
                .fold(Registers::default(), |all, next| all.union(entering[*next]))
        };
        let entering =
            vlk_ir::ir::cfg::backward(&cfg, &Registers::default(), |index, entering, live| {
                *live = reading[index].union(leaving(index, entering).difference(writing[index]));
            });
        let mut found = false;
        for (index, block) in blocks.iter_mut().enumerate() {
            let mut live = leaving(index, &entering);
            for stmt in block.stmts.iter_mut().rev() {
                // What the statement does as it was, before a change here.
                let (written, read) = (writes(stmt), reads(stmt));
                if unknown(stmt)
                    && !live.is_empty()
                    && let StmtKind::Call(Call {
                        convention,
                        clobbers,
                        ..
                    }) = &mut stmt.kind
                {
                    let changed: Registers =
                        convention.clobbered_by(*clobbers).into_iter().collect();
                    if !changed.intersection(live).is_empty() {
                        *clobbers = Some(changed.difference(live));
                        found = true;
                    }
                }
                live = live.difference(written).union(read);
            }
        }
        found
    } {}
}
