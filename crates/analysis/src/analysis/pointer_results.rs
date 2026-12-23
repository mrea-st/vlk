//! How many values the callee of a call through a pointer returns, from what is read
//! after the call.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::{Call, CallOutput, Expr, FunctionIr, Stmt, StmtKind};

/// The place of what `output` holds among the integer results of the convention.
pub fn position(call: &Stmt, output: &CallOutput) -> Option<usize> {
    let StmtKind::Call(Call { convention, .. }) = &call.kind else {
        return None;
    };
    convention
        .integer_results()
        .iter()
        .position(|register| *register == output.register)
}

/// The number for each call, by its address and pointer: one that stands for several has no
/// address.
pub type Counts = FxHashMap<(Option<u64>, Option<Expr>), usize>;

fn key(call: &Stmt) -> Option<(Option<u64>, Option<Expr>)> {
    Some((call.origin(), call.call()?.through.clone()))
}

pub fn count(counts: &Counts, call: &Stmt) -> Option<usize> {
    counts.get(&key(call)?).copied()
}

/// The number for each call where it is more than one. A call keeps no
/// value in a result register, so the furthest one used after it tells.
pub fn counts(ir: &FunctionIr) -> Counts {
    let mut found = Counts::default();
    for (stmt, read) in read_after(ir) {
        // The values past the first are taken together: one read past a value nothing
        // reads is no result.
        let positions: FxHashSet<usize> = stmt
            .call_outputs()
            .iter()
            .filter(|output| read.contains(&output.dest.index))
            .filter_map(|output| position(stmt, output))
            .collect();
        let count = (1..)
            .find(|position| !positions.contains(position))
            .unwrap_or(1);
        if count > 1
            && let Some(key) = key(stmt)
        {
            let known = found.entry(key).or_default();
            *known = (*known).max(count);
        }
    }
    found
}

/// A later call's arguments count as read only where Go lists the callee's arguments:
/// elsewhere the number is itself an estimate.
fn read_after(ir: &FunctionIr) -> Vec<(&Stmt, FxHashSet<u16>)> {
    let through_pointer = |stmt: &Stmt| {
        matches!(&stmt.kind, StmtKind::Call(Call { target, through, convention, .. })
            if convention.several_results() && (through.is_some() || target.is_none()))
    };
    let mut found = Vec::new();
    if !ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(through_pointer)
    {
        return found;
    }
    let step = |stmt: &Stmt, live: &mut FxHashSet<u16>| {
        let (writes, mut reads) = vlk_ir::ir::visit::statement_registers(stmt);
        if let StmtKind::Call(Call {
            target,
            through,
            args,
            ..
        }) = &stmt.kind
        {
            reads.clear();
            if let Some(through) = through {
                vlk_ir::ir::visit::collect_reads(through, &mut reads);
            }
            if through.is_none()
                && target
                    .and_then(|target| ir.callee(target))
                    .is_some_and(|callee| callee.lists_arguments)
            {
                for value in args.iter().flatten() {
                    vlk_ir::ir::visit::collect_reads(value, &mut reads);
                }
            }
        }
        live.retain(|register| writes.binary_search(register).is_err());
        live.extend(reads);
    };
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let leaving = |entering: &[FxHashSet<u16>], index: usize, live: &mut FxHashSet<u16>| {
        for next in &cfg.successors[index] {
            live.extend(&entering[*next]);
        }
    };
    let entering = vlk_ir::ir::cfg::backward(&cfg, &FxHashSet::default(), |index, known, live| {
        leaving(known, index, live);
        for stmt in ir.blocks[index].stmts.iter().rev() {
            step(stmt, live);
        }
    });
    for (index, block) in ir.blocks.iter().enumerate() {
        let mut live = FxHashSet::default();
        leaving(&entering, index, &mut live);
        for stmt in block.stmts.iter().rev() {
            if through_pointer(stmt) {
                found.push((stmt, live.clone()));
            }
            step(stmt, &mut live);
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_types::types::{CallKind, Convention};

    #[test]
    fn calls_without_an_address_are_told_apart_by_their_pointer() {
        let through = |pointer: u16| Stmt {
            at: None,
            kind: StmtKind::Call(Call {
                through: Some(Expr::reg(pointer, 64)),
                outputs: vlk_ir::ir::fallback_call_outputs(Convention::GoAmd64, Isa::X86_64, None),
                ..Call::new(CallKind::Invoke, Convention::GoAmd64)
            }),
        };
        // rax and rbx are the first two result registers.
        let store = |register| Stmt::store(Expr::number(0x5000), Expr::reg(register, 64), 8);
        let (both, first) = (through(12), through(13));
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                both.clone(),
                store(0),
                store(3),
                first.clone(),
                store(0),
                Stmt::ret(Expr::number(0)),
            ],
        );
        let counts = counts(&ir);
        assert_eq!(count(&counts, &both), Some(2));
        assert_eq!(count(&counts, &first), None);
    }
}
