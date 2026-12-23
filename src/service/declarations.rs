use std::collections::BTreeSet;

use crate::analysis::Analysis;
use crate::ir::{Call, Expr, Stmt, StmtKind};
use crate::program::Program;

pub(crate) fn dependencies(program: &Program, root: &Analysis) -> BTreeSet<u64> {
    let image = program.image();
    if image.go_code(root.ir.addr) {
        return BTreeSet::new();
    }
    let mut targets = BTreeSet::from([root.ir.addr]);
    let mut operands: Vec<_> = root
        .ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(Stmt::operands)
        .collect();
    while let Some(value) = operands.pop() {
        operands.extend(crate::ir::visit::children(value));
        if let Expr::Const(address) = value
            && image.functions.contains_key(address)
        {
            targets.insert(*address);
        }
    }
    let mut callees = BTreeSet::new();
    for stmt in root.ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Call(Call {
            target: Some(target),
            through: None,
            ..
        }) = &stmt.kind
        {
            targets.insert(*target);
            callees.insert(*target);
        }
    }
    let mut addresses = BTreeSet::new();
    for target in targets {
        if image.go_code(target) {
            continue;
        }
        if crate::analysis::declarations::unknown_import(image, target) {
            addresses.extend(few_callers(program, target));
            continue;
        }
        if target != root.ir.addr
            && callees.contains(&target)
            && crate::analysis::summary::needs_parameter_analysis(program, target)
        {
            addresses.insert(target);
        }
        let summary = crate::analysis::summary::summary(program, target);
        if summary.arity.is_some_and(|count| count != 0)
            || summary.floats.is_some_and(|count| count != 0)
            || summary.stack != 0
            || !image.functions.contains_key(&target)
            || image.functions[&target]
                .sources
                .contains(&crate::loader::NameSource::Plt)
        {
            continue;
        }
        addresses.insert(target);
        addresses.extend(few_callers(program, target));
    }
    addresses
}

/// None when there are too many callers to analyse for one request: a declaration needs
/// all of them, and a function much of a large binary calls has thousands.
fn few_callers(program: &Program, target: u64) -> Vec<u64> {
    const MOST: usize = 16;
    let callers = crate::analysis::results::callers(program, target);
    if callers.len() > MOST {
        return Vec::new();
    }
    callers.to_vec()
}

#[cfg(test)]
mod tests;
