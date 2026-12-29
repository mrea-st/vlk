//! Registers a function clears right before it returns, as a compiler option has every function
//! do with those it used, so that nothing of its own is left in them.

use std::borrow::Cow;

use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Expr, Operation, Stmt, StmtKind};
use vlk_types::types::{Convention, Registers};

/// `blocks` for a look at what they return: the [`cleared`] registers hold nothing.
pub(crate) fn without_clearing(
    isa: Isa,
    convention: Convention,
    blocks: &[Block],
) -> Cow<'_, [Block]> {
    let cleared = cleared(isa, convention, blocks);
    if cleared.is_empty() {
        return Cow::Borrowed(blocks);
    }
    let mut blocks = blocks.to_vec();
    for block in &mut blocks {
        let clears = run(block).filter(|(dest, _)| cleared.contains(*dest));
        let clears: Vec<usize> = clears.map(|(_, at)| at).collect();
        for at in clears {
            if let StmtKind::Assign { value, .. } = &mut block.stmts[at].kind {
                *value = Expr::apply(Operation::Undefined, Vec::new());
            }
        }
    }
    Cow::Owned(blocks)
}

/// Whether `block` returns with more than what a call right before that left, as a jump to
/// another function does.
fn returns(block: &Block) -> bool {
    let mut last = block.stmts.iter().rev();
    let ends = |stmt: &Stmt| matches!(stmt.kind, StmtKind::Ret { .. });
    last.next().is_some_and(ends) && last.next().is_none_or(|stmt| stmt.call().is_none())
}

/// The registers set to zero right before `block` returns, each with the place of that.
fn run(block: &Block) -> impl Iterator<Item = (RegisterIndex, usize)> + '_ {
    let end = if returns(block) {
        block.stmts.len() - 1
    } else {
        0
    };
    let before = block.stmts[..end].iter().enumerate().rev();
    before.map_while(|(at, stmt)| match &stmt.kind {
        StmtKind::Assign {
            dest,
            value: Expr::Const(0, _),
            ..
        } => Some((dest.index, at)),
        _ => None,
    })
}

/// The result registers that every return leaves cleared, where each clears one as well that no
/// result comes back in: nothing else would set that. A zero in the first integer one may be
/// the result, unless float registers are cleared but not the first of them, which then has it.
pub(crate) fn cleared(isa: Isa, convention: Convention, blocks: &[Block]) -> Registers {
    let none = Registers::default();
    let integers = convention.integer_results();
    let floats = convention.float_results();
    if convention.go_registers() || convention.go_assembly() {
        return none;
    }
    let mut cleared: Option<Registers> = None;
    for block in blocks.iter().filter(|block| returns(block)) {
        let mut here = none;
        for (register, _) in run(block) {
            here.insert(register);
        }
        cleared = Some(cleared.map_or(here, |cleared| cleared.intersection(here)));
    }
    let Some(cleared) = cleared else { return none };
    let low = |register| vlk_arch::arch::vector_half(isa, register) == Some(false);
    let high = |register| vlk_arch::arch::vector_half(isa, register) == Some(true);
    let scratch = convention.clobbered();
    let shows = |register: RegisterIndex| {
        scratch.contains(register)
            && !high(register)
            && !integers.contains(&register)
            && !floats.contains(&register)
    };
    if !cleared.iter().any(shows) {
        return none;
    }
    let written = |register: RegisterIndex| {
        let mut stmts = blocks.iter().flat_map(|block| &block.stmts);
        stmts.any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register))
    };
    let float = cleared.iter().any(low)
        && (floats.first()).is_some_and(|first| !cleared.contains(*first) && written(*first));
    let first = integers.first().filter(|_| !float);
    let mut results = none;
    for register in integers.iter().chain(floats) {
        if cleared.contains(*register) && Some(register) != first {
            results.insert(*register);
        }
    }
    results
}
