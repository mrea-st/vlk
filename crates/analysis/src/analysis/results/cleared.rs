//! Registers a function clears right before it returns, as a compiler option has every function
//! do with those it used, so that nothing of its own is left in them.

use std::borrow::Cow;

use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{Block, Expr, Operation, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_types::types::{Convention, Registers};

/// `blocks` for a look at what they return: the [`cleared`] registers hold nothing.
pub(crate) fn without_clearing<'a>(
    image: &Image,
    addr: u64,
    convention: Convention,
    blocks: &'a [Block],
) -> Cow<'a, [Block]> {
    let (cleared, _) = cleared(image, addr, convention, blocks);
    if cleared.is_empty() {
        return Cow::Borrowed(blocks);
    }
    let mut blocks = blocks.to_vec();
    for block in &mut blocks {
        let mut clears = zeros(block);
        clears.retain(|zero| cleared.contains(zero.register));
        for zero in clears {
            if let StmtKind::Assign { value, .. } = &mut block.stmts[zero.at].kind {
                *value = Expr::apply(Operation::Undefined, Vec::new());
            }
        }
    }
    Cow::Owned(blocks)
}

/// Whether the zero every return of `blocks` leaves in the first integer result register may be
/// there only because the function clears its registers.
pub(crate) fn clears_first(
    image: &Image,
    addr: u64,
    convention: Convention,
    blocks: &[Block],
) -> bool {
    cleared(image, addr, convention, blocks).1
}

/// Whether `block` returns with more than what a call right before that left, as a jump to
/// another function does.
fn returns(block: &Block) -> bool {
    let mut last = block.stmts.iter().rev();
    let ends = |stmt: &Stmt| matches!(stmt.kind, StmtKind::Ret { .. });
    last.next().is_some_and(ends) && last.next().is_none_or(|stmt| stmt.call().is_none())
}

/// A register a block returns with a zero in that it does not read again.
struct Zero {
    register: RegisterIndex,
    at: usize,
    /// Whether nothing but others like it stands between it and the return.
    last: bool,
}

fn zeros(block: &Block) -> Vec<Zero> {
    let mut found = Vec::new();
    if !returns(block) {
        return found;
    }
    let mut used = Registers::default();
    let mut last = true;
    let before = &block.stmts[..block.stmts.len() - 1];
    for (at, stmt) in before.iter().enumerate().rev() {
        match &stmt.kind {
            StmtKind::Call(_) => break,
            StmtKind::Assign {
                dest,
                value: Expr::Const(0, _),
                ..
            } => {
                let register = dest.index;
                if !used.contains(register) {
                    found.push(Zero { register, at, last });
                }
                used.insert(register);
            }
            _ => {
                last = false;
                vlk_ir::ir::visit::for_each_read(stmt, |register| used.insert(register));
                vlk_ir::ir::visit::for_each_write(stmt, |register| used.insert(register));
            }
        }
    }
    found
}

/// The result registers that every return leaves cleared, where each clears one as well that no
/// result comes back in: nothing else would set that. Nor would a function that makes an integer
/// for nothing but its return set the first float one. A zero in the first integer one may be
/// the result, unless float registers are cleared but not the first of them, which then has it:
/// it is not among them, and whether it is cleared is given beside them.
fn cleared(
    image: &Image,
    addr: u64,
    convention: Convention,
    blocks: &[Block],
) -> (Registers, bool) {
    let isa = image.isa;
    let none = Registers::default();
    let integers = convention.integer_results();
    let floats = convention.float_results();
    if convention.go_registers() || convention.go_assembly() {
        return (none, false);
    }
    let mut cleared: Option<Registers> = None;
    for block in blocks.iter().filter(|block| returns(block)) {
        let mut here = none;
        // The compiler orders what clears a register among other instructions, but `return 0.0`
        // and the zero of a pair stand there as well.
        let result = |register| integers.contains(&register) || floats.first() == Some(&register);
        for zero in zeros(block) {
            if zero.last || !result(zero.register) {
                here.insert(zero.register);
            }
        }
        cleared = Some(cleared.map_or(here, |cleared| cleared.intersection(here)));
    }
    let Some(cleared) = cleared else {
        return (none, false);
    };
    let low = |register| vlk_arch::arch::vector_half(isa, register) == Some(false);
    let high = |register| vlk_arch::arch::vector_half(isa, register) == Some(true);
    let scratch = convention.clobbered();
    let shows = |register: RegisterIndex| {
        scratch.contains(register)
            && !high(register)
            && !integers.contains(&register)
            && !floats.contains(&register)
    };
    let beside_result = || {
        (floats.first()).is_some_and(|first| cleared.contains(*first))
            && (integers.first()).is_some_and(|first| !cleared.contains(*first))
            && crate::analysis::float_result::makes_integer(image, addr, blocks)
    };
    if !cleared.iter().any(shows) && !beside_result() {
        return (none, false);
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
    (results, first.is_some_and(|first| cleared.contains(*first)))
}
