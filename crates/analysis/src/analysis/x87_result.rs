//! What a function without a declaration returns on the x87 stack. The lifter
//! returns what is there where the stack holds one value at every return; this
//! finds the float it was widened from, or that its callers make of it.

use vlk_arch::arch::x86::{X87_RESULT, st};
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Expr, Operation, Stmt};
use vlk_program::program::Program;
use vlk_types::types::{CallKind, Precision};

use crate::lift;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum X87Result {
    Float(Precision),
    /// A `long double`, which holds every value there exactly.
    Extended,
}

/// The bytes of a `long double` that hold its value, as a summary counts the
/// float a function returns.
pub(super) const EXTENDED_BYTES: u8 = 10;

impl X87Result {
    pub(super) fn bytes(self) -> u8 {
        match self {
            Self::Float(precision) => precision.bits() / 8,
            Self::Extended => EXTENDED_BYTES,
        }
    }
}

/// Whether the lifter returned what the x87 stack holds.
pub(super) fn returns_extended(value: &Expr) -> bool {
    matches!(
        value,
        Expr::Apply {
            op: Operation::LongDouble(_),
            ..
        }
    )
}

pub(super) fn x87_result(program: &Program, addr: u64, blocks: &[Block]) -> Option<X87Result> {
    let isa = program.image.isa;
    if !matches!(isa, Isa::I386 | Isa::X86_64) {
        return None;
    }
    let mut returned: Option<[bool; 2]> = None;
    let mut held = None;
    let mut left = None;
    for (index, block) in blocks.iter().enumerate() {
        let [before @ .., Stmt::Ret { value, .. }] = block.stmts.as_slice() else {
            continue;
        };
        let precisions = if returns_extended(value)
            || left.get_or_insert_with(|| left_by_calls(blocks))[index]
        {
            held.get_or_insert_with(|| crate::passes::x87::top_at_ends(blocks, isa))[index]
        } else {
            // The callee's result is the function's own.
            let call = before.iter().rev().find(|stmt| {
                matches!(
                    stmt,
                    Stmt::Call {
                        kind: CallKind::Tail,
                        ..
                    }
                )
            })?;
            let output = call
                .call_outputs()
                .iter()
                .find(|output| output.register == X87_RESULT)?;
            [output.dest.width == 32, output.dest.width == 64]
        };
        returned = Some(match returned {
            None => precisions,
            Some(others) => std::array::from_fn(|index| others[index] && precisions[index]),
        });
    }
    let returned = returned?;
    Some(match returned {
        // x86-64 returns a float in xmm0.
        _ if isa == Isa::X86_64 => X87Result::Extended,
        [_, true] => X87Result::Float(Precision::Double),
        [true, false] => X87Result::Float(Precision::Single),
        [false, false] => {
            taken_by_callers(program, addr).map_or(X87Result::Extended, X87Result::Float)
        }
    })
}

/// For each block, whether its end finds on the stack the float a call left there,
/// which nothing took: a function returns with the stack empty but for its result.
fn left_by_calls(blocks: &[Block]) -> Vec<bool> {
    let left_after = |mut left: bool, block: &Block| {
        let mut stmts = block.stmts.iter();
        while let Some(stmt) = stmts.next() {
            if !matches!(
                stmt,
                Stmt::Call {
                    kind: CallKind::Tail,
                    ..
                }
            ) && stmt
                .call_outputs()
                .iter()
                .any(|output| output.register == X87_RESULT)
            {
                // The two statements that put it there.
                stmts.nth(1);
                left = true;
                continue;
            }
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                left &= !(st(0, false)..X87_RESULT).contains(&register);
            });
        }
        left
    };
    let successors = vlk_ir::ir::cfg::block_successors(blocks);
    let mut entries: Vec<Option<bool>> = vec![None; blocks.len()];
    let mut work = Vec::new();
    if !blocks.is_empty() {
        entries[0] = Some(false);
        work.push(0);
    }
    while let Some(index) = work.pop() {
        let left = left_after(entries[index] == Some(true), &blocks[index]);
        for &next in &successors[index] {
            let joined = entries[next].unwrap_or(true) && left;
            if entries[next] != Some(joined) {
                entries[next] = Some(joined);
                work.push(next);
            }
        }
    }
    blocks
        .iter()
        .zip(entries)
        .map(|(block, entry)| entry.is_some_and(|left| left_after(left, block)))
        .collect()
}

/// The precision every caller that takes the result of `addr` off the x87 stack
/// rounds it to at once. The parts of the value past it are then no one's.
pub(super) fn taken_by_callers(program: &Program, addr: u64) -> Option<Precision> {
    if program.image.isa != Isa::I386 {
        return None;
    }
    let mut found = None;
    for &caller in super::results::callers(program, addr).iter() {
        let blocks = super::results::body(program, caller)?;
        for block in blocks.iter() {
            for (position, stmt) in block.stmts.iter().enumerate() {
                if !matches!(stmt, Stmt::Call { target: Some(target), .. } if *target == addr) {
                    continue;
                }
                match taken(&block.stmts[position + 1..]) {
                    Taken::Dropped => {}
                    Taken::Rounded(precision) if found.is_none_or(|known| known == precision) => {
                        found = Some(precision);
                    }
                    Taken::Rounded(_) | Taken::Otherwise => return None,
                }
            }
        }
    }
    found
}

enum Taken {
    Dropped,
    Rounded(Precision),
    Otherwise,
}

/// What the statements after a call make of the value it left on the stack.
fn taken(after: &[Stmt]) -> Taken {
    let top = [st(0, false), st(0, true)];
    let mut left = false;
    let mut rounded = None;
    for stmt in after {
        if lift::x87_unknown_result(stmt) && !left {
            left = true;
            continue;
        }
        let mut reads = rustc_hash::FxHashSet::default();
        vlk_ir::ir::visit::collect_statement_reads(stmt, &mut reads);
        if top.iter().any(|register| reads.contains(register)) {
            let Stmt::Store {
                value:
                    Expr::Apply {
                        op: Operation::RoundExtended(precision),
                        args,
                    },
                ..
            } = stmt
            else {
                return Taken::Otherwise;
            };
            let whole = matches!(args.as_slice(), [Expr::Reg { index: low, .. }, Expr::Reg { index: high, .. }]
                if [*low, *high] == top);
            if !whole || rounded.is_some_and(|known| known != *precision) {
                return Taken::Otherwise;
            }
            rounded = Some(*precision);
        }
        if vlk_ir::ir::visit::statement_writes_register(stmt, top[0]) {
            return match rounded {
                _ if !left || matches!(stmt, Stmt::Unsupported { .. }) => Taken::Otherwise,
                Some(precision) => Taken::Rounded(precision),
                None => Taken::Dropped,
            };
        }
    }
    // The value may still be there where the block ends.
    if left {
        Taken::Otherwise
    } else {
        Taken::Dropped
    }
}
