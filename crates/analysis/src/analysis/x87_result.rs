//! What a function without a declaration returns on the x87 stack. The lifter
//! returns what is there where the stack holds one value at every return; this
//! finds the float it was widened from, or that its callers make of it.

use rustc_hash::FxHashSet;
use vlk_arch::arch::x86::{X87_RESULT, st};
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Call, Expr, Operation, Stmt, StmtKind};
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
pub(crate) const EXTENDED_BYTES: u8 = 10;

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
            op: Operation::LongDouble,
            ..
        }
    )
}

pub(super) fn x87_result(program: &Program, addr: u64, blocks: &[Block]) -> Option<X87Result> {
    let isa = program.image().isa;
    if !matches!(isa, Isa::I386 | Isa::X86_64) {
        return None;
    }
    let mut returned: Option<[bool; 2]> = None;
    // Whether some return hands on a long double a call left. Making a float of one takes
    // an instruction, so the function returns no less.
    let mut handed_on = false;
    let mut held = None;
    let mut left = None;
    for (index, block) in blocks.iter().enumerate() {
        let [
            before @ ..,
            Stmt {
                kind: StmtKind::Ret { value, .. },
                ..
            },
        ] = block.stmts.as_slice()
        else {
            continue;
        };
        let precisions = if returns_extended(value)
            || left.get_or_insert_with(|| left_by_calls(blocks))[index]
        {
            let precisions =
                held.get_or_insert_with(|| crate::passes::x87::top_at_ends(blocks, isa))[index];
            handed_on |= precisions == [false; 2]
                && left.get_or_insert_with(|| left_by_calls(blocks))[index];
            precisions
        } else {
            // The callee's result is the function's own.
            let call = before.iter().rev().find(|stmt| {
                matches!(
                    &stmt.kind,
                    StmtKind::Call(Call {
                        kind: CallKind::Tail,
                        ..
                    })
                )
            })?;
            let float = call
                .call_outputs()
                .iter()
                .find(|output| output.register == X87_RESULT);
            match float {
                Some(output) => [output.dest.width == 32, output.dest.width == 64],
                None if lift::leaves_extended(call) => {
                    handed_on = true;
                    [false; 2]
                }
                None => return None,
            }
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
        [false, false] if handed_on => X87Result::Extended,
        [false, false] => taken_by_callers(program, addr).unwrap_or(X87Result::Extended),
    })
}

/// For each block, whether its end finds on the stack the float a call left there,
/// which nothing took: a function returns with the stack empty but for its result.
pub(super) fn left_by_calls(blocks: &[Block]) -> Vec<bool> {
    use vlk_ir::ir::cfg;
    // Whether the float is there, and how many statements still put it there.
    let mut analysis = cfg::analysis(
        |(left, putting): &mut (bool, usize), _, stmt| {
            let returns = !matches!(
                &stmt.kind,
                StmtKind::Call(Call {
                    kind: CallKind::Tail,
                    ..
                })
            );
            if returns && lift::leaves_extended(stmt) {
                (*left, *putting) = (true, 0);
            } else if returns
                && stmt
                    .call_outputs()
                    .iter()
                    .any(|output| output.register == X87_RESULT)
            {
                (*left, *putting) = (true, 2);
            } else if *putting > 0 {
                *putting -= 1;
            } else {
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    *left &= !(st(0, false)..X87_RESULT).contains(&register);
                });
            }
        },
        |known, other| cfg::replace(known, (known.0 && other.0, known.1.min(other.1))),
    );
    let start = (!blocks.is_empty()).then_some((0, (false, 0)));
    let entries =
        cfg::forward_on_known_ways(&mut analysis, blocks, &cfg::Cfg::normal(blocks), start);
    cfg::leaving(&mut analysis, blocks, entries)
        .into_iter()
        .map(|state| state.is_some_and(|(left, _)| left))
        .collect()
}

/// What the callers of `addr` show it to return on the x87 stack: a float where every one
/// of them on i386 rounds it to that precision at once, since the parts of the value past
/// it are then no one's.
pub(super) fn taken_by_callers(program: &Program, addr: u64) -> Option<X87Result> {
    let isa = program.image().isa;
    if !matches!(isa, Isa::I386 | Isa::X86_64) {
        return None;
    }
    let uses = Uses::by_callers(program, addr).filter(|uses| uses.left)?;
    let rounded = uses.rounded.filter(|_| isa == Isa::I386 && !uses.whole);
    Some(rounded.map_or(X87Result::Extended, X87Result::Float))
}

#[derive(Default)]
struct Uses {
    /// Whether some caller finds a value on the stack.
    left: bool,
    rounded: Option<Precision>,
    /// Whether one may take more of it than a float holds.
    whole: bool,
}

impl Uses {
    /// What the callers of `addr` make of its result, one that ends in a jump to it leaving
    /// that to its own callers; none where the code of one is not known.
    fn by_callers(program: &Program, addr: u64) -> Option<Self> {
        let mut uses = Self::default();
        let mut seen = FxHashSet::from_iter([addr]);
        let mut pending = vec![addr];
        while let Some(callee) = pending.pop() {
            for &caller in super::results::callers(program, callee).iter() {
                for block in super::results::body(program, caller)?.iter() {
                    for (position, stmt) in block.stmts.iter().enumerate() {
                        if lift::called(program.image(), stmt) != Some(callee) {
                            continue;
                        }
                        if !matches!(&stmt.kind, StmtKind::Call(call) if call.kind == CallKind::Tail)
                        {
                            uses.add(stmt, &block.stmts[position + 1..]);
                        } else if seen.insert(caller) {
                            pending.push(caller);
                        }
                    }
                }
            }
        }
        Some(uses)
    }

    fn add(&mut self, call: &Stmt, after: &[Stmt]) {
        let left = lift::leaves_extended(call);
        self.left |= left;
        match taken(after, left) {
            Taken::Dropped => {}
            Taken::Rounded(precision) if self.rounded.is_none_or(|known| known == precision) => {
                self.rounded = Some(precision);
            }
            Taken::Rounded(_) | Taken::Otherwise => self.whole = true,
        }
    }
}

enum Taken {
    Dropped,
    Rounded(Precision),
    Otherwise,
}

/// What the statements after a call make of the value on the stack, which it `left` there.
fn taken(after: &[Stmt], left: bool) -> Taken {
    let top = [st(0, false), st(0, true)];
    let mut rounded = None;
    for stmt in after {
        let mut reads = FxHashSet::default();
        vlk_ir::ir::visit::collect_statement_reads(stmt, &mut reads);
        if top.iter().any(|register| reads.contains(register)) {
            let StmtKind::Store {
                value:
                    Expr::Apply {
                        op: Operation::RoundExtended(precision),
                        args,
                    },
                ..
            } = &stmt.kind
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
                _ if !left || matches!(&stmt.kind, StmtKind::Unsupported { .. }) => {
                    Taken::Otherwise
                }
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
