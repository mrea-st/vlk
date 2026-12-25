//! Values on the x87 register stack that are floats widened. The extended format
//! takes two registers, which no expression joins once they are variables of their
//! own; the float they were widened from is one value.

use vlk_arch::arch::RegisterIndex;
use vlk_arch::arch::x86::{X87_FLOATS, st};
use vlk_ir::ir::semantics::apply;
use vlk_ir::ir::temporaries::X86_HELD;
use vlk_ir::ir::{Block, Expr, ExtendedOp, FunctionIr, Operation, RegRef, Stmt, StmtKind, cfg};
use vlk_types::types::Precision;

mod comparisons;
mod halves;
mod sources;
mod unread;

pub use comparisons::settle_comparisons;
pub use halves::join_halves;
pub(crate) use unread::drop_unread;

/// The register stack, then the places its values are held in while an
/// instruction writes it.
const PLACES: usize = 10;

const PRECISIONS: [Precision; 2] = [Precision::Single, Precision::Double];

/// For each place, the precisions of the floats widening which gives its value.
type State = [[bool; 2]; PLACES];

const UNKNOWN: State = [[false; 2]; PLACES];

/// Keeps the float a place on the register stack was widened from beside it, and
/// reads the place as that float widened wherever every way there leaves one.
pub fn read_floats(ir: &mut FunctionIr) {
    crate::observer::checked("passes::x87::read_floats", ir, read_floats_unchecked)
}

fn read_floats_unchecked(ir: &mut FunctionIr) {
    if vlk_arch::arch::x87_registers(ir.isa).is_empty() {
        return;
    }
    let statements = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    if !statements().any(
        |stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if place(dest.index).is_some()),
    ) || statements().any(|stmt| matches!(&stmt.kind, StmtKind::BrIndirect { .. }))
    {
        return;
    }
    let entries = entries(&ir.code.blocks, &ir.code.landing_pads);
    for (block, entry) in ir.code.blocks.iter_mut().zip(entries) {
        let Some(mut state) = entry else {
            continue;
        };
        let mut stmts = Vec::with_capacity(block.stmts.len());
        let mut rest = std::mem::take(&mut block.stmts).into_iter().peekable();
        while let Some(mut stmt) = rest.next() {
            let written = rest.peek().and_then(|next| Written::by(&stmt, next));
            let Some(written) = written else {
                for operand in stmt.operands_mut() {
                    read(operand, &state);
                }
                forget(&stmt, &mut state);
                stmts.push(stmt);
                continue;
            };
            let second = rest.next().expect("the other register of the pair");
            stmts.extend([stmt, second]);
            for precision in PRECISIONS {
                if let Some(value) = written.float(precision, &state) {
                    stmts.push(Stmt::assign(
                        RegRef {
                            index: float(written.place, precision),
                            width: 64,
                        },
                        value,
                    ));
                }
            }
            state[written.place] = written.floats(&state);
        }
        block.stmts = stmts;
    }
}

/// For each block, whether the top of the stack is a single widened, and whether
/// a double, where it ends.
pub(crate) fn top_at_ends(blocks: &[Block], isa: vlk_base::target::Isa) -> Vec<[bool; 2]> {
    if vlk_arch::arch::x87_registers(isa).is_empty() {
        return vec![[false; 2]; blocks.len()];
    }
    cfg::leaving(&mut floats(blocks), blocks, entries(blocks, &[]))
        .into_iter()
        .map(|state| state.map_or([false; 2], |state| state[0]))
        .collect()
}

/// What the places hold, a pair of statements that write one being one write.
fn floats(blocks: &[Block]) -> impl cfg::Forward<State = State> {
    cfg::analysis(
        |state: &mut State, at, stmt| {
            let stmts = &blocks[at.block].stmts;
            let before = at.position.checked_sub(1).map(|before| &stmts[before]);
            if let Some(written) = before.and_then(|before| Written::by(before, stmt)) {
                state[written.place] = written.floats(state);
            } else if stmts
                .get(at.position + 1)
                .is_none_or(|next| Written::by(stmt, next).is_none())
            {
                forget(stmt, state);
            }
        },
        |known, other| {
            let joined = std::array::from_fn(|place| {
                std::array::from_fn(|precision| known[place][precision] && other[place][precision])
            });
            cfg::replace(known, joined)
        },
    )
}

/// What each block is entered with; nothing for one no path reaches.
fn entries(blocks: &[Block], landing_pads: &cfg::LandingPads) -> Vec<Option<State>> {
    let starts = blocks
        .iter()
        .enumerate()
        .filter(|(index, block)| {
            *index == 0 || landing_pads.iter().any(|(pad, _)| *pad == block.start)
        })
        .map(|(index, _)| (index, UNKNOWN));
    cfg::forward(
        &mut floats(blocks),
        blocks,
        &cfg::Cfg::normal(blocks),
        starts,
    )
}

/// The place `register` is part of, and whether it is the sign and exponent.
fn place(register: RegisterIndex) -> Option<(usize, bool)> {
    let (first, count) = [(st(0, false), 8), (X86_HELD, PLACES - 8)]
        .into_iter()
        .find(|(first, count)| (*first..first + 2 * *count as RegisterIndex).contains(&register))?;
    let offset = (register - first) as usize;
    let before = if count == 8 { 0 } else { 8 };
    Some((before + offset / 2, offset % 2 == 1))
}

/// The register beside `place` that holds the float it was widened from.
fn float(place: usize, precision: Precision) -> RegisterIndex {
    X87_FLOATS + 2 * place as RegisterIndex + RegisterIndex::from(precision == Precision::Double)
}

enum Source {
    /// A float widened.
    Float(Precision, Expr),
    Place(usize),
    /// The bits of the float of each precision that widens to a constant.
    Constant([Option<u64>; 2]),
}

/// Two statements that write both registers of a place.
struct Written {
    place: usize,
    source: Source,
}

impl Written {
    fn by(first: &Stmt, second: &Stmt) -> Option<Self> {
        let (
            Stmt {
                kind:
                    StmtKind::Assign {
                        dest: low,
                        value: significand,
                        ..
                    },
                ..
            },
            Stmt {
                kind:
                    StmtKind::Assign {
                        dest: high,
                        value: top,
                        ..
                    },
                ..
            },
        ) = (first, second)
        else {
            return None;
        };
        let (written, false) = place(low.index)? else {
            return None;
        };
        if place(high.index)? != (written, true) {
            return None;
        }
        let source = match (significand, top) {
            (
                Expr::Apply {
                    op:
                        Operation::ExtendSignificand {
                            from: precision,
                            quiet: true,
                        },
                    args: value,
                },
                Expr::Apply {
                    op: Operation::ExtendTop(other),
                    args: same,
                },
            ) if precision == other && value == same => Source::Float(*precision, value[0].clone()),
            (Expr::Reg { index: low, .. }, Expr::Reg { index: high, .. }) => {
                let (from, false) = place(*low)? else {
                    return None;
                };
                if from == written || place(*high)? != (from, true) {
                    return None;
                }
                Source::Place(from)
            }
            (Expr::Const(significand, _), Expr::Const(top, _)) => {
                Source::Constant(PRECISIONS.map(|precision| {
                    let bits = apply(Operation::RoundExtended(precision), &[*significand, *top]);
                    (apply(
                        Operation::ExtendSignificand {
                            from: precision,
                            quiet: true,
                        },
                        &[bits],
                    ) == *significand
                        && apply(Operation::ExtendTop(precision), &[bits]) == *top)
                        .then_some(bits)
                }))
            }
            _ => return None,
        };
        // The value is read again after both registers are written.
        if let Source::Float(_, value) = &source {
            let mut reads = rustc_hash::FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(value, &mut reads);
            if reads.contains(&low.index) || reads.contains(&high.index) {
                return None;
            }
        }
        Some(Self {
            place: written,
            source,
        })
    }

    fn float(&self, precision: Precision, state: &State) -> Option<Expr> {
        let index = usize::from(precision == Precision::Double);
        match &self.source {
            Source::Float(of, value) => (*of == precision).then(|| value.clone()),
            Source::Place(from) => {
                state[*from][index].then(|| Expr::reg(float(*from, precision), 64))
            }
            Source::Constant(bits) => bits[index].map(Expr::number),
        }
    }

    fn floats(&self, state: &State) -> [bool; 2] {
        PRECISIONS.map(|precision| self.float(precision, state).is_some())
    }
}

/// Drops what `stmt` writes one register of.
fn forget(stmt: &Stmt, state: &mut State) {
    vlk_ir::ir::visit::for_each_write(stmt, |register| {
        if let Some((written, _)) = place(register) {
            state[written] = [false; 2];
        }
    });
}

/// Reads the places in `expr` as the floats beside them, widened. A pair rounded to
/// a precision is read as the float of that one, where there is a choice.
fn read(expr: &mut Expr, state: &State) {
    let widened = |register: RegisterIndex, preferred: Option<Precision>| {
        let (from, high) = place(register)?;
        let [single, double] = state[from];
        let precision = match preferred {
            Some(Precision::Single) if single => Precision::Single,
            _ if double => Precision::Double,
            _ if single => Precision::Single,
            _ => return None,
        };
        let op = if high {
            Operation::ExtendTop(precision)
        } else {
            Operation::ExtendSignificand {
                from: precision,
                quiet: true,
            }
        };
        let value = Expr::reg(float(from, precision), precision.bits());
        Some(Expr::apply(op, vec![value]))
    };
    let mut preferred = None;
    if let Expr::Apply {
        op: Operation::RoundExtended(precision),
        ..
    } = expr
    {
        preferred = Some(*precision);
    }
    if let Expr::Reg { index, .. } = expr {
        if let Some(value) = widened(*index, None) {
            *expr = value;
        }
        return;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        match child {
            Expr::Reg { index, .. } => {
                if let Some(value) = widened(*index, preferred) {
                    *child = value;
                }
            }
            _ => read(child, state),
        }
    }
}

/// The float `significand` and `top` are widened from, a constant one where a
/// float holds it exactly.
fn narrowed(significand: &Expr, top: &Expr) -> Option<(Precision, Expr)> {
    match (significand, top) {
        (Expr::Const(significand, _), Expr::Const(top, _)) => {
            PRECISIONS.into_iter().find_map(|precision| {
                let bits = apply(Operation::RoundExtended(precision), &[*significand, *top]);
                (apply(
                    Operation::ExtendSignificand {
                        from: precision,
                        quiet: true,
                    },
                    &[bits],
                ) == *significand
                    && apply(Operation::ExtendTop(precision), &[bits]) == *top)
                    .then_some((precision, Expr::number(bits)))
            })
        }
        (
            Expr::Apply {
                op:
                    Operation::ExtendSignificand {
                        from: precision, ..
                    },
                args,
            },
            Expr::Apply {
                op: Operation::ExtendTop(other),
                args: same,
            },
        ) if precision == other && args == same => Some((*precision, args[0].clone())),
        _ => None,
    }
}

/// The operation on floats an operation on them widened is: widening loses
/// nothing, and a comparison or a conversion to an integer rounds none of it.
pub fn on_floats(expr: &Expr) -> Option<Expr> {
    use vlk_ir::ir::{Limit, Unrepresentable};
    let Expr::Apply { op, args } = expr else {
        return None;
    };
    match *op {
        Operation::RoundExtended(to) => match args.as_slice() {
            // A choice between floats is made after rounding each.
            [
                Expr::Select {
                    cond,
                    width,
                    lhs,
                    rhs,
                    then,
                    els,
                    ..
                },
                Expr::Select {
                    cond: other,
                    width: same_width,
                    lhs: same_lhs,
                    rhs: same_rhs,
                    then: top_then,
                    els: top_els,
                    ..
                },
            ] if cond == other
                && width == same_width
                && lhs == same_lhs
                && rhs == same_rhs
                && narrowed(then, top_then).is_some()
                && narrowed(els, top_els).is_some() =>
            {
                let rounded = |significand: &Expr, top: &Expr| {
                    let args = vec![significand.clone(), top.clone()];
                    Box::new(Expr::apply(Operation::RoundExtended(to), args))
                };
                Some(Expr::select(
                    *cond,
                    *width,
                    *lhs.clone(),
                    *rhs.clone(),
                    *rounded(then, top_then),
                    *rounded(els, top_els),
                ))
            }
            [
                Expr::Apply {
                    op: Operation::Extended(ExtendedOp::IntegerSignificand),
                    args: value,
                },
                Expr::Apply {
                    op: Operation::Extended(ExtendedOp::IntegerTop),
                    args: same,
                },
            ] if value == same => Some(Expr::apply(
                Operation::IntToFloat {
                    signed: true,
                    bits: 64,
                    to,
                },
                value.clone(),
            )),
            _ => None,
        },
        Operation::Extended(ExtendedOp::ToInteger {
            bits: bits @ (32 | 64),
            rounding,
        }) => {
            let (from, value) = narrowed(&args[0], &args[1])?;
            Some(Expr::apply(
                Operation::FloatToInt {
                    signed: true,
                    bits,
                    from,
                    invalid: Unrepresentable::constant(Limit::Least),
                    rounding,
                },
                vec![value],
            ))
        }
        Operation::Extended(
            op @ (ExtendedOp::Equal
            | ExtendedOp::Less
            | ExtendedOp::LessEqual
            | ExtendedOp::Unordered),
        ) => {
            let (a, b) = (narrowed(&args[0], &args[1])?, narrowed(&args[2], &args[3])?);
            let precision = if a.0 == b.0 { a.0 } else { Precision::Double };
            let at = |(from, value): (Precision, Expr)| match (from, value) {
                (from, value) if from == precision => value,
                (from, Expr::Const(bits, _)) => Expr::number(apply(
                    Operation::FloatConvert {
                        from,
                        to: precision,
                    },
                    &[bits],
                )),
                (from, value) => Expr::apply(
                    Operation::FloatConvert {
                        from,
                        to: precision,
                    },
                    vec![value],
                ),
            };
            let op = match op {
                ExtendedOp::Equal => Operation::FloatEqual(precision),
                ExtendedOp::Less => Operation::FloatLess(precision),
                ExtendedOp::LessEqual => Operation::FloatLessEqual(precision),
                _ => Operation::FloatUnordered(precision),
            };
            Some(Expr::apply(op, vec![at(a), at(b)]))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests;
