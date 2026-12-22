//! Values on the x87 register stack that are floats widened. The extended format
//! takes two registers, which no expression joins once they are variables of their
//! own; the float they were widened from is one value.

use vlk_arch::arch::x86::{X87_FLOATS, st};
use vlk_ir::ir::semantics::apply;
use vlk_ir::ir::temporaries::X86_HELD;
use vlk_ir::ir::{Expr, FunctionIr, Operation, RegRef, Stmt};
use vlk_types::types::Precision;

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
    crate::passes::checked("passes::x87::read_floats", ir, read_floats_unchecked)
}

fn read_floats_unchecked(ir: &mut FunctionIr) {
    if vlk_arch::arch::x87_registers(ir.isa).is_empty() {
        return;
    }
    let statements = || ir.blocks.iter().flat_map(|block| &block.stmts);
    if !statements()
        .any(|stmt| matches!(stmt, Stmt::Assign { dest, .. } if place(dest.index).is_some()))
        || statements().any(|stmt| {
            matches!(
                stmt,
                Stmt::BrIndirect { .. } | Stmt::Br { target: None, .. }
            )
        })
    {
        return;
    }
    let entries = entries(ir);
    for (block, entry) in ir.blocks.iter_mut().zip(entries) {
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
                    stmts.push(Stmt::Assign {
                        dest: RegRef {
                            index: float(written.place, precision),
                            width: 64,
                        },
                        value,
                        at: None,
                    });
                }
            }
            state[written.place] = written.floats(&state);
        }
        block.stmts = stmts;
    }
}

/// What each block is entered with; nothing for one no path reaches.
fn entries(ir: &FunctionIr) -> Vec<Option<State>> {
    let successors = vlk_ir::ir::cfg::block_successors(&ir.blocks);
    let mut entries: Vec<Option<State>> = vec![None; ir.blocks.len()];
    let mut work = Vec::new();
    for (index, block) in ir.blocks.iter().enumerate() {
        if index == 0 || ir.landing_pads.iter().any(|(pad, _)| *pad == block.start) {
            entries[index] = Some(UNKNOWN);
            work.push(index);
        }
    }
    while let Some(index) = work.pop() {
        let mut state = entries[index].expect("a block reached");
        let stmts = &ir.blocks[index].stmts;
        let mut at = 0;
        while let Some(stmt) = stmts.get(at) {
            match stmts.get(at + 1).and_then(|next| Written::by(stmt, next)) {
                Some(written) => {
                    state[written.place] = written.floats(&state);
                    at += 2;
                }
                None => {
                    forget(stmt, &mut state);
                    at += 1;
                }
            }
        }
        for &next in &successors[index] {
            let joined = match entries[next] {
                None => state,
                Some(held) => std::array::from_fn(|place| {
                    std::array::from_fn(|precision| {
                        held[place][precision] && state[place][precision]
                    })
                }),
            };
            if entries[next] != Some(joined) {
                entries[next] = Some(joined);
                work.push(next);
            }
        }
    }
    entries
}

/// The place `register` is part of, and whether it is the sign and exponent.
fn place(register: u16) -> Option<(usize, bool)> {
    let (first, count) = [(st(0, false), 8), (X86_HELD, PLACES - 8)]
        .into_iter()
        .find(|(first, count)| (*first..first + 2 * *count as u16).contains(&register))?;
    let offset = usize::from(register - first);
    let before = if count == 8 { 0 } else { 8 };
    Some((before + offset / 2, offset % 2 == 1))
}

/// The register beside `place` that holds the float it was widened from.
fn float(place: usize, precision: Precision) -> u16 {
    X87_FLOATS + 2 * place as u16 + u16::from(precision == Precision::Double)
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
            Stmt::Assign {
                dest: low,
                value: significand,
                ..
            },
            Stmt::Assign {
                dest: high,
                value: top,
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
                    op: Operation::ExtendSignificand(precision),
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
            (Expr::Const(significand), Expr::Const(top)) => {
                Source::Constant(PRECISIONS.map(|precision| {
                    let bits = apply(Operation::RoundExtended(precision), &[*significand, *top]);
                    (apply(Operation::ExtendSignificand(precision), &[bits]) == *significand
                        && apply(Operation::ExtendTop(precision), &[bits]) == *top)
                        .then_some(bits)
                }))
            }
            _ => return None,
        };
        // The value is read again after both registers are written.
        if let Source::Float(_, value) = &source {
            let mut reads = rustc_hash::FxHashSet::default();
            vlk_ir::ir::visit::expr_reads(value, &mut reads);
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
            Source::Constant(bits) => bits[index].map(Expr::constant),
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
    let widened = |register: u16, preferred: Option<Precision>| {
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
            Operation::ExtendSignificand(precision)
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

#[cfg(test)]
mod tests;
