//! The floats among the arguments an i386 function takes on the stack: a word, or two in
//! a row, that the code reads as a float and never computes with in another way.

use std::collections::{BTreeMap, BTreeSet};

use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{Cfg, Forward, Place, analysis, forward};
use vlk_ir::ir::frame::{Frame, State};
use vlk_ir::ir::visit::{children, children_mut, for_each_write};
use vlk_ir::ir::{BinOp, Block, Call, Expr, FunctionIr, StmtKind};
use vlk_types::types::{Convention, Precision};

/// Bytes of the stack, by how far they are past the stack pointer on entry.
type Slot = (i64, u8);

/// The registers that hold what an argument's slot does.
type Copies = BTreeMap<u16, Slot>;

#[derive(Clone, Copy)]
enum Use {
    Float(Precision),
    /// Moved or stored as it is, which any type is.
    Copy,
    Other,
}

#[derive(Default)]
struct Uses {
    floats: BTreeMap<i64, BTreeSet<u8>>,
    /// The words something other than a float operation computes with.
    others: BTreeSet<i64>,
}

/// The float at each offset from the stack pointer on entry. `handed` are those passed on
/// as they are to a callee that declares a float.
pub(super) fn arguments(
    isa: Isa,
    convention: Convention,
    blocks: &[Block],
    handed: &[(i64, Precision)],
) -> BTreeMap<i64, Precision> {
    if isa != Isa::I386
        || handed.is_empty()
            && !blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .flat_map(|stmt| stmt.operands())
                .any(computes_with_floats)
    {
        return BTreeMap::new();
    }
    let mut ir = FunctionIr::new(isa, convention, blocks.to_vec());
    crate::passes::memory::promote_frame_slots(&mut ir);
    let mut uses = Uses::default();
    for (offset, precision) in handed {
        let bytes = precision.bits() / 8;
        uses.floats.entry(*offset).or_default().insert(bytes);
    }
    let loaded = name_loads(&mut ir, super::stack_first(isa), &mut uses.others);
    let mut copies = analysis(
        |held: &mut Copies, _, stmt| {
            let copied = match &stmt.kind {
                StmtKind::Assign { dest, value, .. } => {
                    slot(value, held).map(|slot| (dest.index, slot))
                }
                _ => None,
            };
            for_each_write(stmt, |register| {
                held.remove(&register);
            });
            held.extend(copied);
        },
        |known: &mut Copies, other: &Copies| {
            let before = known.len();
            known.retain(|register, slot| other.get(register) == Some(slot));
            known.len() != before
        },
    );
    let entries = forward(&mut copies, &ir.blocks, &Cfg::of(&ir), [(0, loaded)]);
    for (block, entry) in entries.into_iter().enumerate() {
        let Some(mut held) = entry else {
            continue;
        };
        for (position, stmt) in ir.blocks[block].stmts.iter().enumerate() {
            match &stmt.kind {
                StmtKind::Assign { value, .. } | StmtKind::Ret { value, .. } => {
                    uses.walk(value, Use::Copy, &held);
                }
                StmtKind::Store { addr, value, .. } => {
                    uses.walk(addr, Use::Other, &held);
                    uses.walk(value, Use::Copy, &held);
                }
                StmtKind::Call(Call { through, args, .. }) => {
                    if let Some(target) = through {
                        uses.walk(target, Use::Other, &held);
                    }
                    for argument in args.iter().flatten() {
                        uses.walk(argument, Use::Copy, &held);
                    }
                }
                _ => {
                    for operand in stmt.operands() {
                        uses.walk(operand, Use::Other, &held);
                    }
                }
            }
            copies.step(&mut held, Place { block, position }, stmt);
        }
    }
    uses.settled()
}

fn computes_with_floats(expr: &Expr) -> bool {
    matches!(expr, Expr::Apply { op, .. } if op.argument_precision().is_some())
        || children(expr).into_iter().any(computes_with_floats)
}

/// Reads each argument on the stack from a variable, which holds its slot on entry, and
/// adds the words the function itself writes to `written`.
fn name_loads(ir: &mut FunctionIr, first: i64, written: &mut BTreeSet<i64>) -> Copies {
    let frame = Frame::of(ir);
    let mut variables = ir.unused_variables();
    let mut named: BTreeMap<Slot, u16> = BTreeMap::new();
    for (block, body) in ir.blocks.iter_mut().enumerate() {
        let Some(mut state) = frame.entry(block).cloned() else {
            continue;
        };
        for (position, stmt) in body.stmts.iter_mut().enumerate() {
            let original = stmt.clone();
            if let StmtKind::Store { addr, width, .. } = &original.kind
                && let Some(offset) = state.stack(addr)
            {
                written.extend(words((offset, *width)));
            }
            let mut name = |slot: Slot| {
                if slot.0 < first {
                    return None;
                }
                if let Some(variable) = named.get(&slot) {
                    return Some(*variable);
                }
                let variable = variables.next()?;
                named.insert(slot, variable);
                Some(variable)
            };
            for operand in stmt.operands_mut() {
                name_loads_in(operand, &state, &mut name);
            }
            state.step(Place { block, position }, &original);
        }
    }
    named
        .into_iter()
        .map(|(slot, variable)| (variable, slot))
        .collect()
}

fn name_loads_in(expr: &mut Expr, state: &State, name: &mut dyn FnMut(Slot) -> Option<u16>) {
    if let Expr::Load { addr, width, .. } = expr
        && let Some(offset) = state.stack(addr)
        && let Some(variable) = name((offset, *width))
    {
        *expr = Expr::reg(variable, 64);
        return;
    }
    for child in children_mut(expr) {
        name_loads_in(child, state, name);
    }
}

fn words((offset, width): Slot) -> impl Iterator<Item = i64> {
    let last = offset + i64::from(width) - 1;
    (offset.div_euclid(4)..=last.div_euclid(4)).map(|word| word * 4)
}

/// The slot `expr` is the value of, or the low word of.
fn slot(expr: &Expr, held: &Copies) -> Option<Slot> {
    match expr {
        Expr::Reg { index, .. } => held.get(index).copied(),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => {
            let (offset, width) = slot(lhs, held)?;
            (width >= 4).then_some((offset, 4))
        }
        _ => None,
    }
}

impl Uses {
    fn walk(&mut self, expr: &Expr, used: Use, held: &Copies) {
        if let Some(slot) = slot(expr, held) {
            match used {
                Use::Copy => {}
                Use::Float(precision) if precision.bits() == slot.1 * 8 => {
                    self.floats.entry(slot.0).or_default().insert(slot.1);
                }
                Use::Float(_) | Use::Other => self.others.extend(words(slot)),
            }
            return;
        }
        let passed = match expr {
            Expr::Apply { op, .. } => op.argument_precision().map_or(Use::Other, Use::Float),
            // Halves and lanes are put together with these, and signs of floats changed.
            Expr::Bin {
                op: BinOp::And | BinOp::Or | BinOp::Xor | BinOp::Shl | BinOp::Shr,
                ..
            } => match used {
                Use::Float(_) => Use::Copy,
                used => used,
            },
            Expr::Select {
                lhs,
                rhs,
                then,
                els,
                ..
            } => {
                self.walk(lhs, Use::Other, held);
                self.walk(rhs, Use::Other, held);
                self.walk(then, used, held);
                self.walk(els, used, held);
                return;
            }
            _ => Use::Other,
        };
        for child in children(expr) {
            self.walk(child, passed, held);
        }
    }

    fn settled(self) -> BTreeMap<i64, Precision> {
        let reads: Vec<Slot> = self
            .floats
            .iter()
            .flat_map(|(offset, widths)| widths.iter().map(|width| (*offset, *width)))
            .collect();
        let apart = |one: &Slot, other: &Slot| {
            one == other
                || one.0 + i64::from(one.1) <= other.0
                || other.0 + i64::from(other.1) <= one.0
        };
        reads
            .iter()
            .filter(|read| {
                read.0 % 4 == 0
                    && words(**read).all(|word| !self.others.contains(&word))
                    && reads.iter().all(|other| apart(read, other))
            })
            .map(|(offset, width)| {
                let precision = if *width == 8 {
                    Precision::Double
                } else {
                    Precision::Single
                };
                (*offset, precision)
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_arch::arch::x86::RSP;
    use vlk_ir::ir::{Operation, RegRef, Stmt};

    fn load(offset: u64, width: u8) -> Expr {
        Expr::Load {
            addr: Box::new(Expr::bin(
                BinOp::Add,
                Expr::reg(RSP, 64),
                Expr::number(offset),
            )),
            width,
            signed: false,
        }
    }

    fn assign(index: u16, value: Expr) -> Stmt {
        Stmt::assign(RegRef { index, width: 64 }, value)
    }

    /// A result the function leaves in memory.
    fn result(value: Expr) -> Stmt {
        Stmt::store(Expr::number(0x2000), value, 8)
    }

    fn found(stmts: Vec<Stmt>) -> Vec<(i64, Precision)> {
        let blocks = [Block { start: 0, stmts }];
        arguments(Isa::I386, Convention::Cdecl, &blocks, &[])
            .into_iter()
            .collect()
    }

    #[test]
    fn a_word_only_float_operations_compute_with_is_a_float() {
        let held = 40;
        let root = |precision, value| Expr::Apply {
            op: Operation::FloatSqrt(precision),
            args: vec![value],
        };
        let whole = result(root(Precision::Double, Expr::reg(held, 64)));
        assert_eq!(
            found(vec![assign(held, load(4, 8)), whole.clone()]),
            [(4, Precision::Double)]
        );
        // Kept in memory as well, which any value may be.
        let kept = Stmt::store(Expr::number(0x1000), load(8, 4), 4);
        assert_eq!(
            found(vec![kept.clone(), assign(held, load(4, 8)), whole.clone()]),
            [(4, Precision::Double)]
        );
        assert_eq!(found(vec![kept.clone()]), []);
        // A callee declares it.
        let handed = |handed: &[(i64, Precision)]| {
            let blocks = [Block {
                start: 0,
                stmts: vec![kept.clone()],
            }];
            arguments(Isa::I386, Convention::Cdecl, &blocks, handed)
        };
        assert_eq!(
            handed(&[(4, Precision::Double)]),
            BTreeMap::from([(4, Precision::Double)])
        );
        let sum = Expr::bin(BinOp::Add, load(8, 4), Expr::number(1));
        assert_eq!(
            found(vec![assign(held, load(4, 8)), whole, result(sum)]),
            []
        );
        assert_eq!(
            found(vec![result(root(Precision::Single, load(12, 4)))]),
            [(12, Precision::Single)]
        );
    }
}
