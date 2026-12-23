//! The floats among the arguments a function takes in general registers and on the stack: a
//! word, or two in a row, that the code reads as a float and never computes with in another
//! way.

use std::collections::{BTreeMap, BTreeSet};

use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{Cfg, Forward, Place, analysis, forward};
use vlk_ir::ir::frame::{Frame, State};
use vlk_ir::ir::visit::{children, children_mut, for_each_write};
use vlk_ir::ir::{BinOp, Block, Call, Expr, FunctionIr, StmtKind};
use vlk_types::types::{Convention, Precision};

/// Bytes of the stack, by how far they are past the stack pointer on entry.
type Slot = (i64, u8);

/// What 32 bits of a value are.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Half {
    /// The argument word that far past the stack pointer on entry, those in registers
    /// before the ones on the stack.
    Word(i64),
    Zero,
    Unknown,
}

/// The low and the high half of a value made of argument words.
type Halves = [Half; 2];

/// The registers that hold argument words.
type Copies = BTreeMap<u16, Halves>;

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
    high_first: bool,
}

/// The float at each offset from the stack pointer on entry. `handed` are those passed on
/// as they are to a callee that declares a float.
pub(super) fn arguments(
    isa: Isa,
    convention: Convention,
    blocks: &[Block],
    handed: &[(i64, Precision)],
    high_first: bool,
) -> BTreeMap<i64, Precision> {
    if handed.is_empty()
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
    let mut uses = Uses {
        high_first,
        ..Uses::default()
    };
    for (offset, precision) in handed {
        let bytes = precision.bits() / 8;
        uses.floats.entry(*offset).or_default().insert(bytes);
    }
    let first = super::stack_first(isa);
    let mut loaded = name_loads(&mut ir, first, high_first, &mut uses.others);
    let registers = convention.arguments().iter().rev();
    loaded.extend((1..).zip(registers).map(|(back, register)| {
        let word = Half::Word(first - 4 * back);
        (*register, [word, Half::Zero])
    }));
    let mut copies = analysis(
        |held: &mut Copies, _, stmt| {
            let copied = match &stmt.kind {
                StmtKind::Assign { dest, value, .. } => {
                    halves(value, held).map(|halves| (dest.index, halves))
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
            known.retain(|register, halves| other.get(register) == Some(halves));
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
/// adds the words the function itself writes, or reads a part of, to `written`.
fn name_loads(
    ir: &mut FunctionIr,
    first: i64,
    high_first: bool,
    written: &mut BTreeSet<i64>,
) -> Copies {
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
                if slot.0 % 4 != 0 || !matches!(slot.1, 4 | 8) {
                    written.extend(words(slot));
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
        .map(|((offset, width), variable)| {
            let [first, second] = [offset, offset + 4].map(Half::Word);
            let halves = match width {
                8 if high_first => [second, first],
                8 => [first, second],
                _ => [first, Half::Zero],
            };
            (variable, halves)
        })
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

/// The halves of `expr`, where it only moves argument words. None too where it mixes one
/// with something else.
fn halves(expr: &Expr, held: &Copies) -> Option<Halves> {
    moved(expr, held).filter(|halves| halves.iter().any(|half| matches!(half, Half::Word(_))))
}

fn moved(expr: &Expr, held: &Copies) -> Option<Halves> {
    match expr {
        Expr::Reg { index, .. } => held.get(index).copied(),
        Expr::Const(value, _) => Some(
            [*value as u32, (*value >> 32) as u32]
                .map(|half| if half == 0 { Half::Zero } else { Half::Unknown }),
        ),
        Expr::Bin { op, lhs, rhs, .. } => {
            let left = moved(lhs, held).unwrap_or([Half::Unknown; 2]);
            match (op, rhs.as_ref()) {
                (BinOp::And, Expr::Const(0xffff_ffff, _)) => Some([left[0], Half::Zero]),
                (BinOp::And, Expr::Const(0xffff_ffff_0000_0000, _)) => Some([Half::Zero, left[1]]),
                (BinOp::Shl, Expr::Const(32, _)) => Some([Half::Zero, left[0]]),
                (BinOp::Shr, Expr::Const(32, _)) => Some([left[1], Half::Zero]),
                (BinOp::Or, _) => {
                    let right = moved(rhs, held).unwrap_or([Half::Unknown; 2]);
                    let joined = [0, 1].map(|half| match (left[half], right[half]) {
                        (one, Half::Zero) | (Half::Zero, one) => Some(one),
                        (Half::Unknown, Half::Unknown) => Some(Half::Unknown),
                        _ => None,
                    });
                    Some([joined[0]?, joined[1]?])
                }
                _ => None,
            }
        }
        _ => None,
    }
}

impl Uses {
    fn walk(&mut self, expr: &Expr, used: Use, held: &Copies) {
        if let Some(halves) = halves(expr, held) {
            let words = halves.into_iter().filter_map(|half| match half {
                Half::Word(word) => Some(word),
                _ => None,
            });
            let whole = match (used, halves) {
                (Use::Copy, _) => return,
                (Use::Float(Precision::Single), [Half::Word(word), Half::Zero | Half::Unknown]) => {
                    Some((word, 4))
                }
                (Use::Float(Precision::Double), [Half::Word(low), Half::Word(high)]) => {
                    let (first, second) = if self.high_first {
                        (high, low)
                    } else {
                        (low, high)
                    };
                    (first + 4 == second).then_some((first, 8))
                }
                _ => None,
            };
            match whole {
                Some((word, width)) => {
                    self.floats.entry(word).or_default().insert(width);
                }
                None => self.others.extend(words),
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
        arguments(Isa::I386, Convention::Cdecl, &blocks, &[], false)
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
            arguments(Isa::I386, Convention::Cdecl, &blocks, handed, false)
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

    /// `mtc1 $7, $f0; mthc1 $6, $f0` of a big-endian MIPS joins the third and fourth word.
    #[test]
    fn words_joined_from_two_registers_are_a_double() {
        let words = &Convention::O32.arguments()[2..];
        let [first, second] = [0, 1].map(|word| Expr::reg(words[word], 64));
        let float = |mask| Expr::bin(BinOp::And, Expr::reg(40, 64), Expr::number(mask));
        let word = |value| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
        let low = Expr::bin(BinOp::Or, float(!0xffff_ffff), word(second));
        let high = Expr::bin(BinOp::Shl, first.clone(), Expr::number(32));
        let root = Expr::Apply {
            op: Operation::FloatSqrt(Precision::Double),
            args: vec![Expr::reg(40, 64)],
        };
        let mut stmts = vec![
            assign(40, low),
            assign(40, Expr::bin(BinOp::Or, float(0xffff_ffff), high)),
            result(root),
        ];
        let found = |stmts: &[Stmt]| {
            let blocks = [Block {
                start: 0,
                stmts: stmts.to_vec(),
            }];
            arguments(Isa::Mips32, Convention::O32, &blocks, &[], true)
        };
        assert_eq!(found(&stmts), BTreeMap::from([(8, Precision::Double)]));
        // One of the words is a number too.
        stmts.push(result(Expr::bin(BinOp::Add, first, Expr::number(1))));
        assert_eq!(found(&stmts), BTreeMap::new());
    }
}
