//! The tests code makes of the x87 status word: a comparison leaves one of four
//! patterns in it, and what a test of the word gives for each says which relations
//! of the two values it asks for.

use super::sources::{Place, Sources};
use vlk_ir::ir::semantics::evaluate;
use vlk_ir::ir::visit::children_mut;
use vlk_ir::ir::{BinOp, Cond, Expr, ExtendedOp, FunctionIr, Operation, RELATIONS, StmtKind};

/// How far a tested value is followed through the variables it was computed in.
const DEPTH: usize = 6;

pub fn settle_comparisons(ir: &mut FunctionIr) {
    if vlk_arch::arch::x87_registers(ir.isa).is_empty() || !compares(ir) {
        return;
    }
    crate::passes::checked("passes::x87::settle_comparisons", ir, settle)
}

fn compares(ir: &FunctionIr) -> bool {
    fn within(expr: &Expr) -> bool {
        relation(expr).is_some() || vlk_ir::ir::visit::children(expr).into_iter().any(within)
    }
    ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| stmt.operands().into_iter().any(within))
}

fn relation(expr: &Expr) -> Option<&Vec<Expr>> {
    match expr {
        Expr::Apply {
            op: Operation::Extended(ExtendedOp::Relation),
            args,
        } => Some(args),
        _ => None,
    }
}

fn settle(ir: &mut FunctionIr) {
    let sources = Sources::of(ir);
    for block in 0..ir.blocks.len() {
        for position in 0..ir.blocks[block].stmts.len() {
            let mut stmt = ir.blocks[block].stmts[position].clone();
            let mut test = |cond: &mut Cond, width: &mut u8, lhs: &mut Expr, rhs: &mut Expr| {
                let asked = sources.asked(ir, (block, position), (*cond, *width, lhs, rhs));
                if let Some((args, truths)) = asked {
                    (*cond, *lhs) = condition(truths, &args);
                    *rhs = Expr::number(0);
                    *width = 64;
                }
            };
            if let StmtKind::Brif {
                cond,
                width,
                lhs,
                rhs,
                ..
            } = &mut stmt.kind
            {
                test(cond, width, lhs, rhs);
            }
            for operand in stmt.operands_mut() {
                selects(operand, &mut test);
            }
            ir.blocks[block].stmts[position] = stmt;
        }
    }
}

fn selects(expr: &mut Expr, test: &mut impl FnMut(&mut Cond, &mut u8, &mut Expr, &mut Expr)) {
    if let Expr::Select {
        cond,
        width,
        lhs,
        rhs,
        ..
    } = expr
    {
        test(cond, width, lhs, rhs);
    }
    for child in children_mut(expr) {
        selects(child, test);
    }
}

impl Sources {
    /// The operands of the one comparison the test at `place` depends on alone, and
    /// for each relation what the test gives.
    fn asked(
        &self,
        ir: &FunctionIr,
        place: Place,
        (cond, width, lhs, rhs): (Cond, u8, &Expr, &Expr),
    ) -> Option<(Vec<Expr>, [bool; 4])> {
        let mut compared = None;
        let mut sides = [lhs.clone(), rhs.clone()];
        for side in &mut sides {
            self.expand(ir, side, u64::MAX, place, 0, &mut compared)?;
        }
        let compared = compared?;
        let [lhs, rhs] = sides;
        let test = Expr::holds(cond, width, lhs, rhs);
        let mut truths = [false; 4];
        for (truth, relation) in truths.iter_mut().zip(RELATIONS) {
            let given = Bits::of(&test, relation)?;
            if given.unknown != 0 {
                return None;
            }
            *truth = given.value != 0;
        }
        Some((compared, truths))
    }

    /// Replaces the variables in `expr`, read at `place`, by what they hold, the
    /// comparison by [`RELATION`] and a word of the unit's by [`WORD`]; nothing when it
    /// reads anything else, or when the operands of the comparison have changed
    /// since. The bits outside `asked` may come out otherwise. Tells whether it reads
    /// the comparison.
    fn expand(
        &self,
        ir: &FunctionIr,
        expr: &mut Expr,
        asked: u64,
        place: Place,
        depth: usize,
        compared: &mut Option<Vec<Expr>>,
    ) -> Option<bool> {
        if asked == 0 {
            *expr = Expr::number(0);
            return Some(false);
        }
        if let Some(args) = relation(expr) {
            if compared.as_ref().is_some_and(|known| known != args) {
                return None;
            }
            *compared = Some(args.clone());
            *expr = Expr::reg(RELATION, 64);
            return Some(true);
        }
        match expr {
            Expr::Reg { index, .. } if self.words.contains(index) => {
                *expr = Expr::reg(WORD, 64);
                Some(false)
            }
            Expr::Reg { index, width } => {
                let kept = u64::MAX >> (64 - u32::from(*width).clamp(1, 64));
                let definition = self.single.get(index)?;
                if depth == DEPTH || definition.dest.width < *width {
                    return None;
                }
                let mut value = definition.value.clone();
                let reads = self.expand(
                    ir,
                    &mut value,
                    asked & kept,
                    definition.at,
                    depth + 1,
                    compared,
                )?;
                if let Some(args) = compared
                    && reads
                    && !self.unchanged(ir, args, definition.at, place)
                {
                    return None;
                }
                if kept != u64::MAX {
                    value = Expr::bin(BinOp::And, value, Expr::number(kept));
                }
                *expr = value;
                Some(reads)
            }
            Expr::Load { .. } => None,
            Expr::Bin { op, lhs, rhs, .. } if let Some(asked) = asked_of_first(*op, asked, rhs) => {
                self.expand(ir, lhs, asked, place, depth, compared)
            }
            Expr::Bin {
                op: BinOp::And | BinOp::Or | BinOp::Xor,
                lhs,
                rhs,
                ..
            } => {
                let first = self.expand(ir, lhs, asked, place, depth, compared)?;
                Some(first | self.expand(ir, rhs, asked, place, depth, compared)?)
            }
            _ => {
                let mut reads = false;
                for child in children_mut(expr) {
                    reads |= self.expand(ir, child, u64::MAX, place, depth, compared)?;
                }
                Some(reads)
            }
        }
    }
}

/// The bits of its first operand the bits `asked` of an operation with a constant
/// depend on.
fn asked_of_first(op: BinOp, asked: u64, second: &Expr) -> Option<u64> {
    let &Expr::Const(constant, _) = second else {
        return None;
    };
    match op {
        BinOp::And => Some(asked & constant),
        BinOp::Shr if constant < 64 => Some(asked << constant),
        BinOp::Shl if constant < 64 => Some(asked >> constant),
        _ => None,
    }
}

/// Stand for the comparison and a word whose bits are not known in an expanded test.
const RELATION: u16 = u16::MAX;
const WORD: u16 = u16::MAX - 1;

/// The bits of a value that do not depend on such a word, and which do.
#[derive(Clone, Copy)]
struct Bits {
    value: u64,
    unknown: u64,
}

impl Bits {
    fn known(value: u64) -> Self {
        Self { value, unknown: 0 }
    }

    /// What `expr` gives where the comparison gave `relation`.
    fn of(expr: &Expr, relation: u64) -> Option<Self> {
        match expr {
            Expr::Const(value, _) => return Some(Self::known(*value)),
            Expr::Reg {
                index: RELATION, ..
            } => return Some(Self::known(relation)),
            Expr::Reg { index: WORD, .. } => {
                return Some(Self {
                    value: 0,
                    unknown: u64::MAX,
                });
            }
            Expr::Bin { op, lhs, rhs, .. } => {
                let (a, b) = (Self::of(lhs, relation)?, Self::of(rhs, relation)?);
                match op {
                    BinOp::And => {
                        let zeros = !(a.value | a.unknown) | !(b.value | b.unknown);
                        let unknown = (a.unknown | b.unknown) & !zeros;
                        return Some(Self {
                            value: a.value & b.value & !unknown,
                            unknown,
                        });
                    }
                    BinOp::Or => {
                        let ones = a.value | b.value;
                        return Some(Self {
                            value: ones,
                            unknown: (a.unknown | b.unknown) & !ones,
                        });
                    }
                    BinOp::Shl | BinOp::Shr if b.unknown == 0 && b.value < 64 => {
                        let moved = |bits: u64| {
                            if *op == BinOp::Shl {
                                bits << b.value
                            } else {
                                bits >> b.value
                            }
                        };
                        return Some(Self {
                            value: moved(a.value),
                            unknown: moved(a.unknown),
                        });
                    }
                    _ => {}
                }
            }
            _ => {}
        }
        let mut constant = expr.clone();
        for child in children_mut(&mut constant) {
            let bits = Self::of(child, relation)?;
            if bits.unknown != 0 {
                return None;
            }
            *child = Expr::number(bits.value);
        }
        evaluate(&constant, &|_| None).map(Self::known)
    }
}

/// The test that holds for the relations `truths` names: greater, less, equal and
/// unordered: whether the value is zero or not.
fn condition(truths: [bool; 4], args: &[Expr]) -> (Cond, Expr) {
    let (a, b) = (&args[..2], &args[2..]);
    let of = |op, first: &[Expr], second: &[Expr]| {
        Expr::apply(Operation::Extended(op), [first, second].concat())
    };
    let any = truths.iter().filter(|truth| **truth).count();
    // An unordered result belongs to the negation of a comparison.
    let negated = truths[3] && any > 1;
    let test = match truths.map(|truth| truth != negated) {
        [false, false, false, false] => Expr::number(0),
        [false, true, false, false] => of(ExtendedOp::Less, a, b),
        [true, false, false, false] => of(ExtendedOp::Less, b, a),
        [false, false, true, false] => of(ExtendedOp::Equal, a, b),
        [false, true, true, false] => of(ExtendedOp::LessEqual, a, b),
        [true, false, true, false] => of(ExtendedOp::LessEqual, b, a),
        [true, true, false, false] => Expr::bin(
            BinOp::Or,
            of(ExtendedOp::Less, a, b),
            of(ExtendedOp::Less, b, a),
        ),
        [false, false, false, true] => of(ExtendedOp::Unordered, a, b),
        // Ordered.
        _ => {
            let unordered = of(ExtendedOp::Unordered, a, b);
            Expr::truth(Cond::Eq, unordered, Expr::number(0))
        }
    };
    let cond = if negated { Cond::Eq } else { Cond::Ne };
    (cond, test)
}

#[cfg(test)]
mod tests;
