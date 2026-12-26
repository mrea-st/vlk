//! The tests code makes of the x87 status word: a comparison leaves one of four
//! patterns in it, and what a test of the word gives for each says which relations
//! of the two values it asks for.

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;

use super::sources::{Place, Sources};
use crate::passes::copies::DEEPEST;
use vlk_ir::ir::semantics::{evaluate, holds, mask};
use vlk_ir::ir::visit::{children, children_mut};
use vlk_ir::ir::{
    BinOp, Cond, Expr, ExtendedOp, FunctionIr, Operation, RELATIONS, Select, StmtKind,
};

pub fn settle_comparisons(ir: &mut FunctionIr) {
    if vlk_arch::arch::x87_registers(ir.isa).is_empty() || !compares(ir) {
        return;
    }
    crate::observer::checked("passes::x87::settle_comparisons", ir, settle)
}

fn compares(ir: &FunctionIr) -> bool {
    fn within(expr: &Expr) -> bool {
        relation(expr).is_some() || vlk_ir::ir::visit::children(expr).into_iter().any(within)
    }
    ir.code
        .blocks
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
    for block in 0..ir.code.blocks.len() {
        for position in 0..ir.code.blocks[block].stmts.len() {
            let mut stmt = ir.code.blocks[block].stmts[position].clone();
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
            ir.code.blocks[block].stmts[position] = stmt;
        }
    }
}

fn selects(expr: &mut Expr, test: &mut impl FnMut(&mut Cond, &mut u8, &mut Expr, &mut Expr)) {
    if let Some(Select {
        cond,
        width,
        lhs,
        rhs,
        ..
    }) = expr.as_select_mut()
    {
        test(cond, width, lhs, rhs);
    }
    for child in children_mut(expr) {
        selects(child, test);
    }
}

/// What a value is for each of [`RELATIONS`] the comparison may give, and whether it
/// reads the comparison.
#[derive(Clone, Copy)]
struct Given {
    bits: [Bits; 4],
    reads: bool,
}

/// The values a test depends on.
struct Followed<'a> {
    sources: &'a Sources,
    ir: &'a FunctionIr,
    /// The operands of the one comparison.
    compared: Option<Vec<Expr>>,
    /// The variables, each with the bits of it asked for, and none for one still followed.
    known: FxHashMap<(RegisterIndex, u64), Option<Given>>,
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
        let mut followed = Followed {
            sources: self,
            ir,
            compared: None,
            known: FxHashMap::default(),
        };
        let tested = mask(u32::from(width));
        let left = followed.given(lhs, tested, place, 0)?.bits;
        let right = followed.given(rhs, tested, place, 0)?.bits;
        let mut truths = [false; 4];
        for ((truth, left), right) in truths.iter_mut().zip(left).zip(right) {
            if (left.unknown | right.unknown) & tested != 0 {
                return None;
            }
            *truth = holds(cond, left.value, right.value, u32::from(width));
        }
        Some((followed.compared?, truths))
    }
}

impl Followed<'_> {
    /// What `expr`, read at `place`, is; none when it reads anything but the comparison and
    /// words of the unit's own, or when the operands of the comparison have changed since.
    /// The bits outside `asked` may come out otherwise.
    fn given(&mut self, expr: &Expr, asked: u64, place: Place, depth: usize) -> Option<Given> {
        let alike = |bits| {
            Some(Given {
                bits: [bits; 4],
                reads: false,
            })
        };
        if asked == 0 {
            return alike(Bits::known(0));
        }
        if let Some(args) = relation(expr) {
            if self.compared.as_ref().is_some_and(|known| known != args) {
                return None;
            }
            self.compared = Some(args.clone());
            return Some(Given {
                bits: RELATIONS.map(Bits::known),
                reads: true,
            });
        }
        match expr {
            Expr::Const(value, _) => alike(Bits::known(*value)),
            Expr::Reg { index, .. } if self.sources.words.contains(index) => alike(Bits {
                value: 0,
                unknown: u64::MAX,
            }),
            Expr::Reg { index, width } => self.variable(*index, *width, asked, place, depth),
            Expr::Load { .. } => None,
            _ => {
                let first = match expr {
                    Expr::Bin { op, rhs, .. } => asked_of_first(*op, asked, rhs),
                    _ => None,
                };
                let each = match expr {
                    Expr::Bin {
                        op: BinOp::And | BinOp::Or | BinOp::Xor,
                        ..
                    } => asked,
                    _ => u64::MAX,
                };
                let parts: Vec<Given> = children(expr)
                    .into_iter()
                    .enumerate()
                    .map(|(number, part)| {
                        let asked = first.filter(|_| number == 0).unwrap_or(each);
                        self.given(part, asked, place, depth)
                    })
                    .collect::<Option<_>>()?;
                let mut bits = [Bits::known(0); 4];
                for (relation, bits) in bits.iter_mut().enumerate() {
                    let parts: Vec<Bits> = parts.iter().map(|part| part.bits[relation]).collect();
                    *bits = Bits::of(expr, &parts)?;
                }
                Some(Given {
                    bits,
                    reads: parts.iter().any(|part| part.reads),
                })
            }
        }
    }

    fn variable(
        &mut self,
        index: RegisterIndex,
        width: u8,
        asked: u64,
        place: Place,
        depth: usize,
    ) -> Option<Given> {
        let kept = mask(u32::from(width));
        let definition = self.sources.single.get(&index)?;
        if depth == DEEPEST || definition.dest.width < width {
            return None;
        }
        let key = (index, asked & kept);
        let mut given = match self.known.get(&key).copied() {
            Some(known) => known?,
            None => {
                self.known.insert(key, None);
                let given = self.given(&definition.value, key.1, definition.at, depth + 1)?;
                self.known.insert(key, Some(given));
                given
            }
        };
        if let Some(args) = &self.compared
            && given.reads
            && !self.sources.unchanged(self.ir, args, definition.at, place)
        {
            return None;
        }
        for bits in &mut given.bits {
            bits.value &= kept;
            bits.unknown &= kept;
        }
        Some(given)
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

/// The bits of a value that do not depend on a word of the unit's own, and which do.
#[derive(Clone, Copy)]
struct Bits {
    value: u64,
    unknown: u64,
}

impl Bits {
    fn known(value: u64) -> Self {
        Self { value, unknown: 0 }
    }

    /// What `expr` gives where its operands are `parts`.
    fn of(expr: &Expr, parts: &[Self]) -> Option<Self> {
        if let (Expr::Bin { op, .. }, [a, b]) = (expr, parts) {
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
        if parts.iter().any(|part| part.unknown != 0) {
            return None;
        }
        let mut constant = expr.clone();
        for (child, part) in children_mut(&mut constant).into_iter().zip(parts) {
            *child = Expr::number(part.value);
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
            Expr::holds(Cond::Eq, 64, unordered, Expr::number(0))
        }
    };
    let cond = if negated { Cond::Eq } else { Cond::Ne };
    (cond, test)
}

#[cfg(test)]
mod tests;
