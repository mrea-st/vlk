use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;

use crate::ssa::{operand_demand, statement_demand};
use bitwise::{INPUTS, ONES, Table};
use polynomial::Polynomial;
use search::{Search, shorter};
use vlk_ir::ir::visit::{
    children, children_mut, faults, for_each_expr_read, reads_any, reads_memory, reads_register,
    rename_registers, statement_writes,
};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt, StmtKind};

mod bitwise;
mod polynomial;
mod search;
#[cfg(test)]
mod tests;

/// How many nodes one expression is looked at with, and how deep.
const NODES: usize = 20_000;
const DEPTH: usize = 1000;
/// The fewest nodes that something is gained from, and how many are looked at to find out
/// what an expression consists of.
const LEAST: usize = 7;
const SHAPE: usize = 1000;

/// Names from here on stand for what registers held before they were written again. No
/// code reads them, so an expression must do without.
const LOST: RegisterIndex = RegisterIndex::MAX / 2;

/// What the registers that a block has set hold, in terms of registers that were not written
/// since.
#[derive(Default)]
struct Held {
    values: FxHashMap<RegisterIndex, (RegRef, Expr)>,
    lost: RegisterIndex,
}

impl Held {
    fn get(&self, index: RegisterIndex) -> Option<&(RegRef, Expr)> {
        self.values.get(&index)
    }

    /// Brings what the registers hold past `stmt`.
    fn pass(&mut self, stmt: &Stmt) {
        // The value is that of the registers before the statement writes one of them.
        let set = match &stmt.kind {
            StmtKind::Assign { dest, value }
                if matches!(value, Expr::Bin { .. } | Expr::Reg { .. }) && total(value) =>
            {
                Some((*dest, value.clone()))
            }
            _ => None,
        };
        if let Some(set) = set {
            self.values.insert(LOST, set);
        }
        if !self.values.is_empty() {
            for written in statement_writes(stmt) {
                self.write(written);
            }
        }
        if let Some(set) = self.values.remove(&LOST) {
            self.values.insert(set.0.index, set);
        }
    }

    fn write(&mut self, register: RegisterIndex) {
        let value = self.values.remove(&register);
        if !self
            .values
            .values()
            .any(|(_, value)| reads_register(value, register))
        {
            return;
        }
        let Some(value) = value else {
            self.values
                .retain(|_, (_, value)| !reads_register(value, register));
            return;
        };
        self.lost += 1;
        let name = LOST + self.lost;
        let renamed = FxHashMap::from_iter([(register, name)]);
        for (_, value) in self.values.values_mut() {
            rename_registers(value, &renamed);
        }
        self.values.insert(name, value);
    }
}

/// What an expression is modulo a power of two.
#[derive(Clone)]
enum Form {
    Bits(Table),
    Sum(Polynomial),
}

impl Form {
    fn sum(self) -> Polynomial {
        match self {
            Form::Bits(table) => Polynomial::of(table),
            Form::Sum(sum) => sum,
        }
    }
}

/// A value that bitwise functions take as a whole.
enum Value {
    Whole(Expr),
    Sum(Polynomial),
}

struct Analysis<'a> {
    mask: u64,
    held: Option<&'a Held>,
    values: Vec<Value>,
    /// Whether a value comes more than once.
    repeats: bool,
    /// The amounts of the shifts taken as products, a bit for each.
    shifts: u64,
    forms: FxHashMap<RegisterIndex, Option<Form>>,
    nodes: usize,
}

impl<'a> Analysis<'a> {
    fn new(mask: u64, held: Option<&'a Held>) -> Self {
        Analysis {
            mask,
            held,
            values: Vec::new(),
            repeats: false,
            shifts: 0,
            forms: FxHashMap::default(),
            nodes: 0,
        }
    }

    fn form(&mut self, expr: &Expr, depth: usize) -> Option<Form> {
        self.nodes += 1;
        if self.nodes > NODES || depth > DEPTH {
            return None;
        }
        match expr {
            Expr::Const(value, _) => Some(match value & self.mask {
                0 => Form::Bits(0),
                value if value == self.mask => Form::Bits(ONES),
                value => Form::Sum(Polynomial::constant(value)),
            }),
            Expr::Reg { index, width } => {
                if self.fits(*width)
                    && let Some((dest, value)) = self.held.and_then(|held| held.get(*index))
                    && self.fits(dest.width)
                {
                    let form = match self.forms.get(index) {
                        Some(form) => {
                            self.repeats = true;
                            form.clone()
                        }
                        None => {
                            let form = self.form(value, depth + 1);
                            self.forms.insert(*index, form.clone());
                            form
                        }
                    };
                    if form.is_some() {
                        return form;
                    }
                }
                (*width <= 64).then(|| self.value(expr))?
            }
            _ if let Some((value, width)) = self.cut(expr) => {
                let value = replacement(value, width, self.held).unwrap_or_else(|| value.clone());
                let mask = vlk_ir::ir::semantics::mask(width.into());
                self.value(&Expr::bin(BinOp::And, value, Expr::number(mask)))
            }
            Expr::Bin {
                op: op @ (BinOp::And | BinOp::Or | BinOp::Xor),
                lhs,
                rhs,
                ..
            } => {
                let (a, b) = (self.form(lhs, depth + 1)?, self.form(rhs, depth + 1)?);
                let (a, b) = match (op, a, b) {
                    // All that counts is kept.
                    (BinOp::And, kept, Form::Bits(ONES)) => return Some(kept),
                    (_, a, b) => (self.bits(a)?, self.bits(b)?),
                };
                Some(Form::Bits(match op {
                    BinOp::And => a & b,
                    BinOp::Or => a | b,
                    _ => a ^ b,
                }))
            }
            Expr::Bin {
                op: op @ (BinOp::Add | BinOp::Sub | BinOp::Mul),
                lhs,
                rhs,
                ..
            } => {
                let mut a = self.form(lhs, depth + 1)?.sum();
                let b = self.form(rhs, depth + 1)?.sum();
                match op {
                    BinOp::Mul => a = a.times(&b)?,
                    BinOp::Add => a.add_scaled(&b, 1),
                    _ => a.add_scaled(&b, u64::MAX),
                }
                a.cut(self.mask);
                Some(Form::Sum(a))
            }
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
                ..
            } if let Expr::Const(shift, _) = **rhs => {
                let mut sum = self.form(lhs, depth + 1)?.sum();
                let factor = 1_u64.wrapping_shl(shift as u32);
                self.shifts |= factor;
                sum = sum.scaled(factor);
                sum.cut(self.mask);
                Some(Form::Sum(sum))
            }
            _ if total(expr) => self.value(expr),
            _ => None,
        }
    }

    /// The value that `expr` cuts to a width of less than what counts, and that width.
    fn cut<'e>(&self, expr: &'e Expr) -> Option<(&'e Expr, u8)> {
        match expr {
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if let Expr::Const(mask, _) = **rhs
                && ones(rhs)
                && mask < self.mask =>
            {
                Some((lhs, mask.count_ones() as u8))
            }
            _ => None,
        }
    }

    /// Whether `width` bits hold all that counts.
    fn fits(&self, width: u8) -> bool {
        self.mask.count_ones() <= u32::from(width)
    }

    fn value(&mut self, expr: &Expr) -> Option<Form> {
        if reads_any(expr, |register| register >= LOST) {
            return None;
        }
        let same = |value: &Value| match (value, expr) {
            (
                Value::Whole(Expr::Reg { index, width }),
                Expr::Reg {
                    index: other,
                    width: read,
                },
            ) => index == other && (width == read || self.fits(*width) && self.fits(*read)),
            (Value::Whole(held), expr) => held == expr,
            (Value::Sum(_), _) => false,
        };
        if let Some(at) = self.values.iter().position(same) {
            self.repeats = true;
            return Some(Form::Bits(INPUTS[at]));
        }
        self.hold(Value::Whole(expr.clone())).map(Form::Bits)
    }

    fn hold(&mut self, value: Value) -> Option<Table> {
        let input = INPUTS.get(self.values.len()).copied();
        self.values.extend(input.map(|_| value));
        input
    }

    /// The bitwise function of the values that `form` is, in which a sum that is none
    /// counts as one more value.
    fn bits(&mut self, form: Form) -> Option<Table> {
        let sum = match form {
            Form::Bits(table) => return Some(table),
            Form::Sum(sum) => sum,
        };
        if let Some(table) = sum.table(self.mask) {
            return Some(table);
        }
        let mut complement = Polynomial::constant(u64::MAX);
        complement.add_scaled(&sum, u64::MAX);
        complement.cut(self.mask);
        for (value, input) in self.values.iter().zip(INPUTS) {
            if let Value::Sum(held) = value
                && (*held == sum || *held == complement)
            {
                self.repeats = true;
                return Some(if *held == sum { input } else { !input });
            }
        }
        self.hold(Value::Sum(sum))
    }

    /// An expression of `sum`, looked for as far as it has fewer nodes than `limit`.
    fn shortest(&self, sum: &Polynomial, limit: usize) -> Option<Expr> {
        let mut values = Vec::with_capacity(self.values.len());
        for value in &self.values {
            let expr = match value {
                Value::Whole(expr) => expr.clone(),
                Value::Sum(sum) => self.of_values(sum, limit, &values),
            };
            if expr_size(&expr) >= limit {
                return None;
            }
            values.push(expr);
        }
        Some(self.of_values(sum, limit, &values))
    }

    fn of_values(&self, sum: &Polynomial, limit: usize, values: &[Expr]) -> Expr {
        let search = Search {
            mask: self.mask,
            limit,
            values,
            shifts: self.shifts,
        };
        // A value that is itself a sum may add up with the rest.
        let mut whole = sum.clone();
        let mut best = search.shortest(sum);
        if sum.number() == self.mask {
            let mut complement = sum.scaled(u64::MAX);
            complement.add([0; 4], u64::MAX);
            complement.cut(self.mask);
            let complement = search.shortest(&complement);
            best = shorter(
                best,
                Expr::bin(BinOp::Xor, complement, Expr::number(u64::MAX)),
            );
        }
        let held = &self.values[..values.len()];
        for (at, value) in held.iter().enumerate().rev() {
            if let Value::Sum(inner) = value
                && let Some(coefficient) = whole.0.remove(&[1 << at, 0, 0, 0])
            {
                whole.add_scaled(inner, coefficient);
                whole.cut(self.mask);
            }
        }
        if whole != *sum {
            best = shorter(best, search.shortest(&whole));
        }
        // And the rest may hold the sum that a value is.
        for (at, value) in held.iter().enumerate() {
            let Value::Sum(inner) = value else {
                continue;
            };
            let Some((factors, one)) = inner
                .0
                .iter()
                .find(|(_, coefficient)| [1, self.mask].contains(coefficient))
            else {
                continue;
            };
            let Some(coefficient) = whole.0.get(factors) else {
                continue;
            };
            let coefficient = coefficient.wrapping_mul(*one);
            let mut folded = whole.clone();
            folded.add_scaled(inner, coefficient.wrapping_neg());
            folded.add([1 << at, 0, 0, 0], coefficient);
            folded.cut(self.mask);
            best = shorter(best, search.shortest(&folded));
        }
        best
    }
}

/// Whether an expression can be left out or computed again.
fn total(expr: &Expr) -> bool {
    fn known(expr: &Expr) -> bool {
        !matches!(expr, Expr::Apply { .. }) && children(expr).into_iter().all(known)
    }
    known(expr) && !reads_memory(expr) && !faults(expr)
}

/// What decides whether an expression is worth a look.
#[derive(Default)]
struct Shape {
    nodes: usize,
    complements: bool,
    /// Whether an operation joins the bits of two values.
    joins: bool,
}

/// Whether an expression is a number with the lowest bits of one of the widths set.
fn ones(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(0xff | 0xffff | 0xffff_ffff | u64::MAX, _))
}

/// Whether an expression is a write of part of a register, `(r & keep) | value`, or joins one
/// with something.
fn writes_part(expr: &Expr) -> bool {
    let Expr::Bin {
        op: BinOp::Or,
        lhs,
        rhs,
        ..
    } = expr
    else {
        return false;
    };
    writes_part(lhs)
        || writes_part(rhs)
        || matches!(&**lhs, Expr::Bin { op: BinOp::And, lhs, rhs, .. }
            if matches!((&**lhs, &**rhs), (Expr::Reg { .. }, Expr::Const(..))))
}

/// Whether an expression has an operation on the bits of two values.
fn joins(expr: &Expr) -> bool {
    match expr {
        Expr::Bin {
            op: BinOp::And | BinOp::Or | BinOp::Xor,
            lhs,
            rhs,
            ..
        } if !matches!(
            (&**lhs, &**rhs),
            (Expr::Const(..), _) | (_, Expr::Const(..))
        ) =>
        {
            true
        }
        _ => children(expr).into_iter().any(joins),
    }
}

impl Shape {
    fn of(expr: &Expr, held: Option<&Held>) -> Self {
        let mut shape = Shape::default();
        shape.add(expr, held);
        shape
    }

    fn decided(&self) -> bool {
        self.nodes >= LEAST && self.joins
    }

    fn add(&mut self, expr: &Expr, held: Option<&Held>) {
        self.nodes += 1;
        if self.nodes > SHAPE || self.decided() {
            return;
        }
        if let Expr::Bin { op, lhs, rhs, .. } = expr {
            self.complements |= *op == BinOp::Xor && ones(rhs);
            if matches!(op, BinOp::And | BinOp::Or | BinOp::Xor) && !writes_part(expr) {
                self.joins |= ![lhs, rhs]
                    .iter()
                    .any(|operand| matches!(***operand, Expr::Const(..)));
            }
        }
        if let Expr::Reg { index, .. } = expr
            && let Some((_, value)) = held.and_then(|held| held.get(*index))
        {
            self.add(value, held);
        }
        // The parts of anything else are not taken apart with it.
        if let Expr::Bin {
            op:
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor | BinOp::Shl,
            lhs,
            rhs,
            ..
        } = expr
        {
            self.add(lhs, held);
            self.add(rhs, held);
        }
    }
}

fn replacement(expr: &Expr, width: u8, held: Option<&Held>) -> Option<Expr> {
    if !matches!(
        expr,
        Expr::Bin {
            op: BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::And
                | BinOp::Or
                | BinOp::Xor
                | BinOp::Shl,
            ..
        }
    ) {
        return None;
    }
    // A write of part of a register keeps its form, which tells the width of a result.
    if writes_part(expr) {
        return None;
    }
    let shape = Shape::of(expr, held);
    if shape.nodes < LEAST || !(shape.joins || shape.complements) {
        return None;
    }
    let mut analysis = Analysis::new(vlk_ir::ir::semantics::mask(width.into()), held);
    if analysis.cut(expr).is_some() {
        return None;
    }
    let sum = analysis.form(expr, 0)?.sum();
    if !(analysis.repeats || shape.complements) {
        return None;
    }
    let result = analysis.shortest(&sum, expr_size(expr))?;
    // Writing out scaled complements loses the form of an array index, which names the
    // fields of structures. They stay unless a register is read less often or no number is
    // left.
    (expr_size(&result) < expr_size(expr)
        && (shape.joins || reads(&result) < reads(expr) || !numbers(&result)))
    .then_some(result)
}

/// How many nodes an expression has without the masks that only cut it to a width.
fn expr_size(expr: &Expr) -> usize {
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if ones(rhs) => expr_size(lhs),
        _ => 1 + children(expr).into_iter().map(expr_size).sum::<usize>(),
    }
}

fn numbers(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(..)) || children(expr).into_iter().any(numbers)
}

/// How many places read a register.
fn reads(expr: &Expr) -> usize {
    let mut reads = 0;
    for_each_expr_read(expr, &mut |_| reads += 1);
    reads
}

/// Replaces what it can of an expression of which the bits `needed` count.
fn rewrite(expr: &mut Expr, needed: u64, held: &Held) -> usize {
    let width = (64 - needed.leading_zeros()) as u8;
    if width == 0 {
        return 0;
    }
    // Try the complete expression first, so simplifying one term cannot hide
    // a cancellation between several terms of a polynomial.
    let found = replacement(expr, width, Some(held)).or_else(|| match held.values.is_empty() {
        true => None,
        false => replacement(expr, width, None),
    });
    if let Some(result) = found {
        *expr = result;
        return 1;
    }
    let needs = operand_demand(expr, needed);
    children_mut(expr)
        .into_iter()
        .zip(needs)
        .map(|(child, needed)| rewrite(child, needed, held))
        .sum()
}

pub(super) fn simplify(ir: &mut FunctionIr) -> usize {
    crate::observer::checked("passes::mba::simplify", ir, simplify_unchecked)
}

fn simplify_unchecked(ir: &mut FunctionIr) -> usize {
    let mut changed = 0;
    for block in &mut ir.code.blocks {
        let mut held = Held::default();
        // What was set before matters to expressions that join the bits of values.
        let follows = block
            .stmts
            .iter()
            .any(|stmt| stmt.operands().into_iter().any(joins));
        for stmt in &mut block.stmts {
            let needs = statement_demand(stmt, |_| u64::MAX);
            for (operand, needed) in stmt.operands_mut().into_iter().zip(needs) {
                changed += rewrite(operand, needed, &held);
            }
            if follows {
                held.pass(stmt);
            }
        }
    }
    changed
}
