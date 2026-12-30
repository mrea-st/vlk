//! Updates of a variable by a constant that stay within the values of its signed type.

use std::collections::BTreeMap;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::{RegisterIndex, stack_pointer};

use super::loop_tests::{Test, Values};
use crate::ssa::ENTRY;
use crate::ssa::ranges::{Fact, MAX_GUARD_DEPTH};

use vlk_ir::ir::cfg::Cfg;
use vlk_ir::ir::frame::{Address, VolatileSlots, frame_slot};
use vlk_ir::ir::semantics::{mask, sign_extend};
use vlk_ir::ir::visit::{
    children, children_mut, collect_reads, reads_memory, statement_writes_register, unmasked,
    unused_temporaries,
};
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, Operation, RegRef, Select, Stmt, StmtKind};

/// The steps of a function that never leave the values of a signed type: by the instruction
/// each comes from, the register and the width of the type, what it adds.
pub type ExactSteps = FxHashMap<(u64, RegisterIndex, u32), i64>;

/// The register `stmt` adds a constant to, and the constant as a signed number, when the low
/// `bits` of what it writes back are those of the sum.
#[must_use]
pub fn step(stmt: &Stmt, bits: u32) -> Option<(RegisterIndex, i64)> {
    let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
        return None;
    };
    let Expr::Bin {
        op: op @ (BinOp::Add | BinOp::Sub),
        lhs,
        rhs,
        ..
    } = low(value, bits)
    else {
        return None;
    };
    let (Expr::Reg { index, width }, Expr::Const(by, _)) = (low(lhs, bits), rhs.as_ref()) else {
        return None;
    };
    let by = sign_extend(by & mask(bits), bits);
    let by = if *op == BinOp::Add {
        by
    } else {
        by.checked_neg()?
    };
    (*index == dest.index && u32::from((*width).min(dest.width)) >= bits && by != 0)
        .then_some((dest.index, by))
}

/// `expr` without the masks and extensions around it that keep its low `bits`.
fn low(expr: &Expr, bits: u32) -> &Expr {
    match unmasked(expr, bits) {
        Expr::SignExtend { value, width } if u32::from(*width) * 8 >= bits => low(value, bits),
        expr => expr,
    }
}

pub(super) fn exact_steps(ir: &FunctionIr, values: &Values<'_>) -> ExactSteps {
    let mut verdicts: FxHashMap<(u64, RegisterIndex, u32), Option<i64>> = FxHashMap::default();
    for (block, contents) in ir.code.blocks.iter().enumerate() {
        for (position, stmt) in contents.stmts.iter().enumerate() {
            let Some(at) = stmt.at else {
                continue;
            };
            for bits in [32, 64] {
                let Some((register, by)) = step(stmt, bits) else {
                    continue;
                };
                let exact = Step::of(values, (block, position), by, bits)
                    .is_some_and(|step| step.exact())
                    .then_some(by);
                // One instruction can be in several blocks once they are copied.
                verdicts
                    .entry((at, register, bits))
                    .and_modify(|known| *known = known.filter(|known| exact == Some(*known)))
                    .or_insert(exact);
            }
        }
    }
    verdicts
        .into_iter()
        .filter_map(|(key, by)| Some((key, by?)))
        .collect()
}

/// The steps of slots of the frame that never leave the values of a signed type: by the
/// instruction each comes from, the slot and the width of the type, what it adds.
pub type ExactSlotSteps = FxHashMap<(u64, i64, u32), i64>;

/// The exact steps of `slots`, each a variable of its own in C with its distance from the
/// stack pointer and its bytes: nothing changes one but the stores that name it.
#[must_use]
pub fn exact_slot_steps(
    ir: &FunctionIr,
    slots: impl IntoIterator<Item = (i64, u8)>,
) -> ExactSlotSteps {
    let sp = stack_pointer(ir.isa);
    let volatile = VolatileSlots::of(ir);
    let mut slots: BTreeMap<i64, u8> = slots
        .into_iter()
        .filter(|&(slot, bytes)| !volatile.hold(Address::stack(slot), bytes))
        .collect();
    let code = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let cfg = Cfg::of(ir);
    if code.clone().any(|stmt| statement_writes_register(stmt, sp))
        || (0..cfg.len()).any(|block| !cfg.landing_pads(block).is_empty())
    {
        return ExactSlotSteps::default();
    }
    let whole = |addr: &Expr, bytes: u8, slots: &BTreeMap<i64, u8>| {
        frame_slot(addr, 0, sp).filter(|slot| slots.get(slot) == Some(&bytes))
    };
    for stmt in code {
        let stored = match &stmt.kind {
            StmtKind::Store { addr, width, .. } => whole(addr, *width, &slots).map(|_| addr),
            _ => None,
        };
        let mut pending: Vec<&Expr> = stmt.operands().into_iter().collect();
        pending.retain(|operand| stored.is_none_or(|addr| !std::ptr::eq(*operand, addr)));
        while let Some(expr) = pending.pop() {
            match expr {
                Expr::Load { addr, width, .. } if whole(addr, *width, &slots).is_some() => {}
                _ => match frame_slot(expr, 0, sp) {
                    Some(place) => {
                        slots.retain(|slot, bytes| {
                            !(*slot..*slot + i64::from(*bytes)).contains(&place)
                        });
                    }
                    None => pending.extend(children(expr)),
                },
            }
        }
    }
    let variables: BTreeMap<i64, (RegisterIndex, u8)> = (slots.into_iter())
        .zip(unused_temporaries(ir))
        .map(|((slot, bytes), register)| (slot, (register, bytes)))
        .collect();
    let mut ir = ir.clone();
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for operand in stmt.operands_mut() {
            read_variables(operand, &variables, sp);
        }
        if let StmtKind::Store {
            addr, value, width, ..
        } = &stmt.kind
            && let Some(&(index, bytes)) =
                frame_slot(addr, 0, sp).and_then(|slot| variables.get(&slot))
            && bytes == *width
        {
            stmt.kind = StmtKind::Assign {
                dest: RegRef::new(index, bytes * 8),
                value: value.clone(),
            };
        }
    }
    let Some(ssa) = crate::ssa::build(&ir) else {
        return ExactSlotSteps::default();
    };
    let steps = exact_steps(&ir, &Values::of(&ir, &ssa));
    let slots: FxHashMap<RegisterIndex, i64> = (variables.iter())
        .map(|(slot, (register, _))| (*register, *slot))
        .collect();
    (steps.into_iter())
        .filter_map(|((at, register, bits), by)| Some(((at, *slots.get(&register)?, bits), by)))
        .collect()
}

fn read_variables(
    expr: &mut Expr,
    variables: &BTreeMap<i64, (RegisterIndex, u8)>,
    sp: RegisterIndex,
) {
    if let Expr::Load {
        addr,
        width,
        signed,
    } = expr
        && let Some(&(index, bytes)) = frame_slot(addr, 0, sp).and_then(|slot| variables.get(&slot))
        && bytes == *width
    {
        let value = Expr::reg(index, bytes * 8);
        *expr = if *signed {
            Expr::SignExtend {
                value: Box::new(value),
                width: bytes,
            }
        } else {
            value
        };
        return;
    }
    for child in children_mut(expr) {
        read_variables(child, variables, sp);
    }
}

/// A statement that adds `by` to the value `before`, which gives `after`, as signed numbers
/// of `bits` bits.
struct Step<'a> {
    values: &'a Values<'a>,
    block: usize,
    before: Expr,
    after: Expr,
    by: i64,
    bits: u32,
}

impl<'a> Step<'a> {
    fn of(values: &'a Values<'a>, at: (usize, usize), by: i64, bits: u32) -> Option<Self> {
        let StmtKind::Assign { dest, value, .. } =
            &values.ssa.ir.code.blocks[at.0].stmts[at.1].kind
        else {
            return None;
        };
        let Expr::Bin { lhs, .. } = low(value, bits) else {
            return None;
        };
        Some(Self {
            values,
            block: at.0,
            before: values.source(low(lhs, bits), bits as u8),
            after: values.source(&Expr::reg(dest.index, 64), bits as u8),
            by,
            bits,
        })
    }

    fn exact(&self) -> bool {
        let ranges = &self.values.ranges;
        let before = self.kept(&self.before);
        self.fits(&before, ranges.eval(&before, self.block, MAX_GUARD_DEPTH))
            || self.tested(&self.before, self.values.edges_above(None, self.block))
            || self.header().is_some_and(|(header, args)| {
                self.fits_from_everywhere(header, args) || self.stops_at_a_bound(header, args)
            })
    }

    /// The part of `value` that is stepped.
    fn kept(&self, value: &Expr) -> Expr {
        value.clone().low(self.bits as u8)
    }

    /// Whether `value`, of which `fact` is known, can be stepped.
    fn fits(&self, value: &Expr, fact: Option<Fact>) -> bool {
        fact.is_some_and(|fact| {
            let (least, most) = self.values.ranges.signed_bounds(value, fact, self.bits);
            self.stays(if self.by > 0 { most } else { least })
        })
    }

    fn stays(&self, value: i64) -> bool {
        value
            .checked_add(self.by)
            .is_some_and(|sum| sign_extend(sum as u64 & mask(self.bits), self.bits) == sum)
    }

    /// Whether a branch on one of `edges` is taken only where `value`, on the side it is
    /// stepped to, is within a number that can be stepped.
    fn tested(&self, value: &Expr, mut edges: impl Iterator<Item = (usize, usize)>) -> bool {
        edges.any(|(from, to)| {
            self.values.compared_on(from, to).into_iter().any(|test| {
                let width = u32::from(test.width);
                let whole = width == self.bits
                    || matches!(&test.lhs, Expr::SignExtend { width: extended, .. }
                            if width > self.bits && u32::from(*extended) * 8 == self.bits);
                if !whole
                    || self
                        .values
                        .source(low(&test.lhs, self.bits), self.bits as u8)
                        != *value
                {
                    return false;
                }
                let Some(limit) = self.values.ranges.eval(&test.rhs, from, MAX_GUARD_DEPTH) else {
                    return false;
                };
                let (least, most) = self.values.ranges.signed_bounds(&test.rhs, limit, width);
                let last = match (test.cond, self.by > 0) {
                    (Cond::Lt, true) => most.checked_sub(1),
                    (Cond::Le, true) => Some(most),
                    (Cond::Gt, false) => least.checked_add(1),
                    (Cond::Ge, false) => Some(least),
                    _ => None,
                };
                last.is_some_and(|last| self.stays(last))
            })
        })
    }

    /// The block that chooses the stepped value by the way it was entered, and what it is on
    /// each way.
    fn header(&self) -> Option<(usize, &'a [RegisterIndex])> {
        let Expr::Reg { index, .. } = self.before else {
            return None;
        };
        let block = *self.values.blocks.get(&index)?;
        let phi = (self.values.ssa.phis[block].iter()).find(|phi| phi.value == index)?;
        Some((block, &phi.args))
    }

    /// The ways into `header` that can be taken, with what the stepped value is on each; an
    /// entry of the function is one too.
    fn ways(
        &self,
        header: usize,
        args: &'a [RegisterIndex],
    ) -> impl Iterator<Item = (usize, Expr)> {
        (self.values.ssa.predecessors[header].iter().zip(args))
            .filter(|(from, _)| **from == ENTRY || self.values.ranges.executable(**from))
            .map(|(from, arg)| {
                let arg = Expr::reg(*arg, 64);
                (*from, self.values.source(&arg, self.bits as u8))
            })
    }

    /// Whether the value can be stepped on every way into `header`, as it then can be until
    /// it changes.
    fn fits_from_everywhere(&self, header: usize, args: &'a [RegisterIndex]) -> bool {
        self.ways(header, args).all(|(from, value)| {
            let kept = self.kept(&value);
            value == self.before
                || from != ENTRY
                    && (self.fits(&kept, self.values.ranges.eval_on(&kept, from, header))
                        || self.tested(&value, self.values.edges_above(Some((from, header)), from)))
        })
    }

    /// Whether the loop of `header` steps the value from one side of a bound that it does
    /// not change, by a part of the distance, and never steps on from the bound.
    fn stops_at_a_bound(&self, header: usize, args: &'a [RegisterIndex]) -> bool {
        let values = self.values;
        let (latches, entries): (Vec<_>, Vec<_>) = self
            .ways(header, args)
            .partition(|(from, _)| *from != ENTRY && values.dominates(header, *from));
        let body = values
            .ssa
            .cfg
            .loop_body(header, latches.iter().map(|(from, _)| *from).collect());
        if !body.contains(&self.block)
            || !(latches.iter()).all(|(_, value)| *value == self.before || *value == self.after)
        {
            return false;
        }
        let bounds = |value: &Expr, edge, block| -> Vec<Expr> {
            (values.edges_above(edge, block))
                .filter(|(from, _)| body.contains(from))
                .flat_map(|edge| self.unequal(value, edge, &body))
                .collect()
        };
        let (up_to, below) = if self.by > 0 {
            (Cond::Le, Cond::Lt)
        } else {
            (Cond::Ge, Cond::Gt)
        };
        let starts = |cond, bound: &Expr| {
            (entries.iter()).all(|(from, value)| {
                *from != ENTRY && self.starts(value, cond, bound, (*from, header))
            })
        };
        if (bounds(&self.before, None, self.block).iter()).any(|bound| starts(up_to, bound)) {
            return true;
        }
        let mut after = (latches.iter())
            .filter(|(_, value)| *value == self.after)
            .map(|(from, _)| bounds(&self.after, Some((*from, header)), *from));
        let Some(mut common) = after.next() else {
            return false;
        };
        for other in after {
            common.retain(|bound| other.contains(bound));
        }
        common.iter().any(|bound| starts(below, bound))
    }

    /// What `value` is not equal to where `edge` is taken, if it is the same in every pass of
    /// the loop `body`.
    fn unequal(&self, value: &Expr, edge: (usize, usize), body: &FxHashSet<usize>) -> Option<Expr> {
        let values = self.values;
        // Two such numbers are the same when their low bits are.
        let unsigned = |expr: &Expr| {
            (values.ranges.eval(expr, edge.0, MAX_GUARD_DEPTH))
                .is_some_and(|fact| fact.hi <= mask(self.bits))
        };
        let signed = |expr: &Expr| {
            (values.ranges.eval(expr, edge.0, MAX_GUARD_DEPTH)).is_some_and(|fact| {
                let (least, most) = values.ranges.signed_bounds(expr, fact, 64);
                let end = (mask(self.bits) >> 1) as i64;
                -end - 1 <= least && most <= end
            })
        };
        let source = |expr: &Expr| values.source(low(expr, self.bits), self.bits as u8);
        (values.compared_on(edge.0, edge.1).into_iter())
            .filter(|test| {
                let width = u32::from(test.width);
                test.cond == Cond::Ne
                    && source(&test.lhs) == *value
                    && (width == self.bits
                        || width == 64
                            && (unsigned(&test.lhs) && unsigned(&test.rhs)
                                || signed(&test.lhs) && signed(&test.rhs)))
            })
            .map(|test| source(&test.rhs))
            .find(|bound| {
                let mut read = FxHashSet::default();
                collect_reads(bound, &mut read);
                !changes_by_itself(bound)
                    && !(read.iter())
                        .any(|value| values.blocks.get(value).is_some_and(|at| body.contains(at)))
            })
    }

    /// Whether `cond` holds of `value` and `bound` where `edge` enters the loop, and steps
    /// from the one can end at the other.
    fn starts(&self, value: &Expr, cond: Cond, bound: &Expr, edge: (usize, usize)) -> bool {
        let test = Test {
            at: None,
            cond,
            width: self.bits as u8,
            lhs: self.kept(value),
            rhs: self.kept(bound),
        };
        let by = self.by.unsigned_abs();
        let whole_steps = || {
            let fact = |expr| self.values.ranges.eval_on(expr, edge.0, edge.1);
            let (Some(value), Some(bound)) = (fact(&test.lhs), fact(&test.rhs)) else {
                return false;
            };
            let known = |fact: Fact| (fact.zeros | fact.ones) & (by - 1) == by - 1;
            by.is_power_of_two()
                && known(value)
                && known(bound)
                && (value.ones ^ bound.ones) & (by - 1) == 0
        };
        (by == 1 || whole_steps()) && self.values.holds(&test, edge.0, edge.1).is_some()
    }
}

/// Whether `expr` can be another value each time it is computed from the same registers.
pub(super) fn changes_by_itself(expr: &Expr) -> bool {
    reads_memory(expr)
        || matches!(
            expr,
            Expr::Apply {
                op: Operation::Undefined,
                ..
            }
        )
        || vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(changes_by_itself)
}

/// The comparison a test makes, seen through a flag it makes of one: a
/// test of whether `cond ? 1 : 0` is zero.
pub(super) fn compared<'e>(
    cond: Cond,
    width: u8,
    lhs: &'e Expr,
    rhs: &'e Expr,
) -> Option<(Cond, u8, &'e Expr, &'e Expr)> {
    let Some(Select {
        cond: inner,
        width: inner_width,
        lhs: left,
        rhs: right,
        then,
        els,
        ..
    }) = lhs.as_select()
    else {
        return Some((cond, width, lhs, rhs));
    };
    let holds = match (then, els, rhs, cond) {
        (Expr::Const(1, _), Expr::Const(0, _), Expr::Const(0, _), Cond::Ne)
        | (Expr::Const(0, _), Expr::Const(1, _), Expr::Const(0, _), Cond::Eq) => true,
        (Expr::Const(1, _), Expr::Const(0, _), Expr::Const(0, _), Cond::Eq)
        | (Expr::Const(0, _), Expr::Const(1, _), Expr::Const(0, _), Cond::Ne) => false,
        _ => return None,
    };
    let inner = if holds { *inner } else { inner.invert() };
    Some((inner, *inner_width, left, right))
}

#[cfg(test)]
mod tests;
