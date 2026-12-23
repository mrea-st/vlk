//! Strength reduction turns a loop over a count into one that moves a value,
//! most often a pointer, by a constant step and stops when it reaches its
//! start plus the count times the step. Undone, the value keeps its start, a
//! counter counts the steps, each read of the value is the start plus the
//! step times the counter, and the exit compares the counter with the count.
//!
//! The loop is rewritten only when that removes the end value: the exit
//! compares the stepped value for equality with an end computed from its
//! start, nothing else reads that end, and nothing after the loop reads the
//! stepped value. The pointer form and the count form are equally short
//! otherwise, and the count is what the source most likely wrote.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::cfg::{Dominators, all_successors, live_in, opaque};
use vlk_ir::ir::def_use::{Definitions, Reads};
use vlk_ir::ir::semantics::{self, mask, operand_width};
use vlk_ir::ir::visit::{children_mut, reads_memory, statement_reads_register};
use vlk_ir::ir::{
    BinOp, Cond, Expr, FunctionIr, RegRef, Stmt, StmtKind, VALUE_BASE, VARIABLE_BASE,
};

pub fn count_stepped_loops(ir: &mut FunctionIr) {
    crate::passes::checked("passes::induction::count_stepped_loops", ir, |ir| {
        // Rewriting one loop leaves what is known of the blocks of another
        // true; loops that share a block wait for the next round.
        while rewrite_apart(ir) {}
    });
}

/// Rewrites loops that have no block in common, and says whether any was.
fn rewrite_apart(ir: &mut FunctionIr) -> bool {
    let mut touched: FxHashSet<usize> = FxHashSet::default();
    let mut changed = false;
    for rewrite in candidates(ir) {
        let mut blocks = rewrite.body.iter().chain(&rewrite.entries);
        if blocks.any(|block| touched.contains(block)) || !rewrite.apply(ir) {
            continue;
        }
        touched.extend(rewrite.body.iter().chain(&rewrite.entries));
        changed = true;
    }
    changed
}

/// `Σ coefficient · atom + constant`, modulo the width it was taken at.
#[derive(Clone, Debug, PartialEq)]
pub struct Affine {
    pub terms: Vec<(Expr, u64)>,
    pub constant: u64,
}

impl Affine {
    fn constant(value: u64) -> Self {
        Self {
            terms: Vec::new(),
            constant: value,
        }
    }

    fn atom(expr: Expr) -> Self {
        Self {
            terms: vec![(expr, 1)],
            constant: 0,
        }
    }

    fn plus(mut self, other: Self) -> Self {
        for (atom, coefficient) in other.terms {
            match self
                .terms
                .iter_mut()
                .find(|(existing, _)| *existing == atom)
            {
                Some((_, sum)) => *sum = sum.wrapping_add(coefficient),
                None => self.terms.push((atom, coefficient)),
            }
        }
        self.constant = self.constant.wrapping_add(other.constant);
        self
    }

    fn times(mut self, factor: u64) -> Self {
        for (_, coefficient) in &mut self.terms {
            *coefficient = coefficient.wrapping_mul(factor);
        }
        self.constant = self.constant.wrapping_mul(factor);
        self
    }

    fn reduced(mut self, bits: u32) -> Self {
        let mask = mask(bits);
        for (_, coefficient) in &mut self.terms {
            *coefficient &= mask;
        }
        self.terms.retain(|(_, coefficient)| *coefficient != 0);
        self.constant &= mask;
        self
    }

    fn minus(self, other: Self, bits: u32) -> Self {
        self.plus(other.times(u64::MAX)).reduced(bits)
    }
}

/// The affine form of `expr` modulo 2^bits. A register read at least that
/// wide is the same atom at any such width, so the narrowest of them stands
/// for it.
pub fn affine(expr: &Expr, bits: u32) -> Affine {
    let form = match expr {
        Expr::Const(value) => Affine::constant(*value),
        Expr::Reg { index, width } if u32::from(*width) >= bits => {
            let narrowest = [8, 16, 32, 64]
                .into_iter()
                .find(|width| u32::from(*width) >= bits)
                .unwrap_or(64);
            Affine::atom(Expr::reg(*index, narrowest))
        }
        Expr::Bin { op, lhs, rhs } => match (op, lhs.as_ref(), rhs.as_ref()) {
            (BinOp::Add, _, _) => affine(lhs, bits).plus(affine(rhs, bits)),
            (BinOp::Sub, _, _) => affine(lhs, bits).minus(affine(rhs, bits), bits),
            (BinOp::Mul, _, Expr::Const(factor)) => affine(lhs, bits).times(*factor),
            (BinOp::Mul, Expr::Const(factor), _) => affine(rhs, bits).times(*factor),
            (BinOp::Shl, _, Expr::Const(count)) if *count < 64 => {
                affine(lhs, bits).times(1 << count)
            }
            (BinOp::And, _, Expr::Const(kept)) if kept & mask(bits) == mask(bits) => {
                affine(lhs, bits)
            }
            // `(y << a) >> b` with a >= b keeps the low 64 - a bits of y,
            // moved up by a - b.
            (
                BinOp::Shr,
                Expr::Bin {
                    op: BinOp::Shl,
                    lhs: value,
                    rhs: up,
                },
                Expr::Const(down),
            ) if let Expr::Const(up @ ..64) = up.as_ref()
                && up >= down =>
            {
                let low = Expr::bin(
                    BinOp::And,
                    *value.clone(),
                    Expr::Const(mask(64 - *up as u32)),
                );
                affine(&low, bits).times(1 << (up - down))
            }
            _ => Affine::atom(expr.clone()),
        },
        Expr::SignExtend { value, width } if u32::from(*width) * 8 >= bits => affine(value, bits),
        _ => Affine::atom(expr.clone()),
    };
    form.reduced(bits)
}

/// The inverse of an odd number modulo 2^64.
fn inverse(odd: u64) -> u64 {
    let mut inverse = odd;
    for _ in 0..6 {
        inverse = inverse.wrapping_mul(2u64.wrapping_sub(odd.wrapping_mul(inverse)));
    }
    inverse
}

/// The expression of `form`, whose coefficients and constant count modulo
/// 2^bits: one above half of that is subtracted as its negation.
fn expression(form: &Affine, bits: u32) -> Expr {
    let half = 1u64 << (bits - 1);
    let scaled = |atom: &Expr, factor: u64| {
        if factor == 1 {
            atom.clone()
        } else if factor.is_power_of_two() {
            Expr::bin(
                BinOp::Shl,
                atom.clone(),
                Expr::Const(u64::from(factor.trailing_zeros())),
            )
        } else {
            Expr::bin(BinOp::Mul, atom.clone(), Expr::Const(factor))
        }
    };
    let negative = |value: u64| value > half;
    let mut sum: Option<Expr> = None;
    for (atom, coefficient) in form.terms.iter().filter(|(_, c)| !negative(*c)) {
        let term = scaled(atom, *coefficient);
        sum = Some(match sum {
            None => term,
            Some(sum) => Expr::bin(BinOp::Add, sum, term),
        });
    }
    let mut sum = sum.unwrap_or(Expr::Const(0));
    for (atom, coefficient) in form.terms.iter().filter(|(_, c)| negative(*c)) {
        let magnitude = coefficient.wrapping_neg() & mask(bits);
        sum = Expr::bin(BinOp::Sub, sum, scaled(atom, magnitude));
    }
    match form.constant {
        0 => sum,
        constant if negative(constant) => Expr::bin(
            BinOp::Sub,
            sum,
            Expr::Const(constant.wrapping_neg() & mask(bits)),
        ),
        constant => Expr::bin(BinOp::Add, sum, Expr::Const(constant)),
    }
}

struct Loop {
    header: usize,
    body: FxHashSet<usize>,
}

struct Graph {
    successors: Vec<Vec<usize>>,
    predecessors: Vec<Vec<usize>>,
    dominators: Dominators,
}

impl Graph {
    fn new(ir: &FunctionIr) -> Self {
        let successors = all_successors(ir);
        let predecessors = vlk_ir::ir::cfg::predecessors(&successors);
        let dominators = Dominators::new(&successors, &predecessors);
        Self {
            successors,
            predecessors,
            dominators,
        }
    }

    fn reachable(&self, block: usize) -> bool {
        self.dominators.reachable(block)
    }

    fn dominates(&self, a: usize, b: usize) -> bool {
        self.reachable(b) && self.dominators.dominates(a, b)
    }

    /// The innermost loops: a header with one back edge, from the latch,
    /// and no other cycle in the blocks that reach the latch without it.
    fn innermost_loops(&self) -> Vec<Loop> {
        let mut loops = Vec::new();
        for header in 0..self.successors.len() {
            if !self.reachable(header) {
                continue;
            }
            let latches: Vec<usize> = self.predecessors[header]
                .iter()
                .copied()
                .filter(|block| self.dominates(header, *block))
                .collect();
            let [latch] = latches.as_slice() else {
                continue;
            };
            let mut body: FxHashSet<usize> = [header, *latch].into_iter().collect();
            let mut pending = vec![*latch];
            while let Some(block) = pending.pop() {
                if block == header {
                    continue;
                }
                for predecessor in &self.predecessors[block] {
                    if self.reachable(*predecessor) && body.insert(*predecessor) {
                        pending.push(*predecessor);
                    }
                }
            }
            let nested = body.iter().any(|block| {
                self.successors[*block].iter().any(|next| {
                    body.contains(next)
                        && self.dominates(*next, *block)
                        && (*next, *block) != (header, *latch)
                })
            });
            if !nested {
                loops.push(Loop { header, body });
            }
        }
        loops
    }
}

/// A place in the function: a block and a statement in it.
type Point = (usize, usize);

struct Rewrite {
    stepped: u16,
    counter_width: u8,
    step: i128,
    /// The bits the stepped value's recurrence holds in.
    modulus: u32,
    /// Whether the stepped value has no bits above those.
    bounded: bool,
    /// What the stepped value starts as, when it reads as an element of
    /// an array: a register the loop keeps, and a constant offset.
    origin: Option<(Expr, u32)>,
    increment: Point,
    exit: Point,
    bound: Expr,
    body: FxHashSet<usize>,
    entries: Vec<usize>,
}

/// The rewrites of the innermost loops, those of one loop in turn.
fn candidates(ir: &FunctionIr) -> Vec<Rewrite> {
    let graph = Graph::new(ir);
    let mut loops = graph.innermost_loops();
    loops.retain(|found| {
        !found.body.iter().any(|block| {
            opaque(&ir.blocks[*block])
                || ir.blocks[*block]
                    .stmts
                    .iter()
                    .any(|stmt| matches!(&stmt.kind, StmtKind::Machine { .. }))
        })
    });
    if loops.is_empty() {
        return Vec::new();
    }
    let facts = Facts {
        ir,
        graph,
        definitions: Definitions::new(&ir.blocks),
        reads: Reads::new(&ir.blocks),
        live: live_in(ir),
    };
    let mut rewrites = Vec::new();
    for found in &loops {
        for &block in &found.body {
            let Some(Stmt {
                kind:
                    StmtKind::Brif {
                        cond: cond @ (Cond::Eq | Cond::Ne),
                        lhs,
                        rhs,
                        target,
                        ..
                    },
                ..
            }) = ir.blocks[block].stmts.last()
            else {
                continue;
            };
            // The test leaves the loop when its values are equal, so it
            // never sees a count past the first that matches.
            let taken = ir.blocks.iter().position(|next| next.start == *target);
            let equal = match cond {
                Cond::Eq => taken,
                _ => Some(block + 1),
            };
            if facts.graph.successors[block].len() != 2
                || equal.is_none_or(|equal| found.body.contains(&equal))
            {
                continue;
            }
            let exit = (block, ir.blocks[block].stmts.len() - 1);
            rewrites.extend(facts.candidate(found, exit, lhs, rhs));
            rewrites.extend(facts.candidate(found, exit, rhs, lhs));
        }
    }
    rewrites
}

/// What the search for rewrites knows of the function.
struct Facts<'a> {
    ir: &'a FunctionIr,
    graph: Graph,
    definitions: Definitions,
    reads: Reads,
    live: Vec<FxHashSet<u16>>,
}

impl Facts<'_> {
    /// The rewrite of the loop `found` that leaves by the test `exit`, of
    /// `compared` with `end`.
    fn candidate(&self, found: &Loop, exit: Point, compared: &Expr, end: &Expr) -> Option<Rewrite> {
        let Self {
            ir,
            graph,
            definitions,
            reads,
            live,
        } = self;
        let bits = operand_width(compared, end);
        let form = affine(compared, bits);
        let [(Expr::Reg { index: stepped, .. }, 1)] = form.terms.as_slice() else {
            return None;
        };
        let stepped = *stepped;
        if !(VARIABLE_BASE..VALUE_BASE).contains(&stepped) {
            return None;
        }
        let offset = form.constant;
        // Written once in the loop, by a constant step, and once before it.
        let defined = definitions.of(stepped);
        let inside: Vec<Point> = defined
            .iter()
            .copied()
            .filter(|(block, _)| found.body.contains(block))
            .collect();
        let [increment] = inside.as_slice() else {
            return None;
        };
        let StmtKind::Assign {
            dest,
            value: advanced,
            ..
        } = &ir.blocks[increment.0].stmts[increment.1].kind
        else {
            return None;
        };
        let modulus = [64, 32]
            .into_iter()
            .filter(|modulus| *modulus <= u32::from(dest.width))
            .find(|modulus| {
                let form = affine(advanced, *modulus);
                matches!(form.terms.as_slice(), [(Expr::Reg { index, .. }, 1)] if *index == stepped)
                    && form.constant != 0
            })?;
        if bits > modulus {
            return None;
        }
        let step = affine(advanced, modulus).constant;
        // Each pass runs the step and the exit test once.
        if !graph.dominates(increment.0, *latch(graph, found)?)
            || !graph.dominates(exit.0, *latch(graph, found)?)
        {
            return None;
        }
        let first = if graph.dominates(increment.0, exit.0) {
            1
        } else if graph.dominates(exit.0, increment.0) {
            0
        } else {
            return None;
        };
        // Nothing after the loop reads the stepped value.
        for &block in &found.body {
            for next in &graph.successors[block] {
                if !found.body.contains(next) && live[*next].contains(&stepped) {
                    return None;
                }
            }
        }
        let outside: Vec<Point> = defined
            .iter()
            .copied()
            .filter(|(block, _)| !found.body.contains(block))
            .collect();
        let [start] = outside.as_slice() else {
            return None;
        };
        let entries: Vec<usize> = graph.predecessors[found.header]
            .iter()
            .copied()
            .filter(|block| !found.body.contains(block))
            .collect();
        if entries.is_empty() || !graph.dominates(start.0, found.header) {
            return None;
        }
        let StmtKind::Assign {
            dest: start_dest,
            value: start_value,
            ..
        } = &ir.blocks[start.0].stmts[start.1].kind
        else {
            return None;
        };
        if u32::from(start_dest.width) < bits {
            return None;
        }
        // The end is read only here, and is the start plus a multiple of the
        // step: both resolved through definitions before the loop that the
        // loop entry still sees.
        let context = Context {
            ir,
            graph,
            found,
            definitions,
            stepped,
            start: *start,
        };
        if let Expr::Reg { index, .. } = end
            && reads.count(*index) != 1
        {
            return None;
        }
        let end_form = context.resolve(end, exit, bits)?;
        let origin = match affine(start_value, 64).terms.as_slice() {
            [(Expr::Reg { index, .. }, 1)]
                if *index != stepped
                    && !reads_memory(start_value)
                    && context.unchanged(*start, *index) =>
            {
                Some((start_value.clone(), u32::from(start_dest.width)))
            }
            _ => None,
        };
        let start_form = context.resolve(&Expr::reg(stepped, 64), (start.0, start.1 + 1), bits)?;
        if start_form.terms.is_empty()
            || !start_form
                .terms
                .iter()
                .all(|term| end_form.terms.contains(term))
        {
            return None;
        }
        let distance = end_form
            .minus(start_form, bits)
            .minus(Affine::constant(offset), bits);
        let step_bits = step & mask(bits);
        if step_bits == 0 {
            return None;
        }
        let shift = step_bits.trailing_zeros();
        let odd = step_bits >> shift;
        let low = mask(shift);
        if distance.constant & low != 0 || distance.terms.iter().any(|(_, c)| c & low != 0) {
            return None;
        }
        let count_bits = bits - shift;
        let factor = inverse(odd);
        let count = Affine {
            terms: distance
                .terms
                .iter()
                .map(|(atom, coefficient)| {
                    (atom.clone(), (coefficient >> shift).wrapping_mul(factor))
                })
                .collect(),
            constant: (distance.constant >> shift).wrapping_mul(factor),
        }
        .reduced(count_bits);
        if count.terms.is_empty() {
            return None;
        }
        // The first count the test sees is `first`; the test holds first at the
        // count of steps to the end, taken in [first, first + 2^count_bits).
        let less_first = count.minus(Affine::constant(first), count_bits);
        let exact = expression(&less_first, count_bits);
        let guards = context.guards();
        let fact = crate::ssa::ranges::expression(&narrowed(&exact), &|index, bits| {
            Some(match guards.get(&index) {
                Some((guarded, fact)) if bits <= *guarded => fact.truncate(bits),
                _ => crate::ssa::ranges::Fact::width(bits),
            })
        })
        .unwrap_or(crate::ssa::ranges::Fact::width(64));
        let bounded = count_bits == 64 || fact.hi < 1u64 << count_bits;
        let largest = if bounded {
            u128::from(fact.hi)
        } else {
            u128::from(mask(count_bits))
        } + u128::from(first)
            + 1;
        let reads_narrow = ir
            .blocks
            .iter()
            .enumerate()
            .filter(|(block, _)| found.body.contains(block))
            .flat_map(|(_, block)| &block.stmts)
            .any(|stmt| {
                stmt.operands()
                    .into_iter()
                    .any(|expr| narrow_read(expr, stepped))
            });
        let counter_width = if largest <= u128::from(u32::MAX) && (bits <= 32 || reads_narrow) {
            32
        } else {
            64
        };
        let bound = if bounded {
            Expr::bin(BinOp::Add, exact, Expr::Const(first))
        } else {
            Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::And, exact, Expr::Const(mask(count_bits))),
                Expr::Const(first),
            )
        };
        let bound = simplified(bound);
        let signed_step = if step & mask(modulus) > mask(modulus) >> 1 {
            -i128::from((step.wrapping_neg()) & mask(modulus))
        } else {
            i128::from(step & mask(modulus))
        };
        Some(Rewrite {
            stepped,
            counter_width,
            step: signed_step,
            modulus,
            bounded: u32::from(dest.width) == modulus && u32::from(start_dest.width) <= modulus,
            origin,
            increment: *increment,
            exit,
            bound,
            body: found.body.clone(),
            entries,
        })
    }
}

/// `expr` with each sign extension of a wider register read as the read
/// of the bits it extends, which a range on those bits then bounds.
fn narrowed(expr: &Expr) -> Expr {
    match expr {
        Expr::SignExtend { value, width } => match value.as_ref() {
            Expr::Reg { index, width: read } if *read > *width * 8 => Expr::SignExtend {
                value: Box::new(Expr::reg(*index, *width * 8)),
                width: *width,
            },
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
            } if matches!((lhs.as_ref(), rhs.as_ref()),
                (Expr::Reg { width: read, .. }, Expr::Const(low))
                    if *read > *width * 8 && *low == mask(u32::from(*width) * 8)) =>
            {
                narrowed(&Expr::SignExtend {
                    value: lhs.clone(),
                    width: *width,
                })
            }
            _ => Expr::SignExtend {
                value: Box::new(narrowed(value)),
                width: *width,
            },
        },
        _ => {
            let mut copy = expr.clone();
            for child in children_mut(&mut copy) {
                *child = narrowed(child);
            }
            copy
        }
    }
}

fn latch<'a>(graph: &'a Graph, found: &Loop) -> Option<&'a usize> {
    graph.predecessors[found.header]
        .iter()
        .find(|block| found.body.contains(block))
}

fn narrow_read(expr: &Expr, register: u16) -> bool {
    match expr {
        Expr::Reg { index, width } => *index == register && *width < 64,
        _ => vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|child| narrow_read(child, register)),
    }
}

fn simplified(expr: Expr) -> Expr {
    match expr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(0)) => *lhs,
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => match (*lhs, *rhs) {
            (
                Expr::Bin {
                    op: BinOp::Sub,
                    lhs: inner,
                    rhs: taken,
                },
                Expr::Const(added),
            ) if matches!(taken.as_ref(), Expr::Const(t) if *t == added) => *inner,
            (lhs, rhs) => Expr::bin(BinOp::Add, lhs, rhs),
        },
        other => other,
    }
}

struct Context<'a> {
    ir: &'a FunctionIr,
    graph: &'a Graph,
    found: &'a Loop,
    definitions: &'a Definitions,
    stepped: u16,
    start: Point,
}

impl Context<'_> {
    /// What the branches the loop is entered under say of the registers
    /// they compare with constants, as wide as each comparison, when the
    /// registers keep their values from the branch on.
    fn guards(&self) -> FxHashMap<u16, (u32, crate::ssa::ranges::Fact)> {
        let mut facts: FxHashMap<u16, (u32, crate::ssa::ranges::Fact)> = FxHashMap::default();
        let mut child = self.found.header;
        while let Some(block) = self.graph.dominators.idom[child] {
            if block == child {
                break;
            }
            let entered = child;
            child = block;
            let Some(Stmt {
                kind:
                    StmtKind::Brif {
                        cond,
                        lhs,
                        rhs,
                        target,
                        ..
                    },
                ..
            }) = self.ir.blocks[block].stmts.last()
            else {
                continue;
            };
            // The edge into the dominator below is the only way into it.
            if self.graph.predecessors[entered] != [block] {
                continue;
            }
            let taken = self.ir.blocks.iter().position(|next| next.start == *target);
            let holds = match (taken == Some(entered), block + 1 == entered) {
                (true, false) => *cond,
                (false, true) => cond.invert(),
                _ => continue,
            };
            let bits = operand_width(lhs, rhs);
            // A register, the low bits of one under a mask, or the sign
            // extension of its low bits: compared with the extension of a
            // constant as narrow, that orders and equals as the low bits do.
            let compared = |expr: &Expr| match expr {
                Expr::Reg { index, .. } => Some((*index, bits)),
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                } => match (lhs.as_ref(), rhs.as_ref()) {
                    (Expr::Reg { index, .. }, Expr::Const(low)) if *low == mask(bits) => {
                        Some((*index, bits))
                    }
                    _ => None,
                },
                Expr::SignExtend { value, width } => match value.as_ref() {
                    Expr::Reg { index, width: read }
                        if u32::from(*read) == u32::from(*width) * 8 =>
                    {
                        Some((*index, u32::from(*read)))
                    }
                    _ => None,
                },
                _ => None,
            };
            let (register, holds, limit, bits) = match (compared(lhs), lhs, rhs) {
                (Some((index, read)), _, Expr::Const(limit)) => (index, holds, *limit, read),
                (None, Expr::Const(limit), _) => {
                    let (Some((index, read)), Some(holds)) = (compared(rhs), holds.swap()) else {
                        continue;
                    };
                    (index, holds, *limit, read)
                }
                _ => continue,
            };
            let wide = operand_width(lhs, rhs);
            if bits < wide
                && semantics::sign_extend(limit & mask(bits), bits) as u64 & mask(wide)
                    != limit & mask(wide)
            {
                continue;
            }
            let limit = limit & mask(bits);
            let at = (block, self.ir.blocks[block].stmts.len() - 1);
            if !self.unchanged(at, register) {
                continue;
            }
            let Some(fact) = crate::ssa::ranges::refine(
                holds,
                crate::ssa::ranges::Fact::width(bits),
                crate::ssa::ranges::Fact::constant(limit),
                bits,
            ) else {
                continue;
            };
            match facts.get_mut(&register) {
                Some((known, earlier)) if *known == bits => {
                    if let Some(both) = earlier.meet(fact) {
                        *earlier = both;
                    }
                }
                Some(_) => {}
                None => {
                    facts.insert(register, (bits, fact));
                }
            }
        }
        facts
    }

    /// The affine form of `expr`, read at `at`, modulo 2^bits, through the
    /// definitions it reads that read no memory. Each register it is left
    /// with holds, from where it is read, the value it has when the loop
    /// starts and throughout the loop; the stepped value, read before the
    /// loop, is its start.
    fn resolve(&self, expr: &Expr, at: Point, bits: u32) -> Option<Affine> {
        let expanded = self.expand(expr, at, 0)?;
        Some(affine(&expanded, bits))
    }

    fn expand(&self, expr: &Expr, at: Point, depth: usize) -> Option<Expr> {
        if depth > 8 {
            return None;
        }
        match expr {
            Expr::Reg { index, width } => {
                let definition = if *index == self.stepped {
                    // Only its start, read before the loop.
                    if self.found.body.contains(&at.0)
                        || !self.before(self.start, at)
                        || !self.unchanged_to_loop(at, *index)
                    {
                        return None;
                    }
                    Some(self.start)
                } else {
                    if !self.unchanged(at, *index) {
                        return None;
                    }
                    match self.definitions.of(*index) {
                        [] => None,
                        [point] if self.before(*point, at) => Some(*point),
                        _ => return None,
                    }
                };
                if let Some(point) = definition
                    && let StmtKind::Assign { dest, value, .. } =
                        &self.ir.blocks[point.0].stmts[point.1].kind
                    && !reads_memory(value)
                {
                    let inner = self.expand(value, point, depth + 1)?;
                    let kept = u32::from(dest.width.min(*width));
                    return Some(if kept < 64 {
                        Expr::bin(BinOp::And, inner, Expr::Const(mask(kept)))
                    } else {
                        inner
                    });
                }
                Some(expr.clone())
            }
            Expr::Load { .. } => None,
            _ => {
                let mut copy = expr.clone();
                for child in children_mut(&mut copy) {
                    *child = self.expand(child, at, depth)?;
                }
                Some(copy)
            }
        }
    }

    /// Whether `register` keeps, from `at` on, the value it has there: up
    /// to the loop and throughout it.
    fn unchanged(&self, at: Point, register: u16) -> bool {
        let writes = self.definitions.of(register);
        !writes
            .iter()
            .any(|(block, _)| self.found.body.contains(block))
            && (self.found.body.contains(&at.0) || self.unchanged_to_loop(at, register))
    }

    /// Whether `a` runs before `b` on every path to `b`.
    fn before(&self, a: Point, b: Point) -> bool {
        if a.0 == b.0 {
            a.1 < b.1
        } else {
            self.graph.dominates(a.0, b.0)
        }
    }

    /// Whether nothing writes `register` on a path from just after `at`,
    /// outside the loop, to the loop's header that does not run `at` again.
    fn unchanged_to_loop(&self, at: Point, register: u16) -> bool {
        let writes = self.definitions.of(register);
        let written_after = |block: usize, from: usize| {
            writes
                .iter()
                .any(|(written, position)| *written == block && *position >= from)
        };
        if written_after(at.0, at.1) {
            return false;
        }
        let mut seen: FxHashSet<usize> = FxHashSet::default();
        let mut pending: Vec<usize> = self.graph.successors[at.0].clone();
        while let Some(block) = pending.pop() {
            if block == self.found.header || block == at.0 || !seen.insert(block) {
                continue;
            }
            if written_after(block, 0) {
                return false;
            }
            pending.extend(self.graph.successors[block].iter().copied());
        }
        true
    }
}

impl Rewrite {
    /// Whether every read of the stepped value could be rewritten; else `ir` stays.
    fn apply(&self, ir: &mut FunctionIr) -> bool {
        let Some(index) = ir.unused_variable() else {
            return false;
        };
        let counter = RegRef {
            index,
            width: self.counter_width,
        };
        let counted = Expr::reg(index, self.counter_width);
        let mut rewritten = Vec::new();
        for &block in &self.body {
            for (position, stmt) in ir.blocks[block].stmts.iter().enumerate() {
                let at = (block, position);
                let stmt = if at == self.increment {
                    Stmt {
                        at: stmt.origin(),
                        kind: StmtKind::Assign {
                            dest: counter,
                            value: Expr::bin(BinOp::Add, counted.clone(), Expr::Const(1)),
                        },
                    }
                } else if at == self.exit {
                    let mut test = stmt.clone();
                    if let StmtKind::Brif { lhs, rhs, .. } = &mut test.kind {
                        *lhs = counted.clone();
                        *rhs = self.bound.clone();
                    }
                    test
                } else if statement_reads_register(stmt, self.stepped) {
                    let mut stmt = stmt.clone();
                    if !self.replace_statement(&mut stmt, &counted) {
                        return false;
                    }
                    stmt
                } else {
                    continue;
                };
                rewritten.push((at, stmt));
            }
        }
        for ((block, position), stmt) in rewritten {
            ir.blocks[block].stmts[position] = stmt;
        }
        for &entry in &self.entries {
            let stmts = &mut ir.blocks[entry].stmts;
            let at = match stmts.last() {
                Some(
                    Stmt {
                        kind: StmtKind::Br { .. },
                        ..
                    }
                    | Stmt {
                        kind: StmtKind::Brif { .. },
                        ..
                    }
                    | Stmt {
                        kind: StmtKind::Switch { .. },
                        ..
                    }
                    | Stmt {
                        kind: StmtKind::BrIndirect { .. },
                        ..
                    },
                ) => stmts.len() - 1,
                _ => stmts.len(),
            };
            stmts.insert(at, Stmt::assign(counter, Expr::Const(0)));
        }
        true
    }

    /// The stepped value after `counted` steps, read `width` bits wide:
    /// exact in its low `modulus` bits, and as wide as the read.
    fn stepped_value(&self, width: u8, counted: Expr) -> Expr {
        let magnitude = self.step.unsigned_abs() as u64;
        let distance = if magnitude.is_power_of_two() {
            match magnitude.trailing_zeros() {
                0 => counted,
                shift => Expr::bin(BinOp::Shl, counted, Expr::Const(u64::from(shift))),
            }
        } else {
            Expr::bin(BinOp::Mul, counted, Expr::Const(magnitude))
        };
        let op = if self.step < 0 {
            BinOp::Sub
        } else {
            BinOp::Add
        };
        match &self.origin {
            // The offset goes last, as in the address of a field of an
            // element.
            Some((
                Expr::Bin {
                    op: offset @ (BinOp::Add | BinOp::Sub),
                    lhs,
                    rhs,
                },
                _,
            )) if matches!(rhs.as_ref(), Expr::Const(_)) => {
                Expr::bin(*offset, Expr::bin(op, *lhs.clone(), distance), *rhs.clone())
            }
            Some((value, _)) => Expr::bin(op, value.clone(), distance),
            None => Expr::bin(op, Expr::reg(self.stepped, width), distance),
        }
    }

    /// Rewrites each read of the stepped value in `stmt`, exact in the bits
    /// its use needs; false when one needs bits the recurrence does not
    /// keep.
    fn replace_statement(&self, stmt: &mut Stmt, counted: &Expr) -> bool {
        match stmt {
            Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            } => self.replace(value, mask(u32::from(dest.width)), counted),
            Stmt {
                kind: StmtKind::Store {
                    addr, value, width, ..
                },
                ..
            } => {
                self.replace(addr, u64::MAX, counted)
                    && self.replace(value, mask(u32::from(*width) * 8), counted)
            }
            other => other
                .operands_mut()
                .into_iter()
                .all(|operand| self.replace(operand, u64::MAX, counted)),
        }
    }

    fn replace(&self, expr: &mut Expr, demanded: u64, counted: &Expr) -> bool {
        match expr {
            Expr::Reg { index, width } if *index == self.stepped => {
                let read = u32::from(*width);
                let value = self.stepped_value(*width, counted.clone());
                // The start, when read from its origin, holds only the bits
                // it was assigned.
                let start = self.origin.as_ref().map_or(64, |(_, width)| *width);
                let held = self.modulus.min(start);
                // A wider value would change the width a signed operation
                // or a comparison takes.
                let wider = semantics::width(&value) > read;
                *expr = if demanded & !mask(held.min(read)) == 0 && !wider {
                    value
                } else if read <= held {
                    Expr::bin(BinOp::And, value, Expr::Const(mask(read)))
                } else if self.bounded && start >= self.modulus {
                    Expr::bin(BinOp::And, value, Expr::Const(mask(self.modulus)))
                } else {
                    return false;
                };
                true
            }
            Expr::Bin { op, lhs, rhs } => {
                let low = up_to_highest(demanded);
                match (op, rhs.as_ref()) {
                    (BinOp::And, Expr::Const(kept)) => {
                        let kept = *kept;
                        self.replace(lhs, demanded & kept, counted)
                    }
                    (BinOp::Shl, Expr::Const(count)) if *count < 64 => {
                        let count = *count;
                        self.replace(lhs, up_to_highest(demanded >> count), counted)
                    }
                    (BinOp::Add | BinOp::Sub | BinOp::Mul, _) => {
                        self.replace(lhs, low, counted) && self.replace(rhs, low, counted)
                    }
                    (BinOp::Or | BinOp::Xor | BinOp::And, _) => {
                        self.replace(lhs, demanded, counted) && self.replace(rhs, demanded, counted)
                    }
                    _ => {
                        self.replace(lhs, u64::MAX, counted) && self.replace(rhs, u64::MAX, counted)
                    }
                }
            }
            _ => children_mut(expr)
                .into_iter()
                .all(|child| self.replace(child, u64::MAX, counted)),
        }
    }
}

/// The bits up to the highest set in `bits`.
fn up_to_highest(bits: u64) -> u64 {
    if bits == 0 {
        0
    } else {
        mask(64 - bits.leading_zeros())
    }
}

#[cfg(test)]
mod tests;
