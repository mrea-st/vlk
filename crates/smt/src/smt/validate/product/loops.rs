//! Affine relations between the values a loop steps, for a rewrite that
//! replaces one stepped value by another: a value that each pass moves by
//! a constant is the value it entered the loop with plus a constant times
//! another stepped value, on either side; a definition the loop leaves
//! alone still holds in it; and a counter that a test leaves the loop at
//! stays below what it is tested against, and so does its start where the
//! loop is entered. What a stepped value enters the loop with is what the
//! last assignment on the one path into the loop gives it.

use std::collections::{BTreeMap, BTreeSet};

use super::Candidate;
use super::candidates::kept;
use vlk_ir::ir::{BinOp, Block, Cond, Expr, Stmt};

/// What one side does in the loop headed by one block.
#[derive(Default)]
struct Side {
    /// Each register the loop assigns once, as itself plus a constant, by
    /// that constant and the width assigned.
    steps: BTreeMap<u16, (u64, u8)>,
    /// The registers the loop assigns.
    written: BTreeSet<u16>,
    /// Each register assigned once outside the loop, by what it is
    /// assigned and the width.
    defined: BTreeMap<u16, (Expr, u8)>,
    /// The two operands of each equality test in the loop.
    tests: Vec<(Expr, Expr)>,
    /// Each register the loop steps, by what it holds as the loop is
    /// entered, in terms of registers the loop leaves alone, and the width
    /// assigned.
    starts: BTreeMap<u16, (Expr, u8)>,
}

impl Side {
    fn kept(&self, expr: &Expr) -> bool {
        let mut read = BTreeSet::new();
        reads(expr, &mut read);
        !vlk_ir::ir::visit::reads_memory(expr) && read.is_disjoint(&self.written)
    }
}

fn reads(expr: &Expr, found: &mut BTreeSet<u16>) {
    match expr {
        Expr::Reg { index, .. } => {
            found.insert(*index);
        }
        _ => {
            for child in vlk_ir::ir::visit::children(expr) {
                reads(child, found);
            }
        }
    }
}

/// The blocks each block branches to, and those that branch to it.
fn predecessors(blocks: &[Block]) -> (Vec<Vec<usize>>, Vec<Vec<usize>>) {
    let successors = vlk_ir::ir::cfg::known_successors(blocks);
    let mut predecessors = vlk_ir::ir::cfg::predecessors(&successors);
    for entering in &mut predecessors {
        entering.dedup();
    }
    (successors, predecessors)
}

/// The blocks of each loop, by its header: the header and those that reach a
/// block it branches back from without passing through it, a block whose
/// every path from the first block goes through the header. A loop inside
/// another is its own, apart from the blocks of the outer one.
fn loops(blocks: &[Block]) -> BTreeMap<u64, (usize, BTreeSet<usize>)> {
    let (successors, predecessors) = predecessors(blocks);
    // The blocks reached from the first one without passing through `avoided`.
    let reached = |avoided: Option<usize>| {
        let mut seen = BTreeSet::new();
        let mut pending = vec![0];
        while let Some(block) = pending.pop() {
            if Some(block) != avoided && block < blocks.len() && seen.insert(block) {
                pending.extend(successors[block].iter().copied());
            }
        }
        seen
    };
    let all = reached(None);
    let mut found = BTreeMap::new();
    for (header, block) in blocks.iter().enumerate() {
        if !all.contains(&header) {
            continue;
        }
        let around = reached(Some(header));
        let latches: Vec<usize> = predecessors[header]
            .iter()
            .copied()
            .filter(|from| all.contains(from) && !around.contains(from))
            .collect();
        if latches.is_empty() {
            continue;
        }
        let mut body = BTreeSet::from([header]);
        let mut pending = latches;
        while let Some(block) = pending.pop() {
            if body.insert(block) {
                pending.extend(predecessors[block].iter().copied());
            }
        }
        found.insert(block.start, (header, body));
    }
    found
}

/// The constant `value` adds to `register`, kept to `width` bits.
fn step(value: &Expr, register: u16, width: u8) -> Option<u64> {
    let mask = |value: u64| {
        if width >= 64 {
            value
        } else {
            value & ((1u64 << width) - 1)
        }
    };
    match value {
        Expr::Bin { op, lhs, rhs } => match (op, lhs.as_ref(), rhs.as_ref()) {
            (BinOp::Add, Expr::Reg { index, width: read }, Expr::Const(constant))
            | (BinOp::Add, Expr::Const(constant), Expr::Reg { index, width: read })
                if *index == register && *read >= width =>
            {
                Some(mask(*constant))
            }
            (BinOp::Sub, Expr::Reg { index, width: read }, Expr::Const(constant))
                if *index == register && *read >= width =>
            {
                Some(mask(constant.wrapping_neg()))
            }
            (BinOp::And, inner, Expr::Const(low)) if width < 64 && *low == (1u64 << width) - 1 => {
                step(inner, register, width)
            }
            _ => None,
        },
        _ => None,
    }
}

/// What each of `registers` holds as the loop headed by `header` is
/// entered, where the blocks before it form one path: the value of the last
/// assignment to it on that path, when nothing after it changes a register
/// the value reads, and the width assigned.
fn entry_values(
    blocks: &[Block],
    header: usize,
    body: &BTreeSet<usize>,
    registers: &BTreeSet<u16>,
) -> BTreeMap<u16, (Expr, u8)> {
    let (_, predecessors) = predecessors(blocks);
    let mut found = BTreeMap::new();
    let mut settled = BTreeSet::new();
    let mut changed = BTreeSet::new();
    let entering: Vec<usize> = predecessors[header]
        .iter()
        .copied()
        .filter(|block| !body.contains(block))
        .collect();
    let one = |blocks: &[usize]| match blocks {
        [block] => Some(*block),
        _ => None,
    };
    // The call enters the function's first block besides its predecessors.
    let mut next = if header == 0 { None } else { one(&entering) };
    let mut visited = BTreeSet::new();
    while let Some(block) = next.filter(|block| visited.insert(*block)) {
        for stmt in blocks[block].stmts.iter().rev() {
            let mut writes = Vec::new();
            vlk_ir::ir::visit::for_each_write(stmt, |register| writes.push(register));
            for &register in &writes {
                if !registers.contains(&register) || !settled.insert(register) {
                    continue;
                }
                if let Stmt::Assign { dest, value, .. } = stmt {
                    let mut read = BTreeSet::new();
                    reads(value, &mut read);
                    if !vlk_ir::ir::visit::reads_memory(value)
                        && read.is_disjoint(&changed)
                        && !read.contains(&register)
                    {
                        found.insert(register, (value.clone(), dest.width));
                    }
                }
            }
            changed.extend(writes);
        }
        if settled.len() == registers.len() {
            break;
        }
        next = if block == 0 {
            None
        } else {
            one(&predecessors[block])
        };
    }
    found
}

fn side(blocks: &[Block], header: usize, body: &BTreeSet<usize>) -> Side {
    let mut side = Side::default();
    let mut inside: BTreeMap<u16, Vec<&Stmt>> = BTreeMap::new();
    let mut outside: BTreeMap<u16, Vec<&Stmt>> = BTreeMap::new();
    for (index, block) in blocks.iter().enumerate() {
        let within = body.contains(&index);
        for stmt in &block.stmts {
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                if within {
                    inside.entry(register).or_default().push(stmt);
                } else {
                    outside.entry(register).or_default().push(stmt);
                }
            });
            if within
                && let Stmt::Brif {
                    cond: Cond::Eq | Cond::Ne,
                    lhs,
                    rhs,
                    ..
                } = stmt
            {
                side.tests.push((lhs.clone(), rhs.clone()));
            }
        }
    }
    side.written = inside.keys().copied().collect();
    for (register, stmts) in &inside {
        if let [Stmt::Assign { dest, value, .. }] = stmts.as_slice()
            && let Some(constant) = step(value, *register, dest.width)
            && constant != 0
        {
            side.steps.insert(*register, (constant, dest.width));
        }
    }
    for (register, stmts) in &outside {
        if let [Stmt::Assign { dest, value, .. }] = stmts.as_slice()
            && !side.written.contains(register)
        {
            side.defined.insert(*register, (value.clone(), dest.width));
        }
    }
    let stepped = side.steps.keys().copied().collect();
    side.starts = entry_values(blocks, header, body, &stepped)
        .into_iter()
        .filter(|(_, (value, _))| side.kept(value))
        .collect();
    side
}

/// The k with `k * divisor = value` modulo 2^bits, the least such.
fn quotient(value: u64, divisor: u64, bits: u8) -> Option<u64> {
    let mask = if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    };
    let (value, divisor) = (value & mask, divisor & mask);
    if divisor == 0 {
        return None;
    }
    let shift = divisor.trailing_zeros();
    if value.trailing_zeros() < shift && value != 0 {
        return None;
    }
    let odd = divisor >> shift;
    let mut inverse = odd;
    for _ in 0..6 {
        inverse = inverse.wrapping_mul(2u64.wrapping_sub(odd.wrapping_mul(inverse)));
    }
    let left = u32::from(bits).saturating_sub(shift);
    let low = if left >= 64 {
        u64::MAX
    } else {
        (1u64 << left) - 1
    };
    Some(((value >> shift).wrapping_mul(inverse)) & low)
}

fn scaled(register: u16, factor: u64) -> Expr {
    let read = Expr::reg(register, 64);
    if factor == 1 {
        read
    } else {
        Expr::Bin {
            op: BinOp::Mul,
            lhs: Box::new(read),
            rhs: Box::new(Expr::Const(factor)),
        }
    }
}

fn sum(terms: Vec<Expr>) -> Expr {
    terms
        .into_iter()
        .reduce(|sum, term| Expr::Bin {
            op: BinOp::Add,
            lhs: Box::new(sum),
            rhs: Box::new(term),
        })
        .unwrap_or(Expr::Const(0))
}

fn below(counter: &Expr, limit: &Expr, cond: Cond) -> Expr {
    Expr::Select {
        cond,
        lhs: Box::new(counter.clone()),
        rhs: Box::new(limit.clone()),
        then: Box::new(Expr::Const(1)),
        els: Box::new(Expr::Const(0)),
    }
}

pub(super) fn candidates(before: &[Block], after: &[Block]) -> Vec<Candidate> {
    let mut found = Vec::new();
    let (old_loops, new_loops) = (loops(before), loops(after));
    for (start, (old_header, old_body)) in &old_loops {
        let Some((new_header, new_body)) = new_loops.get(start) else {
            continue;
        };
        let sides = [
            side(before, *old_header, old_body),
            side(after, *new_header, new_body),
        ];
        // Each side's expression on its own side of the pair.
        let pair = |on: usize, expr: Expr| -> Candidate {
            if on == 0 {
                (expr, Expr::Const(0))
            } else {
                (Expr::Const(0), expr)
            }
        };
        for (on, here) in sides.iter().enumerate() {
            // A definition the loop leaves alone.
            for (register, (value, width)) in &here.defined {
                if here.kept(value) && !matches!(value, Expr::Const(_) | Expr::Reg { .. }) {
                    let difference = Expr::Bin {
                        op: BinOp::Sub,
                        lhs: Box::new(Expr::reg(*register, 64)),
                        rhs: Box::new(value.clone()),
                    };
                    found.push(pair(on, kept(difference, *width)));
                }
            }
            // A counter stepped by one stays within what a test leaving
            // the loop compares it with.
            for (lhs, rhs) in &here.tests {
                for (counter, limit) in [(lhs, rhs), (rhs, lhs)] {
                    let Expr::Reg { index, width } = counter else {
                        continue;
                    };
                    if here.steps.get(index) != Some(&(1, *width)) || !here.kept(limit) {
                        continue;
                    }
                    let counter = Expr::reg(*index, 64);
                    let mut bounds: Vec<Expr> = [Cond::Cc, Cond::Ls]
                        .into_iter()
                        .map(|cond| below(&counter, limit, cond))
                        .collect();
                    // Where it starts, as the branches into the loop leave
                    // the limit, signed or not.
                    if let Some((start, _)) = here.starts.get(index) {
                        bounds.extend([Cond::Cc, Cond::Lt].map(|cond| below(start, limit, cond)));
                    }
                    for holds in bounds {
                        found.push(if on == 0 {
                            (holds, Expr::Const(1))
                        } else {
                            (Expr::Const(1), holds)
                        });
                    }
                }
            }
        }
        // A stepped value is where it entered plus a constant times
        // another stepped value, on either side.
        for (a_on, a_side) in sides.iter().enumerate() {
            for (&a, &(a_step, a_width)) in &a_side.steps {
                for (c_on, c_side) in sides.iter().enumerate() {
                    for (&c, &(c_step, c_width)) in &c_side.steps {
                        if (a_on, a) == (c_on, c) {
                            continue;
                        }
                        let bits = a_width.min(c_width);
                        let Some(factor) = quotient(a_step, c_step, bits) else {
                            continue;
                        };
                        // Where `c` starts.
                        let Some(initial) = c_side
                            .starts
                            .get(&c)
                            .filter(|(_, width)| *width >= bits)
                            .map(|(initial, _)| initial)
                        else {
                            continue;
                        };
                        // Where `a` starts: the same register on the other
                        // side when that loop leaves it alone, or what it
                        // enters its own loop with.
                        let other = &sides[1 - a_on];
                        let mut starts: Vec<(usize, Expr)> = Vec::new();
                        if !other.written.contains(&a) {
                            starts.push((1 - a_on, Expr::reg(a, 64)));
                        }
                        if let Some((value, width)) = a_side.starts.get(&a)
                            && *width >= bits
                        {
                            starts.push((a_on, value.clone()));
                        }
                        for (b_on, b) in starts {
                            let mut terms: [Vec<Expr>; 2] = [Vec::new(), Vec::new()];
                            terms[a_on].push(Expr::reg(a, 64));
                            let negated = factor.wrapping_neg();
                            terms[c_on].push(scaled(c, negated));
                            terms[c_on].push(match initial {
                                Expr::Const(initial) => Expr::Const(factor.wrapping_mul(*initial)),
                                initial => Expr::Bin {
                                    op: BinOp::Mul,
                                    lhs: Box::new(initial.clone()),
                                    rhs: Box::new(Expr::Const(factor)),
                                },
                            });
                            // `a - k*(c - initial) - b = 0`, the terms of each
                            // side summed apart: the old sum is the negated
                            // new one.
                            terms[b_on].push(Expr::Bin {
                                op: BinOp::Sub,
                                lhs: Box::new(Expr::Const(0)),
                                rhs: Box::new(b),
                            });
                            let [old, new] = terms;
                            let new = Expr::Bin {
                                op: BinOp::Sub,
                                lhs: Box::new(Expr::Const(0)),
                                rhs: Box::new(sum(new)),
                            };
                            found.push((kept(sum(old), bits), kept(new, bits)));
                        }
                    }
                }
            }
        }
    }
    found
}

#[cfg(test)]
mod tests;
