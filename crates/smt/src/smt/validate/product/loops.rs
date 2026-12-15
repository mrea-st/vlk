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
    let successors: Vec<Vec<usize>> = vlk_ir::ir::cfg::all_edges(blocks, &[])
        .into_iter()
        .map(|edges| edges.normal)
        .collect();
    let mut predecessors = vec![Vec::new(); successors.len()];
    for (block, next) in successors.iter().enumerate() {
        for &successor in next {
            if !predecessors[successor].contains(&block) {
                predecessors[successor].push(block);
            }
        }
    }
    (successors, predecessors)
}

/// The blocks of each loop, by its header: those the header reaches that
/// reach it.
fn loops(blocks: &[Block]) -> BTreeMap<u64, (usize, BTreeSet<usize>)> {
    let (successors, predecessors) = predecessors(blocks);
    let reach = |edges: &[Vec<usize>], from: usize| {
        let mut seen = BTreeSet::new();
        let mut pending = edges[from].clone();
        while let Some(block) = pending.pop() {
            if seen.insert(block) {
                pending.extend(edges[block].iter().copied());
            }
        }
        seen
    };
    let mut found = BTreeMap::new();
    for (header, block) in blocks.iter().enumerate() {
        let ahead = reach(&successors, header);
        if !ahead.contains(&header) {
            continue;
        }
        let behind = reach(&predecessors, header);
        found.insert(
            block.start,
            (header, ahead.intersection(&behind).copied().collect()),
        );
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
mod tests {
    use super::*;

    #[test]
    fn quotients_solve_the_step_relation_modulo_the_width() {
        assert_eq!(quotient(16, 1, 64), Some(16));
        assert_eq!(quotient(16, 8, 64), Some(2));
        assert_eq!(quotient(4, 12, 64).map(|k| k.wrapping_mul(12)), Some(4));
        assert_eq!(quotient(8, 16, 64), None);
        assert_eq!(quotient(u64::MAX, 1, 32), Some(0xffff_ffff));
        let k = quotient(4, 3, 32).unwrap();
        assert_eq!(k.wrapping_mul(3) & 0xffff_ffff, 4);
    }

    #[test]
    fn steps_are_constant_additions_kept_to_the_width() {
        let add = |lhs: Expr, constant: u64| Expr::Bin {
            op: BinOp::Add,
            lhs: Box::new(lhs),
            rhs: Box::new(Expr::Const(constant)),
        };
        assert_eq!(step(&add(Expr::reg(7, 64), 16), 7, 64), Some(16));
        assert_eq!(
            step(&add(Expr::reg(7, 64), u64::MAX), 7, 32),
            Some(0xffff_ffff)
        );
        assert_eq!(step(&add(Expr::reg(8, 64), 16), 7, 64), None);
        // A narrow read of a wider assignment is not a step of the whole.
        assert_eq!(step(&add(Expr::reg(7, 32), 16), 7, 64), None);
    }

    fn assign(index: u16, value: Expr) -> Stmt {
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef { index, width: 64 },
            value,
            at: None,
        }
    }

    fn plus(index: u16, constant: u64) -> Expr {
        Expr::Bin {
            op: BinOp::Add,
            lhs: Box::new(Expr::reg(index, 64)),
            rhs: Box::new(Expr::Const(constant)),
        }
    }

    /// `r1` counts from 0 and `r2` steps by 4 from `r5 + 8` in a loop at
    /// 0x10 that `entry` enters; past the loop `r1` is assigned again.
    fn counted(entry: Vec<Stmt>) -> Vec<Block> {
        vec![
            Block {
                start: 0,
                stmts: entry,
            },
            Block {
                start: 0x10,
                stmts: vec![
                    assign(1, plus(1, 1)),
                    assign(2, plus(2, 4)),
                    Stmt::Brif {
                        at: None,
                        cond: Cond::Ne,
                        lhs: Expr::reg(1, 64),
                        rhs: Expr::reg(6, 64),
                        target: 0x10,
                    },
                ],
            },
            Block {
                start: 0x20,
                stmts: vec![
                    assign(1, Expr::Const(7)),
                    Stmt::Ret {
                        at: None,
                        value: Expr::reg(1, 64),
                    },
                ],
            },
        ]
    }

    #[test]
    fn a_stepped_value_starts_with_what_the_path_into_the_loop_assigns() {
        let blocks = counted(vec![assign(1, Expr::Const(0)), assign(2, plus(5, 8))]);
        let body = BTreeSet::from([1]);
        let stepped = BTreeSet::from([1, 2]);
        assert_eq!(
            entry_values(&blocks, 1, &body, &stepped),
            BTreeMap::from([(1, (Expr::Const(0), 64)), (2, (plus(5, 8), 64))])
        );
        // A value whose reads change before the loop is not what it starts
        // with, and nor is one the register itself feeds.
        let blocks = counted(vec![
            assign(1, Expr::Const(0)),
            assign(1, plus(1, 3)),
            assign(2, plus(5, 8)),
            assign(5, Expr::Const(3)),
        ]);
        assert_eq!(entry_values(&blocks, 1, &body, &stepped), BTreeMap::new());
    }

    #[test]
    fn a_loop_entered_from_two_places_has_no_one_start() {
        let mut blocks = counted(vec![assign(1, Expr::Const(0))]);
        blocks[0].stmts.push(Stmt::Brif {
            at: None,
            cond: Cond::Eq,
            lhs: Expr::reg(5, 64),
            rhs: Expr::Const(0),
            target: 0x30,
        });
        blocks.insert(
            1,
            Block {
                start: 0x8,
                stmts: vec![assign(1, Expr::Const(1))],
            },
        );
        blocks.push(Block {
            start: 0x30,
            stmts: vec![Stmt::Br {
                at: None,
                target: Some(0x10),
            }],
        });
        let body = BTreeSet::from([2]);
        assert_eq!(
            entry_values(&blocks, 2, &body, &BTreeSet::from([1])),
            BTreeMap::new()
        );
    }

    /// The relation of two stepped values counts from where each starts,
    /// though the counter is assigned again past the loop.
    #[test]
    fn stepped_values_are_related_from_their_starts() {
        let blocks = counted(vec![assign(1, Expr::Const(0)), assign(2, plus(5, 8))]);
        let found = candidates(&blocks, &blocks);
        assert!(
            found
                .iter()
                .any(|pair| format!("{pair:?}").contains("index: 5")),
            "{found:#?}"
        );
    }
}
