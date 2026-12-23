//! A small switch is often compiled to compares of one value instead of a jump table. The
//! values that take each way through them are known exactly, and make the switch again.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::cfg::{Cfg, JumpEnds};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, Stmt, StmtKind};

use super::dominance::Loops;
use super::{exits, node};

/// How many case labels a C compiler has to take in one switch.
const CASES: usize = 1023;

pub(super) struct ChainSwitch {
    head: usize,
    width: u8,
    index: Expr,
    cases: Vec<(i64, u64)>,
    default: u64,
    /// The tests the switch stands for, but the first.
    tests: Vec<usize>,
}

/// Unsigned values in inclusive ranges, in ascending order.
type Values = Vec<(u64, u64)>;

fn intersection(left: &[(u64, u64)], right: &[(u64, u64)]) -> Values {
    let (mut left, mut right) = (left.iter().peekable(), right.iter().peekable());
    let mut shared = Vec::new();
    while let (Some(one), Some(other)) = (left.peek(), right.peek()) {
        let (low, high) = (one.0.max(other.0), one.1.min(other.1));
        if low <= high {
            shared.push((low, high));
        }
        if one.1 < other.1 {
            left.next();
        } else {
            right.next();
        }
    }
    shared
}

fn count(values: &[(u64, u64)]) -> u128 {
    values
        .iter()
        .map(|(low, high)| u128::from(high - low) + 1)
        .sum()
}

/// How many `case` labels print for `values`: one for three or more in a row.
fn printed_labels(values: &[(u64, u64)]) -> usize {
    values
        .chunk_by(|one, next| one.1.checked_add(1) == Some(next.0))
        .map(|run| match run[run.len() - 1].1 - run[0].0 {
            0 => 1,
            1 => 2,
            _ => 1,
        })
        .sum()
}

/// The values of `bits` bits for which `cond` holds against `k`.
fn satisfying(cond: Cond, k: u64, bits: u32) -> Option<Values> {
    let max = mask(bits);
    let k = k & max;
    let below = |k: u64| k.checked_sub(1).map(|last| (0, last));
    let above = |k: u64| (k < max).then(|| (k + 1, max));
    // Signed order is unsigned order with the halves of the range exchanged.
    let sign = max / 2 + 1;
    let signed = |ranges: Option<(u64, u64)>| {
        let (low, high) = ranges?;
        Some(if low < sign && high >= sign {
            vec![(0, high - sign), (low + sign, max)]
        } else {
            vec![(low ^ sign, high ^ sign)]
        })
    };
    let ranges = match cond {
        Cond::Eq => Some(vec![(k, k)]),
        Cond::Ne => Some([below(k), above(k)].into_iter().flatten().collect()),
        Cond::Cc => below(k).map(|range| vec![range]),
        Cond::Ls => Some(vec![(0, k)]),
        Cond::Hi => above(k).map(|range| vec![range]),
        Cond::Cs => Some(vec![(k, max)]),
        Cond::Lt => signed(below(k ^ sign)),
        Cond::Le => signed(Some((0, k ^ sign))),
        Cond::Gt => signed(above(k ^ sign)),
        Cond::Ge => signed(Some((k ^ sign, max))),
        Cond::Mi | Cond::Pl | Cond::Vs | Cond::Vc => return None,
    };
    Some(ranges.unwrap_or_default())
}

/// A register's low 32 bits as the 32-bit read they are, so `w0` and
/// `(x0 & 0xffffffff)` compare equal, while the whole register stays apart:
/// a test of the low half says nothing of the upper one.
fn normalized(expr: &Expr) -> Expr {
    if let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
        ..
    } = expr
    {
        match rhs.as_ref() {
            Expr::Const(u64::MAX, _) => return normalized(lhs),
            Expr::Const(0xffff_ffff, _) => {
                if let Expr::Reg {
                    index,
                    width: 32 | 64,
                } = normalized(lhs)
                {
                    return Expr::reg(index, 32);
                }
            }
            _ => {}
        }
    }
    expr.clone()
}

/// The test of a value against a constant that ends a block.
struct Test {
    /// What the test reads at its width.
    value: Expr,
    width: u8,
    holding: Values,
    failing: Values,
    taken: u64,
    otherwise: u64,
}

fn test(ir: &FunctionIr, block: usize) -> Option<Test> {
    let Some(Stmt {
        kind:
            StmtKind::Brif {
                cond,
                width,
                lhs,
                rhs: Expr::Const(k, _),
                target,
                ..
            },
        ..
    }) = ir.blocks[block].stmts.last()
    else {
        return None;
    };
    let bits = u32::from(*width);
    Some(Test {
        value: normalized(&lhs.clone().low(*width)),
        width: *width,
        holding: satisfying(*cond, *k, bits)?,
        failing: satisfying(cond.invert(), *k, bits)?,
        taken: *target,
        otherwise: ir.blocks.get(block + 1)?.start,
    })
}

/// The values that come to `head`, where the only branch to it tested the same value.
fn arriving(ir: &FunctionIr, graph: &Cfg, head: usize, first: &Test) -> Values {
    let all = vec![(0, mask(u32::from(first.width)))];
    let [before] = graph.predecessors[head].as_slice() else {
        return all;
    };
    let Some(before) = test(ir, *before) else {
        return all;
    };
    if head == 0
        || before.value != first.value
        || before.width != first.width
        || before.taken == before.otherwise
    {
        return all;
    }
    let mut reads = rustc_hash::FxHashSet::default();
    vlk_ir::ir::visit::collect_reads(&first.value, &mut reads);
    let loads = vlk_ir::ir::visit::reads_memory(&first.value);
    let stmts = &ir.blocks[head].stmts;
    let keeps = stmts[..stmts.len() - 1]
        .iter()
        .all(|stmt| match &stmt.kind {
            StmtKind::Assign { .. } => vlk_ir::ir::visit::statement_writes(stmt)
                .iter()
                .all(|written| !reads.contains(written)),
            StmtKind::Store { .. } => !loads,
            _ => false,
        });
    if !keeps {
        return all;
    }
    if before.taken == ir.blocks[head].start {
        before.holding
    } else {
        before.failing
    }
}

/// The switch for the compares from `head` on. The blocks no switch can begin at, because
/// their compares lead to no more than two places, are added to `plain`.
fn chain(
    ir: &FunctionIr,
    graph: &Cfg,
    ends: &JumpEnds,
    head: usize,
    plain: &mut [bool],
) -> Option<ChainSwitch> {
    let first = test(ir, head)?;
    let known = arriving(ir, graph, head, &first);
    let mut tests = Vec::new();
    let mut leaves: Vec<(u64, Values)> = Vec::new();
    let mut leaf_of: FxHashMap<u64, usize> = FxHashMap::default();
    let mut pending = vec![(
        ir.blocks[head].start,
        vec![(0, mask(u32::from(first.width)))],
    )];
    while let Some((start, values)) = pending.pop() {
        if values.is_empty() {
            continue;
        }
        let block = graph.index.get(&start).copied();
        let next = block
            .filter(|block| {
                let begins = *block == head && tests.is_empty();
                begins
                    || *block != 0
                        && *block != head
                        && tests.len() < CASES
                        && ir.blocks[*block].stmts.len() == 1
                        && graph.predecessors[*block].len() == 1
            })
            .and_then(|block| Some((block, test(ir, block)?)))
            .filter(|(_, next)| next.value == first.value && next.width == first.width);
        if let Some((block, next)) = next {
            tests.push(block);
            pending.push((next.taken, intersection(&values, &next.holding)));
            pending.push((next.otherwise, intersection(&values, &next.failing)));
            continue;
        }
        let start = ends.of(start);
        let leaf = *leaf_of.entry(start).or_insert_with(|| {
            leaves.push((start, Vec::new()));
            leaves.len() - 1
        });
        leaves[leaf].1.extend(values);
    }
    if leaves.len() <= 2 && tests.len() < CASES {
        for test in tests {
            plain[test] = true;
        }
        return None;
    }
    let default = leaves
        .iter()
        .max_by_key(|(_, values)| count(values))
        .map(|(start, _)| *start)?;
    let cases: Vec<(u64, Values)> = leaves
        .into_iter()
        .filter(|(start, _)| *start != default)
        .map(|(start, mut values)| {
            values.sort_unstable();
            (start, intersection(&values, &known))
        })
        .filter(|(_, values)| !values.is_empty())
        .collect();
    let covered: u128 = cases.iter().map(|(_, values)| count(values)).sum();
    let labels: usize = cases.iter().map(|(_, values)| printed_labels(values)).sum();
    // One case beside the default is a plain test, one that goes back tests a loop, and a few
    // tests read better than many labels.
    let goes_back = |start: &u64| {
        graph
            .index
            .get(start)
            .is_some_and(|block| graph.dominators().dominates(*block, head))
    };
    if cases.iter().filter(|(start, _)| !goes_back(start)).count() < 2
        || covered > CASES as u128
        || !node::repeats_well(labels.saturating_sub(tests.len()), 1)
    {
        return None;
    }
    let mut cases: Vec<(i64, u64)> = cases
        .into_iter()
        .flat_map(|(start, values)| {
            values
                .into_iter()
                .flat_map(|(low, high)| low..=high)
                .map(move |value| (value as i64, start))
        })
        .collect();
    cases.sort_unstable_by_key(|(value, _)| *value as u64);
    tests.remove(0);
    Some(ChainSwitch {
        head,
        width: first.width,
        index: first.value,
        cases,
        default,
        tests,
    })
}

/// The switches that stand for compares, none of them inside another.
pub(super) fn chains(ir: &FunctionIr) -> Vec<ChainSwitch> {
    let graph = Cfg::of(ir);
    let loops = Loops::new(graph.order(), &graph.predecessors, |upper, lower| {
        graph.dominators().dominates(upper, lower)
    });
    // A `break` in a switch does not leave the loop around it, and leads to one place. A case
    // that leaves at once is a test of the loop. A short way out is made again where it is taken,
    // unless all of them together are long.
    let leaves_loop = |chain: &ChainSwitch| {
        let Some(around) = loops.around(chain.head) else {
            return false;
        };
        let inside = |block: usize| loops.contains(around, block);
        let (mut places, mut goes_on) = (FxHashSet::default(), false);
        let mut short: Vec<Vec<&Stmt>> = Vec::new();
        let arms: FxHashSet<usize> = chain
            .cases
            .iter()
            .map(|(_, target)| target)
            .chain([&chain.default])
            .filter_map(|target| graph.index.get(target).copied())
            .collect();
        for arm in arms {
            let mut visit = |from: usize, to: usize| {
                if !inside(to) {
                    let start = ir.blocks[to].start;
                    if let Some(code) = exits::leaving_code(&ir.blocks, &graph.index, start) {
                        short.push(code);
                    } else {
                        places.insert(to);
                        goes_on |= from == chain.head;
                    }
                } else if to == around {
                    goes_on |= from == chain.head;
                } else if !graph.dominators().dominates(arm, to) {
                    goes_on |= from != chain.head;
                }
            };
            visit(chain.head, arm);
            if !inside(arm) || !graph.dominators().dominates(chain.head, arm) {
                continue;
            }
            let mut pending = vec![arm];
            while let Some(block) = pending.pop() {
                for to in &graph.successors[block] {
                    visit(block, *to);
                }
                pending.extend(
                    graph
                        .dominators()
                        .children(block)
                        .iter()
                        .copied()
                        .filter(|block| inside(*block)),
                );
            }
        }
        // Each way out saves a `break`.
        let lines: usize = short.iter().map(|code| code.len() - 1).sum();
        let once: FxHashSet<*const Stmt> = short
            .iter()
            .flat_map(|code| &code[..code.len() - 1])
            .map(|stmt| std::ptr::from_ref(*stmt))
            .collect();
        let long = !node::repeats_well(lines - once.len(), 1);
        let places = places.len() + usize::from(long);
        places > 1 || places > 0 && goes_on
    };
    let returning = super::dominance::returning(&ir.blocks, &graph.successors, &graph.predecessors);
    let comes = |from: usize, to: usize| {
        from != to && returning.reachable(from + 1) && returning.dominates(to + 1, from + 1)
    };
    // One case may run on into the next, but not two, and the default stands last.
    let runs_on = |chain: &ChainSwitch| {
        let place = |start: &u64| graph.index.get(start).copied();
        let mut cases: Vec<usize> = chain
            .cases
            .iter()
            .filter_map(|(_, target)| place(target))
            .collect();
        cases.sort_unstable();
        cases.dedup();
        let default = place(&chain.default);
        cases.iter().chain(&default).any(|to| {
            !comes(chain.head, *to)
                && exits::leaving_lines(&ir.blocks, &graph.index, ir.blocks[*to].start).is_none()
                && (default.is_some_and(|default| comes(default, *to))
                    || cases.iter().filter(|from| comes(**from, *to)).count() > 1)
        })
    };
    // Two cases alone read no better than two tests where the arms go on to more than one place,
    // which `break` does not. A case that another runs on into is no such place.
    let dominators = graph.dominators();
    let parts = |chain: &ChainSwitch| {
        let mut arms: Vec<usize> = chain
            .cases
            .iter()
            .map(|(_, target)| target)
            .chain([&chain.default])
            .filter_map(|target| graph.index.get(target).copied())
            .collect();
        arms.sort_unstable();
        arms.dedup();
        let tests = || std::iter::once(&chain.head).chain(&chain.tests);
        let default = graph.index.get(&chain.default);
        let runs_into = |to: &usize| {
            default != Some(to)
                && arms
                    .iter()
                    .any(|from| default != Some(from) && comes(*from, *to))
        };
        let places: Vec<usize> = tests()
            .flat_map(|test| dominators.children(*test))
            .filter(|place| !arms.contains(place) && !chain.tests.contains(place))
            .chain(arms.iter().filter(|arm| !runs_into(arm)))
            .filter(|place| {
                let entered = |from: &usize| {
                    dominators.dominates(chain.head, *from) && tests().all(|test| test != from)
                };
                graph.predecessors[**place].iter().any(entered)
                    && exits::leaving_lines(&ir.blocks, &graph.index, ir.blocks[**place].start)
                        .is_none()
            })
            .copied()
            .collect();
        // A few lines that lead to another of the places are made again on each way there.
        let leads_on = |place: usize| {
            let repeated = ir.blocks[place].stmts.len() * (graph.predecessors[place].len() - 1);
            matches!(graph.successors[place][..], [next] if places.contains(&next))
                && node::repeats_well(repeated, 1)
        };
        arms.len() == 3 && places.iter().filter(|place| !leads_on(**place)).count() > 1
    };
    let ends = JumpEnds::new(&ir.blocks, &graph.index);
    let mut taken = vec![false; ir.blocks.len()];
    let mut plain = vec![false; ir.blocks.len()];
    let mut found = Vec::new();
    // A compare comes before those it leads to.
    for head in graph.order().iter().copied() {
        if taken[head] || plain[head] {
            continue;
        }
        if let Some(chain) = chain(ir, &graph, &ends, head, &mut plain)
            .filter(|chain| !leaves_loop(chain) && !runs_on(chain) && !parts(chain))
        {
            for test in &chain.tests {
                taken[*test] = true;
            }
            found.push(chain);
        }
    }
    found
}

/// The function with a switch in place of each chain of compares.
pub(super) fn with_switches(ir: &FunctionIr) -> Option<FunctionIr> {
    let chains = chains(ir);
    if chains.is_empty() {
        return None;
    }
    let mut ir = ir.clone();
    for chain in chains {
        *ir.blocks[chain.head].stmts.last_mut().expect("a test") = Stmt {
            at: None,
            kind: StmtKind::Switch {
                width: chain.width,
                index: chain.index,
                cases: chain.cases,
                default: Some(chain.default),
                open: false,
            },
        };
    }
    Some(ir)
}

#[cfg(test)]
mod tests;
