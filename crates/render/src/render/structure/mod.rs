mod build;
mod cleanup;
pub mod compare_chain;
mod dominance;
mod duplicate;
#[cfg(test)]
mod equivalence;
pub mod lower;
pub(super) mod merge_exits;
mod motion;
pub mod node;
mod short_circuit;

use std::borrow::Cow;
use std::time::Instant;

use crate::render::structure::build::{Structurer, branch_targets};
use crate::render::structure::cleanup::flatten_early_returns;
use crate::render::structure::cleanup::prune_labels;
use crate::render::structure::cleanup::prune_unreachable;
pub use node::Node;
use node::has_label;
pub(in crate::render) use node::{breaks_out, continues_out, ends};
use vlk_base::deadline::passed;
use vlk_base::error::Result;
use vlk_ir::ir::{FunctionIr, Stmt, StmtKind};

/// How deep statements nest at most: code nested deeper keeps its jumps.
const MAX_DEPTH: usize = 1500;

/// The default of a switch without one: where the program may have more cases than are
/// known, a value of none of them must not pass for one that never comes.
fn unknown_cases(open: bool) -> Option<Vec<Node>> {
    open.then(|| vec![Node::Stmt(Stmt::trap())])
}

/// Keeps the dominator-tree structuring, also with compare chains as switches, with the
/// fewest labels, then gotos. One with code only an indirect jump reaches is structured
/// in address order instead.
#[must_use]
pub fn structure_best(ir: &FunctionIr) -> Vec<Node> {
    best_structure(ir, None).expect("no deadline to pass").0
}

/// The same, with the function as the chosen structure reads it: the
/// variant whose blocks were structured.
pub(crate) fn best_structure(
    ir: &FunctionIr,
    deadline: Option<Instant>,
) -> Result<(Vec<Node>, Cow<'_, FunctionIr>)> {
    vlk_base::timing::scope!("render/structure/mod::best_structure");
    let mut best = structure_variants(Cow::Borrowed(ir), deadline)?;
    if !has_label(&best.0) {
        return Ok(best);
    }
    // A branch to a block that only jumps on can go where the jump does.
    if let Some(threaded) = duplicate::threaded(ir) {
        let candidate = structure_variants(Cow::Owned(threaded), deadline)?;
        if cost(&candidate.0) < cost(&best.0) {
            best = candidate;
        }
    }
    if !has_label(&best.0) {
        return Ok(best);
    }
    // A test copied into several branches can be made once where they meet.
    if let Some(merged) = duplicate::merged_checks(ir) {
        let merged = duplicate::threaded(&merged).unwrap_or(merged);
        let candidate = structure_variants(Cow::Owned(merged), deadline)?;
        if cost(&candidate.0) < cost(&best.0) {
            best = candidate;
        }
    }
    if !has_label(&best.0) {
        return Ok(best);
    }
    // A branch sent past a test it decided can go through the test again.
    if let Some(unthreaded) = duplicate::unthreaded(&best.1) {
        let candidate = structure_variants(Cow::Owned(unthreaded), deadline)?;
        if cost(&candidate.0) < cost(&best.0) {
            best = candidate;
        }
    }
    if !has_label(&best.0) {
        return Ok(best);
    }
    // Tests that only complete another one can join it as `&&` or `||`.
    if let Some(joined) = short_circuit::short_circuited(&best.1) {
        let candidate = structure_variants(Cow::Owned(joined), deadline)?;
        if cost(&candidate.0) < cost(&best.0) {
            best = candidate;
        }
    }
    Ok(best)
}

fn structure_variants(
    ir: Cow<'_, FunctionIr>,
    deadline: Option<Instant>,
) -> Result<(Vec<Node>, Cow<'_, FunctionIr>)> {
    let best = structure_chosen(ir.clone(), deadline)?;
    if !has_label(&best.0) {
        return Ok(best);
    }
    // Copying short shared blocks into the branches that enter them can
    // leave fewer labels.
    if let Some(duplicated) = duplicate::tail_duplicated(&ir) {
        let candidate = structure_chosen(Cow::Owned(duplicated), deadline)?;
        if cost(&candidate.0) < cost(&best.0) {
            return Ok(candidate);
        }
    }
    Ok(best)
}

fn structure_chosen(
    ir: Cow<'_, FunctionIr>,
    deadline: Option<Instant>,
) -> Result<(Vec<Node>, Cow<'_, FunctionIr>)> {
    passed(deadline)?;
    let Some(primary) = by_dominance(&ir) else {
        return Ok((by_layout(&ir), ir));
    };
    // A compare tree over one value reads as a switch, unless that leaves
    // more labels.
    let chains = crate::render::structure::compare_chain::recover_chains(&ir);
    if !chains.is_empty() {
        let mut chained = ir.clone().into_owned();
        crate::render::structure::compare_chain::apply_chains(&mut chained, &chains);
        if let Some(candidate) = by_dominance(&chained)
            && cost(&candidate) <= cost(&primary)
            && labels_resolve(&ir, &candidate)
        {
            return Ok((candidate, Cow::Owned(chained)));
        }
    }
    Ok((primary, ir))
}

/// Drops labels nothing jumps to but the `kept` ones, code after a jump,
/// and jumps to where the code goes next anyway; hoisting an `else` after
/// a branch that leaves can bring a jump right before its label.
fn cleanup_structure(nodes: &mut Vec<Node>, kept: rustc_hash::FxHashSet<u64>, ir: &FunctionIr) {
    let prune = |nodes: &mut Vec<Node>| {
        let mut used = kept.clone();
        used.extend(node::jumps(nodes).into_keys());
        prune_labels(nodes, &used);
    };
    cleanup::drop_jumps_to_next(nodes, None);
    cleanup::fold_forward_exits(nodes);
    cleanup::inline_return_tails(nodes);
    prune(nodes);
    prune_unreachable(nodes);
    cleanup::shape_forever_loops(nodes);
    cleanup::fold_trailing_continues(nodes);
    cleanup::absorb_switch_tests(nodes);
    flatten_early_returns(nodes);
    cleanup::drop_jumps_to_next(nodes, None);
    prune(nodes);
    cleanup::undo_loop_inversion(nodes);
    cleanup::return_known_constants(nodes);
    short_circuit::fold_conditions(nodes);
    if node::any(nodes, &|node| matches!(node, Node::Switch { .. })) {
        cleanup::fold_switch_exits(nodes);
        prune_unreachable(nodes);
        cleanup::order_switch_cases(nodes);
        prune(nodes);
        cleanup::share_switch_tails(nodes, /* merge_calls */ ir.landing_pads.is_empty());
    }
    cleanup::fold_forward_exits(nodes);
    cleanup::drop_jumps_to_next(nodes, None);
    prune(nodes);
    cleanup::hoist_shared_tails(nodes);
    short_circuit::fold_conditions(nodes);
}

fn by_dominance(ir: &FunctionIr) -> Option<Vec<Node>> {
    let mut graph = dominance::Graph::new(ir);
    let first = graph.setting(
        dominance::Absorb::Nothing,
        /* switch_cases */ false,
        dominance::RootOrder::Address,
    );
    let mut nodes = graph.structure_with(&first)?;
    // Code the entry does not reach keeps its label, which names where it starts.
    let entries: rustc_hash::FxHashSet<u64> = graph.entries().into_iter().collect();
    // Two settings often structure the function the same way, and the
    // second of them can never win. A setting seen before gives the same
    // nodes; otherwise a hash of the nodes finds an earlier structuring to
    // build again and compare, so that a large function is not kept once
    // per setting.
    let hash = |candidate: &[Node]| {
        use std::hash::{Hash, Hasher};
        let mut hasher = rustc_hash::FxHasher::default();
        candidate.hash(&mut hasher);
        hasher.finish()
    };
    let mut seen = vec![first.clone()];
    let mut tried = vec![(hash(&nodes), first)];
    let mut untried = |graph: &mut dominance::Graph<'_>,
                       absorb: dominance::Absorb,
                       switch_cases: bool,
                       order: dominance::RootOrder| {
        let setting = graph.setting(absorb, switch_cases, order);
        if seen.contains(&setting) {
            return None;
        }
        seen.push(setting.clone());
        let candidate = graph.structure_with(&setting)?;
        let candidate_hash = hash(&candidate);
        for (earlier_hash, earlier) in &tried {
            if *earlier_hash == candidate_hash
                && graph.structure_with(earlier).as_ref() == Some(&candidate)
            {
                return None;
            }
        }
        tried.push((candidate_hash, setting));
        Some(candidate)
    };
    cleanup_structure(&mut nodes, entries.clone(), ir);
    if !has_label(&nodes) {
        return Some(nodes);
    }
    // A loop's exits that one branch alone enters can sit where it leaves
    // to them, when that leaves fewer labels.
    let mut best = nodes;
    let switches = ir.blocks.iter().any(|block| {
        matches!(
            block.stmts.last(),
            Some(Stmt {
                kind: StmtKind::Switch { .. },
                ..
            })
        )
    });
    for order in [dominance::RootOrder::Address, dominance::RootOrder::Flow] {
        if order == dominance::RootOrder::Flow && entries.is_empty() {
            continue;
        }
        for absorb in [
            dominance::Absorb::Nothing,
            dominance::Absorb::Private,
            dominance::Absorb::Every,
        ] {
            if (order != dominance::RootOrder::Address || absorb != dominance::Absorb::Nothing)
                && let Some(mut absorbing) =
                    untried(&mut graph, absorb, /* switch_cases */ false, order)
            {
                cleanup_structure(&mut absorbing, entries.clone(), ir);
                if fewer_jumps(&absorbing, &best) && labels_resolve(ir, &absorbing) {
                    best = absorbing;
                }
            }
            if switches
                && has_label(&best)
                && let Some(mut candidate) =
                    untried(&mut graph, absorb, /* switch_cases */ true, order)
            {
                cleanup_structure(&mut candidate, entries.clone(), ir);
                if fewer_jumps(&candidate, &best) && labels_resolve(ir, &candidate) {
                    best = candidate;
                }
            }
            if !has_label(&best) {
                return Some(best);
            }
        }
    }
    Some(best)
}

fn by_layout(ir: &FunctionIr) -> Vec<Node> {
    let primary = structure(ir);
    if !has_label(&primary) {
        return primary;
    }
    let mut candidates = Vec::new();
    let mut alternative = ir.clone();
    vlk_analysis::passes::layout::normalize_layout(&mut alternative);
    candidates.push(structure_with(&alternative, true));
    let mut chained = ir.clone();
    let chains = crate::render::structure::compare_chain::recover_chains(&chained);
    if !chains.is_empty() {
        crate::render::structure::compare_chain::apply_chains(&mut chained, &chains);
        candidates.push(structure(&chained));
    }
    // A variant wins only with fewer labels and every goto into the function
    // reaching exactly one of them.
    let mut best = primary;
    for candidate in candidates {
        if cost(&candidate) < cost(&best) && labels_resolve(ir, &candidate) {
            best = candidate;
        }
    }
    best
}

fn labels_resolve(ir: &FunctionIr, nodes: &[Node]) -> bool {
    let mut labels: rustc_hash::FxHashMap<u64, usize> = rustc_hash::FxHashMap::default();
    node::for_each(nodes, &mut |node| {
        if let Node::Label(address) = node {
            *labels.entry(*address).or_default() += 1;
        }
    });
    let blocks = vlk_ir::ir::cfg::index(&ir.blocks);
    node::jumps(nodes)
        .keys()
        .filter(|target| blocks.contains_key(target))
        .all(|target| labels.get(target) == Some(&1))
}

/// Whether `candidate` leaves fewer jumps than `best` without growing by more code
/// than the jumps it removes.
fn fewer_jumps(candidate: &[Node], best: &[Node]) -> bool {
    let (labels, gotos) = cost(candidate);
    let (best_labels, best_gotos) = cost(best);
    let removed = (best_labels + best_gotos).saturating_sub(labels + gotos);
    (labels, gotos) < (best_labels, best_gotos)
        && node::size(candidate) <= node::size(best) + removed
}

/// What a structure leaves to read as jumps: its labels, then its gotos.
fn cost(nodes: &[Node]) -> (usize, usize) {
    let (mut labels, mut gotos) = (0, 0);
    node::for_each(nodes, &mut |node| match node {
        Node::Label(_) => labels += 1,
        Node::Stmt(Stmt {
            kind: StmtKind::Br { .. },
            ..
        }) => gotos += 1,
        _ => {}
    });
    (labels, gotos)
}

#[must_use]
pub fn structure(ir: &FunctionIr) -> Vec<Node> {
    structure_with(ir, false)
}

/// The blocks only an indirect jump can enter: nothing branches or falls
/// through into them, so they keep a label instead of being pruned. Padding
/// that only traps is left out.
fn indirect_entries(ir: &FunctionIr) -> rustc_hash::FxHashSet<u64> {
    let indirect = ir.blocks.iter().any(|block| {
        matches!(
            block.stmts.last(),
            Some(Stmt {
                kind: StmtKind::BrIndirect { .. },
                ..
            })
        )
    });
    if !indirect {
        return rustc_hash::FxHashSet::default();
    }
    let cfg = vlk_ir::ir::cfg::Cfg::normal(&ir.blocks);
    ir.blocks
        .iter()
        .zip(cfg.reached())
        .filter(|(block, seen)| {
            !**seen
                && !block
                    .stmts
                    .iter()
                    .all(|stmt| matches!(&stmt.kind, StmtKind::Trap(_)))
        })
        .map(|(block, _)| block.start)
        .collect()
}

fn structure_with(ir: &FunctionIr, reordered: bool) -> Vec<Node> {
    let index = vlk_ir::ir::cfg::index(&ir.blocks);
    let entries = indirect_entries(ir);
    let mut structurer = Structurer {
        blocks: &ir.blocks,
        index,
        targeted: ir
            .blocks
            .iter()
            .flat_map(branch_targets)
            .chain(entries.iter().copied())
            .collect(),
        reordered,
        depth: 0,
    };
    let mut nodes = structurer.emit(0, ir.blocks.len());
    cleanup_structure(&mut nodes, entries, ir);
    nodes
}

#[cfg(test)]
mod tests {
    use super::node::merge_origins;
    use super::*;
    use vlk_ir::ir::{Cond, Expr};

    #[test]
    fn shared_nested_effects_keep_only_matching_origins() {
        let body = |at| {
            vec![Node::If {
                width: 64,
                at: Some(0x10),
                cond: Cond::Eq,
                lhs: Expr::reg(0, 64),
                rhs: Expr::number(0),
                then: vec![Node::Stmt(Stmt {
                    at,
                    kind: StmtKind::Ret {
                        released: None,
                        value: Expr::number(7),
                    },
                })],
                els: vec![Node::Break { at: Some(0x30) }],
            }]
        };
        let mut shared = body(Some(0x20));
        merge_origins(&mut shared, &body(Some(0x21)));
        assert_eq!(shared[0].origin(), Some(0x10));
        let Node::If { then, els, .. } = &shared[0] else {
            unreachable!()
        };
        assert_eq!(then[0].origin(), None);
        assert_eq!(els[0].origin(), Some(0x30));
    }

    #[test]
    fn breaks_bind_only_through_conditionals() {
        use std::slice;

        let conditional = |then, els| Node::If {
            width: 64,
            cond: Cond::Eq,
            lhs: Expr::reg(0, 64),
            rhs: Expr::number(0),
            then,
            els,
            at: None,
        };
        assert!(!breaks_out(&[]));
        assert!(breaks_out(&[Node::Break { at: None }]));
        assert!(breaks_out(&[conditional(
            Vec::new(),
            vec![conditional(vec![Node::Break { at: None }], Vec::new())]
        )]));
        let nested = [
            Node::Forever {
                body: vec![Node::Break { at: None }],
            },
            Node::DoWhile {
                width: 64,
                cond: Cond::Eq,
                lhs: Expr::reg(0, 64),
                rhs: Expr::number(0),
                body: vec![Node::Break { at: None }],
                at: None,
            },
            Node::While {
                width: 64,
                prefix: vec![Node::Break { at: None }],
                cond: Cond::Eq,
                lhs: Expr::reg(0, 64),
                rhs: Expr::number(0),
                body: vec![Node::Break { at: None }],
                at: None,
            },
            Node::Switch {
                width: 64,
                index: Expr::reg(0, 64),
                arms: vec![(vec![0], vec![Node::Break { at: None }])],
                default: Some(vec![Node::Break { at: None }]),
                at: None,
            },
            Node::Continue { at: None },
        ];
        for node in nested {
            assert!(!breaks_out(slice::from_ref(&node)), "{node:?}");
            assert!(!breaks_out(&[conditional(vec![node], Vec::new())]));
        }
    }

    #[test]
    fn fewer_jumps_never_cost_more_code_than_the_jumps_they_remove() {
        let statement = |value| Node::Stmt(Stmt::ret(Expr::number(value)));
        let jump = || Node::Stmt(Stmt::branch(0x10));
        let best = vec![
            jump(),
            jump(),
            statement(0),
            Node::Label(0x10),
            statement(1),
        ];
        // Two gotos fewer for two nodes more.
        let close: Vec<Node> = (0..5)
            .map(statement)
            .chain([Node::Label(0x10), statement(1)])
            .collect();
        assert!(fewer_jumps(&close, &best));
        // Two gotos fewer for three nodes more.
        let large: Vec<Node> = (0..6)
            .map(statement)
            .chain([Node::Label(0x10), statement(1)])
            .collect();
        assert!(!fewer_jumps(&large, &best));
        // As many jumps is never fewer, however small.
        assert!(!fewer_jumps(&best[1..], &[jump(), Node::Label(0x10)]));
    }
}
