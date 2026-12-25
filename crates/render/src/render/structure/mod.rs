mod cleanup;
mod compare_chain;
mod dominance;
#[cfg(test)]
mod equivalence;
mod exits;
mod graph;
pub mod lower;
pub(super) mod merge_exits;
mod motion;
pub mod node;
mod short_circuit;

use std::borrow::Cow;
use std::time::Instant;

use rustc_hash::FxHashSet;
use vlk_base::deadline::passed;
use vlk_base::error::Result;
use vlk_ir::ir::FunctionIr;

pub(super) use cleanup::drop_unread_constants;
pub use node::Node;
pub(in crate::render) use node::{breaks_out, continues_out, ends};

/// The function's code as nested statements.
#[must_use]
pub fn structure_best(ir: &FunctionIr) -> Vec<Node> {
    best_structure(ir, None).expect("no deadline to pass").0
}

/// The same, with the function whose blocks were structured.
pub(crate) fn best_structure(
    ir: &FunctionIr,
    deadline: Option<Instant>,
) -> Result<(Vec<Node>, Cow<'_, FunctionIr>)> {
    vlk_base::timing::scope!("render/structure/mod::best_structure");
    passed(deadline)?;
    let ir = graph::settled(ir);
    passed(deadline)?;
    let (mut nodes, entries) = dominance::structure(&ir);
    passed(deadline)?;
    clean(&mut nodes, &entries, &ir);
    Ok((nodes, ir))
}

/// Folds what structuring leaves of the jumps, and drops the labels nothing jumps to but
/// those of `entries`.
fn clean(nodes: &mut Vec<Node>, entries: &FxHashSet<u64>, ir: &FunctionIr) {
    let prune = |nodes: &mut Vec<Node>| {
        let mut used = entries.clone();
        used.extend(node::jumps(nodes).into_keys());
        cleanup::prune_labels(nodes, &used);
        cleanup::prune_unreachable(nodes);
    };
    exits::inline_tails(nodes);
    prune(nodes);
    cleanup::shape_forever_loops(nodes);
    cleanup::fold_trailing_continues(nodes);
    cleanup::absorb_equalities(nodes);
    node::for_each_sequence(nodes, &mut cleanup::flatten_exits);
    cleanup::drop_jumps_to_next(nodes, None);
    prune(nodes);
    cleanup::undo_loop_inversion(nodes);
    cleanup::join_loop_guards(nodes);
    cleanup::leave_early(nodes);
    cleanup::return_known_constants(nodes);
    short_circuit::fold_conditions(nodes);
    if node::any(nodes, &|node| matches!(node, Node::Switch { .. })) {
        cleanup::order_switch_cases(nodes, entries);
        prune(nodes);
        cleanup::share_switch_tails(
            nodes,
            /* merge_calls */ ir.code.landing_pads.is_empty(),
        );
    }
    cleanup::fold_forward_exits(nodes, entries);
    cleanup::drop_jumps_to_next(nodes, None);
    prune(nodes);
    cleanup::hoist_shared_tails(nodes);
    short_circuit::fold_conditions(nodes);
    cleanup::drop_empty_branches(nodes);
    node::for_each_sequence(nodes, &mut cleanup::put_equalities_first);
    prune(nodes);
}

#[cfg(test)]
mod tests {
    use super::node::merge_origins;
    use super::*;
    use vlk_ir::ir::{Cond, Expr, Stmt, StmtKind};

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
                        instruction: None,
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
}
