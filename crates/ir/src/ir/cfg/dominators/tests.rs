use super::Dominators;
use crate::ir::cfg::Lists;

fn lists(successors: &[Vec<usize>]) -> Lists<usize> {
    successors.iter().cloned().collect()
}

fn of(successors: &[Vec<usize>]) -> Dominators {
    let successors = lists(successors);
    Dominators::new(&successors, &successors.reversed())
}

#[test]
fn dominators_and_frontiers_follow_the_edges() {
    type Row = (
        &'static str,
        Vec<Vec<usize>>,
        Vec<Option<usize>>,
        Vec<Vec<usize>>,
    );
    let rows: [Row; 4] = [
        (
            "a diamond joins at its bottom",
            vec![vec![1, 2], vec![3], vec![3], vec![]],
            vec![None, Some(0), Some(0), Some(0)],
            vec![vec![], vec![3], vec![3], vec![]],
        ),
        (
            "a loop body has its header in its frontier",
            vec![vec![1], vec![2, 3], vec![1], vec![]],
            vec![None, Some(0), Some(1), Some(1)],
            vec![vec![], vec![1], vec![1], vec![]],
        ),
        (
            "a loop back to the entry joins it with the call into the function",
            vec![vec![1, 2], vec![0], vec![]],
            vec![None, Some(0), Some(0)],
            vec![vec![0], vec![0], vec![]],
        ),
        (
            "an unreachable block neither dominates nor joins",
            vec![vec![1], vec![], vec![1]],
            vec![None, Some(0), None],
            vec![vec![], vec![], vec![]],
        ),
    ];
    for (name, successors, idom, frontier) in rows {
        let dominators = of(&successors);
        assert_eq!(dominators.idom, idom, "{name}");
        assert_eq!(
            dominators.frontiers(&lists(&successors).reversed()),
            frontier,
            "{name}"
        );
    }
    assert_eq!(
        of(&[vec![1, 2], vec![3], vec![3], vec![]]).children(0),
        [1, 2, 3]
    );
}

#[test]
fn dominance_follows_the_idom_chain_and_leaves_out_unreached_blocks() {
    // 0 -> 1; 1 -> 2, 3; 2 -> 4; 3 -> 4; 5 -> 4, and nothing reaches 5.
    let successors = vec![vec![1], vec![2, 3], vec![4], vec![4], vec![], vec![4]];
    let dominators = of(&successors);
    let walk = |upper: usize, mut lower: usize| loop {
        if upper == lower {
            return true;
        }
        match dominators.idom[lower] {
            Some(up) => lower = up,
            None => return false,
        }
    };
    for upper in 0..successors.len() {
        for lower in 0..successors.len() {
            assert_eq!(
                dominators.dominates(upper, lower),
                walk(upper, lower),
                "{upper} over {lower}"
            );
        }
    }
    assert!(dominators.dominates(5, 5));
    assert!(!dominators.dominates(0, 5));
    assert!(!dominators.reachable(5));
    assert!(dominators.reachable(4));
}

#[test]
fn an_empty_graph_has_no_dominators() {
    let dominators = of(&[]);
    assert!(dominators.idom.is_empty());
    assert!(dominators.frontiers(&Lists::with_capacity(0)).is_empty());
}
