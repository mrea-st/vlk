use super::{dominators, frontiers};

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
        let dominators = dominators(&successors);
        assert_eq!(dominators.idom, idom, "{name}");
        assert_eq!(frontiers(&successors, &dominators), frontier, "{name}");
    }
}
