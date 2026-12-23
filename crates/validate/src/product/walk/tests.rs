use super::*;
use vlk_ir::ir::{Cond, Expr};
use vlk_types::types::Convention;

/// Collects the statements that lie on every way to a block.
struct Passed;

impl Walk for Passed {
    type State = BTreeSet<(usize, usize)>;
    type Stop = Outside;

    fn step(
        &mut self,
        state: &mut Self::State,
        at: (usize, usize),
        _: &Stmt,
    ) -> Result<Way, Outside> {
        state.insert(at);
        Ok(Way::On)
    }

    fn join(&self, known: &Self::State, other: &Self::State) -> Result<Self::State, Outside> {
        Ok(known.intersection(other).copied().collect())
    }

    fn unwind(&self, before: &Self::State, _: &Self::State, _: &Stmt) -> Self::State {
        before.clone()
    }

    fn outside(&self, outside: Outside) -> Result<(), Outside> {
        Err(outside)
    }
}

fn block(start: u64, stmts: Vec<Stmt>) -> Block {
    Block { start, stmts }
}

fn call(kind: CallKind) -> Stmt {
    StmtKind::Call(Call::new(kind, Convention::SysV)).into()
}

/// Statements, each by its block and its place there.
type Places = BTreeSet<(usize, usize)>;

fn passed(
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    start: (usize, usize),
) -> Result<Vec<Option<Places>>, Outside> {
    let index = cfg::index(blocks);
    let graph = Graph {
        blocks,
        landing_pads,
        index: &index,
    };
    walk(&mut Passed, graph, start, BTreeSet::new())
}

#[test]
fn a_walk_takes_the_ways_of_every_statement() {
    let to = |target| Stmt::brif(Cond::Eq, Expr::reg(0, 64), Expr::number(0), target);
    // A branch before the last one of its block, a loop, and a block no way enters.
    let blocks = [
        block(0, vec![to(3), Stmt::branch(2)]),
        block(1, vec![Stmt::trap()]),
        block(2, vec![to(2)]),
        block(3, vec![Stmt::ret(Expr::number(0))]),
    ];
    let Ok(entries) = passed(&blocks, &[], (0, 0)) else {
        panic!("no way leaves the blocks");
    };
    let expected = [
        Some(BTreeSet::new()),
        None,
        Some(BTreeSet::from([(0, 0), (0, 1)])),
        Some(BTreeSet::from([(0, 0)])),
    ];
    assert_eq!(entries, expected);
    let Ok(entries) = passed(&blocks, &[], (0, 1)) else {
        panic!("no way leaves the blocks");
    };
    assert_eq!(entries[0], None);
    assert_eq!(entries[3], Some(BTreeSet::from([(0, 1), (2, 0)])));
}

#[test]
fn a_call_unwinds_as_it_was_made_and_a_tail_call_into_the_caller() {
    let blocks = |kind| {
        [
            block(0, vec![Stmt::trap()]),
            block(1, vec![call(kind), Stmt::ret(Expr::number(0))]),
        ]
    };
    let pads = [(0, vec![(1, 2)])];
    let entered = |kind| passed(&blocks(kind), &pads, (1, 0)).map(|entries| entries[0].clone());
    assert!(matches!(entered(CallKind::Invoke), Ok(Some(state)) if state.is_empty()));
    assert!(matches!(entered(CallKind::Tail), Ok(None)));
}

#[test]
fn a_walk_tells_how_control_leaves_the_blocks() {
    let left = |stmt: Stmt, pads: &[(u64, Vec<(u64, u64)>)]| {
        passed(&[block(0, vec![stmt])], pads, (0, 0)).err()
    };
    assert!(matches!(left(Stmt::branch(9), &[]), Some(Outside::Branch)));
    assert!(matches!(
        left(call(CallKind::Invoke), &[(9, vec![(0, 1)])]),
        Some(Outside::Unwinding)
    ));
    assert!(matches!(
        left(call(CallKind::Invoke), &[]),
        Some(Outside::End)
    ));
    assert!(left(Stmt::trap(), &[]).is_none());
}
