use rustc_hash::FxHashMap;

use super::{forward_meet, visit_forward};
use crate::ir::{Block, Expr, Stmt};

fn set(register: u16, value: u64) -> Stmt {
    Stmt::Assign {
        dest: crate::ir::RegRef {
            index: register,
            width: 64,
        },
        value: Expr::Const(value),
        at: None,
    }
}

fn step(_: usize, _: usize, stmt: &Stmt, state: &mut FxHashMap<u16, u64>) {
    if let Stmt::Assign {
        dest,
        value: Expr::Const(value),
        ..
    } = stmt
    {
        state.insert(dest.index, *value);
    }
}

#[test]
fn a_join_keeps_what_every_path_agrees_on() {
    // 0 -> 1, 0 -> 2, 1 -> 3, 2 -> 3; 4 is a second start.
    let blocks: Vec<Block> = [
        vec![set(1, 7)],
        vec![set(2, 1)],
        vec![set(2, 2)],
        Vec::new(),
        vec![set(3, 9)],
    ]
    .into_iter()
    .enumerate()
    .map(|(index, stmts)| Block {
        start: 8 * index as u64,
        stmts,
    })
    .collect();
    let successors = vec![vec![1, 2], vec![3], vec![3], vec![], vec![3]];
    let entry = forward_meet(&blocks, &successors, [(0, FxHashMap::default())], step);
    assert_eq!(entry[3], Some(FxHashMap::from_iter([(1, 7)])));
    assert_eq!(entry[4], None);
    let starts = [
        (0, FxHashMap::default()),
        (4, FxHashMap::from_iter([(1, 7)])),
    ];
    let entry = forward_meet(&blocks, &successors, starts, step);
    assert_eq!(entry[3], Some(FxHashMap::from_iter([(1, 7)])));
    let mut seen = Vec::new();
    visit_forward(&blocks, &entry, step, |block, position, _, state| {
        seen.push((block, position, state.get(&1).copied()));
    });
    assert_eq!(
        seen,
        vec![
            (0, 0, None),
            (1, 0, Some(7)),
            (2, 0, Some(7)),
            (4, 0, Some(7))
        ]
    );
}

#[test]
fn backward_reaches_the_least_fixed_point_around_a_loop() {
    // 0 -> 1, 1 -> 1, 1 -> 2: block 2 reads bit 0, block 1 writes bit 1 and reads bit 2.
    let successors = vec![vec![1], vec![1, 2], vec![]];
    let reads = [0b000u8, 0b100, 0b001];
    let writes = [0b001u8, 0b010, 0b000];
    let entry = super::backward(
        &successors,
        &0u8,
        |leaving, entry| *leaving |= *entry,
        |index, live| *live = reads[index] | (*live & !writes[index]),
    );
    assert_eq!(entry, vec![0b100, 0b101, 0b001]);
}
