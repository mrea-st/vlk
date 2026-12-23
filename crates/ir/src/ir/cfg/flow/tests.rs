use rustc_hash::FxHashMap;

use super::{Forward, Place, agree, forward, visit};
use crate::ir::cfg::Cfg;
use crate::ir::{Block, Expr, Stmt, StmtKind};

fn set(register: u16, value: u64) -> Stmt {
    Stmt::assign(
        crate::ir::RegRef {
            index: register,
            width: 64,
        },
        Expr::number(value),
    )
}

struct Constants;

impl Forward for Constants {
    type State = FxHashMap<u16, u64>;

    fn step(&mut self, state: &mut Self::State, _: Place, stmt: &Stmt) {
        if let StmtKind::Assign {
            dest,
            value: Expr::Const(value, _),
            ..
        } = &stmt.kind
        {
            state.insert(dest.index, *value);
        }
    }

    fn join(&self, known: &mut Self::State, other: &Self::State, _: usize) -> bool {
        agree(known, other)
    }
}

fn goto(targets: &[u64], open: bool) -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Switch {
            width: 64,
            index: Expr::reg(0, 64),
            cases: targets.iter().map(|target| (0, *target)).collect(),
            default: None,
            open,
        },
    }
}

fn blocks(code: Vec<Vec<Stmt>>) -> Vec<Block> {
    code.into_iter()
        .enumerate()
        .map(|(index, stmts)| Block {
            start: 8 * index as u64,
            stmts,
        })
        .collect()
}

#[test]
fn a_join_keeps_what_every_path_agrees_on() {
    // 0 -> 1, 0 -> 2, 1 -> 3, 2 -> 3; 4 is a second start.
    let blocks = blocks(vec![
        vec![set(1, 7), goto(&[8, 16], false)],
        vec![set(2, 1), goto(&[24], false)],
        vec![set(2, 2), goto(&[24], false)],
        vec![goto(&[], false)],
        vec![set(3, 9), goto(&[24], false)],
    ]);
    let cfg = Cfg::normal(&blocks);
    let start = [(0, FxHashMap::default())];
    let entry = forward(&mut Constants, &blocks, &cfg, start);
    assert_eq!(entry[3], Some(FxHashMap::from_iter([(1, 7)])));
    assert_eq!(entry[4], None);
    let starts = [
        (0, FxHashMap::default()),
        (4, FxHashMap::from_iter([(1, 7)])),
    ];
    let entry = forward(&mut Constants, &blocks, &cfg, starts);
    assert_eq!(entry[3], Some(FxHashMap::from_iter([(1, 7)])));
    let mut seen = Vec::new();
    visit(&mut Constants, &blocks, &entry, |state, at, _| {
        if at.position == 0 {
            seen.push((at.block, state.get(&1).copied()));
        }
    });
    assert_eq!(
        seen,
        vec![
            (0, None),
            (1, Some(7)),
            (2, Some(7)),
            (3, Some(7)),
            (4, Some(7))
        ]
    );
}

#[test]
fn a_switch_with_unknown_cases_may_enter_any_block_after_it() {
    // 0 -> 1, 1 -> 2; the table may lead straight to 2.
    let blocks = |open| {
        blocks(vec![
            vec![set(1, 7), goto(&[8], open)],
            vec![set(1, 8), goto(&[16], false)],
            vec![goto(&[], false)],
        ])
    };
    for (open, expected) in [(false, Some(8)), (true, None)] {
        let blocks = blocks(open);
        let start = [(0, FxHashMap::default())];
        let entry = forward(&mut Constants, &blocks, &Cfg::normal(&blocks), start);
        assert_eq!(entry[2].as_ref().unwrap().get(&1).copied(), expected);
        let start = [(0, FxHashMap::default())];
        let known =
            super::forward_on_known_ways(&mut Constants, &blocks, &Cfg::normal(&blocks), start);
        assert_eq!(known[2].as_ref().unwrap().get(&1).copied(), Some(8));
    }
}

#[test]
fn a_jump_to_no_block_may_enter_any_beside_a_switch_with_unknown_cases() {
    let blocks = blocks(vec![
        vec![goto(&[8, 0x1000], false)],
        vec![goto(&[16], true)],
        vec![goto(&[], false)],
    ]);
    let cfg = Cfg::open(&blocks, &[]);
    assert!(cfg.anywhere.is_some());
    let entry = forward(&mut Constants, &blocks, &cfg, [(0, FxHashMap::default())]);
    assert!(entry.iter().all(Option::is_some));
}

#[test]
fn backward_reaches_the_least_fixed_point_around_a_loop() {
    // 0 -> 1, 1 -> 1, 1 -> 2: block 2 reads bit 0, block 1 writes bit 1 and reads bit 2.
    let blocks = blocks(vec![
        vec![goto(&[8], false)],
        vec![goto(&[8, 16], false)],
        vec![goto(&[], false)],
    ]);
    let cfg = Cfg::normal(&blocks);
    let reads = [0b000u8, 0b100, 0b001];
    let writes = [0b001u8, 0b010, 0b000];
    let entry = super::backward(&cfg, &0u8, |index, entries, live| {
        for next in &cfg.successors[index] {
            *live |= entries[*next];
        }
        *live = reads[index] | (*live & !writes[index]);
    });
    assert_eq!(entry, vec![0b100, 0b101, 0b001]);
}

#[test]
fn a_function_without_blocks_has_no_entries() {
    let cfg = Cfg::normal(&[]);
    assert!(forward(&mut Constants, &[], &cfg, [(0, FxHashMap::default())]).is_empty());
}
