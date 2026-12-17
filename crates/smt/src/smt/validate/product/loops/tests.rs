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

#[test]
fn a_loop_inside_another_is_its_own() {
    // An outer loop at 0 whose pass runs the inner loop at 0x10 and goes back from
    // 0x20; past it, a return at 0x30.
    let branch = |target: u64| Stmt::Brif {
        at: None,
        cond: Cond::Ne,
        lhs: Expr::reg(1, 64),
        rhs: Expr::Const(0),
        target,
    };
    let blocks = vec![
        Block {
            start: 0,
            stmts: vec![assign(2, Expr::Const(0))],
        },
        Block {
            start: 0x10,
            stmts: vec![assign(2, plus(2, 1)), branch(0x10)],
        },
        Block {
            start: 0x20,
            stmts: vec![branch(0)],
        },
        Block {
            start: 0x30,
            stmts: vec![Stmt::Ret {
                at: None,
                value: Expr::reg(2, 64),
            }],
        },
    ];
    assert_eq!(
        loops(&blocks),
        BTreeMap::from([
            (0, (0, BTreeSet::from([0, 1, 2]))),
            (0x10, (1, BTreeSet::from([1]))),
        ])
    );
    // The inner loop steps the counter the outer one sets again on each pass.
    assert_eq!(
        side(&blocks, 1, &BTreeSet::from([1])).steps,
        BTreeMap::from([(2, (1, 64))])
    );
}
