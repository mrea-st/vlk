use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, RegRef, Stmt, VARIABLE_BASE};

const COUNTER: u16 = VARIABLE_BASE + 1;
const BOUND: u16 = 4;

fn counter() -> Expr {
    Expr::reg(COUNTER, 32)
}

fn bound() -> Expr {
    Expr::reg(BOUND, 32)
}

fn set(value: Expr) -> Stmt {
    Stmt::assign(
        RegRef {
            index: COUNTER,
            width: 64,
        },
        value,
    )
}

fn step() -> Stmt {
    set(Expr::bin(
        BinOp::And,
        Expr::bin(BinOp::Add, Expr::reg(COUNTER, 64), Expr::number(1)),
        Expr::number(0xffff_ffff),
    ))
}

/// Blocks at addresses 0, 1, ... in order.
fn function(blocks: Vec<Vec<Stmt>>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::Mips32, Vec::new());
    ir.code.blocks = (0..)
        .zip(blocks)
        .map(|(start, stmts)| Block { start, stmts })
        .collect();
    ir
}

/// `entry; i = 0; do ++i; while (test);`, where the entry can leave to block 3.
fn looped(entry: Vec<Stmt>, test: Stmt) -> FunctionIr {
    function(vec![
        entry,
        vec![set(Expr::number(0))],
        vec![step(), test],
        vec![Stmt::ret(counter())],
    ])
}

fn below() -> Stmt {
    Stmt::brif(Cond::Lt, counter(), bound(), 2)
}

fn single(ir: &FunctionIr) -> Option<usize> {
    let found = Loops::of(ir).held_on_entry;
    assert!(found.len() <= 1);
    found.values().next().map(Vec::len)
}

#[test]
fn the_branch_around_a_loop_makes_its_first_test_hold() {
    let guarded = |cond| {
        single(&looped(
            vec![Stmt::brif(cond, bound(), Expr::number(0), 3)],
            below(),
        ))
    };
    assert_eq!(guarded(Cond::Le), Some(1));
    // A bound of zero enters the loop, whose test then fails.
    assert_eq!(guarded(Cond::Lt), None);
    assert_eq!(guarded(Cond::Ls), None);
    assert_eq!(single(&looped(Vec::new(), below())), None);
}

#[test]
fn a_test_can_hold_for_more_values_than_the_branch_before_it() {
    let ir = looped(
        vec![Stmt::brif(Cond::Le, bound(), Expr::number(0), 3)],
        Stmt::brif(Cond::Ne, counter(), bound(), 2),
    );
    assert_eq!(single(&ir), Some(0));
}

#[test]
fn a_counter_that_starts_below_a_constant_needs_no_branch() {
    let ends_at = |last| {
        single(&looped(
            Vec::new(),
            Stmt::brif(Cond::Ne, counter(), Expr::number(last), 2),
        ))
    };
    assert_eq!(ends_at(10), Some(0));
    assert_eq!(ends_at(0), None);
}

#[test]
fn a_test_of_what_the_pass_computed_says_nothing_of_the_entry() {
    let other = RegRef {
        index: COUNTER + 1,
        width: 64,
    };
    let ir = function(vec![
        vec![Stmt::assign(other, Expr::number(0)), set(Expr::number(0))],
        vec![
            step(),
            Stmt::assign(other, Expr::reg(COUNTER, 64)),
            Stmt::brif(Cond::Ne, Expr::reg(other.index, 32), Expr::number(9), 1),
        ],
        vec![Stmt::ret(counter())],
    ]);
    assert_eq!(single(&ir), None);
}

#[test]
fn a_test_of_memory_is_not_known_at_the_entry() {
    let load = || Expr::Load {
        addr: Box::new(Expr::reg(BOUND, 64)),
        width: 4,
        signed: false,
    };
    let ir = looped(
        vec![Stmt::brif(Cond::Eq, load(), Expr::number(0), 3)],
        Stmt::brif(Cond::Ne, load(), Expr::number(0), 2),
    );
    assert_eq!(single(&ir), None);
}

/// Two loops with one header: the inner is entered again from the end of the outer.
#[test]
fn a_pass_of_an_outer_loop_enters_the_inner_one() {
    let ir = function(vec![
        vec![set(Expr::number(0))],
        vec![step(), Stmt::brif(Cond::Ne, counter(), Expr::number(10), 1)],
        vec![Stmt::brif(Cond::Eq, bound(), Expr::number(0), 1)],
        vec![Stmt::ret(counter())],
    ]);
    assert!(
        Loops::of(&ir)
            .held_on_entry
            .keys()
            .all(|test| test.rhs != Expr::number(10))
    );
}
