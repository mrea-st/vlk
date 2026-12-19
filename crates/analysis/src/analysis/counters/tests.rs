use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, RegRef};

const COUNTER: u16 = vlk_ir::ir::VARIABLE_BASE + 1;
const BOUND: u16 = 4;
const STEP_AT: u64 = 0x100;

fn counter() -> Expr {
    Expr::reg(COUNTER, 64)
}

/// The counter's low word, as a 32-bit comparison reads it.
fn word() -> Expr {
    Expr::reg(COUNTER, 32)
}

fn bound() -> Expr {
    Expr::reg(BOUND, 32)
}

fn set(value: Expr, at: Option<u64>) -> Stmt {
    Stmt::Assign {
        at,
        dest: RegRef {
            index: COUNTER,
            width: 64,
        },
        value,
    }
}

fn stepped() -> Stmt {
    set(
        Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Add, counter(), Expr::Const(1)),
            Expr::Const(0xffff_ffff),
        ),
        Some(STEP_AT),
    )
}

fn branch(cond: Cond, lhs: Expr, rhs: Expr, target: u64) -> Stmt {
    Stmt::Brif {
        at: None,
        cond,
        lhs,
        rhs,
        target,
    }
}

fn jump(target: u64) -> Stmt {
    Stmt::Br {
        at: None,
        target: Some(target),
    }
}

/// Blocks at addresses 0, 1, ... in order.
fn function(blocks: Vec<Vec<Stmt>>) -> FunctionIr {
    let mut blocks = blocks.into_iter();
    let mut ir = FunctionIr::single_block(Isa::Mips32, blocks.next().expect("an entry block"));
    for (start, stmts) in (1..).zip(blocks) {
        ir.blocks.push(Block { start, stmts });
    }
    ir
}

fn exact(ir: &FunctionIr) -> bool {
    exact_steps(ir).contains(&(STEP_AT, COUNTER))
}

/// `if (n > 0) { i = 0; do ++i; while (i != n); }`, the entry test given.
fn counted_to(entry: Vec<Stmt>) -> FunctionIr {
    function(vec![
        entry,
        vec![set(Expr::Const(0), None)],
        vec![stepped(), branch(Cond::Ne, counter(), bound(), 2)],
        vec![Stmt::Ret {
            at: None,
            value: counter(),
        }],
    ])
}

#[test]
fn a_counter_that_stops_at_a_bound_above_its_start_never_wraps() {
    let guarded = counted_to(vec![branch(Cond::Le, bound(), Expr::Const(0), 3)]);
    assert!(exact(&guarded));
    // Without the test, the bound may lie below the start, and the counter
    // passes the largest value on its way round to it.
    assert!(!exact(&counted_to(vec![jump(1)])));
    let below = counted_to(vec![branch(Cond::Le, bound(), Expr::Const(0xffff_fffe), 3)]);
    assert!(!exact(&below));
}

#[test]
fn a_counter_that_goes_on_only_below_a_bound_never_wraps() {
    let after = function(vec![
        vec![set(Expr::Const(0), None)],
        vec![stepped(), branch(Cond::Lt, word(), bound(), 1)],
        vec![Stmt::Ret {
            at: None,
            value: counter(),
        }],
    ]);
    assert!(exact(&after));
    // A test before the step, at the top of each pass.
    let before = function(vec![
        vec![set(Expr::Const(0), None)],
        vec![branch(Cond::Ge, word(), bound(), 3)],
        vec![stepped(), jump(1)],
        vec![Stmt::Ret {
            at: None,
            value: counter(),
        }],
    ]);
    assert!(exact(&before));
    // Unsigned, the bound may be past the largest signed value.
    let unsigned = function(vec![
        vec![set(Expr::Const(0), None)],
        vec![stepped(), branch(Cond::Cc, word(), bound(), 1)],
        vec![Stmt::Ret {
            at: None,
            value: counter(),
        }],
    ]);
    assert!(!exact(&unsigned));
    // Compared in 64 bits, a bound past the largest 32-bit signed value
    // lets the low word go past it.
    let wide = function(vec![
        vec![set(Expr::Const(0), None)],
        vec![stepped(), branch(Cond::Lt, counter(), bound(), 1)],
        vec![Stmt::Ret {
            at: None,
            value: counter(),
        }],
    ]);
    assert!(!exact(&wide));
}

#[test]
fn a_counter_written_twice_in_a_pass_is_not_bounded() {
    let twice = function(vec![
        vec![branch(Cond::Le, bound(), Expr::Const(0), 3)],
        vec![set(Expr::Const(0), None)],
        vec![
            stepped(),
            set(
                Expr::bin(BinOp::Add, counter(), Expr::Const(5)),
                Some(STEP_AT + 4),
            ),
            branch(Cond::Ne, counter(), bound(), 2),
        ],
        vec![Stmt::Ret {
            at: None,
            value: counter(),
        }],
    ]);
    assert!(!exact(&twice));
}
