use super::*;
use crate::analysis::loop_tests::Loops;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Call};
use vlk_types::types::Convention;

const COUNTER: RegisterIndex = vlk_ir::ir::VARIABLE_BASE + 1;
const BOUND: RegisterIndex = 4;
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
    Stmt {
        at,
        kind: StmtKind::Assign {
            dest: RegRef::new(COUNTER, 64),
            value,
        },
    }
}

fn stepped() -> Stmt {
    stepped_by(1)
}

fn stepped_by(by: i32) -> Stmt {
    let op = if by < 0 { BinOp::Sub } else { BinOp::Add };
    set(
        Expr::bin(
            BinOp::And,
            Expr::bin(op, counter(), Expr::number(by.unsigned_abs().into())),
            Expr::number(0xffff_ffff),
        ),
        Some(STEP_AT),
    )
}

fn branch(cond: Cond, lhs: Expr, rhs: Expr, target: u64) -> Stmt {
    Stmt::brif(cond, lhs, rhs, target)
}

fn jump(target: u64) -> Stmt {
    Stmt::branch(target)
}

/// Blocks at addresses 0, 1, ... in order.
fn function(blocks: Vec<Vec<Stmt>>) -> FunctionIr {
    let mut blocks = blocks.into_iter();
    let mut ir = FunctionIr::single_block(Isa::Mips32, blocks.next().expect("an entry block"));
    for (start, stmts) in (1..).zip(blocks) {
        ir.code.blocks.push(Block { start, stmts });
    }
    ir
}

fn exact_at(ir: &FunctionIr, bits: u32) -> bool {
    Loops::of(ir)
        .exact_steps
        .contains_key(&(STEP_AT, COUNTER, bits))
}

fn exact(ir: &FunctionIr) -> bool {
    exact_at(ir, 32)
}

/// `if (n > 0) { i = 0; do ++i; while (i != n); }`, the entry test given.
fn counted_to(entry: Vec<Stmt>) -> FunctionIr {
    function(vec![
        entry,
        vec![set(Expr::number(0), None)],
        vec![stepped(), branch(Cond::Ne, counter(), bound(), 2)],
        vec![Stmt::ret(counter())],
    ])
}

#[test]
fn a_counter_that_stops_at_a_bound_above_its_start_never_wraps() {
    let guarded = counted_to(vec![branch(Cond::Le, bound(), Expr::number(0), 3)]);
    assert!(exact(&guarded));
    // Without the test, the bound may lie below the start, and the counter
    // passes the largest value on its way round to it.
    assert!(!exact(&counted_to(vec![jump(1)])));
    let below = counted_to(vec![branch(
        Cond::Le,
        bound(),
        Expr::number(0xffff_fffe),
        3,
    )]);
    assert!(!exact(&below));
}

#[test]
fn a_counter_that_goes_on_only_below_a_bound_never_wraps() {
    let after = function(vec![
        vec![set(Expr::number(0), None)],
        vec![stepped(), branch(Cond::Lt, word(), bound(), 1)],
        vec![Stmt::ret(counter())],
    ]);
    assert!(exact(&after));
    // A test before the step, at the top of each pass.
    let before = function(vec![
        vec![set(Expr::number(0), None)],
        vec![branch(Cond::Ge, word(), bound(), 3)],
        vec![stepped(), jump(1)],
        vec![Stmt::ret(counter())],
    ]);
    assert!(exact(&before));
    // Unsigned, the bound may be past the largest signed value.
    let unsigned = function(vec![
        vec![set(Expr::number(0), None)],
        vec![stepped(), branch(Cond::Cc, word(), bound(), 1)],
        vec![Stmt::ret(counter())],
    ]);
    assert!(!exact(&unsigned));
    // Compared in 64 bits, a bound past the largest 32-bit signed value
    // lets the low word go past it.
    let wide = function(vec![
        vec![set(Expr::number(0), None)],
        vec![stepped(), branch(Cond::Lt, counter(), bound(), 1)],
        vec![Stmt::ret(counter())],
    ]);
    assert!(!exact(&wide));
}

#[test]
fn a_counter_written_twice_in_a_pass_is_not_bounded() {
    let twice = function(vec![
        vec![branch(Cond::Le, bound(), Expr::number(0), 3)],
        vec![set(Expr::number(0), None)],
        vec![
            stepped(),
            set(
                Expr::bin(BinOp::Add, counter(), Expr::number(5)),
                Some(STEP_AT + 4),
            ),
            branch(Cond::Ne, counter(), bound(), 2),
        ],
        vec![Stmt::ret(counter())],
    ]);
    assert!(!exact(&twice));
}

/// `i = start; do i += by; while (i cond bound);` behind the test in `entry`.
fn until(entry: Vec<Stmt>, start: Expr, by: i32, cond: Cond, bound: Expr) -> FunctionIr {
    function(vec![
        entry,
        vec![set(start, None)],
        vec![stepped_by(by), branch(cond, word(), bound, 2)],
        vec![Stmt::ret(counter())],
    ])
}

fn positive() -> Vec<Stmt> {
    vec![branch(Cond::Le, bound(), Expr::number(0), 3)]
}

fn aligned(by: u64) -> Expr {
    Expr::bin(
        BinOp::And,
        bound(),
        Expr::number(by.wrapping_neg() & 0xffff_ffff),
    )
}

#[test]
fn a_longer_step_reaches_only_a_bound_that_is_whole_steps_away() {
    let entry = |by| vec![branch(Cond::Le, aligned(by), Expr::number(0), 3)];
    let stops =
        |start, by, bound| exact(&until(entry(4), Expr::number(start), by, Cond::Ne, bound));
    assert!(stops(0, 4, aligned(4)));
    assert!(!stops(1, 4, aligned(4)));
    assert!(!stops(0, 8, aligned(4)));
    assert!(!exact(&until(
        positive(),
        Expr::number(0),
        4,
        Cond::Ne,
        bound()
    )));
    // Below any bound but by one, a longer step can pass the largest value.
    assert!(!exact(&until(
        positive(),
        Expr::number(0),
        4,
        Cond::Lt,
        bound()
    )));
    let hundred = Expr::number(100);
    assert!(exact(&until(
        positive(),
        Expr::number(0),
        4,
        Cond::Lt,
        hundred
    )));
}

#[test]
fn a_counter_that_goes_down_stops_above_the_least_value() {
    let down = |start, cond, to: u64| exact(&until(positive(), start, -1, cond, Expr::number(to)));
    assert!(down(bound(), Cond::Ne, 0));
    assert!(down(bound(), Cond::Gt, 0));
    assert!(down(bound(), Cond::Gt, 0xffff_ff00));
    assert!(down(bound(), Cond::Ge, 0));
    assert!(!down(bound(), Cond::Ge, 0x8000_0000));
    // From any number, the counter can go round before it is zero.
    let any = until(vec![jump(1)], bound(), -1, Cond::Ne, Expr::number(0));
    assert!(!exact(&any));
}

#[test]
fn a_bound_that_the_loop_changes_bounds_nothing() {
    let changed = |stmt: Option<Stmt>| {
        let mut ir = counted_to(positive());
        ir.code.blocks[2].stmts.splice(0..0, stmt);
        exact(&ir)
    };
    let write = |value| Stmt::assign(RegRef::new(BOUND, 64), value);
    assert!(changed(None));
    let less = Expr::bin(BinOp::Sub, Expr::reg(BOUND, 64), Expr::number(1));
    assert!(!changed(Some(write(less))));
    let loaded = until(
        positive(),
        Expr::number(0),
        1,
        Cond::Ne,
        Expr::load(Expr::reg(BOUND + 1, 64), 4),
    );
    assert!(!exact(&loaded));
}

#[test]
fn a_largest_bound_included_is_passed() {
    let up_to = |bound| exact(&until(positive(), Expr::number(1), 1, Cond::Le, bound));
    assert!(!up_to(bound()));
    assert!(!up_to(Expr::number(0x7fff_ffff)));
    assert!(up_to(Expr::number(0x7fff_fffe)));
}

#[test]
fn a_way_round_that_skips_the_test_bounds_nothing() {
    // Another way out leaves the bound as it is; another way on does not.
    let leaving = |target| {
        exact(&function(vec![
            vec![branch(Cond::Le, bound(), Expr::number(0), 4)],
            vec![set(Expr::number(0), None)],
            vec![
                stepped(),
                branch(Cond::Eq, Expr::reg(5, 32), Expr::number(3), target),
            ],
            vec![branch(Cond::Ne, word(), bound(), 2)],
            vec![Stmt::ret(counter())],
        ]))
    };
    assert!(leaving(4));
    assert!(!leaving(2));
}

#[test]
fn a_step_is_exact_at_the_width_it_is_kept_at() {
    let wide = |cond, bound| {
        let step = Expr::bin(BinOp::Add, counter(), Expr::number(1));
        function(vec![
            vec![set(Expr::number(0), None)],
            vec![
                set(step, Some(STEP_AT)),
                Stmt::branch_if(cond, 64, counter(), bound, 1),
            ],
            vec![Stmt::ret(counter())],
        ])
    };
    let past_word = wide(Cond::Lt, Expr::number(1 << 40));
    assert!(exact_at(&past_word, 64) && !exact_at(&past_word, 32));
    let within = wide(Cond::Cc, Expr::number(100));
    assert!(exact_at(&within, 64) && exact_at(&within, 32));
}

#[test]
fn a_sum_extended_with_its_sign_is_a_step() {
    let extended = |value| Expr::SignExtend {
        value: Box::new(value),
        width: 4,
    };
    let mut ir = counted_to(positive());
    ir.code.blocks[2].stmts[0] = set(
        extended(Expr::bin(BinOp::Add, counter(), Expr::number(1))),
        Some(STEP_AT),
    );
    ir.code.blocks[2].stmts[1] = branch(Cond::Lt, word(), bound(), 2);
    assert!(exact(&ir));
    ir.code.blocks[2].stmts[1] = branch(Cond::Le, word(), bound(), 2);
    assert!(!exact(&ir));
}

#[test]
fn every_copy_of_an_instruction_has_to_be_exact() {
    let mut ir = counted_to(positive());
    assert!(exact(&ir));
    ir.code.blocks[3].stmts.insert(0, stepped());
    ir.code.blocks[3]
        .stmts
        .insert(0, set(Expr::reg(6, 32), None));
    assert!(!exact(&ir));
}

#[test]
fn a_bound_tested_with_another_condition_bounds_the_counter() {
    let both = |cond, end| {
        let set_byte = Expr::choice(
            Cond::Ne,
            Expr::load(counter(), 4),
            Expr::number(0),
            Expr::number(1),
            Expr::number(0),
        );
        let (then, els) = if end == 0 {
            (set_byte, Expr::number(0))
        } else {
            (Expr::number(1), set_byte)
        };
        exact(&function(vec![
            vec![set(Expr::number(0), None)],
            vec![branch(
                Cond::Eq,
                Expr::choice(cond, word(), bound(), then, els),
                Expr::number(0),
                3,
            )],
            vec![stepped(), jump(1)],
            vec![Stmt::ret(counter())],
        ]))
    };
    assert!(both(Cond::Lt, 0));
    assert!(!both(Cond::Le, 0));
    // Below the bound or before the end.
    assert!(!both(Cond::Lt, 1));
}

#[test]
fn a_slot_tested_below_any_bound_takes_one_more_step() {
    let sp = stack_pointer(Isa::Mips32);
    let place = || Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(-16_i64 as u64));
    let held = || Expr::load(place(), 4);
    let step = || Stmt {
        at: Some(STEP_AT),
        ..Stmt::store(place(), Expr::bin(BinOp::Add, held(), Expr::number(1)), 4)
    };
    // for (i = 0; i < [n]; ++i) inside;
    let exact = |left: Cond, inside: Vec<Stmt>, slots: &[(i64, u8)]| {
        let bound = Expr::load(Expr::reg(BOUND, 64), 4);
        let mut body = inside;
        body.extend([step(), jump(1)]);
        let ir = function(vec![
            vec![Stmt::store(place(), Expr::number(0), 4)],
            vec![branch(left, held(), bound, 3)],
            body,
            vec![Stmt::ret(held())],
        ]);
        exact_slot_steps(&ir, slots.iter().copied()).contains_key(&(STEP_AT, -16, 32))
    };
    let call = |arg| Stmt::from(Call::to(0x500, Convention::O32).with_args(vec![arg]));
    let slot = [(-16, 4)];
    assert!(exact(Cond::Ge, vec![], &slot));
    assert!(exact(Cond::Ge, vec![call(held())], &slot));
    // The bound may be the largest value.
    assert!(!exact(Cond::Gt, vec![], &slot));
    // The callee may change it.
    assert!(!exact(Cond::Ge, vec![call(place())], &slot));
    // Part of another object.
    assert!(!exact(Cond::Ge, vec![], &[]));
    let again = Stmt::store(place(), Expr::reg(BOUND, 32), 4);
    assert!(!exact(Cond::Ge, vec![again], &slot));
}
