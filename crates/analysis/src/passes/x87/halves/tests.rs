use super::join_halves;
use crate::testing::assign;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{
    BinOp, Block, Expr, ExtendedArithmetic, ExtendedOp, FunctionIr, Operation, Stmt, VARIABLE_BASE,
};
use vlk_types::types::Precision;

const X: RegisterIndex = VARIABLE_BASE;
const LOW: RegisterIndex = VARIABLE_BASE + 1;
const HIGH: RegisterIndex = VARIABLE_BASE + 2;

/// Twice the double in `X`, as its two halves.
fn doubled() -> [Expr; 2] {
    let half = |op| Expr::apply(op, vec![Expr::reg(X, 64)]);
    let low = half(Operation::ExtendSignificand {
        from: Precision::Double,
        quiet: true,
    });
    let high = half(Operation::ExtendTop(Precision::Double));
    let args = vec![low.clone(), high.clone(), low, high];
    [
        ExtendedOp::Significand(ExtendedArithmetic::Add),
        ExtendedOp::Top(ExtendedArithmetic::Add),
    ]
    .map(|op| Expr::apply(Operation::Extended(op), args.clone()))
}

fn rounded(low: Expr, high: Expr) -> Expr {
    Expr::apply(Operation::RoundExtended(Precision::Double), vec![low, high])
}

fn returned(value: Expr) -> Stmt {
    Stmt::ret(value)
}

fn after(stmts: Vec<Stmt>) -> Stmt {
    let mut ir = FunctionIr::single_block(Isa::I386, stmts);
    join_halves(&mut ir);
    ir.code.blocks[0].stmts.last().expect("a return").clone()
}

#[test]
fn a_variable_beside_the_other_half_is_its_value() {
    let [low, high] = doubled();
    let load = assign(X, Expr::number(7));
    let whole = returned(rounded(low.clone(), high.clone()));
    let beside = returned(rounded(low.clone(), Expr::reg(HIGH, 64)));
    assert_eq!(
        after(vec![
            load.clone(),
            assign(HIGH, high.clone()),
            beside.clone()
        ]),
        whole
    );
    // The top half with its sign changed.
    let negated = |high| Expr::bin(BinOp::Xor, high, Expr::number(0x8000));
    assert_eq!(
        after(vec![
            load.clone(),
            assign(HIGH, high.clone()),
            returned(rounded(low.clone(), negated(Expr::reg(HIGH, 64)))),
        ]),
        returned(rounded(low.clone(), negated(high.clone())))
    );
    // Both are variables, read here only.
    let both = returned(rounded(Expr::reg(LOW, 64), Expr::reg(HIGH, 64)));
    let halves = [assign(LOW, low.clone()), assign(HIGH, high.clone())];
    let stmts = [vec![load.clone()], halves.to_vec(), vec![both]].concat();
    assert_eq!(after(stmts), whole);
    // The operand has changed since.
    let changed = vec![
        load.clone(),
        assign(HIGH, high),
        assign(X, Expr::number(8)),
        beside.clone(),
    ];
    assert_eq!(after(changed), beside);
    // It holds the same half.
    assert_eq!(after(vec![load, assign(HIGH, low), beside.clone()]), beside);
}

#[test]
fn an_operand_a_loop_writes_again_is_not_the_one_read() {
    let [low, high] = doubled();
    let store = Stmt::store(Expr::number(0x2000), rounded(low, Expr::reg(HIGH, 64)), 8);
    let load = Expr::load(Expr::number(0x3000), 8);
    // The store reads the half that the round before computed.
    let mut ir = FunctionIr::single_block(Isa::I386, vec![assign(9, Expr::number(0))]);
    ir.code.blocks.push(Block {
        start: 0x10,
        stmts: vec![assign(X, load), store.clone()],
    });
    ir.code.blocks.push(Block {
        start: 0x20,
        stmts: vec![assign(HIGH, high), Stmt::branch(0x10)],
    });
    join_halves(&mut ir);
    assert_eq!(ir.code.blocks[1].stmts[1], store);
}

#[test]
fn a_half_read_through_a_copy_is_read_where_it_was_copied_from() {
    let [low, high] = doubled();
    // Two values, so that neither is folded into its readers.
    let pair = |low, high| returned(rounded(Expr::reg(low, 64), Expr::reg(high, 64)));
    let copy = HIGH + 1;
    let start = [
        assign(X, Expr::number(7)),
        assign(LOW, low.clone()),
        assign(HIGH, high.clone()),
        assign(copy, Expr::reg(HIGH, 64)),
    ];
    let again = [assign(LOW, low), assign(HIGH, high)];
    let stmts = [&again[..], &start, &[pair(LOW, copy)]].concat();
    assert_eq!(after(stmts), pair(LOW, HIGH));
    // The variable copied has changed since.
    let stmts = [&start[..], &again, &[pair(LOW, copy)]].concat();
    assert_eq!(after(stmts), pair(LOW, copy));
}

#[test]
fn a_half_computed_from_what_its_variable_held_stays() {
    let [low, high] = [
        Operation::ExtendSignificand {
            from: Precision::Double,
            quiet: true,
        },
        Operation::ExtendTop(Precision::Double),
    ]
    .map(|op| Expr::apply(op, vec![Expr::reg(HIGH, 64)]));
    let read = returned(rounded(low, Expr::reg(HIGH, 64)));
    assert_eq!(after(vec![assign(HIGH, high), read.clone()]), read);
}

#[test]
fn a_half_is_joined_however_large_it_is() {
    let halves = |args: [Expr; 2]| {
        let args = [args.clone(), args].concat();
        [
            ExtendedOp::Significand(ExtendedArithmetic::Add),
            ExtendedOp::Top(ExtendedArithmetic::Add),
        ]
        .map(|op| Expr::apply(Operation::Extended(op), args.clone()))
    };
    let [low, high] = halves(halves(doubled()));
    assert_eq!(
        after(vec![
            assign(X, Expr::number(7)),
            assign(HIGH, high.clone()),
            returned(rounded(low.clone(), Expr::reg(HIGH, 64))),
        ]),
        returned(rounded(low, high))
    );
}

#[test]
fn a_store_elsewhere_leaves_a_half_read_from_memory() {
    let slot = |offset| {
        let sp = Expr::reg(vlk_arch::arch::stack_pointer(Isa::I386), 64);
        Expr::bin(BinOp::Add, sp, Expr::number(offset))
    };
    let half = |op| Expr::apply(op, vec![Expr::load(slot(8), 8)]);
    let low = half(Operation::ExtendSignificand {
        from: Precision::Double,
        quiet: true,
    });
    let high = half(Operation::ExtendTop(Precision::Double));
    let beside = returned(rounded(low.clone(), Expr::reg(HIGH, 64)));
    let stored = |offset| {
        after(vec![
            assign(HIGH, high.clone()),
            Stmt::store(slot(offset), Expr::number(1), 4),
            beside.clone(),
        ])
    };
    assert_eq!(stored(16), returned(rounded(low, high.clone())));
    assert_eq!(stored(12), beside);
}

/// The sum of a value and itself, computed from a sum that reads the value before.
#[test]
fn halves_whose_first_writes_what_the_second_reads_are_joined_together_or_not_at_all() {
    let sum = |low, high| {
        let args = [low, high, low, high].map(|register| Expr::reg(register, 64));
        [
            ExtendedOp::Significand(ExtendedArithmetic::Add),
            ExtendedOp::Top(ExtendedArithmetic::Add),
        ]
        .map(|op| Expr::apply(Operation::Extended(op), args.to_vec()))
    };
    let (next_low, next_high) = (VARIABLE_BASE + 3, VARIABLE_BASE + 4);
    let write = |[low, high]: [RegisterIndex; 2], [significand, top]: [Expr; 2]| {
        [assign(low, significand), assign(high, top)]
    };
    let stmts = [
        write([LOW, HIGH], doubled()),
        write([next_low, next_high], sum(LOW, HIGH)),
        write([LOW, HIGH], sum(next_low, next_high)),
    ]
    .concat();
    let stmts = [
        stmts,
        vec![returned(rounded(Expr::reg(LOW, 64), Expr::reg(HIGH, 64)))],
    ]
    .concat();
    let mut ir = FunctionIr::single_block(Isa::I386, stmts.clone());
    join_halves(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts, stmts);
}
