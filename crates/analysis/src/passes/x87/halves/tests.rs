use super::join_halves;
use vlk_base::target::Isa;
use vlk_ir::ir::{
    BinOp, Block, Expr, ExtendedArithmetic, ExtendedOp, FunctionIr, Operation, RegRef, Stmt,
    VARIABLE_BASE,
};
use vlk_types::types::Precision;

const X: u16 = VARIABLE_BASE;
const LOW: u16 = VARIABLE_BASE + 1;
const HIGH: u16 = VARIABLE_BASE + 2;

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    }
}

/// Twice the double in `X`, as its two halves.
fn doubled() -> [Expr; 2] {
    let half = |op| Expr::apply(op, vec![Expr::reg(X, 64)]);
    let low = half(Operation::ExtendSignificand(Precision::Double));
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
    Stmt::Ret { value, at: None }
}

fn after(stmts: Vec<Stmt>) -> Stmt {
    let mut ir = FunctionIr::single_block(Isa::I386, stmts);
    join_halves(&mut ir);
    ir.blocks[0].stmts.last().expect("a return").clone()
}

#[test]
fn a_variable_beside_the_other_half_is_its_value() {
    let [low, high] = doubled();
    let load = assign(X, Expr::constant(7));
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
    let negated = |high| Expr::bin(BinOp::Xor, high, Expr::constant(0x8000));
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
        assign(X, Expr::constant(8)),
        beside.clone(),
    ];
    assert_eq!(after(changed), beside);
    // It holds the same half.
    assert_eq!(after(vec![load, assign(HIGH, low), beside.clone()]), beside);
}

#[test]
fn an_operand_a_loop_writes_again_is_not_the_one_read() {
    let [low, high] = doubled();
    let store = Stmt::Store {
        addr: Expr::constant(0x2000),
        value: rounded(low, Expr::reg(HIGH, 64)),
        width: 8,
        at: None,
    };
    let load = Expr::Load {
        addr: Box::new(Expr::constant(0x3000)),
        width: 8,
        signed: false,
    };
    // The store reads the half that the round before computed.
    let mut ir = FunctionIr::single_block(Isa::I386, vec![assign(9, Expr::constant(0))]);
    ir.blocks.push(Block {
        start: 0x10,
        stmts: vec![assign(X, load), store.clone()],
    });
    ir.blocks.push(Block {
        start: 0x20,
        stmts: vec![
            assign(HIGH, high),
            Stmt::Br {
                target: Some(0x10),
                at: None,
            },
        ],
    });
    join_halves(&mut ir);
    assert_eq!(ir.blocks[1].stmts[1], store);
}

#[test]
fn a_half_read_through_a_copy_is_read_where_it_was_copied_from() {
    let [low, high] = doubled();
    // Two values, so that neither is folded into its readers.
    let pair = |low, high| returned(rounded(Expr::reg(low, 64), Expr::reg(high, 64)));
    let copy = HIGH + 1;
    let start = [
        assign(X, Expr::constant(7)),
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
