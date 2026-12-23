use super::*;
use crate::passes::va_list::Layout;
use vlk_ir::ir::{BinOp, Cond};

use crate::passes::va_list::tests::{
    AREA_AT, LIST, LIST_AT, branch, field, function, give, jump, memory, plus, put, read, same,
    set, value, variable,
};
use vlk_base::target::Isa;

const COUNTED: u16 = 9;

fn classes() -> Vec<List> {
    [false, true]
        .map(|floating| List {
            floating,
            pair: false,
            layout: Layout::SysV,
            base: 0,
            sp: LIST,
            named: 1,
        })
        .into()
}

fn low(expr: Expr) -> Expr {
    Expr::bin(BinOp::And, expr, Expr::Const(0xffff_ffff))
}

/// A loop that adds up products of two integers. The first read of a turn
/// goes on to the stack read of the second where it leaves no register; the
/// second moves the stack pointer by `step`, and the loop returns `result`.
fn pairs(step: i64, result: Expr) -> FunctionIr {
    let next = |by| low(plus(low(value(1, 8)), by));
    function(
        Isa::X86_64,
        false,
        vec![
            vec![
                set(1, 8, read(field(0), 4)),
                set(2, 8, read(field(16), 8)),
                set(3, 8, Expr::Const(0)),
                set(4, 8, read(field(8), 8)),
                jump(4),
            ],
            vec![
                set(5, 8, plus(value(4, 8), 8)),
                put(field(8), value(5, 8), 8),
                set(6, 8, read(value(4, 8), 4)),
                set(4, 8, value(5, 8)),
            ],
            vec![
                set(7, 8, value(4, 8)),
                set(4, 8, plus(value(4, 8), step)),
                put(field(8), value(4, 8), 8),
            ],
            vec![
                set(
                    3,
                    8,
                    low(Expr::bin(
                        BinOp::Add,
                        low(value(3, 8)),
                        Expr::bin(BinOp::Mul, low(value(6, 8)), read(value(7, 8), 4)),
                    )),
                ),
                set(COUNTED, 8, plus(value(COUNTED, 8), -1)),
                branch(Cond::Eq, value(COUNTED, 8), 0, 8),
            ],
            vec![branch(Cond::Cs, low(value(1, 8)), 0x29, 1)],
            vec![
                set(8, 8, next(8)),
                put(field(0), value(8, 8), 4),
                set(
                    6,
                    8,
                    read(Expr::bin(BinOp::Add, value(2, 8), low(value(1, 8))), 4),
                ),
                branch(Cond::Hi, low(value(1, 8)), 0x20, 7),
            ],
            vec![
                set(7, 8, Expr::bin(BinOp::Add, low(value(8, 8)), value(2, 8))),
                set(1, 8, next(16)),
                put(field(0), value(1, 8), 4),
                jump(3),
            ],
            vec![set(1, 8, low(value(8, 8))), jump(2)],
            vec![give(result)],
        ],
    )
}

#[test]
fn two_reads_whose_ways_share_blocks_are_replaced_together() {
    let original = pairs(8, value(3, 8));
    let mut recovered = original.clone();
    assert!(recover(
        &mut recovered,
        &classes(),
        1,
        &mut (0..16).map(variable).collect()
    ));
    let reads = recovered
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| matches!(&stmt.kind, StmtKind::Machine { .. }))
        .count();
    assert_eq!(reads, 2, "{}", recovered.render());
    vlk_ir::ir::va_list::expand(&mut recovered.blocks, false);
    let states: Vec<_> = (8..=48)
        .step_by(8)
        .flat_map(|taken| (1..=4).map(move |turns| (taken, turns)))
        .map(|(taken, turns)| {
            let words = [
                (LIST_AT, taken | 48 << 32),
                (LIST_AT + 8, AREA_AT + 0x80),
                (LIST_AT + 16, AREA_AT),
            ];
            (memory(&words), vec![(variable(COUNTED), turns)])
        })
        .collect();
    same(&original, &recovered, &states);
}

#[test]
fn a_turn_that_leaves_something_else_stays() {
    // A list moved too far, and a count read after the loop.
    for ir in [pairs(16, value(3, 8)), pairs(8, value(1, 8))] {
        let mut same = ir.clone();
        assert!(!recover(
            &mut same,
            &classes(),
            1,
            &mut (0..16).map(variable).collect()
        ));
        assert_eq!(same.render(), ir.render());
    }
}

#[test]
fn registers_are_set_after_the_last_read_of_what_they_held() {
    let sum = |register| plus(value(register, 8), 1);
    let ordered = in_order(vec![(variable(1), sum(1)), (variable(2), sum(1))]);
    let order: Vec<u16> = ordered
        .expect("an order")
        .iter()
        .map(|(at, _)| *at)
        .collect();
    assert_eq!(order, [variable(2), variable(1)]);
    assert!(in_order(vec![(variable(1), sum(2)), (variable(2), sum(1))]).is_none());
}
