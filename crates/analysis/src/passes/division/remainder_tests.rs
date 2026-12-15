use super::*;
use rustc_hash::FxHashSet;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Cond, RegRef};
use vlk_smt::smt::raw_bin;
use vlk_types::types::Param;

fn assign(index: u16, width: u8, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width },
        value,
        at: None,
    }
}

#[test]
fn a_following_remainder_types_the_register_its_dividend_comes_from() {
    let x = Expr::reg(1, 32);
    let quotient = raw_bin(BinOp::DivU, x.clone(), Expr::Const(10));
    let statements = vec![
        assign(3, 32, quotient.clone()),
        assign(
            6,
            32,
            raw_bin(
                BinOp::Sub,
                x,
                raw_bin(BinOp::Mul, Expr::reg(3, 32), Expr::Const(10)),
            ),
        ),
    ];
    let mut replacements = vec![(0, quotient)];
    let mut domains = FxHashSet::default();
    apply_remainder_follows(
        &statements,
        &mut FxHashSet::default(),
        &mut replacements,
        &mut domains,
        &mut Vec::new(),
        &mut Vec::new(),
    );
    assert_eq!(replacements.len(), 2);
    assert_eq!(domains, FxHashSet::from_iter([(1, false)]));
}

#[test]
fn a_power_of_two_remainder_with_its_adjustment_inline_is_written() {
    // r = x - (select(x >= 0, x, x + 15) & -16), with nothing else to consume.
    let x = Expr::reg(0, 32);
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            assign(
                3,
                32,
                Expr::Select {
                    cond: Cond::Ge,
                    lhs: Box::new(x.clone()),
                    rhs: Box::new(Expr::Const(0)),
                    then: Box::new(x.clone()),
                    els: Box::new(raw_bin(BinOp::Add, x.clone(), Expr::Const(15))),
                },
            ),
            assign(
                4,
                32,
                raw_bin(
                    BinOp::And,
                    Expr::reg(3, 32),
                    Expr::Const(16u64.wrapping_neg()),
                ),
            ),
            assign(5, 32, raw_bin(BinOp::Sub, x, Expr::reg(4, 32))),
            Stmt::Ret {
                value: Expr::reg(5, 32),
                at: None,
            },
        ],
    );
    ir.params = vec![Param {
        index: 0,
        name: "a1".into(),
        ty: CType::I64,
    }];
    recover_divisions(&mut ir);
    assert!(
        matches!(
            &ir.blocks[0].stmts[2],
            Stmt::Assign {
                value: Expr::Bin {
                    op: BinOp::ModS,
                    ..
                },
                ..
            }
        ),
        "{}",
        ir.render()
    );
    assert_eq!(ir.params[0].ty, CType::I32);
}
