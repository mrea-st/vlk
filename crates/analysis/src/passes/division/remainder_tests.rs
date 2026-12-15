use super::*;
use rustc_hash::FxHashSet;
use vlk_ir::ir::{BinOp, RegRef};
use vlk_smt::smt::raw_bin;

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
