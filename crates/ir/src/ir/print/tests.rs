use super::*;
use crate::ir::Cond;

#[test]
fn the_text_shows_the_sign_and_the_width_of_an_operation() {
    let text = |value: Expr| value.render(Isa::X86_64);
    let operand = |register| Expr::reg(register, 64);
    let divided = |op, width| text(Expr::op(op, width, operand(1), operand(2)));
    assert_ne!(divided(BinOp::DivS, 64), divided(BinOp::DivU, 64));
    assert_ne!(divided(BinOp::ModS, 64), divided(BinOp::ModU, 64));
    assert_ne!(divided(BinOp::Sar, 64), divided(BinOp::Sar, 32));
    let chosen = |width| text(Expr::holds(Cond::Lt, width, operand(1), operand(2)));
    assert_ne!(chosen(64), chosen(32));
}
