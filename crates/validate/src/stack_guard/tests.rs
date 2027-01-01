use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Block, Cond, Stmt};

fn blocks(ends: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
    ir.code.blocks = (0..)
        .zip(ends)
        .map(|(start, end)| Block {
            start,
            stmts: vec![end],
        })
        .collect();
    ir
}

#[test]
fn the_guard_is_what_a_dropped_branch_compares_with() {
    let sp = stack_pointer(Isa::X86_64);
    let slot = Expr::load(Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(8)), 8);
    let guard = Expr::load(Expr::number(0x4000), 8);
    let other = Expr::load(Expr::number(0x5000), 8);
    let check = |with: &Expr| Stmt::brif(Cond::Ne, slot.clone(), with.clone(), 9);
    let ret = || Stmt::ret(Expr::reg(0, 64));

    let before = blocks(vec![check(&guard), check(&other), ret()]);
    let after = blocks(vec![check(&other), ret()]);
    assert_eq!(of(&before, &after), Some(guard.clone()));
    // Two loads, or none, name no guard.
    assert_eq!(of(&before, &blocks(vec![ret()])), None);
    assert_eq!(of(&before, &before), None);

    let mut kept = before;
    keep(&mut kept, &guard);
    let expected = blocks(vec![check(&Expr::reg(GUARD, 64)), check(&other), ret()]);
    assert_eq!(
        format!("{:?}", kept.code.blocks),
        format!("{:?}", expected.code.blocks)
    );
}
