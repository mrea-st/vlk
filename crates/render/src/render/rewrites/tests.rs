use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt, VARIABLE_BASE};
use vlk_types::types::{CType, Param};

/// A sum assigned to a 32-bit variable wraps there, also where the function returns the
/// variable as 64 bits.
#[test]
fn a_returned_variable_keeps_its_width() {
    let sum = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(1));
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::assign(RegRef::new(VARIABLE_BASE, 32), sum),
            Stmt::ret(Expr::reg(VARIABLE_BASE, 32)),
        ],
    );
    ir.declaration.params = vec![Param {
        index: 7,
        name: "x".to_owned(),
        ty: CType::U32,
    }];
    ir.declaration.ret_type = CType::U64;
    let code = crate::render::render(&ir, &[], &Default::default(), &[]);
    assert!(code.contains("return x + 1;"), "{code}");
}
