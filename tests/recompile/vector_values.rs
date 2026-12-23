use super::*;
use vlk::ir::RegRef;

#[test]
fn printed_vector_members_preserve_order_and_partial_writes() {
    let low = vlk::ir::VARIABLE_BASE;
    let high = low + 1;
    let address = |offset| Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(offset));
    let load = |offset| Expr::Load {
        addr: Box::new(address(offset)),
        width: 8,
        signed: false,
    };
    let mut ir = synthetic_ir(
        "vector_copy",
        vec![Param {
            index: 7,
            name: "p".into(),
            ty: CType::pointer_to(CType::U64),
        }],
        CType::U64,
        vec![
            Stmt::assign(
                RegRef {
                    index: low,
                    width: 64,
                },
                load(0),
            ),
            Stmt::assign(
                RegRef {
                    index: high,
                    width: 64,
                },
                load(8),
            ),
            Stmt::store(address(8), Expr::reg(low, 64), 8),
            Stmt::assign(
                RegRef {
                    index: low,
                    width: 64,
                },
                Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, Expr::reg(low, 64), Expr::number(!0xff)),
                    Expr::number(0x5a),
                ),
            ),
            Stmt::store(address(0), Expr::reg(high, 64), 8),
            Stmt::store(address(16), Expr::reg(low, 64), 8),
            Stmt::ret(Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::And, Expr::reg(low, 64), Expr::number(0xffff)),
                Expr::bin(BinOp::And, Expr::reg(high, 64), Expr::number(0xffff)),
            )),
        ],
    );
    ir.variable_registers = [(low, 18), (high, 19)].into();
    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
    assert!(code.contains("struct vlk_vector vector"), "{code}");
    assert!(
        code.contains("vector.low") && code.contains("vector.high"),
        "{code}"
    );
    let code = vlk::render::combine(&format!(
        "{code}{}",
        code.replace("vector_copy", "vector_copy_again")
    ));
    assert_eq!(code.matches("struct vlk_vector {").count(), 1, "{code}");
    let source = format!(
        "#include <stdint.h>\n{code}\nint main(void) {{\nuint64_t p[3] = {{UINT64_C(0x123456789abcdef0), UINT64_C(0xfedcba9876543210), 0}};\nuint64_t result = vector_copy(p);\nreturn p[0] != UINT64_C(0xfedcba9876543210) || p[1] != UINT64_C(0x123456789abcdef0) || p[2] != UINT64_C(0x123456789abcde5a) || result != (UINT64_C(0xde5a) + UINT64_C(0x3210));\n}}\n"
    );
    common::compiler::run_c_with("vector-values", &["-Werror"], &source);
}
