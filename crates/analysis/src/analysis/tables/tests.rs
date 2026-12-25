use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Origin, RegRef, Stmt};
use vlk_loader::loader::Image;

const TABLE: u64 = 0x5000;

/// Whether the constant in the sum the last statement holds is an address, after `stmts`.
fn is_marked(mut stmts: Vec<Stmt>, last: Stmt) -> bool {
    fn constants(expr: &Expr, found: &mut Vec<bool>) {
        if matches!(expr, Expr::Const(value, _) if (TABLE..TABLE + 16).contains(value)) {
            found.push(expr.is_address());
        }
        for child in vlk_ir::ir::visit::children(expr) {
            constants(child, found);
        }
    }
    stmts.push(last);
    let mut ir = FunctionIr::single_block(Isa::RiscV32, stmts);
    let mut image = Image::from_code(Isa::RiscV32, TABLE, vec![0; 16]);
    image.data_symbols.insert(TABLE, "table".to_owned());
    super::mark(&mut ir, &image);
    let mut found = Vec::new();
    for operand in ir.code.blocks[0].stmts.last().unwrap().operands() {
        constants(operand, &mut found);
    }
    let [marked] = found[..] else {
        panic!("{found:?}");
    };
    marked
}

#[test]
fn a_constant_only_multiples_are_added_to_is_the_address_of_a_table() {
    let sum = |place: u64, index: Expr| {
        Expr::bin(BinOp::Add, Expr::literal(place, Origin::Unknown), index)
    };
    let scaled = || Expr::bin(BinOp::Shl, Expr::reg(10, 32), Expr::number(2));
    let limited = || Expr::bin(BinOp::And, scaled(), Expr::number(0x1c));
    let read = |addr: Expr| Stmt::ret(Expr::load(addr, 4));
    let set = |value: Expr| Stmt::assign(RegRef::new(11, 32), value);
    let through = || Expr::reg(11, 32);
    for (stmts, last, expected) in [
        (vec![], read(sum(TABLE, scaled())), true),
        (vec![], read(sum(TABLE + 8, limited())), true),
        (vec![set(limited())], read(sum(TABLE, through())), true),
        (vec![], Stmt::ret(sum(TABLE, scaled())), true),
        (
            vec![],
            Stmt::store(sum(TABLE + 8, scaled()), Expr::number(0), 4),
            true,
        ),
        // A number may lie within the table; an access leads there.
        (vec![], Stmt::ret(sum(TABLE + 8, scaled())), false),
        // The register may hold a pointer, and the constant be the offset of a member.
        (vec![], read(sum(TABLE, Expr::reg(10, 32))), false),
        (
            vec![set(limited()), set(Expr::reg(12, 32))],
            read(sum(TABLE, through())),
            false,
        ),
    ] {
        assert_eq!(is_marked(stmts, last.clone()), expected, "{last:?}");
    }
}

#[test]
fn registers_that_copy_each_other_hold_no_multiple() {
    let copy = |to, from| Stmt::assign(RegRef::new(to, 32), Expr::reg(from, 32));
    let addr = Expr::bin(
        BinOp::Add,
        Expr::literal(TABLE, Origin::Unknown),
        Expr::reg(11, 32),
    );
    let stmts = vec![copy(11, 12), copy(12, 11)];
    assert!(!is_marked(stmts, Stmt::ret(Expr::load(addr, 4))));
}
