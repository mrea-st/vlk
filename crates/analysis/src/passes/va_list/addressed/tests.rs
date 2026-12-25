use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, StmtKind, VARIABLE_BASE};
use vlk_types::types::{CType, Convention, Param};

const AREA: i64 = -64;

fn load(addr: Expr) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width: 8,
        signed: false,
    }
}

/// A function with one named argument that saves the others and returns
/// `value`.
fn returning(value: Expr) -> FunctionIr {
    let isa = Isa::RiscV64;
    let sp = vlk_arch::arch::stack_pointer(isa);
    let arguments = Convention::Lp64.arguments();
    let mut stmts: Vec<Stmt> = (1..8)
        .map(|position| {
            Stmt::store(
                address(sp, AREA + 8 * position as i64),
                Expr::reg(arguments[position], 64),
                8,
            )
        })
        .collect();
    stmts.push(Stmt::ret(value));
    let mut ir = FunctionIr::single_block(isa, stmts);
    ir.declaration.convention = Convention::Lp64;
    ir.declaration.variadic = true;
    ir.declaration.ret_type = CType::I64;
    ir.declaration.params = vec![Param {
        index: arguments[0],
        name: "count".to_owned(),
        ty: CType::I64,
    }];
    ir
}

fn recovered(ir: &FunctionIr) -> Option<FunctionIr> {
    let layout = Convention::Lp64.variadic().expect("a list");
    recover(ir, layout)
}

#[test]
fn an_indexed_argument_counts_from_the_list() {
    let sp = vlk_arch::arch::stack_pointer(Isa::RiscV64);
    let count = Expr::reg(Convention::Lp64.arguments()[0], 64);
    let indexed = |base: Expr| load(Expr::bin(BinOp::Add, base, count.clone()));
    let ir = returning(indexed(address(sp, AREA + 8)));
    let after = recovered(&ir).expect("the list");
    let stmts = &after.code.blocks[0].stmts;
    assert!(vlk_ir::ir::va_list::is_list_access(&stmts[0]));
    let StmtKind::Assign { dest, value, .. } = &stmts[1].kind else {
        panic!("{}", after.render());
    };
    assert!(dest.index >= VARIABLE_BASE && vlk_ir::ir::va_list::is_list(value));
    let list = Expr::reg(dest.index, 64);
    assert!(stmts[2].operands().into_iter().eq([&indexed(list)]));
    assert_eq!(stmts.len(), 3, "{}", after.render());
}

#[test]
fn an_address_that_may_be_a_local_keeps_the_saves() {
    let sp = vlk_arch::arch::stack_pointer(Isa::RiscV64);
    let count = Expr::reg(Convention::Lp64.arguments()[0], 64);
    let sum = |lhs: Expr, rhs: Expr| Expr::bin(BinOp::Add, lhs, rhs);
    let indexed = load(sum(address(sp, AREA + 8), count.clone()));
    for (what, value) in [
        (
            "the stack pointer and an index",
            sum(indexed, load(sum(Expr::reg(sp, 64), count.clone()))),
        ),
        ("no further argument", count),
    ] {
        let ir = returning(value);
        assert!(recovered(&ir).is_none(), "{what}: {}", ir.render());
    }
}

/// The register holds the argument that its save does, until it is written.
#[test]
fn a_saved_register_is_read_through_the_list() {
    let sp = vlk_arch::arch::stack_pointer(Isa::RiscV64);
    let arguments = Convention::Lp64.arguments();
    let first = Expr::reg(arguments[1], 64);
    let sum = |lhs: Expr, rhs: Expr| Expr::bin(BinOp::Add, lhs, rhs);
    let indexed = |base: Expr| load(sum(base, Expr::reg(arguments[0], 64)));
    let mut ir = returning(sum(indexed(address(sp, AREA + 8)), first));
    let after = recovered(&ir).expect("the list");
    let stmts = &after.code.blocks[0].stmts;
    let StmtKind::Assign { dest, value, .. } = &stmts[1].kind else {
        panic!("{}", after.render());
    };
    assert!(vlk_ir::ir::va_list::is_list(value));
    let list = || Expr::reg(dest.index, 64);
    // Taken before anything may write the argument.
    let StmtKind::Assign { dest, value, .. } = &stmts[2].kind else {
        panic!("{}", after.render());
    };
    assert_eq!(*value, load(list()), "{}", after.render());
    let expected = sum(indexed(list()), Expr::reg(dest.index, 64));
    assert!(
        stmts[3].operands().into_iter().eq([&expected]),
        "{}",
        after.render()
    );

    let write = Stmt::assign(
        RegRef {
            index: arguments[1],
            width: 64,
        },
        Expr::number(1),
    );
    let end = ir.code.blocks[0].stmts.len() - 1;
    ir.code.blocks[0].stmts.insert(end, write);
    let after = recovered(&ir).expect("the list");
    let [.., write, ret] = after.code.blocks[0].stmts.as_slice() else {
        panic!("{}", after.render());
    };
    assert!(
        vlk_ir::ir::visit::statement_writes_register(write, arguments[1])
            && vlk_ir::ir::visit::statement_reads_register(ret, arguments[1]),
        "{}",
        after.render()
    );
}
