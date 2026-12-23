use vlk_ir::ir::{
    BinOp, Block, Call, Cond, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE,
};
use vlk_types::types::CType;

fn call(at: u64) -> Stmt {
    Stmt {
        at: Some(at),
        kind: StmtKind::Call(Call {
            target: Some(0x30),
            args: Some(Vec::new()),
            floats_named: true,
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::SysV,
            )
        }),
    }
}

#[test]
fn of_two_equal_calls_only_the_protected_one_unwinds_into_the_handler() {
    let mut original =
        FunctionIr::single_block(vlk_base::target::Isa::X86_64, vec![call(0x10), call(0x20)]);
    original.blocks[0].start = 0x10;
    let handler = Block {
        start: 0x40,
        stmts: vec![Stmt::ret(Expr::Const(0))],
    };
    original.blocks.push(handler.clone());
    original.landing_pads = vec![(0x40, vec![(0x10, 0x18)])];
    let mut lowered = original.clone();
    let block = |start, stmt| Block {
        start,
        stmts: vec![stmt],
    };
    lowered.blocks = vec![
        block(0x1000, call(0x10)),
        block(0x2000, call(0x20)),
        handler,
    ];

    super::exception_edges(&original, &mut lowered);

    assert_eq!(lowered.landing_pads, [(2, vec![(0, 1)])]);
}

#[test]
fn a_variable_that_only_counts_has_no_pointer_type() {
    let (counter, cursor) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let assign = |index, value| Stmt::assign(RegRef { index, width: 64 }, value);
    let step = |index, op| assign(index, Expr::bin(op, Expr::reg(index, 64), Expr::Const(1)));
    let mut ir = FunctionIr::single_block(
        vlk_base::target::Isa::AArch64,
        vec![
            assign(counter, Expr::Const(5)),
            assign(cursor, Expr::Const(0x4000)),
            step(counter, BinOp::Sub),
            step(cursor, BinOp::Add),
            Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: Cond::Ne,
                    lhs: Expr::reg(counter, 64),
                    rhs: Expr::Const(0),
                    target: 0,
                },
            },
        ],
    );
    ir.addresses.insert(0x4000);
    let text = CType::Pointer(Box::new(CType::Named("char".to_owned())));
    for variable in [counter, cursor] {
        ir.value_types.insert(variable, text.clone());
        ir.pointer_values.push(variable);
    }
    super::drop_counter_types(&mut ir);
    assert_eq!(ir.pointer_values, [cursor]);
    assert_eq!(ir.value_types.keys().copied().collect::<Vec<_>>(), [cursor]);
}
