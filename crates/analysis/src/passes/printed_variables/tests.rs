use vlk_ir::ir::{Block, Call, Expr, FunctionIr, Stmt, StmtKind};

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
