use super::*;

#[test]
fn a_table_pointer_dead_after_its_call_moves_into_the_target() {
    use vlk_ir::ir::{RegRef, VARIABLE_BASE};
    use vlk_types::types::{CallKind, Convention};

    let slot = VARIABLE_BASE;
    let object = Expr::reg(VARIABLE_BASE + 1, 64);
    let table_entry = |offset| Expr::Load {
        addr: Box::new(Expr::bin(
            BinOp::Add,
            Expr::Load {
                addr: Box::new(object.clone()),
                width: 8,
                signed: false,
            },
            Expr::number(offset),
        )),
        width: 8,
        signed: false,
    };
    let load = |offset| {
        Stmt::assign(
            RegRef {
                index: slot,
                width: 64,
            },
            table_entry(offset),
        )
    };
    let call = |args: Option<Vec<Expr>>| Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            through: Some(Expr::reg(slot, 64)),
            args,
            ..Call::new(CallKind::Invoke, Convention::Aapcs64)
        }),
    };
    let ret = |value| Stmt::ret(value);
    // The slot register is loaded again for a second call, and the last
    // value is returned, so only the first load moves.
    let mut ir = FunctionIr::single_block(
        vlk_base::target::Isa::AArch64,
        vec![
            load(8),
            call(None),
            load(0x10),
            call(Some(vec![object.clone()])),
            ret(Expr::reg(slot, 64)),
        ],
    );
    inline_target_loads(&mut ir, |_, _| false);
    let stmts = &ir.code.blocks[0].stmts;
    assert_eq!(stmts.len(), 4, "{stmts:?}");
    assert!(
        matches!(&stmts[0].kind, StmtKind::Call(Call { through: Some(through), .. })
        if *through == table_entry(8))
    );
    assert!(matches!(&stmts[1].kind, StmtKind::Assign { .. }));
    assert!(
        matches!(&stmts[2].kind, StmtKind::Call(Call { through: Some(through), .. })
        if *through == Expr::reg(slot, 64))
    );
}

#[test]
fn a_table_pointer_of_32_bits_moves_into_the_target() {
    use vlk_ir::ir::{RegRef, VARIABLE_BASE};
    use vlk_types::types::{CallKind, Convention};

    let load = |addr| Expr::Load {
        addr: Box::new(addr),
        width: 4,
        signed: false,
    };
    let object = || Expr::reg(VARIABLE_BASE + 1, 32);
    let method = |table| load(Expr::bin(BinOp::Add, table, Expr::number(8)));
    let mut ir = FunctionIr::single_block(
        vlk_base::target::Isa::I386,
        vec![
            Stmt::assign(
                RegRef {
                    index: VARIABLE_BASE,
                    width: 32,
                },
                load(object()),
            ),
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    through: Some(method(Expr::reg(VARIABLE_BASE, 32))),
                    args: Some(vec![object()]),
                    ..Call::new(CallKind::Invoke, Convention::Cdecl)
                }),
            },
            Stmt::ret(Expr::number(0)),
        ],
    );
    inline_target_loads(&mut ir, |_, _| false);
    let stmts = &ir.code.blocks[0].stmts;
    assert!(
        matches!(&stmts[0].kind, StmtKind::Call(Call { through: Some(through), .. })
        if *through == method(load(object()))),
        "{stmts:?}"
    );
}

#[test]
fn a_loaded_target_a_landing_pad_reads_stays() {
    use vlk_ir::ir::{Block, RegRef, VARIABLE_BASE};
    use vlk_types::types::Convention;

    let target = || Expr::reg(VARIABLE_BASE, 64);
    let assign = |value| {
        Stmt::assign(
            RegRef {
                index: VARIABLE_BASE,
                width: 64,
            },
            value,
        )
    };
    let mut ir = FunctionIr::single_block(
        vlk_base::target::Isa::AArch64,
        vec![
            assign(Expr::Load {
                addr: Box::new(Expr::reg(0, 64)),
                width: 8,
                signed: false,
            }),
            Stmt {
                at: None,
                kind: StmtKind::Call(Call::through(target(), Convention::Aapcs64)),
            },
            assign(Expr::number(0)),
            Stmt::ret(target()),
        ],
    );
    ir.code.blocks.push(Block {
        start: 0x40,
        stmts: vec![Stmt::ret(target())],
    });
    ir.code.landing_pads = vec![(0x40, vec![(0, 0x10)])];

    inline_target_loads(&mut ir, |_, _| false);

    assert_eq!(ir.code.blocks[0].stmts.len(), 4, "{}", ir.render());
}
