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
            Expr::Const(offset),
        )),
        width: 8,
        signed: false,
    };
    let load = |offset| Stmt::Assign {
        at: None,
        dest: RegRef {
            index: slot,
            width: 64,
        },
        value: table_entry(offset),
    };
    let call = |args: Option<Vec<Expr>>| Stmt::Call {
        at: None,
        kind: CallKind::Invoke,
        target: None,
        through: Some(Expr::reg(slot, 64)),
        convention: Convention::Aapcs64,
        args,
        floats_named: false,
        outputs: Vec::new(),
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
    };
    let ret = |value| Stmt::Ret { at: None, value };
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
    let stmts = &ir.blocks[0].stmts;
    assert_eq!(stmts.len(), 4, "{stmts:?}");
    assert!(
        matches!(&stmts[0], Stmt::Call { through: Some(through), .. }
        if *through == table_entry(8))
    );
    assert!(matches!(&stmts[1], Stmt::Assign { .. }));
    assert!(
        matches!(&stmts[2], Stmt::Call { through: Some(through), .. }
        if *through == Expr::reg(slot, 64))
    );
}
