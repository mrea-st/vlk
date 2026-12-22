use vlk_ir::ir::{BinOp, Cond, Expr, RegRef, Stmt, VARIABLE_BASE};
use vlk_types::types::CType;

#[test]
fn instruction_origins_do_not_change_exception_site_matching() {
    let call = Stmt::Call {
        at: Some(0x10),
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x30),
        through: None,
        convention: vlk_types::types::Convention::SysV,
        args: Some(Vec::new()),
        floats_named: true,
        outputs: Vec::new(),
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
    };
    let original = super::exception_statement(&call);
    let mut moved = call;
    moved.set_origin(Some(0x20));
    assert_eq!(super::exception_statement(&moved), original);
    let Stmt::Call { target, .. } = &mut moved else {
        panic!("call remains a call");
    };
    *target = Some(0x40);
    assert_ne!(super::exception_statement(&moved), original);
}

#[test]
fn a_variable_that_only_counts_has_no_pointer_type() {
    let (counter, cursor) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let assign = |index, value| Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    };
    let step = |index, op| assign(index, Expr::bin(op, Expr::reg(index, 64), Expr::Const(1)));
    let mut ir = vlk_ir::ir::FunctionIr::single_block(
        vlk_base::target::Isa::AArch64,
        vec![
            assign(counter, Expr::Const(5)),
            assign(cursor, Expr::Const(0x4000)),
            step(counter, BinOp::Sub),
            step(cursor, BinOp::Add),
            Stmt::Brif {
                cond: Cond::Ne,
                lhs: Expr::reg(counter, 64),
                rhs: Expr::Const(0),
                target: 0,
                at: None,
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
