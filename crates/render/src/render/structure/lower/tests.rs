use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt, VARIABLE_BASE};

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
        abi: None,
        outputs: Vec::new(),
        clobbers: None,
        via: None,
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
fn coalesced_copy_is_removed_from_the_rendered_statements() {
    let source = VARIABLE_BASE;
    let copy = source + 1;
    let copy_next = source + 2;
    let copy_last = source + 3;
    let result = source + 4;
    let assign = |index, value| Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    };
    let ir = FunctionIr::single_block(
        vlk_base::target::Isa::X86_64,
        vec![
            assign(source, Expr::Const(19)),
            assign(copy, Expr::reg(source, 64)),
            assign(copy_next, Expr::reg(copy, 64)),
            assign(copy_last, Expr::reg(copy_next, 64)),
            assign(
                result,
                Expr::bin(BinOp::Add, Expr::reg(copy_last, 64), Expr::Const(5)),
            ),
            Stmt::Ret {
                value: Expr::reg(result, 64),
                at: None,
            },
        ],
    );
    let mut nodes = crate::render::structure::structure_best(&ir);
    let lowered = super::split_variables(&ir, &mut nodes);

    for stmt in lowered.blocks.iter().flat_map(|block| &block.stmts) {
        let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
        assert!(
            ![copy, copy_next, copy_last]
                .iter()
                .any(|value| writes.contains(value) || reads.contains(value))
        );
    }
    for node in &nodes {
        let crate::render::structure::Node::Stmt(stmt) = node else {
            continue;
        };
        let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
        assert!(
            ![copy, copy_next, copy_last]
                .iter()
                .any(|value| writes.contains(value) || reads.contains(value))
        );
    }
}
