use vlk_ir::ir::Stmt;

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
