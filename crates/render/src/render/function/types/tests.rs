use vlk_arch::arch::x86::XMM0;
use vlk_base::target::Isa;
use vlk_ir::ir::{CallOutput, Expr, FunctionIr, RegRef, Stmt};

const PASSED: u16 = XMM0 + 2;

/// `f(register); return value;`, the call returning in `outputs`.
fn passed_on(outputs: Vec<CallOutput>, value: Expr) -> FunctionIr {
    let call = Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x2000),
        through: None,
        convention: vlk_types::types::Convention::SysV,
        args: Some(vec![Expr::reg(PASSED, 64)]),
        floats_named: true,
        outputs,
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: Some(0),
    };
    FunctionIr::single_block(Isa::X86_64, vec![call, Stmt::Ret { value, at: Some(4) }])
}

#[test]
fn a_register_a_call_may_change_holds_its_parameter_until_it_is_read_again() {
    let replaced = |outputs, value| {
        super::replaced(&passed_on(outputs, value), &[PASSED].into_iter().collect())
            .contains(&PASSED)
    };
    let output = CallOutput {
        register: PASSED,
        dest: RegRef {
            index: PASSED,
            width: 64,
        },
    };
    assert!(!replaced(Vec::new(), Expr::Const(0)));
    assert!(replaced(Vec::new(), Expr::reg(PASSED, 64)));
    assert!(replaced(vec![output], Expr::Const(0)));
}

#[test]
fn a_call_in_a_loop_replaces_a_parameter_the_next_turn_passes_again() {
    let mut ir = passed_on(Vec::new(), Expr::Const(0));
    let entry = ir.blocks[0].start;
    let after = ir.blocks[0].stmts.split_off(1);
    ir.blocks[0].stmts.push(Stmt::Brif {
        cond: vlk_ir::ir::Cond::Ne,
        lhs: Expr::reg(0, 64),
        rhs: Expr::Const(0),
        target: entry,
        at: None,
    });
    ir.blocks.push(vlk_ir::ir::Block {
        start: entry + 0x10,
        stmts: after,
    });
    let parameters = [PASSED].into_iter().collect();
    assert!(super::replaced(&ir, &parameters).contains(&PASSED));
}
