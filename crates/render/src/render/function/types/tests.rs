use vlk_arch::arch::x86::XMM0;
use vlk_base::target::Isa;
use vlk_ir::ir::{Call, CallOutput, Expr, FunctionIr, RegRef, Stmt, StmtKind};

const PASSED: u16 = XMM0 + 2;

/// `f(register); return value;`, the call returning in `outputs`.
fn passed_on(outputs: Vec<CallOutput>, value: Expr) -> FunctionIr {
    let call = Stmt {
        at: Some(0),
        kind: StmtKind::Call(Call {
            target: Some(0x2000),
            args: Some(vec![Expr::reg(PASSED, 64)]),
            floats_named: true,
            outputs,
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::SysV,
            )
        }),
    };
    FunctionIr::single_block(
        Isa::X86_64,
        vec![
            call,
            Stmt {
                at: Some(4),
                kind: StmtKind::Ret { value },
            },
        ],
    )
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
    ir.blocks[0].stmts.push(Stmt {
        at: None,
        kind: StmtKind::Brif {
            cond: vlk_ir::ir::Cond::Ne,
            lhs: Expr::reg(0, 64),
            rhs: Expr::Const(0),
            target: entry,
        },
    });
    ir.blocks.push(vlk_ir::ir::Block {
        start: entry + 0x10,
        stmts: after,
    });
    let parameters = [PASSED].into_iter().collect();
    assert!(super::replaced(&ir, &parameters).contains(&PASSED));
}
