use super::drop_unreached;
use vlk_ir::ir::{Block, Expr, Stmt};

fn call() -> Stmt {
    Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention: vlk_types::types::Convention::SysV,
        args: Some(Vec::new()),
        floats_named: false,
        outputs: Vec::new(),
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: Some(0x4),
    }
}

fn block(start: u64, stmts: Vec<Stmt>) -> Block {
    Block { start, stmts }
}

fn ret() -> Stmt {
    Stmt::Ret {
        value: Expr::Const(0),
        at: None,
    }
}

#[test]
fn code_after_a_trap_goes_while_a_landing_pad_a_call_unwinds_to_stays() {
    // f() unwinding to 0x30; trap; 0x20 follows the trap and no edge reaches it.
    let mut blocks = vec![
        block(0, vec![call(), Stmt::Trap { at: None }]),
        block(
            0x20,
            vec![Stmt::Br {
                target: Some(0x40),
                at: None,
            }],
        ),
        block(0x30, vec![ret()]),
        block(0x40, vec![ret()]),
    ];
    let landing_pads = vec![(0x30, vec![(0x0, 0x10)])];
    drop_unreached(&mut blocks, &landing_pads);
    let starts: Vec<u64> = blocks.iter().map(|block| block.start).collect();
    assert_eq!(starts, [0, 0x30]);
}
