use super::dce;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Call, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_types::types::{CallKind, Convention};

fn assign(register: u16, value: u64) -> Stmt {
    Stmt::assign(
        RegRef {
            index: register,
            width: 64,
        },
        Expr::number(value),
    )
}

fn copy(register: u16, from: u16) -> Stmt {
    let dest = RegRef {
        index: register,
        width: 64,
    };
    Stmt::assign(dest, Expr::reg(from, 64))
}

fn ret(value: Expr) -> Stmt {
    Stmt::ret(value)
}

#[test]
fn a_switch_keeps_what_one_of_its_cases_reads_and_drops_what_none_does() {
    // x9 = 5; x10 = 7; switch (x0) { case 0: return x9; default: x10 = 1; return x10; }
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            assign(9, 5),
            assign(10, 7),
            Stmt {
                at: None,
                kind: StmtKind::Switch {
                    width: 64,
                    index: Expr::reg(0, 64),
                    cases: vec![(0, 0x10), (1, 0x20)],
                    default: Some(0x20),
                    open: false,
                },
            },
        ],
    );
    ir.blocks.push(Block {
        start: 0x10,
        stmts: vec![ret(Expr::reg(9, 64))],
    });
    ir.blocks.push(Block {
        start: 0x20,
        stmts: vec![assign(10, 1), ret(Expr::reg(10, 64))],
    });
    dce(&mut ir);
    let first = &ir.blocks[0].stmts;
    assert!(
        matches!(first.as_slice(), [Stmt { kind: StmtKind::Assign { dest, .. }, .. }, Stmt { kind: StmtKind::Switch { .. }, .. }] if dest.index == 9),
        "{}",
        ir.render()
    );
}

#[test]
fn a_goroutine_set_for_a_callee_stays() {
    let left = |callee, register| {
        let call = Stmt::from(StmtKind::Call(Call {
            target: Some(0x40),
            args: Some(Vec::new()),
            ..Call::new(CallKind::Invoke, callee)
        }));
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![copy(register, 6), call, ret(Expr::reg(0, 64))],
        );
        ir.convention = Convention::GoArm64;
        dce(&mut ir);
        ir.blocks[0].stmts.len()
    };
    for callee in [Convention::GoArm64, Convention::GoAbi0Arm64] {
        assert_eq!(left(callee, 28), 3);
        assert_eq!(left(callee, 27), 2);
    }
    // The function itself hands it on when it returns.
    assert_eq!(left(Convention::Aapcs64, 28), 3);
    assert_eq!(left(Convention::Aapcs64, 27), 2);
}
