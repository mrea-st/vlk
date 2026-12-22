use super::*;
use crate::smt::raw_bin;
use vlk_base::target::Isa;
use vlk_ir::ir::{ArgumentReach, BinOp};
use vlk_types::types::Convention;

const SP: u16 = vlk_arch::arch::x86::RSP;

fn frame(offset: i64) -> Expr {
    raw_bin(BinOp::Add, Expr::reg(SP, 64), Expr::Const(offset as u64))
}

fn store(offset: i64, width: u8) -> Stmt {
    Stmt::Store {
        at: None,
        addr: frame(offset),
        value: Expr::Const(0),
        width,
    }
}

fn call(args: Vec<Expr>) -> Stmt {
    Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x2000),
        through: None,
        convention: Convention::SysV,
        args: Some(args),
        floats_named: false,
        outputs: Vec::new(),
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: Some(0x1004),
    }
}

fn function(stmts: Vec<Stmt>, objects: Vec<(i64, u64)>, reaches: Vec<ArgumentReach>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.frame_objects = FrameObjects { objects, reaches };
    ir
}

#[test]
fn accesses_inside_their_objects_or_outside_all_hold() {
    let ir = function(
        vec![store(-16, 8), store(-12, 4), store(-24, 8)],
        vec![(-16, 16)],
        Vec::new(),
    );
    assert_eq!(check(&ir), Outcome::Holds);
}

#[test]
fn an_access_across_two_objects_is_refuted() {
    let ir = function(vec![store(-12, 8)], vec![(-16, 8), (-8, 8)], Vec::new());
    assert!(matches!(check(&ir), Outcome::Refuted(_)));
}

#[test]
fn a_callee_reaching_past_the_object_it_is_passed_is_refuted() {
    let reach = |bytes| {
        vec![ArgumentReach {
            at: 0x1004,
            argument: 0,
            bytes,
        }]
    };
    let passing = || vec![call(vec![frame(-32), Expr::Const(0)])];
    assert_eq!(
        check(&function(passing(), vec![(-32, 16)], reach(16))),
        Outcome::Holds
    );
    assert!(matches!(
        check(&function(passing(), vec![(-32, 16), (-16, 8)], reach(20))),
        Outcome::Refuted(_)
    ));
}

#[test]
fn accesses_in_a_landing_pad_are_checked_too() {
    let block = |start, stmts| vlk_ir::ir::Block { start, stmts };
    let ret = || Stmt::Ret {
        at: None,
        value: Expr::reg(0, 64),
    };
    let checked = |stored: Stmt, pads: Vec<(u64, Vec<(u64, u64)>)>| {
        let mut ir = function(Vec::new(), vec![(-16, 8), (-8, 8)], Vec::new());
        ir.blocks = vec![
            block(0x1000, vec![call(vec![frame(-16)]), ret()]),
            block(0x1010, vec![stored, ret()]),
        ];
        ir.landing_pads = pads;
        check(&ir)
    };
    let pads = || vec![(0x1010, vec![(0x1000, 0x1010)])];
    assert_eq!(checked(store(-8, 8), pads()), Outcome::Holds);
    assert!(matches!(
        checked(store(-12, 8), pads()),
        Outcome::Refuted(_)
    ));
    assert!(matches!(
        checked(store(-8, 8), Vec::new()),
        Outcome::Unchecked(_)
    ));
}
