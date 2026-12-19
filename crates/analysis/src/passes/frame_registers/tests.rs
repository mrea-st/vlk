use super::rebase;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt, VARIABLE_BASE};

const SP: u16 = 4;
const V1: u16 = VARIABLE_BASE;
const V2: u16 = VARIABLE_BASE + 1;

fn frame(offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::Const(offset as u64))
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    }
}

fn load(addr: Expr) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width: 8,
        signed: false,
    }
}

fn store(addr: Expr, value: Expr) -> Stmt {
    Stmt::Store {
        addr,
        value,
        width: 8,
        at: None,
    }
}

fn ret(value: Expr) -> Stmt {
    Stmt::Ret { value, at: None }
}

#[test]
fn addresses_a_register_carries_become_frame_addresses() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(V1, frame(-32)),
            store(
                Expr::bin(BinOp::Add, Expr::reg(V1, 64), Expr::Const(8)),
                Expr::Const(7),
            ),
            ret(load(frame(-24))),
        ],
    );
    rebase(&mut ir);
    assert_eq!(
        ir.blocks[0].stmts,
        [store(frame(-24), Expr::Const(7)), ret(load(frame(-24)))]
    );
}

#[test]
fn a_spilled_frame_address_is_reloaded_as_the_address() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            store(frame(-8), frame(-16)),
            assign(V2, load(load(frame(-8)))),
            ret(Expr::reg(V2, 64)),
        ],
    );
    rebase(&mut ir);
    assert_eq!(
        ir.blocks[0].stmts,
        [
            store(frame(-8), frame(-16)),
            assign(V2, load(frame(-16))),
            ret(Expr::reg(V2, 64)),
        ]
    );
}

#[test]
fn a_spill_slot_read_as_a_value_stays() {
    let stmts = vec![
        store(frame(-8), frame(-16)),
        assign(
            V2,
            Expr::bin(BinOp::And, load(frame(-8)), Expr::Const(0xff)),
        ),
        ret(Expr::reg(V2, 64)),
    ];
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts.clone());
    rebase(&mut ir);
    assert_eq!(ir.blocks[0].stmts, stmts);
}

#[test]
fn variadic_functions_and_other_conventions_are_left_alone() {
    let stmts = vec![
        assign(V1, frame(-32)),
        store(Expr::reg(V1, 64), Expr::Const(7)),
        ret(Expr::Const(0)),
    ];
    let mut variadic = FunctionIr::single_block(Isa::X86_64, stmts.clone());
    variadic.variadic = true;
    assert!(rebase(&mut variadic).is_empty());
    assert_eq!(variadic.blocks[0].stmts, stmts);
    let mut other = FunctionIr::single_block(Isa::I386, stmts.clone());
    assert!(rebase(&mut other).is_empty());
    assert_eq!(other.blocks[0].stmts, stmts);
}

fn call(args: Vec<Expr>) -> Stmt {
    let convention = vlk_types::types::Convention::SysV;
    Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention,
        args: Some(args),
        floats_named: false,
        outputs: Vec::new(),
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    }
}

#[test]
fn a_spill_stays_where_an_address_in_the_frame_leaves_the_function() {
    // A frame address spilled and reloaded past a call: the call may reach the spill slot
    // from any address in the frame it is given, the reloaded one or another.
    let spilled = |given: Vec<Expr>| {
        vec![
            store(frame(-8), frame(-16)),
            call(given),
            assign(V2, load(load(frame(-8)))),
            ret(Expr::reg(V2, 64)),
        ]
    };
    let rebased = |stmts: Vec<Stmt>| {
        let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
        rebase(&mut ir);
        ir.blocks[0].stmts.clone()
    };
    assert_eq!(
        rebased(spilled(vec![Expr::Const(1)]))[2],
        assign(V2, load(frame(-16)))
    );
    for given in [frame(-48), load(frame(-8))] {
        let stmts = spilled(vec![given]);
        assert_eq!(rebased(stmts.clone()), stmts);
    }
}

#[test]
fn a_frame_address_set_again_before_any_read_is_dropped() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(V1, frame(-32)),
            store(
                Expr::bin(BinOp::Add, Expr::reg(V1, 64), Expr::Const(8)),
                Expr::Const(7),
            ),
            assign(V1, load(frame(-24))),
            ret(Expr::reg(V1, 64)),
        ],
    );
    rebase(&mut ir);
    assert_eq!(
        ir.blocks[0].stmts,
        [
            store(frame(-24), Expr::Const(7)),
            assign(V1, load(frame(-24))),
            ret(Expr::reg(V1, 64)),
        ]
    );
}
