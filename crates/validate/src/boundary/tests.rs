use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::RegRef;
use vlk_types::types::{CallKind, Convention};

fn r(index: u16) -> Expr {
    Expr::reg(index, 64)
}

fn plus(index: u16, offset: i64) -> Expr {
    Expr::unfolded(BinOp::Add, r(index), Expr::number(offset as u64))
}

fn load(addr: Expr) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width: 8,
        signed: false,
    }
}

fn assign(index: u16, width: u8, value: Expr) -> Stmt {
    Stmt::assign(RegRef { index, width }, value)
}

fn store(addr: Expr, value: Expr) -> Stmt {
    Stmt::store(addr, value, 8)
}

fn ret() -> Stmt {
    Stmt::ret(r(0))
}

fn call(target: u64) -> Stmt {
    Stmt {
        at: Some(0x10),
        kind: StmtKind::Call(Call {
            target: Some(target),
            ..Call::new(CallKind::Invoke, Convention::SysV)
        }),
    }
}

fn left(stmts: Vec<Stmt>) -> Vec<(u16, Return)> {
    let ir = FunctionIr::single_block(Isa::X86_64, stmts);
    changed(&ir).left.into_iter().collect()
}

#[test]
fn a_register_saved_and_reloaded_comes_back() {
    let framed = |body: Vec<Stmt>, reloaded: i64| {
        let mut stmts = vec![assign(4, 64, plus(4, -16)), store(plus(4, 8), r(3))];
        stmts.extend(body);
        stmts.extend([
            assign(3, 64, load(plus(4, reloaded))),
            assign(4, 64, plus(4, 16)),
            ret(),
        ]);
        left(stmts)
    };
    let body = vec![assign(3, 64, r(7)), call(1)];
    assert_eq!(framed(body.clone(), 8), []);
    assert_eq!(framed(body, 0), [(3, Return::Unfollowed)]);
    // Written over in its slot.
    let over = vec![store(plus(4, 8), r(7))];
    assert_eq!(framed(over, 8), [(3, Return::Changed)]);
}

#[test]
fn a_stack_pointer_rounded_down_comes_back_through_the_register_that_kept_it() {
    let rounded = Expr::unfolded(BinOp::And, plus(4, -8), Expr::number(!63));
    let stmts = |restored: Expr| {
        vec![
            assign(10, 64, r(4)),
            assign(4, 64, rounded.clone()),
            store(plus(4, 8), r(10)),
            store(plus(4, 16), r(5)),
            assign(5, 64, r(4)),
            assign(10, 64, load(plus(5, 8))),
            assign(5, 64, load(plus(5, 16))),
            assign(4, 64, restored),
            ret(),
        ]
    };
    assert_eq!(left(stmts(r(10))), []);
    assert_eq!(left(stmts(plus(4, 16))), [(4, Return::Changed)]);
}

#[test]
fn a_register_a_function_returns_in_or_changes_on_one_path_does_not_come_back() {
    // A helper that returns its return address in rbx.
    assert_eq!(
        left(vec![assign(3, 64, load(r(4))), ret()]),
        [(3, Return::Unfollowed)]
    );
    assert_eq!(
        left(vec![assign(3, 64, Expr::number(1)), ret()]),
        [(3, Return::Changed)]
    );
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::brif(vlk_ir::ir::Cond::Eq, r(7), Expr::number(0), 2)],
    );
    ir.blocks.push(Block {
        start: 1,
        stmts: vec![assign(3, 64, r(7))],
    });
    ir.blocks.push(Block {
        start: 2,
        stmts: vec![ret()],
    });
    assert_eq!(changed(&ir).left, BTreeMap::from([(3, Return::Changed)]));
}

#[test]
fn a_caller_reads_of_a_result_what_the_code_after_the_call_depends_on() {
    let read = |stmts: Vec<Stmt>| {
        let mut all = vec![call(0x40)];
        all.extend(stmts);
        let ir = FunctionIr::single_block(Isa::X86_64, all);
        results_read(&ir).remove(&0x40).unwrap_or_default()
    };
    let low = |index| Expr::reg(index, 32);
    assert_eq!(read(vec![ret()]), BTreeMap::new());
    assert_eq!(
        read(vec![store(r(3), r(0)), ret()]),
        BTreeMap::from([(0, 64)])
    );
    // A sum computed whole of which the low half alone is used.
    assert_eq!(
        read(vec![
            assign(1, 64, plus(0, 1)),
            assign(1, 32, low(1)),
            store(r(3), r(1)),
            ret()
        ]),
        BTreeMap::from([(0, 32)])
    );
    // A byte written into a register, of which nothing else is used.
    let byte = Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::And, r(2), Expr::number(!0xff)),
        Expr::number(2),
    );
    let written = |width| {
        read(vec![
            assign(2, 64, byte.clone()),
            Stmt::store(r(3), Expr::reg(2, width * 8), width),
            ret(),
        ])
    };
    assert_eq!(written(1), BTreeMap::new());
    assert_eq!(written(2), BTreeMap::from([(2, 16)]));
    // A second result, and a register another call leaves.
    assert_eq!(
        read(vec![store(r(3), r(2)), ret()]),
        BTreeMap::from([(2, 64)])
    );
    assert_eq!(
        read(vec![call(0x50), store(r(3), r(0)), ret()]),
        BTreeMap::new()
    );
}

#[test]
fn a_save_slot_other_code_may_reach_is_told() {
    let told = |between: Stmt| {
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                store(plus(4, -8), r(3)),
                between,
                assign(3, 64, load(plus(4, -8))),
                ret(),
            ],
        );
        let returned = changed(&ir);
        assert_eq!(returned.left, BTreeMap::new());
        returned.addressed_saves
    };
    assert!(!told(store(plus(4, -16), r(7))));
    assert!(told(store(r(7), r(6))));
    assert!(told(call(1)));
}

#[test]
fn no_register_the_passes_take_as_clobbered_is_preserved() {
    for convention in [
        Convention::SysV,
        Convention::Win64,
        Convention::Cdecl,
        Convention::GoAmd64,
        Convention::GoAbi0,
        Convention::GoWriteBarrier,
        Convention::Aapcs64,
        Convention::AppleArm64,
        Convention::GoArm64,
        Convention::GoAbi0Arm64,
        Convention::GoWriteBarrierArm64,
        Convention::Aapcs32,
        Convention::Lp64,
        Convention::Ilp32,
        Convention::O32,
        Convention::N64,
        Convention::PowerPc,
        Convention::Elfv2,
        Convention::Wasm,
    ] {
        let both: Vec<u16> = preserved(convention)
            .into_iter()
            .filter(|register| convention.clobbered().contains(register))
            .collect();
        assert!(both.is_empty(), "{convention:?}: {both:?}");
    }
}

#[test]
fn a_caller_sees_no_local_of_webassembly_and_no_register_that_holds_a_constant() {
    let left = |isa, convention, register| {
        let mut ir =
            FunctionIr::single_block(isa, vec![assign(register, 64, Expr::number(0)), ret()]);
        ir.convention = convention;
        changed(&ir).left
    };
    let none = BTreeMap::new();
    let local = vlk_arch::arch::wasm::LOCAL0;
    assert_eq!(left(Isa::Wasm32, Convention::Wasm, local), none);
    assert_eq!(left(Isa::X86_64, Convention::GoAmd64, 48), none);
    assert_eq!(
        left(Isa::X86_64, Convention::GoAmd64, 14),
        BTreeMap::from([(14, Return::Changed)])
    );
}
