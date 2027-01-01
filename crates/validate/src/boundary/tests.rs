use super::*;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{Cond, RegRef, Select};
use vlk_types::types::Convention;

fn r(index: RegisterIndex) -> Expr {
    Expr::reg(index, 64)
}

fn plus(index: RegisterIndex, offset: i64) -> Expr {
    Expr::unfolded(BinOp::Add, r(index), Expr::number(offset as u64))
}

fn load(addr: Expr) -> Expr {
    Expr::load(addr, 8)
}

fn assign(index: RegisterIndex, width: u8, value: Expr) -> Stmt {
    Stmt::assign(RegRef::new(index, width), value)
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
        kind: StmtKind::Call(Box::new(Call::to(target, Convention::SysV))),
    }
}

fn sure(bits: u32) -> Read {
    Read { bits, sure: true }
}

fn left(stmts: Vec<Stmt>) -> Vec<(RegisterIndex, Return)> {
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
fn a_frame_whose_size_is_in_a_register_is_followed() {
    // mov x9, #size; sub sp, sp, x9; str x19, [sp, #8] … mov x9, #size; add sp, sp, x9
    let framed = |freed: u64| {
        let moved = |op| Expr::unfolded(op, r(31), r(9));
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![
                assign(9, 64, Expr::number(0x1010)),
                assign(31, 64, moved(BinOp::Sub)),
                store(plus(31, 8), r(19)),
                assign(19, 64, r(0)),
                assign(9, 64, Expr::number(8)),
                assign(19, 64, load(Expr::unfolded(BinOp::Add, r(31), r(9)))),
                assign(9, 64, Expr::number(freed)),
                assign(31, 64, moved(BinOp::Add)),
                ret(),
            ],
        );
        ir.declaration.convention = Convention::Aapcs64;
        changed(&ir).left
    };
    assert_eq!(framed(0x1010), BTreeMap::new());
    assert_eq!(framed(0x1000), BTreeMap::from([(31, Return::Changed)]));
}

#[test]
fn a_sum_of_low_halves_is_no_register_given_back() {
    let halves = |value: Expr| {
        left(vec![
            assign(3, 64, value),
            assign(3, 64, plus(3, -8)),
            ret(),
        ])
    };
    assert_eq!(halves(plus(3, 8)), []);
    let low = Expr::unfolded(BinOp::Add, Expr::reg(3, 32), Expr::number(8));
    let low = Expr::Bin {
        op: BinOp::Add,
        width: 32,
        lhs: Box::new(low),
        rhs: Box::new(Expr::number(0)),
    };
    assert_eq!(halves(low), [(3, Return::Unfollowed)]);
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
fn rounding_an_aligned_stack_pointer_moves_it_by_what_is_known() {
    let moved = |modulus: u64, by: i64| {
        let rounded = Expr::unfolded(BinOp::And, plus(4, -16), Expr::number(!15));
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![assign(4, 64, rounded), assign(4, 64, plus(4, by)), ret()],
        );
        ir.frame.entry_alignment = Some(vlk_types::types::EntryAlignment {
            residue: 8,
            modulus,
        });
        changed(&ir).left
    };
    let elsewhere = BTreeMap::from([(4, Return::Changed)]);
    assert_eq!(moved(16, 24), BTreeMap::new());
    assert_eq!(moved(16, 16), elsewhere);
    // Eight bytes of alignment do not tell.
    assert_eq!(moved(8, 24), elsewhere);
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
    ir.code.blocks.push(Block {
        start: 1,
        stmts: vec![assign(3, 64, r(7))],
    });
    ir.code.blocks.push(Block {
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
        BTreeMap::from([(0, sure(64))])
    );
    // A sum computed whole of which the low half alone is used.
    assert_eq!(
        read(vec![
            assign(1, 64, plus(0, 1)),
            assign(1, 32, low(1)),
            store(r(3), r(1)),
            ret()
        ]),
        BTreeMap::from([(0, sure(32))])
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
    assert_eq!(written(2), BTreeMap::from([(2, sure(16))]));
    // The upper half set whatever the register holds there.
    let set = Expr::bin(BinOp::Or, r(0), Expr::number(0xffff_ffff << 32));
    assert_eq!(
        read(vec![store(r(3), set), ret()]),
        BTreeMap::from([(0, sure(32))])
    );
    let extended = Expr::SignExtend {
        value: Box::new(r(0)),
        width: 4,
    };
    assert_eq!(
        read(vec![store(r(3), extended), ret()]),
        BTreeMap::from([(0, sure(32))])
    );
    // A factor that shifts bits out, and a value taken on one way alone.
    let stored = |value| read(vec![store(r(3), value), ret()]);
    assert_eq!(
        stored(Expr::bin(BinOp::Mul, r(0), Expr::number(24))),
        BTreeMap::from([(0, sure(61))])
    );
    let either = Expr::Select(Box::new(Select {
        cond: vlk_ir::ir::Cond::Eq,
        width: 64,
        lhs: (r(7)),
        rhs: (Expr::number(0)),
        then: (r(0)),
        els: (Expr::number(1)),
    }));
    assert_eq!(stored(either), BTreeMap::from([(0, sure(64))]));
    // A second result, and a register another call leaves.
    assert_eq!(
        read(vec![store(r(3), r(2)), ret()]),
        BTreeMap::from([(2, sure(64))])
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
        Convention::AppleArm32,
        Convention::Lp64,
        Convention::Ilp32,
        Convention::O32,
        Convention::N64,
        Convention::PowerPc,
        Convention::Elfv2,
        Convention::Wasm,
    ] {
        let both: Vec<RegisterIndex> = preserved(convention)
            .into_iter()
            .filter(|register| convention.clobbered().contains(*register))
            .collect();
        assert!(both.is_empty(), "{convention:?}: {both:?}");
    }
}

#[test]
fn a_caller_sees_no_local_of_webassembly_and_no_register_that_holds_a_constant() {
    let left = |isa, convention, register| {
        let mut ir =
            FunctionIr::single_block(isa, vec![assign(register, 64, Expr::number(0)), ret()]);
        ir.declaration.convention = convention;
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

#[test]
fn a_jump_through_a_table_does_not_take_the_way_past_it() {
    let left = |convention, case| {
        let block = |start, stmts| Block { start, stmts };
        let switch = Stmt::from(StmtKind::Switch {
            width: 32,
            index: r(7),
            cases: vec![(0, 2), (1, case)],
            default: Some(3),
            open: false,
        });
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![Stmt::brif(Cond::Hi, r(7), Expr::number(1), 3)],
        );
        ir.declaration.convention = convention;
        ir.code.blocks.extend([
            block(1, vec![assign(4, 64, plus(4, -8)), switch]),
            block(2, vec![assign(4, 64, plus(4, 8)), ret()]),
            block(3, vec![ret()]),
        ]);
        changed(&ir).left
    };
    let moved = BTreeMap::from([(4, Return::Changed)]);
    assert_eq!(left(Convention::SysV, 2), BTreeMap::new());
    assert_eq!(left(Convention::SysV, 3), moved);
    assert_eq!(left(Convention::Wasm, 2), moved);
}

#[test]
fn a_return_from_another_stack_goes_back_to_the_caller() {
    let push = |register| vec![assign(4, 64, plus(4, -8)), store(r(4), r(register))];
    let pop = |register| {
        vec![
            assign(register, 64, load(r(4))),
            assign(4, 64, plus(4, 8)),
            ret(),
        ]
    };
    let switched = |to: Vec<Stmt>, back: Vec<Stmt>| {
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            [push(5), to, vec![call(0x40)], back, pop(5)].concat(),
        );
        let returned = changed(&ir);
        (
            returned.left.into_iter().collect::<Vec<_>>(),
            returned.own_return,
        )
    };
    let other = || vec![assign(4, 64, load(plus(7, 0x38)))];
    // Back to the first stack, whose place the function keeps in memory.
    let back = || {
        let mut set = assign(4, 64, r(0));
        set.at = Some(0x30);
        vec![assign(0, 64, load(plus(7, 8))), set]
    };
    assert_eq!(
        switched(other(), back()),
        (vec![], BTreeMap::from([(0x30, -8)]))
    );
    assert_eq!(switched(vec![], vec![]), (vec![], BTreeMap::new()));
    // Moved in the frame by an amount the walk does not know, or by one that is wrong.
    let moved = vec![assign(4, 64, Expr::bin(BinOp::Sub, r(4), r(0)))];
    assert_eq!(
        switched(vec![], moved),
        (
            vec![(4, Return::Unfollowed), (5, Return::Unfollowed)],
            BTreeMap::new()
        )
    );
    assert_eq!(
        switched(vec![], vec![assign(4, 64, plus(4, 16))]).0[0],
        (4, Return::Changed)
    );
}

#[test]
fn a_caller_that_tested_the_source_of_a_bit_scan_reads_no_old_destination() {
    let read = |tested: RegisterIndex, extra: Vec<Stmt>| {
        let kept = Expr::choice(Cond::Eq, r(1), Expr::number(0), r(2), plus(1, 1));
        let scan = vec![assign(2, 64, kept), store(r(3), r(2)), ret()];
        let block = |start, stmts| Block { start, stmts };
        let branch = Stmt::brif(Cond::Ne, r(tested), Expr::number(0), 0x30);
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        *ir.code.blocks = vec![
            block(0x10, vec![call(0x40), branch]),
            block(0x20, vec![ret()]),
            block(0x30, [extra, scan].concat()),
        ];
        results_read(&ir).remove(&0x40).unwrap_or_default()
    };
    assert_eq!(read(1, vec![]).get(&2), None);
    // Another register tested, and the source written again after the test.
    assert_eq!(read(6, vec![]).get(&2), Some(&sure(64)));
    assert_eq!(read(1, vec![assign(1, 64, r(6))]).get(&2), Some(&sure(64)));
}

#[test]
fn a_result_of_go_assembly_is_read_from_no_register() {
    let read = |convention| {
        let mut called = call(0x40);
        if let StmtKind::Call(call) = &mut called.kind {
            call.convention = convention;
        }
        let stmts = vec![called, store(r(3), r(1)), ret()];
        let ir = FunctionIr::single_block(Isa::X86_64, stmts);
        results_read(&ir).remove(&0x40).unwrap_or_default()
    };
    assert_eq!(read(Convention::GoAmd64).get(&1), Some(&sure(64)));
    assert_eq!(read(Convention::GoAbi0), BTreeMap::new());
}

#[test]
fn a_caller_that_replaces_what_a_bit_scan_kept_reads_no_old_destination() {
    let read = |tested: RegisterIndex, extra: Vec<Stmt>| {
        let zero = || Expr::number(0);
        let scan = Expr::choice(Cond::Eq, r(1), zero(), r(2), plus(1, 1));
        let moved = Expr::choice(Cond::Eq, r(tested), zero(), r(8), r(2));
        let ends = vec![assign(2, 64, moved), store(r(3), r(2)), ret()];
        let begins = vec![call(0x40), assign(2, 64, scan)];
        let ir = FunctionIr::single_block(Isa::X86_64, [begins, extra, ends].concat());
        results_read(&ir).remove(&0x40).unwrap_or_default()
    };
    assert_eq!(read(1, vec![]).get(&2), None);
    assert_eq!(read(1, vec![assign(8, 64, Expr::number(64))]).get(&2), None);
    assert_eq!(read(6, vec![]).get(&2), Some(&sure(64)));
    assert_eq!(read(1, vec![assign(1, 64, r(6))]).get(&2), Some(&sure(64)));
    assert_eq!(read(1, vec![store(r(3), r(2))]).get(&2), Some(&sure(64)));
}

#[test]
fn a_register_other_code_sets_on_another_way_may_be_left_over_from_the_call() {
    let read = |other: Vec<Stmt>, stored: RegisterIndex| {
        let block = |start, stmts| Block { start, stmts };
        let branch = Stmt::brif(Cond::Eq, r(7), Expr::number(0), 0x30);
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        *ir.code.blocks = vec![
            block(0x10, vec![branch]),
            block(0x20, vec![call(0x40), Stmt::branch(0x40)]),
            block(0x30, other),
            block(0x40, vec![store(r(3), r(stored)), ret()]),
        ];
        results_read(&ir).remove(&0x40).unwrap_or_default()
    };
    let set = || vec![assign(2, 64, Expr::number(5))];
    let maybe = Read {
        bits: 64,
        sure: false,
    };
    assert_eq!(read(set(), 2), BTreeMap::from([(2, maybe)]));
    assert_eq!(read(vec![], 2), BTreeMap::from([(2, maybe)]));
    assert_eq!(read(vec![call(0x50)], 2), BTreeMap::from([(2, sure(64))]));
    assert_eq!(read(set(), 0), BTreeMap::from([(0, maybe)]));
}

#[test]
fn a_spilled_result_is_read_as_far_as_what_is_loaded_again() {
    let sp = |offset| plus(4, offset);
    let read = |between: Vec<Stmt>, loaded: i64| {
        let begins = vec![call(0x40), store(sp(-16), r(0))];
        let ends = vec![
            assign(6, 64, load(sp(loaded))),
            Stmt::store(r(3), Expr::reg(6, 8), 1),
            ret(),
        ];
        let ir = FunctionIr::single_block(Isa::X86_64, [begins, between, ends].concat());
        results_read(&ir).remove(&0x40).unwrap_or_default()
    };
    assert_eq!(read(vec![], -16).get(&0), Some(&sure(8)));
    // Another slot loaded, one that overlaps it, and its address handed out.
    assert_eq!(read(vec![], -32).get(&0), Some(&sure(64)));
    assert_eq!(read(vec![], -12).get(&0), Some(&sure(64)));
    let handed = |offset| vec![store(r(3), sp(offset))];
    assert_eq!(read(handed(-16), -16).get(&0), Some(&sure(64)));
    assert_eq!(read(handed(-40), -16).get(&0), Some(&sure(8)));
    // Its low half loaded, which big-endian code finds elsewhere.
    let half = |big_endian| {
        let low = Expr::load(sp(-16), 4);
        let stmts = vec![call(0x40), store(sp(-16), r(0)), store(r(3), low), ret()];
        let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
        ir.big_endian = big_endian;
        results_read(&ir).remove(&0x40).unwrap_or_default()
    };
    assert_eq!(half(false).get(&0), Some(&sure(32)));
    assert_eq!(half(true).get(&0), Some(&sure(64)));
}
