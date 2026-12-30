use super::*;
use crate::testing::assign;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::RegRef;

const RSP: RegisterIndex = 4;
const RBX: RegisterIndex = 3;
const RBP: RegisterIndex = 5;
const RCX: RegisterIndex = 1;
const RDX: RegisterIndex = 2;
const RDI: RegisterIndex = 7;

fn reg(index: RegisterIndex) -> Expr {
    Expr::reg(index, 64)
}

fn push(index: RegisterIndex) -> [Stmt; 2] {
    [
        assign(RSP, Expr::bin(BinOp::Sub, reg(RSP), Expr::number(8))),
        Stmt::store(reg(RSP), reg(index), 8),
    ]
}

fn pop(index: RegisterIndex) -> [Stmt; 2] {
    [
        assign(index, Expr::load(reg(RSP), 8)),
        assign(RSP, Expr::bin(BinOp::Add, reg(RSP), Expr::number(8))),
    ]
}

fn call() -> Stmt {
    Stmt::from(
        Call::to(0x2000, Convention::SysV)
            .with_args(vec![])
            .with_results(vlk_base::target::Isa::X86_64),
    )
}

fn ret() -> Stmt {
    Stmt::ret(reg(0))
}

fn block(start: u64, stmts: Vec<Stmt>) -> Block {
    Block { start, stmts }
}

#[test]
fn a_float_register_saved_and_restored_as_two_words_is_kept() {
    use vlk_arch::arch::mips32::SP;
    // $f20 and $f21 are the two words of one register.
    const F20: RegisterIndex = vlk_arch::arch::mips32::F0 + 10;
    const WORD: u64 = 0xffff_ffff;
    let slot = |offset: u64| Expr::bin(BinOp::Add, reg(SP), Expr::number(offset));
    let store = |offset: u64, value: Expr| Stmt::store(slot(offset), value, 4);
    let load = |offset: u64| Expr::load(slot(offset), 4);
    let call = Stmt {
        at: None,
        kind: StmtKind::Call(Box::new(Call {
            target: Some(0x2000),
            // The address of a local goes to the callee, which may write
            // the object there and what lies above it.
            args: Some(vec![slot(0x8)]),
            outputs: vlk_ir::ir::fallback_call_outputs(
                Convention::O32,
                vlk_base::target::Isa::Mips32,
                None,
            ),
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::O32)
        })),
    };
    // addiu $sp, $sp, -32; swc1 $f20, 16($sp); swc1 $f21, 20($sp);
    // $f20 = 1.0; call; lwc1 $f20, 16($sp); ...; lwc1 $f21, 20($sp);
    // addiu $sp, $sp, 32; jr $ra
    let body = |restore_high: bool| {
        let mut stmts = vec![
            assign(SP, Expr::bin(BinOp::Sub, reg(SP), Expr::number(0x20))),
            store(0x10, Expr::bin(BinOp::And, reg(F20), Expr::number(WORD))),
            store(0x14, Expr::bin(BinOp::Shr, reg(F20), Expr::number(32))),
            assign(F20, Expr::number(0x3ff0_0000_0000_0000)),
            call.clone(),
            assign(
                F20,
                Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, reg(F20), Expr::number(!WORD)),
                    load(0x10),
                ),
            ),
        ];
        if restore_high {
            stmts.push(assign(
                F20,
                Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, reg(F20), Expr::number(WORD)),
                    Expr::bin(BinOp::Shl, load(0x14), Expr::number(32)),
                ),
            ));
        }
        stmts.push(assign(
            SP,
            Expr::bin(BinOp::Add, reg(SP), Expr::number(0x20)),
        ));
        stmts.push(ret());
        clobbers(&[block(0x1000, stmts)], Convention::O32, SP).unwrap()
    };
    assert!(!body(true).contains(F20));
    assert!(body(false).contains(F20));
}

#[test]
fn joined_flag_operands_do_not_expose_saved_register_slots() {
    let mut temporaries = vlk_ir::ir::FLAG_OPERANDS.to_vec();
    temporaries.extend(vlk_ir::ir::FLAG_CARRIED);
    temporaries.push(vlk_ir::ir::EXCHANGE);
    for temporary in temporaries {
        let mut entry = push(RBP).to_vec();
        entry.push(assign(temporary, reg(RSP)));
        entry.push(Stmt::branch(0x1010));
        let mut exit = vec![Stmt::store(reg(7), Expr::number(19), 4)];
        exit.extend(pop(RBP));
        exit.push(ret());
        let blocks = [
            block(0x1000, entry),
            block(
                0x1010,
                vec![
                    assign(temporary, Expr::number(2)),
                    Stmt::brif(vlk_ir::ir::Cond::Eq, reg(0), Expr::number(0), 0x1010),
                ],
            ),
            block(0x1020, exit),
        ];
        let changed = clobbers(&blocks, Convention::SysV, RSP).unwrap();
        assert_eq!(changed.contains(RBP), temporary == vlk_ir::ir::EXCHANGE);
    }
}

#[test]
fn a_call_below_a_block_of_unknown_size_keeps_the_saves_above_it() {
    // push rbp; rbp = rsp; push rbx; rsp = rsp - rcx; f(); rbx = 7;
    // rsp = rbp - 8; pop rbx; pop rbp; ret
    let body = |lowered: bool| {
        let mut stmts: Vec<Stmt> = push(RBP).into();
        stmts.push(assign(RBP, reg(RSP)));
        stmts.extend(push(RBX));
        stmts.push(assign(
            RSP,
            Expr::bin(
                if lowered { BinOp::Sub } else { BinOp::Add },
                reg(RSP),
                reg(1),
            ),
        ));
        stmts.push(call());
        stmts.push(assign(RBX, Expr::number(7)));
        stmts.push(assign(
            RSP,
            Expr::bin(BinOp::Sub, reg(RBP), Expr::number(8)),
        ));
        stmts.extend(pop(RBX));
        stmts.extend(pop(RBP));
        stmts.push(ret());
        clobbers(&[block(0x1000, stmts)], Convention::SysV, RSP).unwrap()
    };
    // The block lies below the saves, and the callee's frame below it.
    assert!(!body(true).contains(RBX));
    // A stack pointer moved up by an amount not known may have the
    // callee's frame anywhere.
    assert!(body(false).contains(RBX));
}

#[test]
fn a_store_at_an_index_into_a_block_of_unknown_size_keeps_the_saves_above_it() {
    // push rbp; rbp = rsp; push rbx; rsp = rsp - rcx; [at] = 0 (one byte); rbx = 7;
    // rsp = rbp - 8; pop rbx; pop rbp; ret
    let lost = |at: Expr| {
        let mut stmts: Vec<Stmt> = push(RBP).into();
        stmts.push(assign(RBP, reg(RSP)));
        stmts.extend(push(RBX));
        stmts.push(assign(RSP, Expr::bin(BinOp::Sub, reg(RSP), reg(RCX))));
        stmts.push(Stmt::store(at, Expr::number(0), 1));
        stmts.push(assign(RBX, Expr::number(7)));
        stmts.push(assign(
            RSP,
            Expr::bin(BinOp::Sub, reg(RBP), Expr::number(8)),
        ));
        stmts.extend(pop(RBX));
        stmts.extend(pop(RBP));
        stmts.push(ret());
        let changed = clobbers(&[block(0x1000, stmts)], Convention::SysV, RSP).unwrap();
        changed.contains(RBX)
    };
    assert!(!lost(Expr::bin(BinOp::Add, reg(RSP), reg(RDX))));
    // The save's own address is still written through.
    assert!(lost(Expr::bin(BinOp::Sub, reg(RBP), Expr::number(8))));
}

#[test]
fn an_address_of_either_of_two_stack_arguments_keeps_the_saves_below_them() {
    // push rbx; rdx = rsp + 24; if (rdi == 0) skip; rdx = rsp + second; skip: [rdx] = 0;
    // rbx = 7; pop rbx; ret
    let lost = |second: u64| {
        let at = |offset: u64| assign(RDX, Expr::bin(BinOp::Add, reg(RSP), Expr::number(offset)));
        let mut entry: Vec<Stmt> = push(RBX).into();
        entry.push(at(24));
        entry.push(Stmt::brif(
            vlk_ir::ir::Cond::Eq,
            reg(RDI),
            Expr::number(0),
            0x1020,
        ));
        let mut rest = vec![
            Stmt::store(reg(RDX), Expr::number(0), 8),
            assign(RBX, Expr::number(7)),
        ];
        rest.extend(pop(RBX));
        rest.push(ret());
        let blocks = [
            block(0x1000, entry),
            block(0x1010, vec![at(second)]),
            block(0x1020, rest),
        ];
        let changed = clobbers(&blocks, Convention::SysV, RSP).unwrap();
        changed.contains(RBX)
    };
    assert!(!lost(16));
    assert!(lost(0));
}

#[test]
fn a_block_taken_on_one_path_only_keeps_the_saves_where_the_paths_meet() {
    // push rbp; rbp = rsp; push rbx; if (rdi == 0) skip;
    // rsp = rsp - rcx; skip: f(); rbx = 7; rsp = rbp - 8; pop rbx;
    // pop rbp; ret
    let mut entry: Vec<Stmt> = push(RBP).into();
    entry.push(assign(RBP, reg(RSP)));
    entry.extend(push(RBX));
    entry.push(Stmt::brif(
        vlk_ir::ir::Cond::Eq,
        reg(7),
        Expr::number(0),
        0x1020,
    ));
    let taken = vec![assign(RSP, Expr::bin(BinOp::Sub, reg(RSP), reg(1)))];
    let mut rest = vec![call(), assign(RBX, Expr::number(7))];
    rest.push(assign(
        RSP,
        Expr::bin(BinOp::Sub, reg(RBP), Expr::number(8)),
    ));
    rest.extend(pop(RBX));
    rest.extend(pop(RBP));
    rest.push(ret());
    let changed = clobbers(
        &[
            block(0x1000, entry),
            block(0x1010, taken),
            block(0x1020, rest),
        ],
        Convention::SysV,
        RSP,
    )
    .unwrap();
    assert!(!changed.contains(RBX));
    assert!(!changed.contains(RBP));
}

#[test]
fn a_block_taken_page_by_page_keeps_the_saves_above_it() {
    // push rbp; rbp = rsp; push rbx; rsp = rsp - 16; rsi = rsp - rcx;
    // page: rsp = rsp - 0x1000; [rsp + 0xff8] = [rsp + 0xff8];
    // if (rsp != rsi) goto page; rsp = rsp - rdx;
    // [rsp + rdx - 8] = [rsp + rdx - 8]; rdi = (rsp + 15) & -16;
    // [rdi + by] = rax; f(); rbx = 7; rsp = rbp - 8; pop rbx; pop rbp; ret
    let touch = |addr: Expr| Stmt::store(addr.clone(), Expr::load(addr, 8), 8);
    let add = |a, b| Expr::bin(BinOp::Add, a, b);
    let body = |by: u64| {
        let mut entry: Vec<Stmt> = push(RBP).into();
        entry.push(assign(RBP, reg(RSP)));
        entry.extend(push(RBX));
        entry.push(assign(
            RSP,
            Expr::bin(BinOp::Sub, reg(RSP), Expr::number(16)),
        ));
        entry.push(assign(6, Expr::bin(BinOp::Sub, reg(RSP), reg(1))));
        let page = vec![
            assign(RSP, Expr::bin(BinOp::Sub, reg(RSP), Expr::number(0x1000))),
            touch(add(reg(RSP), Expr::number(0xff8))),
            Stmt::brif(vlk_ir::ir::Cond::Ne, reg(RSP), reg(6), 0x1020),
        ];
        let mut rest = vec![
            assign(RSP, Expr::bin(BinOp::Sub, reg(RSP), reg(2))),
            touch(add(add(reg(RSP), reg(2)), Expr::number((-8i64) as u64))),
            assign(
                7,
                Expr::bin(
                    BinOp::And,
                    add(reg(RSP), Expr::number(15)),
                    Expr::number((-16i64) as u64),
                ),
            ),
            Stmt::store(add(reg(7), Expr::number(by)), reg(0), 8),
            call(),
            assign(RBX, Expr::number(7)),
            assign(RSP, Expr::bin(BinOp::Sub, reg(RBP), Expr::number(8))),
        ];
        rest.extend(pop(RBX));
        rest.extend(pop(RBP));
        rest.push(ret());
        clobbers(
            &[
                block(0x1000, entry),
                block(0x1020, page),
                block(0x1040, rest),
            ],
            Convention::SysV,
            RSP,
        )
        .unwrap()
    };
    let changed = body(16);
    assert!(!changed.contains(RBX));
    assert!(!changed.contains(RBP));
    // Past the least the block takes, the write may reach the saves: the
    // aligned address is at most 0x1018 below the entry's, and rbx is saved
    // 16 below it.
    assert!(!body(0x1000).contains(RBX));
    assert!(body(0x1008).contains(RBX));
}

/// An array that starts at a multiple of 64 takes 64 bytes more than its size.
#[test]
fn an_aligned_array_of_unknown_size_keeps_the_saves_above_it() {
    let add = |a, b| Expr::bin(BinOp::Add, a, Expr::number(b));
    let aligned = |a| Expr::bin(BinOp::And, add(a, 63), Expr::number(!63));
    let kept = |size: Expr| {
        let mut stmts: Vec<_> = push(RBP).into();
        stmts.push(assign(RBP, reg(RSP)));
        stmts.extend(push(RBX));
        stmts.extend([
            assign(1, size),
            assign(2, reg(7)),
            assign(RSP, Expr::bin(BinOp::Sub, reg(RSP), reg(1))),
            assign(7, aligned(reg(RSP))),
            Stmt::store(reg(7), reg(0), 8),
            assign(RSP, Expr::bin(BinOp::Sub, reg(RBP), Expr::number(8))),
        ]);
        stmts.extend(pop(RBX));
        stmts.extend(pop(RBP));
        stmts.push(ret());
        let changed = clobbers(&[block(0x1000, stmts)], Convention::SysV, RSP).unwrap();
        !changed.contains(RBX)
    };
    assert!(kept(add(aligned(reg(6)), 64)));
    assert!(kept(Expr::bin(
        BinOp::And,
        add(reg(6), 79),
        Expr::number(!15)
    )));
    assert!(!kept(aligned(reg(6))));
    let odd = Expr::bin(BinOp::And, add(reg(6), 79), Expr::number(!0x50));
    assert!(!kept(odd));
    let less = Expr::bin(BinOp::Sub, reg(6), Expr::number(1));
    assert!(!kept(add(less, 64)));
}

#[test]
fn only_a_store_of_what_its_place_holds_leaves_the_saves() {
    // push rbx; rbp = rsp * rcx, which may be any place in the frame; `between`, which may
    // read [rbp] into rax; [rbp] = rax; rbx = 7; pop rbx; ret
    let anywhere = || assign(RBP, Expr::bin(BinOp::Mul, reg(RSP), reg(RCX)));
    let lost = |between: Vec<Stmt>, width: u8| {
        let mut stmts: Vec<Stmt> = push(RBX).into();
        stmts.push(anywhere());
        stmts.extend(between);
        stmts.push(Stmt::store(reg(RBP), reg(0), width));
        stmts.push(assign(RBX, Expr::number(7)));
        stmts.extend(pop(RBX));
        stmts.push(ret());
        clobbers(&[block(0x1000, stmts)], Convention::SysV, RSP)
            .unwrap()
            .contains(RBX)
    };
    let read = || assign(0, Expr::load(reg(RBP), 8));
    let set = |index| assign(index, Expr::number(1));
    assert!(!lost(vec![read()], 8));
    assert!(!lost(vec![read(), set(RDX)], 8));
    let plus = |of, amount| Expr::bin(BinOp::Add, reg(of), Expr::number(amount));
    let elsewhere = assign(0, Expr::load(plus(RBP, 8), 8));
    let moved = vec![assign(RBP, reg(RDI)), read(), anywhere()];
    let stored = Stmt::store(reg(RDI), reg(RDX), 8);
    for (what, between, width) in [
        ("another width", vec![read()], 4),
        ("another place", vec![elsewhere], 8),
        ("another address since", moved, 8),
        ("a changed value", vec![read(), assign(0, plus(0, 1))], 8),
        ("another value", vec![read(), set(0)], 8),
        ("a store between", vec![read(), stored], 8),
        ("a call between", vec![read(), call()], 8),
    ] {
        assert!(lost(between, width), "{what}");
    }
}

#[test]
fn an_address_rising_through_a_loop_is_given_up_soon() {
    // push rbp; rbp = rsp; push rbx; rsp = rsp - 64; rdi = rsp;
    // down: rdi = rdi - 1; if (rcx != 0) goto down;
    // up: [rdi] = rax; rdi = rdi + 8; rsp = rsp + 8;
    // if (rdx != 0) goto up; rbx = 7; rsp = rbp - 8; pop rbx; pop rbp; ret
    let step = |index: RegisterIndex, by: i64| {
        assign(
            index,
            Expr::bin(BinOp::Add, reg(index), Expr::number(by as u64)),
        )
    };
    let again = |index: RegisterIndex, target: u64| {
        Stmt::brif(vlk_ir::ir::Cond::Ne, reg(index), Expr::number(0), target)
    };
    let mut entry: Vec<Stmt> = push(RBP).into();
    entry.push(assign(RBP, reg(RSP)));
    entry.extend(push(RBX));
    entry.push(step(RSP, -64));
    entry.push(assign(7, reg(RSP)));
    let down = vec![step(7, -1), again(1, 0x1010)];
    let up = vec![
        Stmt::store(reg(7), reg(0), 8),
        step(7, 8),
        step(RSP, 8),
        again(2, 0x1020),
    ];
    let mut rest = vec![
        assign(RBX, Expr::number(7)),
        assign(RSP, Expr::bin(BinOp::Sub, reg(RBP), Expr::number(8))),
    ];
    rest.extend(pop(RBX));
    rest.extend(pop(RBP));
    rest.push(ret());
    // Were the bounds followed upward, the visits would run out.
    let changed = clobbers(
        &[
            block(0x1000, entry),
            block(0x1010, down),
            block(0x1020, up),
            block(0x1030, rest),
        ],
        Convention::SysV,
        RSP,
    )
    .expect("the walk ends");
    assert!(!changed.contains(RBX));
    assert!(!changed.contains(RBP));
}

/// The rules of a frame whose stack pointer is a multiple of `modulus` on entry.
fn aligned_to(modulus: u64, narrow: bool) -> Rules {
    Rules {
        sp: RSP,
        convention: Convention::SysV,
        alignment: Some(vlk_types::types::EntryAlignment {
            residue: 0,
            modulus,
        }),
        narrow,
    }
}

#[test]
fn a_mask_moves_a_known_address_to_a_known_one() {
    let masked = |op, residue: u64, at, mask: u64| {
        let mut rules = aligned_to(16, false);
        rules.alignment = Some(vlk_types::types::EntryAlignment {
            residue,
            modulus: 16,
        });
        let mut state = State::entry(rules, 0);
        state.set(RSP, Value::Frame(at));
        state.value(&Expr::bin(op, reg(RSP), Expr::number(mask)))
    };
    assert_eq!(masked(BinOp::And, 8, -16, !15), Value::Frame(-24));
    assert_eq!(masked(BinOp::And, 0, -24, !15), Value::Frame(-32));
    assert_eq!(masked(BinOp::Or, 0, -24, 8), Value::Frame(-24));
    assert_eq!(masked(BinOp::And, 8, -16, !63), Value::Derived(!63));
}

#[test]
fn a_bound_rises_where_paths_meet_but_not_around_a_loop() {
    let at = |value: Value| {
        let mut state = State::entry(aligned_to(16, false), 0);
        state.set(RSP, value);
        state
    };
    let mut met = at(Value::Beneath(-48));
    assert!(met.join(&at(Value::Beneath(-32)), false, |_| true));
    assert_eq!(met.register(RSP), Value::Beneath(-32));
    assert!(!met.join(&at(Value::Beneath(-40)), true, |_| true));
    assert_eq!(met.register(RSP), Value::Beneath(-32));
    assert!(met.join(&at(Value::Beneath(-24)), true, |_| true));
    assert_eq!(met.register(RSP), Value::Other);
    assert_eq!(met.exposed_below, Some(-32));
}

#[test]
fn an_aligned_address_is_as_low_as_the_stack_pointer_is_aligned() {
    let aligned = |alignment: u64| {
        let mut state = State::entry(aligned_to(alignment, false), 0);
        state.set(RSP, Value::Beneath(-25));
        state.value(&Expr::bin(
            BinOp::And,
            reg(RSP),
            Expr::number((-16i64) as u64),
        ))
    };
    assert_eq!(aligned(1), Value::Beneath(-25));
    assert_eq!(aligned(8), Value::Beneath(-32));
}

#[test]
fn a_constant_moves_an_address_down_at_the_width_of_the_registers() {
    let moved = |narrow: RegisterIndex, held: Value| {
        let mut state = State::entry(aligned_to(4, narrow != 0), narrow);
        state.set(RSP, held);
        state.value(&Expr::unfolded(
            BinOp::Add,
            reg(RSP),
            Expr::number(0xffff_fff8),
        ))
    };
    assert_eq!(moved(16, Value::Frame(-4)), Value::Frame(-12));
    assert_eq!(moved(16, Value::Beneath(-4)), Value::Beneath(-12));
    assert_eq!(moved(0, Value::Frame(-4)), Value::Frame(0xffff_fff4));
}

#[test]
fn a_lowered_stack_pointer_given_back_a_saved_value_stays_bounded() {
    // push rbp; rbp = rsp; push rbx; r12 = rsp; rsp = rsp - rcx; f();
    // rsp = load [rdx]; f(); rbx = 7; rsp = rbp - 8; pop rbx; pop rbp; ret
    let mut stmts: Vec<Stmt> = push(RBP).into();
    stmts.push(assign(RBP, reg(RSP)));
    stmts.extend(push(RBX));
    stmts.push(assign(RSP, Expr::bin(BinOp::Sub, reg(RSP), reg(1))));
    stmts.push(call());
    stmts.push(assign(RSP, Expr::load(reg(2), 8)));
    stmts.push(call());
    stmts.push(assign(RBX, Expr::number(7)));
    stmts.push(assign(
        RSP,
        Expr::bin(BinOp::Sub, reg(RBP), Expr::number(8)),
    ));
    stmts.extend(pop(RBX));
    stmts.extend(pop(RBP));
    stmts.push(ret());
    let changed = clobbers(&[block(0x1000, stmts)], Convention::SysV, RSP).unwrap();
    assert!(!changed.contains(RBX));
}

#[test]
fn cache_zeroing_invalidates_saved_registers_in_the_same_block() {
    let mut stmts = Vec::from(push(RBX));
    stmts.push(Stmt::machine(
        vlk_ir::ir::MachineInstruction::ArmCacheZero,
        vec![Expr::bin(BinOp::Add, reg(RSP), Expr::number(8))],
        vec![],
    ));
    stmts.extend(pop(RBX));
    stmts.push(ret());
    let changed = clobbers(&[block(0x1000, stmts)], Convention::SysV, RSP).unwrap();
    assert!(changed.contains(RBX));
}

fn atomic_add(addr: Expr) -> Stmt {
    atomic_added(addr, 1)
}

fn atomic_added(addr: Expr, amount: u64) -> Stmt {
    use vlk_ir::ir::{AtomicOp, MachineInstruction, Ordering};
    Stmt::machine(
        MachineInstruction::Atomic {
            op: AtomicOp::Add,
            width: 8,
            ordering: Ordering::SeqCst,
        },
        vec![addr, Expr::number(amount)],
        Vec::new(),
    )
}

/// Whether rbx comes back changed from `push rbx; body; pop rbx; ret`,
/// that is whether something in `body` may write the slot it is saved in.
#[test]
fn writes_that_may_reach_a_save_slot_change_the_register() {
    let called = |args: Option<Vec<Expr>>| {
        let mut called = call();
        if let Some(Call { args: values, .. }) = called.call_mut() {
            *values = args;
        }
        called
    };
    let seven = || assign(RBX, Expr::number(7));
    let frame = |offset: u64, op: BinOp| assign(RSP, Expr::bin(op, reg(RSP), Expr::number(offset)));
    let store = |addr: Expr, value: Expr| Stmt::store(addr, value, 8);
    let load_rsi = assign(6, Expr::load(reg(7), 8));
    for (name, body, changed) in [
        (
            "an atomic on other memory",
            vec![seven(), atomic_add(reg(7))],
            false,
        ),
        (
            "an atomic on the save slot",
            vec![seven(), atomic_add(reg(RSP))],
            true,
        ),
        (
            "an atomic that adds nothing to the save slot",
            vec![seven(), atomic_added(reg(RSP), 0)],
            false,
        ),
        (
            "an atomic inside the save slot",
            vec![
                seven(),
                atomic_add(Expr::bin(BinOp::Add, reg(RSP), Expr::number(4))),
            ],
            true,
        ),
        (
            "an atomic after the slot address is stored",
            vec![seven(), store(reg(7), reg(RSP)), atomic_add(reg(7))],
            true,
        ),
        (
            "an atomic after the slot address is passed on",
            vec![seven(), called(Some(vec![reg(RSP)])), atomic_add(reg(7))],
            true,
        ),
        (
            "an atomic after a call of unknown arguments",
            vec![seven(), called(None), atomic_add(reg(7))],
            false,
        ),
        (
            "an atomic after a call of unknown arguments that may get the slot address",
            vec![
                seven(),
                assign(7, reg(RSP)),
                called(None),
                atomic_add(reg(7)),
            ],
            true,
        ),
        (
            "an atomic on other memory once a local's address escaped",
            vec![
                frame(0x20, BinOp::Sub),
                called(Some(vec![Expr::bin(BinOp::Add, reg(RSP), Expr::number(8))])),
                seven(),
                atomic_add(reg(0)),
                frame(0x20, BinOp::Add),
            ],
            false,
        ),
        (
            "a byte stored at an index into a local",
            vec![
                frame(0x20, BinOp::Sub),
                assign(0, Expr::bin(BinOp::Add, reg(RSP), reg(1))),
                Stmt::store(reg(0), Expr::number(0), 1),
                seven(),
                atomic_add(reg(7)),
                frame(0x20, BinOp::Add),
            ],
            false,
        ),
        (
            "a store through the slot address kept in memory",
            vec![
                store(reg(7), reg(RSP)),
                load_rsi.clone(),
                store(reg(6), Expr::number(0)),
            ],
            true,
        ),
        (
            "an atomic through the slot address kept in memory",
            vec![store(reg(7), reg(RSP)), load_rsi, atomic_add(reg(6))],
            true,
        ),
    ] {
        let mut stmts: Vec<Stmt> = push(RBX).into();
        stmts.extend(body);
        stmts.extend(pop(RBX));
        stmts.push(ret());
        let found = clobbers(&[block(0x1000, stmts)], Convention::SysV, RSP).unwrap();
        assert_eq!(found.contains(RBX), changed, "{name}");
    }
}

#[test]
fn a_save_slot_address_held_on_one_way_into_a_join_is_still_written_through() {
    let mut entry: Vec<_> = push(RBX).into();
    entry.push(Stmt::brif(
        vlk_ir::ir::Cond::Eq,
        reg(0),
        Expr::number(0),
        0x1020,
    ));
    let mut exit = vec![Stmt::store(reg(6), Expr::number(0), 8)];
    exit.extend(pop(RBX));
    exit.push(ret());
    let blocks = vec![
        block(0x1000, entry),
        block(0x1010, vec![assign(6, reg(RSP)), Stmt::branch(0x1030)]),
        block(0x1020, vec![assign(6, reg(7)), Stmt::branch(0x1030)]),
        block(0x1030, exit),
    ];
    assert!(
        clobbers(&blocks, Convention::SysV, RSP)
            .unwrap()
            .contains(RBX)
    );
}

/// The end of an object is where the lowest save is, and a callee known to leave the register
/// alone keeps its address there.
#[test]
fn a_save_slot_address_no_code_reads_after_a_join_is_not_written_through() {
    let end = || Expr::bin(BinOp::Add, reg(RSP), Expr::number(16));
    let kept = |last: Vec<Stmt>| {
        let mut entry: Vec<_> = push(RBX).into();
        entry.extend([
            assign(RSP, Expr::bin(BinOp::Sub, reg(RSP), Expr::number(16))),
            assign(6, end()),
            Stmt::brif(vlk_ir::ir::Cond::Eq, reg(0), Expr::number(0), 0x1020),
        ]);
        let mut exit = vec![Stmt::store(reg(7), Expr::number(0), 8)];
        exit.extend(last);
        exit.push(assign(RSP, end()));
        exit.extend(pop(RBX));
        exit.push(ret());
        let blocks = vec![
            block(0x1000, entry),
            block(0x1010, vec![assign(6, reg(7)), Stmt::branch(0x1020)]),
            block(0x1020, exit),
        ];
        let changed = clobbers(&blocks, Convention::SysV, RSP).unwrap();
        !changed.contains(RBX)
    };
    assert!(kept(Vec::new()));
    assert!(kept(vec![
        assign(6, reg(7)),
        Stmt::store(reg(6), Expr::number(0), 8)
    ]));
    assert!(!kept(vec![Stmt::store(reg(6), Expr::number(0), 8)]));
    // A call may leave the register alone.
    assert!(!kept(vec![call(), Stmt::store(reg(6), Expr::number(0), 8)]));
}

#[test]
fn an_exposed_address_reaches_the_rest_of_its_object() {
    // Registers spilled above the return address, as Go spills its
    // arguments, are one object with the slot whose address a callee
    // gets: it may change them all.
    let at = |offset: u64| Expr::bin(BinOp::Add, reg(RSP), Expr::number(offset));
    let mut called = call();
    if let Some(Call { args, .. }) = called.call_mut() {
        *args = Some(vec![at(8)]);
    }
    let stmts = vec![
        Stmt::store(at(8), reg(0), 8),
        Stmt::store(at(16), reg(RBX), 8),
        called,
        assign(RBX, Expr::load(at(16), 8)),
        ret(),
    ];
    let changed = clobbers(&[block(0x1000, stmts)], Convention::SysV, RSP).unwrap();
    assert!(changed.contains(RBX));
}

#[test]
fn joined_frame_pointers_keep_atomic_aliasing_conservative() {
    use vlk_ir::ir::{AtomicOp, MachineInstruction, Ordering};

    let mut entry: Vec<_> = push(RBX).into();
    entry.push(Stmt::brif(
        vlk_ir::ir::Cond::Eq,
        reg(0),
        Expr::number(0),
        0x1020,
    ));
    let mut exit = vec![
        Stmt::store(reg(7), reg(6), 8),
        Stmt::machine(
            MachineInstruction::Atomic {
                op: AtomicOp::Add,
                width: 8,
                ordering: Ordering::SeqCst,
            },
            vec![reg(7), Expr::number(1)],
            Vec::new(),
        ),
    ];
    exit.extend(pop(RBX));
    exit.push(ret());
    let blocks = vec![
        block(0x1000, entry),
        block(0x1010, vec![assign(6, reg(RSP)), Stmt::branch(0x1030)]),
        block(
            0x1020,
            vec![assign(6, Expr::number(0)), Stmt::branch(0x1030)],
        ),
        block(0x1030, exit),
    ];
    assert!(
        clobbers(&blocks, Convention::SysV, RSP)
            .unwrap()
            .contains(RBX)
    );
}

#[test]
fn a_register_pushed_and_popped_back_is_kept() {
    let mut stmts: Vec<Stmt> = push(RBX).into();
    stmts.push(assign(RBX, Expr::number(7)));
    stmts.push(assign(0, reg(RBX)));
    stmts.extend(pop(RBX));
    stmts.push(ret());
    let changed = clobbers(&[block(0x1000, stmts)], Convention::SysV, RSP).unwrap();
    assert_eq!(changed.iter().collect::<Vec<_>>(), vec![0]);
}

#[test]
fn a_register_restored_on_one_path_only_is_changed() {
    let mut first: Vec<Stmt> = push(RBX).into();
    first.push(assign(RBX, Expr::number(7)));
    first.push(Stmt::brif(
        vlk_ir::ir::Cond::Eq,
        reg(7),
        Expr::number(0),
        0x1020,
    ));
    let mut restoring: Vec<Stmt> = pop(RBX).into();
    restoring.push(ret());
    let leaving = vec![
        assign(RSP, Expr::bin(BinOp::Add, reg(RSP), Expr::number(8))),
        ret(),
    ];
    let blocks = [
        block(0x1000, first),
        block(0x1010, restoring),
        block(0x1020, leaving),
    ];
    let changed = clobbers(&blocks, Convention::SysV, RSP).unwrap();
    assert!(changed.contains(RBX));
}

#[test]
fn a_call_changes_what_its_callee_does_and_a_save_survives_it() {
    let mut stmts: Vec<Stmt> = push(RBP).into();
    stmts.push(call());
    stmts.extend(pop(RBP));
    stmts.push(ret());
    let changed = clobbers(&[block(0x1000, stmts.clone())], Convention::SysV, RSP).unwrap();
    assert!(!changed.contains(RBP) && !changed.contains(RBX));
    assert!(changed.contains(0) && changed.contains(11));
    stmts[2] = Stmt::from(
        (Call {
            clobbers: Some([RBX].into_iter().collect()),
            ..Call::to(0x2000, Convention::SysV).with_args(vec![])
        })
        .with_results(vlk_base::target::Isa::X86_64),
    );
    let changed = clobbers(&[block(0x1000, stmts)], Convention::SysV, RSP).unwrap();
    assert_eq!(changed.iter().collect::<Vec<_>>(), vec![RBX]);
}

/// A Go function links a frame of its own to its caller's where it calls into the middle
/// of the routine that fills memory: it stores its frame pointer below the stack pointer.
#[test]
fn a_frame_pointer_stored_in_the_frame_leaves_its_save_alone() {
    let below = |depth: u64| Expr::bin(BinOp::Sub, reg(RSP), Expr::number(depth));
    let body = |stored: Vec<Stmt>, args: Vec<Expr>| {
        let mut stmts: Vec<Stmt> = push(RBP).into();
        stmts.push(assign(RBP, reg(RSP)));
        stmts.push(assign(RSP, below(0x20)));
        stmts.extend(stored);
        let mut called = call();
        if let Some(Call { args: passed, .. }) = called.call_mut() {
            *passed = Some(args);
        }
        stmts.push(called);
        stmts.push(assign(
            RSP,
            Expr::bin(BinOp::Add, reg(RSP), Expr::number(0x20)),
        ));
        stmts.extend(pop(RBP));
        stmts.push(ret());
        clobbers(&[block(0x1000, stmts)], Convention::SysV, RSP).unwrap()
    };
    let linked = vec![
        Stmt::store(below(0x10), reg(RBP), 8),
        assign(RBP, below(0x10)),
    ];
    assert!(!body(linked, vec![]).contains(RBP));
    // The callee gets the address of the slot itself.
    assert!(body(vec![], vec![reg(RBP)]).contains(RBP));
}

/// On arm64 a function of Go saves its frame pointer in the word below its frame, which its
/// callees leave alone.
#[test]
fn a_frame_pointer_saved_below_the_stack_pointer_is_kept_over_calls_of_go() {
    let (sp, frame_pointer) = (31, 29);
    let below = |depth: u64| Expr::bin(BinOp::Sub, reg(sp), Expr::number(depth));
    let changed = |convention: Convention| {
        let called = Call::to(0x2000, convention)
            .with_args(vec![])
            .with_results(vlk_base::target::Isa::AArch64);
        let stmts = vec![
            assign(sp, below(0x20)),
            Stmt::store(below(8), reg(frame_pointer), 8),
            assign(frame_pointer, below(8)),
            Stmt::from(called),
            assign(frame_pointer, Expr::load(below(8), 8)),
            assign(sp, Expr::bin(BinOp::Add, reg(sp), Expr::number(0x20))),
            ret(),
        ];
        clobbers(&[block(0x1000, stmts)], convention, sp).unwrap()
    };
    assert!(!changed(Convention::GoArm64).contains(frame_pointer));
    assert!(changed(Convention::Aapcs64).contains(frame_pointer));
}

#[test]
fn precise_callee_effects_override_stale_fallback_outputs() {
    let blocks = [block(0x1000, vec![call(), ret()])];
    let nothing = |_| Some(Some(Registers::default()));
    let mut indifferent = Indifferent::default();
    let changed =
        clobbers_knowing(&blocks, Convention::SysV, RSP, &nothing, &mut indifferent).unwrap();
    assert_eq!(changed, Registers::default());
}

#[test]
fn named_outputs_do_not_hide_physical_callee_effects() {
    let mut called = call();
    let Some(Call {
        outputs, clobbers, ..
    }) = called.call_mut()
    else {
        unreachable!()
    };
    *clobbers = Some([2].into_iter().collect());
    *outputs = vec![vlk_ir::ir::CallOutput {
        register: 2,
        dest: RegRef::new(vlk_ir::ir::VARIABLE_BASE, 64),
    }];
    let changed =
        super::clobbers(&[block(0x1000, vec![called, ret()])], Convention::SysV, RSP).unwrap();
    assert_eq!(changed.iter().collect::<Vec<_>>(), vec![2]);
}

#[test]
fn preserved_output_destinations_use_one_pre_call_snapshot() {
    let mut called = call();
    let Some(Call {
        outputs, clobbers, ..
    }) = called.call_mut()
    else {
        unreachable!()
    };
    *clobbers = Some(Registers::default());
    *outputs = vec![
        vlk_ir::ir::CallOutput {
            register: 0,
            dest: RegRef::new(2, 64),
        },
        vlk_ir::ir::CallOutput {
            register: 2,
            dest: RegRef::new(0, 64),
        },
    ];
    let changed =
        super::clobbers(&[block(0x1000, vec![called, ret()])], Convention::SysV, RSP).unwrap();
    assert_eq!(changed.iter().collect::<Vec<_>>(), vec![0, 2]);
}

#[test]
fn an_unknown_way_out_leaves_the_registers_unknown() {
    let blocks = [block(0x1000, vec![Stmt::jump(reg(0))])];
    assert_eq!(clobbers(&blocks, Convention::SysV, RSP), None);
    let blocks = [block(
        0x1000,
        push(RBX).into_iter().chain([ret()]).collect(),
    )];
    assert_eq!(clobbers(&blocks, Convention::SysV, RSP), None);
}

#[test]
fn a_tagged_frame_address_handed_out_reaches_only_its_aligned_block() {
    // push rbx; rsp -= 0x18; rax = rsp | (rdi & tag); rax += delta;
    // [0x5000] = rax; f(); rsp += 0x18; pop rbx; ret
    // The stack pointer enters 8 past a multiple of 16, so the address
    // rsp holds, 0x20 below it, is a multiple of 8 alone.
    let body = |tag: u64, delta: u64| {
        let mut stmts: Vec<Stmt> = push(RBX).into();
        stmts.push(assign(
            RSP,
            Expr::bin(BinOp::Sub, reg(RSP), Expr::number(0x18)),
        ));
        stmts.push(assign(2, Expr::bin(BinOp::And, reg(7), Expr::number(tag))));
        stmts.push(assign(0, Expr::bin(BinOp::Or, reg(RSP), reg(2))));
        stmts.push(assign(
            0,
            Expr::bin(BinOp::Add, reg(0), Expr::number(delta)),
        ));
        stmts.push(Stmt::store(Expr::number(0x5000), reg(0), 8));
        stmts.push(call());
        stmts.push(assign(
            RSP,
            Expr::bin(BinOp::Add, reg(RSP), Expr::number(0x18)),
        ));
        stmts.extend(pop(RBX));
        stmts.push(ret());
        clobbers(&[block(0x1000, stmts)], Convention::SysV, RSP)
    };
    assert!(!body(0x7, 0).unwrap().contains(RBX));
    assert!(!body(0x3, 4).unwrap().contains(RBX));
    // A tag or an offset past the alignment may reach the save: whether the
    // saved register comes back is then not known.
    assert_eq!(body(0xf, 0), None);
    assert_eq!(body(0x7, 1), None);
}

#[test]
fn an_address_stepping_down_from_below_a_save_never_reaches_it() {
    // push rbp; rbp = rsp; rsp -= 0x80; r8 = rbp + start;
    // loop: [r8 - 1] = 0 (one byte); r8 -= 1; if rax != 0 goto loop;
    // f(r8); rsp += 0x80; pop rbp; ret
    let body = |start: u64| {
        let mut entry: Vec<Stmt> = push(RBP).into();
        entry.push(assign(RBP, reg(RSP)));
        entry.push(assign(
            RSP,
            Expr::bin(BinOp::Sub, reg(RSP), Expr::number(0x80)),
        ));
        entry.push(assign(
            8,
            Expr::bin(BinOp::Add, reg(RBP), Expr::number(start)),
        ));
        let step = vec![
            Stmt::store(
                Expr::bin(BinOp::Add, reg(8), Expr::number(u64::MAX)),
                Expr::number(0),
                1,
            ),
            assign(8, Expr::bin(BinOp::Sub, reg(8), Expr::number(1))),
            Stmt::brif(vlk_ir::ir::Cond::Ne, reg(0), Expr::number(0), 0x1010),
        ];
        let mut called = call();
        if let Some(Call { args, .. }) = called.call_mut() {
            *args = Some(vec![reg(8)]);
        }
        let mut exit = vec![
            called,
            assign(RSP, Expr::bin(BinOp::Add, reg(RSP), Expr::number(0x80))),
        ];
        exit.extend(pop(RBP));
        exit.push(ret());
        let blocks = [
            block(0x1000, entry),
            block(0x1010, step),
            block(0x1020, exit),
        ];
        clobbers(&blocks, Convention::SysV, RSP).unwrap()
    };
    // From the saved frame pointer's own address, the bytes go below it.
    assert!(!body(0).contains(RBP));
    // From the return address down, the first byte is the save's.
    assert!(body(8).contains(RBP));
}

#[test]
fn a_vector_register_past_the_first_ones_is_changed_where_a_way_writes_it() {
    use vlk_arch::arch::powerpc::{SP, V0};
    // v2, where the ELF v2 ABI returns a vector.
    let (first, second) = (V0 + 4, V0 + 5);
    let changed = |stmts: Vec<Stmt>| {
        let blocks = [
            block(
                0x1000,
                vec![Stmt::brif(
                    vlk_ir::ir::Cond::Eq,
                    reg(0),
                    Expr::number(0),
                    0x1020,
                )],
            ),
            block(0x1010, stmts),
            block(0x1020, vec![ret()]),
        ];
        clobbers(&blocks, Convention::Elfv2, SP)
            .unwrap()
            .iter()
            .collect::<Vec<_>>()
    };
    let swapped = vec![assign(first, reg(second)), assign(second, Expr::number(0))];
    assert_eq!(changed(swapped), [first, second]);
    // v20, saved in the frame, is what it was once loaded back.
    let kept = V0 + 40;
    let slot = Expr::bin(BinOp::Add, reg(SP), Expr::number((-16i64) as u64));
    let load = Expr::load(slot.clone(), 8);
    let restored = vec![
        Stmt::store(slot, reg(kept), 8),
        assign(kept, Expr::number(0)),
        assign(kept, load),
    ];
    assert_eq!(changed(restored), Vec::<RegisterIndex>::new());
}

#[test]
fn a_function_of_go_that_sets_the_goroutine_says_so() {
    for (convention, sp) in [(Convention::GoAmd64, 4), (Convention::GoArm64, 31)] {
        let goroutine = convention.goroutine().unwrap();
        let blocks = [block(0x1000, vec![assign(goroutine, reg(0)), ret()])];
        let changed = clobbers(&blocks, convention, sp).unwrap();
        assert!(changed.contains(goroutine), "{convention:?}");
    }
}

#[test]
fn go_code_that_reloads_the_goroutine_keeps_it() {
    use vlk_arch::arch::x86::FS_BASE;
    let slot = Expr::bin(BinOp::Add, reg(FS_BASE), Expr::number((-8i64) as u64));
    let blocks = [block(
        0x1000,
        vec![
            assign(14, Expr::number(0)),
            assign(14, Expr::load(slot, 8)),
            ret(),
        ],
    )];
    let changed = clobbers(&blocks, Convention::GoAmd64, 4).unwrap();
    assert!(!changed.contains(14));
}

#[test]
fn a_function_that_puts_another_goroutine_in_the_slot_changes_the_register() {
    use vlk_arch::arch::x86::FS_BASE;
    let slot = || Expr::bin(BinOp::Add, reg(FS_BASE), Expr::number((-8i64) as u64));
    let changes = |convention, stmts| {
        clobbers(&[block(0x1000, stmts)], convention, 4)
            .unwrap()
            .contains(14)
    };
    let set = vec![Stmt::store(slot(), reg(0), 8), ret()];
    assert!(changes(Convention::GoAbi0, set));
    let put_back = vec![
        assign(3, Expr::load(slot(), 8)),
        Stmt::store(slot(), reg(0), 8),
        Stmt::store(slot(), reg(3), 8),
        ret(),
    ];
    assert!(!changes(Convention::GoAbi0, put_back));
    let scratch = vec![assign(14, Expr::number(0)), ret()];
    assert!(!changes(Convention::GoAbi0, scratch));

    let caller = [block(
        0x1000,
        vec![call(), assign(14, Expr::load(slot(), 8)), ret()],
    )];
    let callee = |_| Some(Some([14].into_iter().collect()));
    let changed = clobbers_knowing(
        &caller,
        Convention::GoAmd64,
        4,
        &callee,
        &mut Indifferent::default(),
    )
    .unwrap();
    assert!(changed.contains(14));
}

#[test]
fn a_callee_that_changes_what_held_nothing_known_tells_nothing() {
    let callee = |changed: &[RegisterIndex]| {
        let changed: Registers = changed.iter().copied().collect();
        let known = move |_| Some(Some(changed));
        let blocks = [block(
            0x1000,
            vec![assign(RCX, Expr::load(reg(RDI), 8)), call(), ret()],
        )];
        let mut indifferent = Indifferent::default();
        let found =
            clobbers_knowing(&blocks, Convention::SysV, RSP, &known, &mut indifferent).unwrap();
        (found, indifferent)
    };
    let (before, indifferent) = callee(&[]);
    let target = call().call().unwrap().target.unwrap();
    assert!(indifferent[&target].contains(RCX));
    assert!(!indifferent[&target].contains(RDX));
    assert_eq!(callee(&[RCX]).0, before);
    assert_ne!(callee(&[RDX]).0, before);
}

#[test]
fn a_store_at_an_index_of_few_bits_set_in_an_aligned_address_keeps_the_saves_past_it() {
    // push rbx; rsp -= 0x18; [rsp | (rdi & mask) << 1] = si; rsp += 0x18; pop rbx; ret
    let body = |mask: u64| {
        let index = Expr::bin(BinOp::And, reg(7), Expr::number(mask));
        let index = Expr::bin(BinOp::Shl, index, Expr::number(1));
        let mut stmts: Vec<Stmt> = push(RBX).into();
        stmts.extend([
            assign(RSP, Expr::bin(BinOp::Sub, reg(RSP), Expr::number(0x18))),
            assign(0, Expr::bin(BinOp::Or, reg(RSP), index)),
            Stmt::store(reg(0), Expr::reg(6, 16), 2),
            assign(RSP, Expr::bin(BinOp::Add, reg(RSP), Expr::number(0x18))),
        ]);
        stmts.extend(pop(RBX));
        stmts.push(ret());
        clobbers(&[block(0x1000, stmts)], Convention::SysV, RSP)
    };
    assert!(!body(3).unwrap().contains(RBX));
    assert!(body(7).is_none_or(|changed| changed.contains(RBX)));
}
