use super::*;
use vlk_ir::ir::{Cond, fallback_call_outputs};
use vlk_types::types::{CallKind, Convention};

/// The x86-64 stack pointer, rbx, rax and rdi.
const SP: u16 = 4;
const RBX: u16 = 3;
const RAX: u16 = 0;
const RDI: u16 = 7;

fn call(convention: Convention, args: Option<Vec<Expr>>) -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x9000),
            args,
            outputs: fallback_call_outputs(convention, vlk_base::target::Isa::X86_64, None),
            ..Call::new(CallKind::Invoke, convention)
        }),
    }
}

/// Arguments of unknown type, none of them read from the stack.
fn values(count: usize) -> Option<Vec<Expr>> {
    Some(vec![Expr::number(0); count])
}

fn sp_plus(offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(offset as u64))
}

fn sp_minus(offset: u64) -> Expr {
    Expr::bin(BinOp::Sub, Expr::reg(SP, 64), Expr::number(offset))
}

fn load(addr: Expr, width: u8) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width,
        signed: false,
    }
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::assign(RegRef { index, width: 64 }, value)
}

fn store(addr: Expr, value: Expr) -> Stmt {
    Stmt::store(addr, value, 8)
}

fn ret() -> Stmt {
    Stmt::ret(Expr::number(0))
}

fn block(start: u64, stmts: Vec<Stmt>) -> Block {
    Block { start, stmts }
}

#[test]
fn stack_offsets_follow_constant_moves_and_copies_until_written() {
    let call = call(Convention::SysV, values(0));
    for (row, blocks, expected) in [
        (
            "push and pop",
            vec![block(
                0,
                vec![
                    assign(SP, sp_minus(8)),
                    store(Expr::reg(SP, 64), Expr::number(1)),
                    assign(SP, sp_plus(8)),
                    ret(),
                ],
            )],
            Some(vec![vec![Some(0), Some(-8), Some(-8), Some(0)]]),
        ),
        // rbx keeps its distance across a store and a call, which by the
        // System V ABI preserves rbx.
        (
            "restored from a callee-saved copy",
            vec![block(
                0,
                vec![
                    assign(RBX, sp_minus(16)),
                    store(Expr::reg(RBX, 64), Expr::number(1)),
                    call.clone(),
                    assign(
                        SP,
                        Expr::bin(BinOp::Add, Expr::reg(RBX, 64), Expr::number(16)),
                    ),
                    ret(),
                ],
            )],
            Some(vec![vec![Some(0); 5]]),
        ),
        // rax is a call's result, so its distance is gone after the call.
        (
            "restored from a caller-saved copy",
            vec![block(
                0,
                vec![
                    assign(RAX, Expr::reg(SP, 64)),
                    call,
                    assign(SP, Expr::reg(RAX, 64)),
                    ret(),
                ],
            )],
            None,
        ),
        (
            "set from memory",
            vec![block(
                0,
                vec![assign(SP, load(Expr::reg(SP, 64), 8)), ret()],
            )],
            None,
        ),
        (
            "different on two edges",
            vec![
                block(
                    0,
                    vec![Stmt::brif(Cond::Eq, Expr::reg(RAX, 64), Expr::number(0), 2)],
                ),
                block(1, vec![assign(SP, sp_minus(8))]),
                block(2, vec![ret()]),
            ],
            None,
        ),
        (
            "unreachable block",
            vec![
                block(0, vec![Stmt::branch(2)]),
                block(1, vec![assign(SP, load(Expr::number(0), 8))]),
                block(2, vec![ret()]),
            ],
            Some(vec![vec![Some(0)], vec![None], vec![Some(0)]]),
        ),
    ] {
        assert_eq!(stack_offsets(&blocks, SP, &[]), expected, "{row}");
    }
}

#[test]
fn stack_offsets_enter_a_landing_pad_with_the_arguments_pushed_for_the_call_taken_off() {
    let invoke = |at: u64, pushed_args: u64| {
        let mut invoke = call(Convention::SysV, values(0));
        if let Stmt {
            at: call_at,
            kind:
                StmtKind::Call(Call {
                    pushed_args: pushed,
                    stack_depth: 0,
                    argument_bytes: None,
                    undecided: false,
                    ..
                }),
        } = &mut invoke
        {
            *call_at = Some(at);
            *pushed = pushed_args;
        }
        invoke
    };
    // sub rsp, 0x20; call f; push; push; call g; add rsp, 0x10; ret, both calls
    // unwinding into the pad at 0x40.
    let blocks = |pushed_args: u64| {
        vec![
            block(
                0,
                vec![
                    assign(SP, sp_minus(0x20)),
                    invoke(0x4, 0),
                    assign(SP, sp_minus(8)),
                    assign(SP, sp_minus(8)),
                    invoke(0xb, pushed_args),
                    assign(SP, sp_plus(0x10)),
                    ret(),
                ],
            ),
            block(0x40, vec![ret()]),
        ]
    };
    let pads = [(0x40, vec![(0x4, 0x10)])];
    let pad_entry = |pushed_args: u64, pads: &[(u64, Vec<(u64, u64)>)]| {
        stack_offsets(&blocks(pushed_args), SP, pads).map(|offsets| offsets[1].clone())
    };
    assert_eq!(pad_entry(0x10, &pads), Some(vec![Some(-0x20)]));
    // The calls bring the pad the stack pointer at two places.
    assert_eq!(pad_entry(0, &pads), None);
    // A call outside the pad's code ranges does not unwind into it.
    assert_eq!(
        pad_entry(0, &[(0x40, vec![(0x4, 0x8)])]),
        Some(vec![Some(-0x20)])
    );
    assert_eq!(pad_entry(0x10, &[]), Some(vec![None]));
}

fn entry(narrow: bool) -> FrameAddresses {
    FrameAddresses {
        bases: FrameBases::from([(SP, 0)]),
        others: BTreeSet::new(),
        escaped: false,
        narrow,
    }
}

#[test]
fn frame_addresses_escape_only_through_memory_callees_and_machine_code() {
    let call_with = |args| call(Convention::SysV, Some(args));
    for (row, stmts, escaped) in [
        (
            "a store into the frame",
            vec![store(sp_minus(8), Expr::number(1))],
            false,
        ),
        (
            "a frame address stored",
            vec![store(Expr::reg(RAX, 64), sp_minus(8))],
            true,
        ),
        (
            "a frame address computed into a register",
            vec![assign(RDI, sp_minus(16))],
            false,
        ),
        (
            "a frame address passed",
            vec![
                assign(RDI, sp_minus(16)),
                call_with(vec![Expr::reg(RDI, 64)]),
            ],
            true,
        ),
        (
            "a value passed",
            vec![call_with(vec![Expr::number(7)])],
            false,
        ),
        (
            "a frame address left in an argument register",
            vec![assign(RDI, sp_minus(16)), call_with(Vec::new())],
            false,
        ),
    ] {
        let mut state = entry(false);
        for stmt in &stmts {
            assert_eq!(state.step(stmt, SP), Some(()), "{row}");
        }
        assert_eq!(state.escaped, escaped, "{row}");
    }
}

#[test]
fn frame_addresses_track_values_loaded_after_an_escape_and_registers_a_call_writes() {
    let mut state = entry(false);
    let value = load(Expr::reg(RAX, 64), 8);
    assert!(state.outside(&value));
    state
        .step(&store(Expr::reg(RAX, 64), sp_minus(8)), SP)
        .unwrap();
    assert!(!state.outside(&value));
    state.step(&call(Convention::SysV, values(0)), SP).unwrap();
    assert!(
        state.others.contains(&RAX),
        "a callee may return a frame address"
    );
    assert!(!state.others.contains(&RBX), "rbx is preserved");
    assert_eq!(state.step(&assign(SP, Expr::reg(RAX, 64)), SP), None);
}

#[test]
fn narrow_frame_addresses_are_read_at_32_bits_or_masked() {
    let masked = Expr::bin(BinOp::And, sp_minus(8), Expr::number(0xffff_ffff));
    for (row, value, narrow, expected) in [
        ("wide base", sp_minus(8), false, Some(-8)),
        ("32-bit read of the base", Expr::reg(SP, 32), true, Some(0)),
        (
            "32-bit read on a 64-bit machine",
            Expr::reg(SP, 32),
            false,
            None,
        ),
        ("masked address", masked.clone(), true, Some(-8)),
        ("masked address on a 64-bit machine", masked, false, None),
    ] {
        assert_eq!(entry(narrow).offset(&value), expected, "{row}");
    }
}

#[test]
fn frame_addresses_drop_a_base_two_edges_bring_at_different_offsets() {
    let blocks = vec![
        block(
            0,
            vec![
                assign(RBX, sp_minus(8)),
                assign(RDI, sp_minus(24)),
                Stmt::brif(Cond::Eq, Expr::reg(RAX, 64), Expr::number(0), 2),
            ],
        ),
        block(1, vec![assign(RBX, sp_minus(16))]),
        block(2, vec![ret()]),
    ];
    let entries = frame_addresses(&blocks, SP, false).expect("followed");
    let join = &entries[2];
    assert_eq!(join.bases.get(&RDI), Some(&-24));
    assert_eq!(join.bases.get(&RBX), None);
    assert!(join.others.contains(&RBX));
    assert!(!join.escaped);
    let moved = vec![block(
        0,
        vec![assign(SP, load(Expr::reg(SP, 64), 8)), ret()],
    )];
    assert_eq!(frame_addresses(&moved, SP, false), None);
}

#[test]
fn a_frame_of_32_bit_addresses_is_kept_where_they_are_followed_at_32_bits() {
    let esp = || Expr::reg(SP, 32);
    let slot = || Expr::bin(BinOp::Add, esp(), Expr::number(4));
    let blocks = [Block {
        start: 0,
        stmts: vec![
            Stmt::assign(
                RegRef {
                    index: SP,
                    width: 32,
                },
                Expr::bin(BinOp::Sub, esp(), Expr::number(8)),
            ),
            Stmt::store(slot(), Expr::reg(0, 32), 4),
            Stmt::ret(Expr::Load {
                addr: Box::new(slot()),
                width: 4,
                signed: false,
            }),
        ],
    }];
    assert!(frame_kept(&blocks, SP, true));
    // Read as 64-bit addresses, the stack pointer set at 32 bits is no longer followed.
    assert!(!frame_kept(&blocks, SP, false));
    let mut handed_on = blocks;
    handed_on[0].stmts[1] = Stmt::store(Expr::number(0x1000), slot(), 4);
    assert!(!frame_kept(&handed_on, SP, true));
}
