use super::*;
use vlk_ir::ir::{Cond, Trap, fallback_call_outputs};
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
        slots: BTreeSet::new(),
        clear: BTreeMap::new(),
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
            "a frame address kept in the frame",
            vec![
                assign(SP, sp_minus(16)),
                store(Expr::reg(SP, 64), Expr::reg(SP, 64)),
                assign(RBX, Expr::load(Expr::reg(SP, 64), 8)),
                call_with(vec![Expr::number(7)]),
            ],
            false,
        ),
        (
            "one read back and passed",
            vec![
                assign(SP, sp_minus(16)),
                store(Expr::reg(SP, 64), Expr::reg(SP, 64)),
                assign(RBX, Expr::load(Expr::reg(SP, 64), 8)),
                call_with(vec![Expr::reg(RBX, 64)]),
            ],
            true,
        ),
        (
            "one kept where the caller sees it",
            vec![store(Expr::reg(SP, 64), sp_minus(16))],
            true,
        ),
        (
            "one kept where a callee may take arguments",
            vec![
                assign(SP, sp_minus(16)),
                store(Expr::reg(SP, 64), Expr::reg(SP, 64)),
                call(Convention::SysV, None),
            ],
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
fn a_slot_holds_no_frame_address_from_a_store_of_another_value_to_a_write_that_may_reach_it() {
    let handed = || {
        vec![
            assign(SP, sp_minus(64)),
            call(Convention::SysV, Some(vec![sp_plus(8)])),
        ]
    };
    let kept = || store(sp_plus(32), Expr::reg(12, 64));
    let outside = |after: Vec<Stmt>, read: Expr| {
        let mut state = entry(false);
        for stmt in handed().iter().chain(&after) {
            state.step(stmt, SP).unwrap();
        }
        state.outside(&read)
    };
    let read = || load(sp_plus(32), 8);
    assert!(!outside(vec![], read()), "a callee may have stored one");
    assert!(outside(vec![kept()], read()));
    assert!(outside(vec![kept()], load(sp_plus(36), 4)));
    assert!(!outside(vec![kept()], load(sp_plus(36), 8)));
    // A store elsewhere leaves it, also one through an address that is not of the frame.
    assert!(outside(
        vec![kept(), store(sp_plus(24), sp_plus(8))],
        read()
    ));
    assert!(outside(
        vec![kept(), store(Expr::reg(12, 64), sp_plus(8))],
        read()
    ));
    for (row, written) in [
        ("a frame address over it", store(sp_plus(32), sp_plus(8))),
        ("one over a part of it", store(sp_plus(28), sp_plus(8))),
        (
            "a store that may reach it",
            store(Expr::reg(RAX, 64), sp_plus(8)),
        ),
        ("a callee", call(Convention::SysV, values(0))),
    ] {
        assert!(!outside(vec![kept(), written], read()), "{row}");
    }
    // The caller may write its own part of the stack.
    let above = || store(sp_plus(64), Expr::reg(12, 64));
    assert!(!outside(vec![above()], load(sp_plus(64), 8)));
    // Where two ways meet, both have to leave it so.
    let after = |stmts: &[Stmt]| {
        let mut state = entry(false);
        for stmt in handed().iter().chain(stmts) {
            state.step(stmt, SP).unwrap();
        }
        state
    };
    let (with, without) = (after(&[kept()]), after(&[]));
    assert!(with.join(&with).outside(&read()));
    assert!(!with.join(&without).outside(&read()));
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
fn a_frame_is_followed_up_to_where_the_stack_pointer_is_lost() {
    let tested = |target| Stmt::brif(Cond::Eq, Expr::reg(RAX, 64), Expr::number(0), target);
    let mut blocks = vec![
        block(0, vec![tested(2)]),
        block(1, vec![assign(SP, sp_minus(16))]),
        block(2, vec![tested(4)]),
        block(3, vec![ret()]),
        block(4, vec![ret()]),
    ];
    let known = |blocks: &[Block]| -> Vec<bool> {
        let entries = partly_followed(blocks, SP, false, &[]).expect("no way leads anywhere");
        entries.iter().map(Option::is_some).collect()
    };
    // Two ways bring the stack pointer to block 2 at different places.
    assert_eq!(known(&blocks), [true, true, false, false, false]);
    assert_eq!(
        stack_entries(&blocks, SP, &[]),
        [Some(0), Some(0), None, None, None]
    );
    blocks[1] = block(1, vec![ret()]);
    assert_eq!(known(&blocks), [true; 5]);
    // No way enters block 3, which goes on into block 4.
    blocks[2] = block(2, vec![Stmt::branch(4)]);
    blocks[3] = block(3, vec![assign(RDI, Expr::number(1))]);
    assert_eq!(known(&blocks), [true, true, true, false, false]);
    assert_eq!(frame_addresses(&blocks, SP, false), None);
    blocks[3] = block(3, vec![StmtKind::Trap(Trap::Other).into()]);
    assert_eq!(known(&blocks), [true; 5]);
    // The two ways meet at a return.
    let meeting = |value: Expr| {
        let blocks = [
            block(0, vec![tested(2)]),
            block(1, vec![assign(SP, sp_minus(16))]),
            block(2, vec![Stmt::ret(value)]),
        ];
        assert_eq!(known(&blocks), [true, true, false]);
        frame_addresses(&blocks, SP, false).is_some()
    };
    assert!(meeting(Expr::number(0)));
    assert!(!meeting(sp_minus(16)));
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

struct Random(u64);

impl Random {
    fn below(&mut self, bound: u64) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 32) % bound
    }

    fn register(&mut self) -> u16 {
        [SP, SP, RBX, RAX, RDI, 1, 2][self.below(7) as usize]
    }

    fn address(&mut self) -> Expr {
        let base = Expr::reg(self.register(), 64);
        Expr::bin(BinOp::Add, base, Expr::number(8 * self.below(8)))
    }

    fn statement(&mut self, narrow: bool) -> Stmt {
        let low = |value: Expr| {
            if narrow {
                Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff))
            } else {
                value
            }
        };
        let dest = [RBX, RAX, RDI, 1, 2][self.below(5) as usize];
        match self.below(9) {
            0 | 1 => assign(SP, low(sp_plus(8 * self.below(9) as i64 - 32))),
            2 | 3 => assign(dest, low(self.address())),
            4 => assign(dest, load(self.address(), 8)),
            5 => {
                let op = [BinOp::Add, BinOp::Xor, BinOp::And][self.below(3) as usize];
                let (left, right) = (self.register(), self.register());
                assign(
                    dest,
                    Expr::bin(op, Expr::reg(left, 64), Expr::reg(right, 64)),
                )
            }
            6 | 7 => store(self.address(), Expr::reg(self.register(), 64)),
            _ => call(Convention::SysV, Some(vec![Expr::reg(self.register(), 64)])),
        }
    }
}

/// Runs functions of random statements up to each statement and compares what the
/// registers and memory hold there with what the analysis states.
#[test]
fn a_run_finds_the_frame_where_the_analysis_places_it() {
    const REACHED: u16 = 500;
    let mut random = Random(0x0f4a_3e5e_ed12_3456);
    let (mut offsets, mut bases, mut escapes) = (0, 0, 0);
    for round in 0..3_000u64 {
        let narrow = round % 2 == 1;
        let isa = if narrow {
            vlk_base::target::Isa::I386
        } else {
            vlk_base::target::Isa::X86_64
        };
        let entry = vlk_eval::eval::entry_stack(isa);
        let in_frame = |value: u64| value.abs_diff(entry) < 0x1000;
        let last = 4;
        let blocks: Vec<Block> = (0..=last)
            .map(|index| {
                let mut stmts: Vec<Stmt> = (0..1 + random.below(4))
                    .map(|_| random.statement(narrow))
                    .collect();
                if index == last {
                    stmts.push(ret());
                } else if random.below(2) == 0 {
                    let target = index + 1 + random.below(last - index);
                    let tested = Expr::reg(100 + index as u16, 64);
                    stmts.push(Stmt::brif(Cond::Eq, tested, Expr::number(0), target));
                }
                block(index, stmts)
            })
            .collect();
        let placed = stack_offsets(&blocks, SP, &[]);
        let addresses = frame_addresses(&blocks, SP, narrow);
        if placed.is_none() && addresses.is_none() {
            continue;
        }
        let mut registers = Vec::new();
        for register in [RBX, RAX, RDI, 1, 2] {
            registers.push((register, 0x10_0000 * (1 + random.below(0x100)) + 0x8000));
        }
        registers.extend((0..last as u16).map(|index| (100 + index, random.below(2))));
        let setup = vlk_eval::eval::Setup {
            convention: vlk_eval::eval::Convention {
                arguments: Convention::SysV.arguments(),
                clobbered: Convention::SysV.clobbered(),
            },
            registers: &registers,
            seed: random.below(u64::MAX),
            ..Default::default()
        };
        for at in 0..blocks.len() {
            let mut state = addresses.as_ref().map(|entries| entries[at].clone());
            for position in 0..blocks[at].stmts.len() {
                let mut cut = blocks.clone();
                cut[at].stmts.truncate(position);
                cut[at]
                    .stmts
                    .extend([assign(REACHED, Expr::number(1)), ret()]);
                let mut ir = vlk_ir::ir::FunctionIr::single_block(isa, Vec::new());
                ir.code.blocks = cut;
                let (held, memory) =
                    vlk_eval::eval::state_after(&ir, &setup).expect("the statements run");
                if held.get(&REACHED) == Some(&1) {
                    if let Some(placed) = &placed {
                        let offset = placed[at][position].expect("a block a run enters");
                        assert_eq!(held[&SP], entry.wrapping_add_signed(offset), "{blocks:#?}");
                        offsets += 1;
                    }
                    if let Some(state) = &state {
                        for register in [SP, RBX, RAX, RDI, 1, 2] {
                            let value = held[&register];
                            if let Some(offset) = state.bases.get(&register) {
                                assert_eq!(value, entry.wrapping_add_signed(*offset));
                                bases += 1;
                            } else {
                                assert!(
                                    !in_frame(value) || state.others.contains(&register),
                                    "r{register} at {at}, {position} of {blocks:#?}"
                                );
                            }
                        }
                        let mut stored = memory.keys().copied().filter(|&start| {
                            let bytes: Option<Vec<u8>> = (0..8)
                                .map(|at| memory.get(&start.wrapping_add(at)).copied())
                                .collect();
                            bytes.is_some_and(|bytes| {
                                in_frame(u64::from_le_bytes(bytes.try_into().expect("8 bytes")))
                            })
                        });
                        let followed = |start: u64| {
                            state.escaped
                                || state.slots.contains(&(start.wrapping_sub(entry) as i64))
                        };
                        escapes += usize::from(stored.clone().next().is_some());
                        assert!(stored.all(followed), "{at}, {position} of {blocks:#?}");
                    }
                }
                if let Some(state) = &mut state {
                    state
                        .step(&blocks[at].stmts[position], SP)
                        .expect("a followed statement");
                }
            }
        }
    }
    assert!(
        offsets > 1_000 && bases > 1_000 && escapes > 100,
        "{offsets} {bases} {escapes}"
    );
}
