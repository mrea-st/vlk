use super::{drop_dead_frame_stores, elide_callee_saves};
use crate::passes::dce::dce;
use crate::passes::frame_slots::{name_addresses, settle};
use crate::testing::assign;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Block, Call, Cond, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_types::types::Convention;

const RSP: u16 = 4;
const RBP: u16 = 5;

#[test]
fn stores_crossing_abi_spill_bounds_remain() {
    use vlk_types::types::Convention;

    for (isa, convention, spills, start, end) in [
        (Isa::X86_64, Convention::Win64, None, 8_i64, 40_i64),
        (Isa::X86_64, Convention::GoAmd64, Some((24, 40)), 24, 40),
        (Isa::AArch64, Convention::Aapcs64, Some((24, 40)), 24, 40),
    ] {
        let sp = vlk_arch::arch::stack_pointer(isa);
        for (offset, bits) in [(start - 1, 64), (end - 1, 64), (start, 32)] {
            let mut ir = FunctionIr::single_block(
                isa,
                vec![
                    Stmt::store(
                        Expr::bin(BinOp::Add, Expr::reg(sp, bits), Expr::number(offset as u64)),
                        Expr::number(42),
                        2,
                    ),
                    Stmt::ret(Expr::number(0)),
                ],
            );
            ir.declaration.convention = convention;
            ir.frame.stack_spills = spills;
            assert!(!crate::passes::memory::private_slot(
                end,
                0,
                crate::passes::memory::spill_range(&ir)
            ));
            assert!(!crate::passes::memory::private_slot(0, 0, None));
            drop_dead_frame_stores(&mut ir);
            crate::passes::memory::forward_stored_values(&mut ir);
            assert_eq!(
                ir.code.blocks[0].stmts.len(),
                2,
                "{convention:?}/{offset}/{bits}: {}",
                ir.render()
            );
            ir.code.blocks[0].stmts.insert(
                0,
                assign(
                    sp,
                    Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(64)),
                ),
            );
            drop_dead_frame_stores(&mut ir);
            crate::passes::memory::forward_stored_values(&mut ir);
            assert_eq!(ir.code.blocks[0].stmts.len(), 3, "{}", ir.render());
        }
    }
}

#[test]
fn abi_spills_are_private_but_stack_outputs_remain() {
    use vlk_types::types::Convention;

    for (isa, convention, spills, spill, output) in [
        (Isa::X86_64, Convention::Win64, None, 8, 40),
        (Isa::X86_64, Convention::GoAmd64, Some((24, 40)), 24, 8),
        (Isa::AArch64, Convention::Aapcs64, Some((24, 40)), 24, 8),
        (Isa::X86_64, Convention::SysV, None, -8, 8),
        (Isa::I386, Convention::Cdecl, None, -8, 4),
        (Isa::I386, Convention::Stdcall, None, -8, 4),
        (Isa::Arm32, Convention::Aapcs32, None, -8, 0),
    ] {
        let sp = vlk_arch::arch::stack_pointer(isa);
        for width in [1, 2, 4, 8] {
            let address =
                |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
            for read in [false, true] {
                let mut ir = FunctionIr::single_block(
                    isa,
                    vec![
                        Stmt::store(address(spill), Expr::number(42), width),
                        Stmt::store(address(output), Expr::number(17), width),
                        Stmt::ret(if read {
                            Expr::Load {
                                addr: Box::new(address(spill)),
                                width,
                                signed: false,
                            }
                        } else {
                            Expr::number(0)
                        }),
                    ],
                );
                ir.declaration.convention = convention;
                ir.frame.stack_spills = spills;
                drop_dead_frame_stores(&mut ir);
                assert_eq!(
                    ir.code.blocks[0].stmts.len(),
                    if read { 3 } else { 2 },
                    "{convention:?}/{width}: {}",
                    ir.render()
                );
                assert!(ir.code.blocks[0].stmts.iter().any(
                    |stmt| matches!(&stmt.kind, StmtKind::Store { addr, .. } if *addr == address(output))
                ));
            }
        }
    }
}

#[test]
fn unread_stores_outside_the_private_frame_remain() {
    for isa in [Isa::X86_64, Isa::I386, Isa::AArch64, Isa::Arm32] {
        let sp = vlk_arch::arch::stack_pointer(isa);
        for width in [1, 2, 4, 8] {
            for offset in [-8_i64, -1, 0, 8, i64::MAX] {
                let addr = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
                let mut ir = FunctionIr::single_block(
                    isa,
                    vec![
                        Stmt::store(addr, Expr::number(42), width),
                        Stmt::ret(Expr::number(0)),
                    ],
                );
                drop_dead_frame_stores(&mut ir);
                // An address of a 32-bit target wraps at its width.
                let place = if vlk_arch::arch::pointer_bytes(isa) == 4 {
                    i64::from(offset as i32)
                } else {
                    offset
                };
                let private = place
                    .checked_add(i64::from(width))
                    .is_some_and(|end| end <= 0);
                assert_eq!(
                    ir.code.blocks[0].stmts.len(),
                    if private { 1 } else { 2 },
                    "{isa:?}/{width}/{offset}: {}",
                    ir.render()
                );
            }
        }
    }
}

fn adjust(delta: i64) -> Stmt {
    assign(
        RSP,
        Expr::bin(BinOp::Add, Expr::reg(RSP, 64), Expr::number(delta as u64)),
    )
}

fn restore() -> Vec<Stmt> {
    vec![
        assign(
            RBP,
            Expr::Load {
                addr: Box::new(Expr::reg(RSP, 64)),
                width: 8,
                signed: false,
            },
        ),
        adjust(8),
        Stmt::ret(Expr::reg(0, 64)),
    ]
}

/// `push rbp; mov rbp, rsp; if (rdi == 0) goto other;` returning through
/// a restore, with `other` at 0x20.
fn frame_pointer_function(other: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            adjust(-8),
            Stmt::store(Expr::reg(RSP, 64), Expr::reg(RBP, 64), 8),
            assign(RBP, Expr::reg(RSP, 64)),
            Stmt::brif(Cond::Eq, Expr::reg(7, 64), Expr::number(0), 0x20),
        ],
    );
    ir.code.blocks.push(Block {
        start: 0x10,
        stmts: restore(),
    });
    ir.code.blocks.push(Block {
        start: 0x20,
        stmts: other,
    });
    ir
}

#[test]
fn a_frame_pointer_save_goes_unless_the_body_reads_it_back() {
    // The body reads the pushed rbp back through rbp, then uses rbp.
    let mut reads_back = vec![
        assign(
            3,
            Expr::Load {
                addr: Box::new(Expr::reg(RBP, 64)),
                width: 8,
                signed: false,
            },
        ),
        assign(RBP, Expr::reg(3, 64)),
        Stmt::store(Expr::number(0x1000), Expr::reg(RBP, 64), 8),
    ];
    reads_back.extend(restore());
    for (name, body, elided) in [
        ("a save restored on every return path", restore(), true),
        ("a save the body reads through rbp", reads_back, false),
    ] {
        let mut ir = frame_pointer_function(body);
        let before = ir.render();
        if elided {
            settle(&mut ir);
            let left = ir.code.blocks.iter().flat_map(|block| &block.stmts).count();
            assert_eq!(
                left,
                3,
                "{name}: only the branch and the returns stay:\n{}",
                ir.render()
            );
        } else {
            elide_callee_saves(&mut ir);
            assert_eq!(ir.render(), before, "{name}");
        }
    }
}

/// The array lies 36 bytes below the frame pointer, which points at its own save.
#[test]
fn an_index_counted_from_the_frame_pointer_does_not_read_its_save() {
    let element = |from: i64| {
        let scaled = Expr::bin(BinOp::Mul, Expr::reg(7, 64), Expr::number(4));
        Expr::Load {
            addr: Box::new(Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::Add, Expr::reg(RBP, 64), scaled),
                Expr::number(from as u64),
            )),
            width: 4,
            signed: false,
        }
    };
    for (from, saves) in [(-36, 0), (0, 1)] {
        let mut body = vec![assign(0, element(from))];
        body.extend(restore());
        let mut ir = frame_pointer_function(body);
        name_addresses(&mut ir);
        elide_callee_saves(&mut ir);
        let left = ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter(|stmt| matches!(&stmt.kind, StmtKind::Store { .. }))
            .count();
        assert_eq!(left, saves, "{from}:\n{}", ir.render());
    }
}

/// Unoptimized code keeps an argument in its slot, sets its register for a call and reads
/// the argument back. The call takes what the register was set to from its argument list.
#[test]
fn an_argument_read_back_after_its_register_was_set_is_the_argument() {
    const RCX: u16 = 1;
    let slot = || Expr::bin(BinOp::Add, Expr::reg(RSP, 64), Expr::number(-8_i64 as u64));
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::store(slot(), Expr::reg(RCX, 64), 8),
            assign(RCX, Expr::number(4)),
            assign(
                RCX,
                Expr::Load {
                    addr: Box::new(slot()),
                    width: 8,
                    signed: false,
                },
            ),
            Stmt::ret(Expr::reg(RCX, 64)),
        ],
    );
    elide_callee_saves(&mut ir);
    dce(&mut ir);
    let stmts = &ir.code.blocks[0].stmts;
    assert_eq!(stmts, &[Stmt::ret(Expr::reg(RCX, 64))], "{}", ir.render());
}

#[test]
fn only_one_frame_pointer_setup_goes_with_its_save() {
    // `other` sets rbp up from rsp a second time before its restore.
    let mut again = vec![assign(RBP, Expr::reg(RSP, 64))];
    again.extend(restore());
    let mut ir = frame_pointer_function(again);
    elide_callee_saves(&mut ir);
    let setups = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| {
            matches!(&stmt.kind, StmtKind::Assign { dest, value: Expr::Reg { index, .. }, .. }
                if dest.index == RBP && *index == RSP)
        })
        .count();
    assert_eq!(setups, 2, "{}", ir.render());
}

#[test]
fn keeps_the_goroutine_stored_for_a_callee() {
    // A closure of three words on the frame, whose address the callee is passed.
    for (isa, convention, sp, goroutine, frame) in [
        (Isa::X86_64, Convention::GoAmd64, RSP, 14, RBP),
        (Isa::AArch64, Convention::GoArm64, 31, 28, 29),
    ] {
        let place = |offset: u64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset));
        let stored = |register| {
            let call = Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(0x100),
                    args: Some(vec![place(8)]),
                    ..Call::new(vlk_types::types::CallKind::Invoke, convention)
                }),
            };
            let block = Block {
                start: 0,
                stmts: vec![
                    assign(sp, place(-32_i64 as u64)),
                    Stmt::store(place(8), Expr::number(0x4000), 8),
                    Stmt::store(place(16), Expr::reg(register, 64), 8),
                    call,
                    assign(sp, place(32)),
                    Stmt::ret(Expr::number(0)),
                ],
            };
            let mut ir = FunctionIr::new(isa, convention, vec![block]);
            elide_callee_saves(&mut ir);
            ir.code.blocks[0].stmts.len() == 6
        };
        assert!(stored(goroutine));
        // The caller's frame pointer means nothing to a callee.
        assert!(!stored(frame));
    }
}

#[test]
fn keeps_a_spill_a_later_path_clobbers() {
    // *slot = rax; loop: rax = *slot; if (rdi == 0) return; call; goto loop;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::store(Expr::reg(RSP, 64), Expr::reg(0, 64), 8),
            Stmt::branch(0x10),
        ],
    );
    ir.code.blocks.push(Block {
        start: 0x10,
        stmts: vec![
            assign(
                0,
                Expr::Load {
                    addr: Box::new(Expr::reg(RSP, 64)),
                    width: 8,
                    signed: false,
                },
            ),
            Stmt::brif(Cond::Eq, Expr::reg(7, 64), Expr::number(0), 0x30),
        ],
    });
    ir.code.blocks.push(Block {
        start: 0x18,
        stmts: vec![
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(0x100),
                    outputs: vlk_ir::ir::fallback_call_outputs(
                        Convention::SysV,
                        vlk_base::target::Isa::X86_64,
                        None,
                    ),
                    ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
                }),
            },
            Stmt::branch(0x10),
        ],
    });
    ir.code.blocks.push(Block {
        start: 0x30,
        stmts: vec![Stmt::ret(Expr::reg(0, 64))],
    });

    elide_callee_saves(&mut ir);

    assert!(
        matches!(ir.code.blocks[1].stmts.first(), Some(Stmt { kind: StmtKind::Assign { dest, .. }, .. }) if dest.index == 0),
        "the reload after the call stays:\n{}",
        ir.render()
    );
}

#[test]
fn keeps_a_frame_pointer_another_path_reads() {
    // The other path passes a frame address to a call that never returns.
    let mut ir = frame_pointer_function(vec![
        assign(7, Expr::reg(RBP, 64)),
        Stmt {
            at: None,
            kind: StmtKind::Call(Call {
                target: Some(0x100),
                outputs: vlk_ir::ir::fallback_call_outputs(
                    Convention::SysV,
                    vlk_base::target::Isa::X86_64,
                    None,
                ),
                ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
            }),
        },
        Stmt::trap(),
    ]);
    elide_callee_saves(&mut ir);
    assert!(
        ir.code.blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == RBP)),
        "{}",
        ir.render()
    );
}

#[test]
fn keeps_a_spill_the_body_reads_other_than_into_its_register() {
    const RBX: u16 = 3;
    let top = || Expr::Load {
        addr: Box::new(Expr::reg(RSP, 64)),
        width: 8,
        signed: false,
    };
    let save = |value: Expr| Stmt::store(Expr::reg(RSP, 64), value, 8);
    let returns = || vec![assign(RBX, top()), Stmt::ret(Expr::reg(0, 64))];
    for (name, body) in [
        (
            "a branch compares the slot",
            vec![
                save(Expr::reg(RBX, 64)),
                Stmt::brif(Cond::Eq, top(), Expr::number(0), 0x10),
            ],
        ),
        (
            "a constant overwrites the slot",
            vec![
                save(Expr::reg(RBX, 64)),
                save(Expr::number(0)),
                Stmt::brif(Cond::Eq, Expr::reg(7, 64), Expr::number(0), 0x10),
            ],
        ),
    ] {
        let mut ir = FunctionIr::single_block(Isa::X86_64, body);
        ir.code.blocks.push(Block {
            start: 0x8,
            stmts: returns(),
        });
        ir.code.blocks.push(Block {
            start: 0x10,
            stmts: returns(),
        });
        let before = ir.render();
        elide_callee_saves(&mut ir);
        assert_eq!(ir.render(), before, "{name}");
    }
}

#[test]
fn a_comparison_with_the_end_of_an_array_does_not_reach_what_lies_there() {
    const RAX: u16 = 0;
    let top = || Expr::bin(BinOp::Sub, Expr::reg(RSP, 64), Expr::number(8));
    let past = Expr::bin(BinOp::Sub, Expr::reg(7, 64), top());
    for (kept, reader) in [
        (false, Stmt::brif(Cond::Ne, Expr::reg(7, 64), top(), 0)),
        (false, Stmt::brif(Cond::Cc, past, Expr::number(8), 0)),
        (true, assign(7, top())),
    ] {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![Stmt::store(top(), Expr::reg(RAX, 64), 8), reader],
        );
        ir.code.blocks.push(Block {
            start: 0x8,
            stmts: vec![Stmt::ret(Expr::reg(7, 64))],
        });
        elide_callee_saves(&mut ir);
        assert_eq!(ir.code.blocks[0].stmts.len() == 2, kept, "{}", ir.render());
    }
}

fn slot(offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::number(offset as u64))
}

fn store(offset: i64, value: Expr, width: u8) -> Stmt {
    Stmt::store(slot(offset), value, width)
}

fn load(offset: i64, width: u8) -> Expr {
    Expr::Load {
        addr: Box::new(slot(offset)),
        width,
        signed: false,
    }
}

#[test]
fn keeps_a_store_a_wider_load_reads() {
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![store(-4, Expr::number(5), 4), Stmt::ret(load(-8, 8))],
    );
    drop_dead_frame_stores(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts.len(), 2, "{}", ir.render());
}

#[test]
fn drops_a_store_later_stores_cover() {
    // An 8-byte store both halves of which are written before the read.
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(-8, Expr::reg(0, 64), 8),
            store(-8, Expr::number(1), 4),
            store(-4, Expr::number(2), 4),
            Stmt::ret(load(-8, 8)),
        ],
    );
    drop_dead_frame_stores(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts.len(), 3, "{}", ir.render());
}

#[test]
fn keeps_a_store_an_address_reads_back() {
    // [sp-8] = rdi; *(uint8_t *)[sp-8] = 1: the pointer comes from the slot.
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(-8, Expr::reg(0, 64), 8),
            Stmt::store(load(-8, 8), Expr::number(1), 1),
            Stmt::ret(Expr::reg(0, 64)),
        ],
    );
    drop_dead_frame_stores(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts.len(), 3, "{}", ir.render());
}

#[test]
fn keeps_a_store_a_callee_may_read() {
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(0, Expr::number(9), 8),
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(0x100),
                    outputs: vlk_ir::ir::fallback_call_outputs(
                        Convention::Aapcs64,
                        vlk_base::target::Isa::AArch64,
                        None,
                    ),
                    ..Call::new(vlk_types::types::CallKind::Invoke, Convention::Aapcs64)
                }),
            },
            Stmt::ret(Expr::reg(0, 64)),
        ],
    );
    drop_dead_frame_stores(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts.len(), 3, "{}", ir.render());
}

#[test]
fn keeps_what_an_assembly_callee_finds_beside_its_named_arguments() {
    // sp -= 32; three words stored for a callee that has two; f([sp + 8]); sp += 32
    let mut call = Call::to(0x100, Convention::GoAbi0Arm64).with_args(vec![Expr::reg(0, 64)]);
    call.argument_bytes = Some(16);
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            assign(31, slot(-32)),
            store(8, Expr::reg(0, 64), 8),
            store(16, Expr::reg(1, 64), 8),
            store(24, Expr::reg(2, 64), 8),
            call.into(),
            assign(31, slot(32)),
            Stmt::ret(Expr::number(0)),
        ],
    );
    let mut expected = ir.code.blocks[0].stmts.clone();
    expected.remove(3);
    expected.remove(1);
    drop_dead_frame_stores(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts, expected);
}

#[test]
fn a_link_register_restored_before_a_tail_call_is_a_save() {
    // sp -= 16; [sp] = x30; f(); x30 = [sp]; sp += 16; tail g(); ret
    const SP: u16 = 31;
    const X30: u16 = 30;
    let call = |kind| Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x1000),
            args: Some(Vec::new()),
            floats_named: true,
            outputs: vlk_ir::ir::fallback_call_outputs(
                Convention::Aapcs64,
                vlk_base::target::Isa::AArch64,
                None,
            ),
            ..Call::new(kind, Convention::Aapcs64)
        }),
    };
    let body = |tail: bool| {
        let mut stmts = vec![
            assign(
                SP,
                Expr::bin(BinOp::Sub, Expr::reg(SP, 64), Expr::number(16)),
            ),
            Stmt::store(Expr::reg(SP, 64), Expr::reg(X30, 64), 8),
            call(vlk_types::types::CallKind::Invoke),
            assign(
                X30,
                Expr::Load {
                    addr: Box::new(Expr::reg(SP, 64)),
                    width: 8,
                    signed: false,
                },
            ),
            assign(
                SP,
                Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(16)),
            ),
        ];
        // Something else may use the register after the restore.
        stmts.push(if tail {
            call(vlk_types::types::CallKind::Tail)
        } else {
            assign(0, Expr::reg(X30, 64))
        });
        stmts.push(Stmt::ret(Expr::reg(0, 64)));
        let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
        ir.declaration.convention = Convention::Aapcs64;
        elide_callee_saves(&mut ir);
        ir.code.blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(&stmt.kind, StmtKind::Store { .. }))
    };
    assert!(!body(true));
    assert!(body(false));
}

#[test]
fn a_register_holding_one_frame_address_reads_as_that_address() {
    let frame = || {
        Expr::bin(
            BinOp::Add,
            Expr::reg(RSP, 64),
            Expr::number(0xfffffffffffffff0),
        )
    };
    let load = |addr| Expr::Load {
        addr: Box::new(addr),
        width: 4,
        signed: false,
    };
    let base = |index| Stmt::assign(RegRef { index, width: 64 }, frame());
    let body = |moved: bool| {
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![base(0)]);
        if moved {
            ir.code.blocks[0].stmts.push(Stmt::assign(
                RegRef {
                    index: RSP,
                    width: 64,
                },
                Expr::bin(BinOp::Add, Expr::reg(RSP, 64), Expr::number(8)),
            ));
        }
        ir.code.blocks.push(Block {
            start: 0x10,
            stmts: vec![Stmt::ret(load(Expr::bin(
                BinOp::Add,
                Expr::reg(0, 64),
                Expr::number(4),
            )))],
        });
        ir
    };
    let named = |mut ir: FunctionIr, offset: i64| {
        name_addresses(&mut ir);
        dce(&mut ir);
        assert!(
            !ir.code.blocks[0]
                .stmts
                .iter()
                .any(|stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == 0)),
            "{}",
            ir.render()
        );
        let address = Expr::bin(BinOp::Add, Expr::reg(RSP, 64), Expr::number(offset as u64));
        assert_eq!(ir.code.blocks[1].stmts, vec![Stmt::ret(load(address),)]);
    };
    named(body(false), -12);
    // It is counted from where the stack pointer has moved to.
    named(body(true), -20);
    // The register holds what it was set to last.
    let mut two = body(false);
    two.code.blocks[0].stmts.push(Stmt::assign(
        RegRef {
            index: 0,
            width: 64,
        },
        Expr::reg(RSP, 64),
    ));
    named(two, 4);
}

/// `push fp; mov fp, sp; r0 = 1; pop fp; ret` in one block, with `sp` the
/// stack pointer and the push `word` bytes wide.
fn pushed_frame_pointer(isa: Isa, sp: u16, frame: u16, word: u8) -> FunctionIr {
    let bits = word * 8;
    let step = |delta: i64| {
        Stmt::assign(
            RegRef {
                index: sp,
                width: bits,
            },
            Expr::bin(BinOp::Add, Expr::reg(sp, bits), Expr::number(delta as u64)),
        )
    };
    let set = |index, value| Stmt::assign(RegRef { index, width: bits }, value);
    FunctionIr::single_block(
        isa,
        vec![
            step(-i64::from(word)),
            Stmt::store(Expr::reg(sp, bits), Expr::reg(frame, bits), word),
            set(frame, Expr::reg(sp, bits)),
            set(0, Expr::number(1)),
            set(
                frame,
                Expr::Load {
                    addr: Box::new(Expr::reg(sp, bits)),
                    width: word,
                    signed: false,
                },
            ),
            step(i64::from(word)),
            Stmt::ret(Expr::reg(0, bits)),
        ],
    )
}

#[test]
fn elides_a_frame_pointer_pushed_through_the_stack_pointer_of_the_isa() {
    for isa in [Isa::X86_64, Isa::I386, Isa::AArch64] {
        let word = vlk_arch::arch::pointer_bytes(isa);
        let mut ir = pushed_frame_pointer(isa, vlk_arch::arch::stack_pointer(isa), RBP, word);
        settle(&mut ir);
        assert_eq!(
            ir.code.blocks[0].stmts,
            [Stmt::ret(Expr::number(1))],
            "{isa:?}: {}",
            ir.render()
        );
    }
    // On AArch64, registers 4 and 5 are general registers: x4 is no stack
    // pointer, and storing x5 through it is no push. A push is as wide as a pointer.
    for (isa, word) in [(Isa::AArch64, 8), (Isa::X86_64, 4)] {
        let mut ir = pushed_frame_pointer(isa, RSP, RBP, word);
        settle(&mut ir);
        let stmts = &ir.code.blocks[0].stmts;
        assert!(
            stmts.iter().any(|stmt| matches!(&stmt.kind, StmtKind::Store { .. }))
                && stmts.iter().any(|stmt| matches!(&stmt.kind, StmtKind::Assign { dest, value: Expr::Load { .. }, .. } if dest.index == RBP)),
            "{}",
            ir.render()
        );
    }
}

/// Loads and stores through a register that holds a frame address address
/// the frame by the stack pointer.
#[test]
fn accesses_through_a_frame_address_register_use_the_stack_pointer() {
    let base = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(RSP, 64), Expr::number(offset as u64));
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            adjust(-0x20),
            assign(1, base(8)),
            Stmt::store(
                Expr::bin(BinOp::Add, Expr::reg(1, 64), Expr::number(4)),
                Expr::reg(7, 32),
                4,
            ),
            Stmt::ret(Expr::Load {
                addr: Box::new(Expr::reg(1, 64)),
                width: 8,
                signed: false,
            }),
        ],
    );
    name_addresses(&mut ir);
    let stmts = &ir.code.blocks[0].stmts;
    assert!(
        matches!(&stmts[2].kind, StmtKind::Store { addr, .. } if *addr == base(0xc)),
        "{}",
        ir.render()
    );
    assert!(
        matches!(&stmts[3].kind, StmtKind::Ret { value: Expr::Load { addr, .. }, .. } if **addr == base(8)),
        "{}",
        ir.render()
    );
}

/// A register that may hold another address stays as it is.
#[test]
fn accesses_through_a_register_of_unknown_value_stay() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            adjust(-0x20),
            Stmt::store(Expr::reg(7, 64), Expr::number(1), 4),
            Stmt::ret(Expr::number(0)),
        ],
    );
    let before = ir.render();
    name_addresses(&mut ir);
    assert_eq!(ir.render(), before);
}

fn escaped_frame(between: Vec<Stmt>) -> FunctionIr {
    // [sp-16] = sp-32 lets the frame be read through the pointer in [sp-16].
    let mut stmts = vec![store(-16, slot(-32), 8), store(-8, Expr::reg(0, 64), 8)];
    stmts.extend(between);
    stmts.extend([store(-8, Expr::reg(1, 64), 8), Stmt::ret(load(-8, 8))]);
    FunctionIr::single_block(Isa::AArch64, stmts)
}

#[test]
fn drops_a_store_overwritten_in_an_escaped_frame() {
    let mut ir = escaped_frame(vec![assign(2, load(-16, 8))]);
    drop_dead_frame_stores(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts.len(), 4, "{}", ir.render());
}

#[test]
fn keeps_a_store_a_pointer_may_read_in_an_escaped_frame() {
    let mut ir = escaped_frame(vec![assign(
        2,
        Expr::Load {
            addr: Box::new(Expr::bin(BinOp::Add, load(-16, 8), Expr::reg(3, 64))),
            width: 8,
            signed: false,
        },
    )]);
    drop_dead_frame_stores(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts.len(), 5, "{}", ir.render());
}

/// A masked access of two 32-bit lanes at `offset`.
fn masked(offset: i64, stores: bool) -> Stmt {
    use vlk_ir::ir::MachineInstruction::{LoadLanes, StoreLanes};
    let (lanes, bits) = (2, 32);
    let mut inputs = vec![slot(offset), Expr::reg(1, 64)];
    if stores {
        inputs.push(Expr::number(5));
        return Stmt::machine(StoreLanes { lanes, bits }, inputs, Vec::new());
    }
    let output = RegRef {
        index: 2,
        width: 64,
    };
    Stmt::machine(LoadLanes { lanes, bits }, inputs, vec![output])
}

#[test]
fn a_masked_store_makes_no_store_dead_and_a_masked_load_reads_one() {
    let left = |stmts: Vec<Stmt>| {
        let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
        drop_dead_frame_stores(&mut ir);
        ir.code.blocks[0].stmts.len()
    };
    let first = || store(-8, Expr::number(9), 8);
    assert_eq!(
        left(vec![first(), masked(-8, true), Stmt::ret(load(-8, 8))]),
        3
    );
    assert_eq!(
        left(vec![
            first(),
            masked(-8, false),
            Stmt::ret(Expr::reg(2, 64))
        ]),
        3
    );
    assert_eq!(
        left(vec![
            first(),
            masked(-24, false),
            Stmt::ret(Expr::reg(2, 64))
        ]),
        2
    );
}

/// Back from another stack, the function finds its save through a stack pointer it takes
/// from memory.
#[test]
fn a_save_goes_only_with_the_restores_after_a_switch_of_the_stack() {
    let taken = || assign(RSP, Expr::load(Expr::reg(0, 64), 8));
    let allocated = || {
        assign(
            RSP,
            Expr::bin(BinOp::Sub, Expr::reg(RSP, 64), Expr::reg(0, 64)),
        )
    };
    let reads = || Stmt::store(Expr::number(0x1000), Expr::reg(RBP, 64), 8);
    for (name, set, read, saves, loads) in [
        ("taken from memory", taken(), None, 0, 0),
        ("taken from memory and read", taken(), Some(reads()), 1, 2),
        ("moved in the frame", allocated(), None, 0, 1),
    ] {
        let mut body = vec![set];
        body.extend(restore());
        let end = body.len() - 1;
        body.splice(end..end, read);
        let mut ir = frame_pointer_function(body);
        elide_callee_saves(&mut ir);
        let count = |wanted: fn(&Stmt) -> bool| {
            let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
            stmts.filter(|stmt| wanted(stmt)).count()
        };
        let saved = count(|stmt| {
            matches!(&stmt.kind, StmtKind::Store { value: Expr::Reg { index, .. }, addr, .. }
                if *index == RBP && matches!(addr, Expr::Reg { .. }))
        });
        let restored = count(|stmt| {
            matches!(&stmt.kind, StmtKind::Assign { dest, value: Expr::Load { .. }, .. }
                if dest.index == RBP)
        });
        assert_eq!(
            (saved, restored),
            (saves, loads),
            "{name}:\n{}",
            ir.render()
        );
    }
}
