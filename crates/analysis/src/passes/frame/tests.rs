use super::{
    drop_dead_frame_stores, elide_callee_saves, fold_frame_address_registers, rebase_frame_accesses,
};
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Block, Cond, Expr, FunctionIr, RegRef, Stmt};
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
                    Stmt::Store {
                        addr: Expr::bin(
                            BinOp::Add,
                            Expr::reg(sp, bits),
                            Expr::Const(offset as u64),
                        ),
                        value: Expr::Const(42),
                        width: 2,
                        at: None,
                    },
                    Stmt::Ret {
                        value: Expr::Const(0),
                        at: None,
                    },
                ],
            );
            ir.convention = convention;
            ir.stack_spills = spills;
            assert!(!crate::passes::memory::private_slot(
                end,
                0,
                crate::passes::memory::spill_range(&ir)
            ));
            assert!(!crate::passes::memory::private_slot(0, 0, None));
            drop_dead_frame_stores(&mut ir);
            crate::passes::memory::forward_spilled_variables(&mut ir);
            assert_eq!(
                ir.blocks[0].stmts.len(),
                2,
                "{convention:?}/{offset}/{bits}: {}",
                ir.render()
            );
            ir.blocks[0].stmts.insert(
                0,
                assign(
                    sp,
                    Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(64)),
                ),
            );
            drop_dead_frame_stores(&mut ir);
            crate::passes::memory::forward_spilled_variables(&mut ir);
            assert_eq!(ir.blocks[0].stmts.len(), 3, "{}", ir.render());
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
                |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(offset as u64));
            for read in [false, true] {
                let mut ir = FunctionIr::single_block(
                    isa,
                    vec![
                        Stmt::Store {
                            addr: address(spill),
                            value: Expr::Const(42),
                            width,
                            at: None,
                        },
                        Stmt::Store {
                            addr: address(output),
                            value: Expr::Const(17),
                            width,
                            at: None,
                        },
                        Stmt::Ret {
                            value: if read {
                                Expr::Load {
                                    addr: Box::new(address(spill)),
                                    width,
                                    signed: false,
                                }
                            } else {
                                Expr::Const(0)
                            },
                            at: None,
                        },
                    ],
                );
                ir.convention = convention;
                ir.stack_spills = spills;
                drop_dead_frame_stores(&mut ir);
                assert_eq!(
                    ir.blocks[0].stmts.len(),
                    if read { 3 } else { 2 },
                    "{convention:?}/{width}: {}",
                    ir.render()
                );
                assert!(ir.blocks[0].stmts.iter().any(
                    |stmt| matches!(stmt, Stmt::Store { addr, .. } if *addr == address(output))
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
                let addr = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(offset as u64));
                let mut ir = FunctionIr::single_block(
                    isa,
                    vec![
                        Stmt::Store {
                            addr,
                            value: Expr::Const(42),
                            width,
                            at: None,
                        },
                        Stmt::Ret {
                            value: Expr::Const(0),
                            at: None,
                        },
                    ],
                );
                drop_dead_frame_stores(&mut ir);
                let private = offset
                    .checked_add(i64::from(width))
                    .is_some_and(|end| end <= 0);
                assert_eq!(
                    ir.blocks[0].stmts.len(),
                    if private { 1 } else { 2 },
                    "{isa:?}/{width}/{offset}: {}",
                    ir.render()
                );
            }
        }
    }
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    }
}

fn adjust(delta: i64) -> Stmt {
    assign(
        RSP,
        Expr::bin(BinOp::Add, Expr::reg(RSP, 64), Expr::Const(delta as u64)),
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
        Stmt::Ret {
            value: Expr::reg(0, 64),
            at: None,
        },
    ]
}

/// `push rbp; mov rbp, rsp; if (rdi == 0) goto other;` returning through
/// a restore, with `other` at 0x20.
fn frame_pointer_function(other: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            adjust(-8),
            Stmt::Store {
                addr: Expr::reg(RSP, 64),
                value: Expr::reg(RBP, 64),
                width: 8,
                at: None,
            },
            assign(RBP, Expr::reg(RSP, 64)),
            Stmt::Brif {
                cond: Cond::Eq,
                lhs: Expr::reg(7, 64),
                rhs: Expr::Const(0),
                target: 0x20,
                at: None,
            },
        ],
    );
    ir.blocks.push(Block {
        start: 0x10,
        stmts: restore(),
    });
    ir.blocks.push(Block {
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
        Stmt::Store {
            addr: Expr::Const(0x1000),
            value: Expr::reg(RBP, 64),
            width: 8,
            at: None,
        },
    ];
    reads_back.extend(restore());
    for (name, body, elided) in [
        ("a save restored on every return path", restore(), true),
        ("a save the body reads through rbp", reads_back, false),
    ] {
        let mut ir = frame_pointer_function(body);
        let before = ir.render();
        elide_callee_saves(&mut ir);
        if elided {
            let left = ir.blocks.iter().flat_map(|block| &block.stmts).count();
            assert_eq!(
                left,
                3,
                "{name}: only the branch and the returns stay:\n{}",
                ir.render()
            );
        } else {
            assert_eq!(ir.render(), before, "{name}");
        }
    }
}

#[test]
fn only_one_frame_pointer_setup_goes_with_its_save() {
    // `other` sets rbp up from rsp a second time before its restore.
    let mut again = vec![assign(RBP, Expr::reg(RSP, 64))];
    again.extend(restore());
    let mut ir = frame_pointer_function(again);
    elide_callee_saves(&mut ir);
    let setups = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| {
            matches!(stmt, Stmt::Assign { dest, value: Expr::Reg { index, .. }, .. }
                if dest.index == RBP && *index == RSP)
        })
        .count();
    assert_eq!(setups, 2, "{}", ir.render());
}

#[test]
fn keeps_a_spill_a_later_path_clobbers() {
    // *slot = rax; loop: rax = *slot; if (rdi == 0) return; call; goto loop;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::Store {
                addr: Expr::reg(RSP, 64),
                value: Expr::reg(0, 64),
                width: 8,
                at: None,
            },
            Stmt::Br {
                target: Some(0x10),
                at: None,
            },
        ],
    );
    ir.blocks.push(Block {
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
            Stmt::Brif {
                cond: Cond::Eq,
                lhs: Expr::reg(7, 64),
                rhs: Expr::Const(0),
                target: 0x30,
                at: None,
            },
        ],
    });
    ir.blocks.push(Block {
        start: 0x18,
        stmts: vec![
            Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x100),
                through: None,
                convention: Convention::SysV,
                args: None,
                floats_named: false,
                clobbers: None,
                outputs: vlk_ir::ir::fallback_call_outputs(
                    Convention::SysV,
                    vlk_base::target::Isa::X86_64,
                    None,
                ),
                via: None,
                pushed_args: 0,
                stack_depth: 0,
                argument_bytes: None,
                at: None,
            },
            Stmt::Br {
                target: Some(0x10),
                at: None,
            },
        ],
    });
    ir.blocks.push(Block {
        start: 0x30,
        stmts: vec![Stmt::Ret {
            value: Expr::reg(0, 64),
            at: None,
        }],
    });

    elide_callee_saves(&mut ir);

    assert!(
        matches!(ir.blocks[1].stmts.first(), Some(Stmt::Assign { dest, .. }) if dest.index == 0),
        "the reload after the call stays:\n{}",
        ir.render()
    );
}

#[test]
fn keeps_a_frame_pointer_another_path_reads() {
    // The other path passes a frame address to a call that never returns.
    let mut ir = frame_pointer_function(vec![
        assign(7, Expr::reg(RBP, 64)),
        Stmt::Call {
            kind: vlk_types::types::CallKind::Invoke,
            target: Some(0x100),
            through: None,
            convention: Convention::SysV,
            args: None,
            floats_named: false,
            clobbers: None,
            outputs: vlk_ir::ir::fallback_call_outputs(
                Convention::SysV,
                vlk_base::target::Isa::X86_64,
                None,
            ),
            via: None,
            pushed_args: 0,
            stack_depth: 0,
            argument_bytes: None,
            at: None,
        },
        Stmt::Trap { at: None },
    ]);
    elide_callee_saves(&mut ir);
    assert!(
        ir.blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(stmt, Stmt::Assign { dest, .. } if dest.index == RBP)),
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
    let save = |value: Expr| Stmt::Store {
        addr: Expr::reg(RSP, 64),
        value,
        width: 8,
        at: None,
    };
    let returns = || {
        vec![
            assign(RBX, top()),
            Stmt::Ret {
                value: Expr::reg(0, 64),
                at: None,
            },
        ]
    };
    for (name, body) in [
        (
            "a branch compares the slot",
            vec![
                save(Expr::reg(RBX, 64)),
                Stmt::Brif {
                    cond: Cond::Eq,
                    lhs: top(),
                    rhs: Expr::Const(0),
                    target: 0x10,
                    at: None,
                },
            ],
        ),
        (
            "a constant overwrites the slot",
            vec![
                save(Expr::reg(RBX, 64)),
                save(Expr::Const(0)),
                Stmt::Brif {
                    cond: Cond::Eq,
                    lhs: Expr::reg(7, 64),
                    rhs: Expr::Const(0),
                    target: 0x10,
                    at: None,
                },
            ],
        ),
    ] {
        let mut ir = FunctionIr::single_block(Isa::X86_64, body);
        ir.blocks.push(Block {
            start: 0x8,
            stmts: returns(),
        });
        ir.blocks.push(Block {
            start: 0x10,
            stmts: returns(),
        });
        let before = ir.render();
        elide_callee_saves(&mut ir);
        assert_eq!(ir.render(), before, "{name}");
    }
}

fn slot(offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::Const(offset as u64))
}

fn store(offset: i64, value: Expr, width: u8) -> Stmt {
    Stmt::Store {
        addr: slot(offset),
        value,
        width,
        at: None,
    }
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
        vec![
            store(-4, Expr::Const(5), 4),
            Stmt::Ret {
                value: load(-8, 8),
                at: None,
            },
        ],
    );
    drop_dead_frame_stores(&mut ir);
    assert_eq!(ir.blocks[0].stmts.len(), 2, "{}", ir.render());
}

#[test]
fn drops_a_store_later_stores_cover() {
    // An 8-byte store both halves of which are written before the read.
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(-8, Expr::reg(0, 64), 8),
            store(-8, Expr::Const(1), 4),
            store(-4, Expr::Const(2), 4),
            Stmt::Ret {
                value: load(-8, 8),
                at: None,
            },
        ],
    );
    drop_dead_frame_stores(&mut ir);
    assert_eq!(ir.blocks[0].stmts.len(), 3, "{}", ir.render());
}

#[test]
fn keeps_a_store_an_address_reads_back() {
    // [sp-8] = rdi; *(uint8_t *)[sp-8] = 1: the pointer comes from the slot.
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(-8, Expr::reg(0, 64), 8),
            Stmt::Store {
                addr: load(-8, 8),
                value: Expr::Const(1),
                width: 1,
                at: None,
            },
            Stmt::Ret {
                value: Expr::reg(0, 64),
                at: None,
            },
        ],
    );
    drop_dead_frame_stores(&mut ir);
    assert_eq!(ir.blocks[0].stmts.len(), 3, "{}", ir.render());
}

#[test]
fn keeps_a_store_a_callee_may_read() {
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(0, Expr::Const(9), 8),
            Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x100),
                through: None,
                convention: Convention::Aapcs64,
                args: None,
                floats_named: false,
                clobbers: None,
                outputs: vlk_ir::ir::fallback_call_outputs(
                    Convention::Aapcs64,
                    vlk_base::target::Isa::AArch64,
                    None,
                ),
                via: None,
                pushed_args: 0,
                stack_depth: 0,
                argument_bytes: None,
                at: None,
            },
            Stmt::Ret {
                value: Expr::reg(0, 64),
                at: None,
            },
        ],
    );
    drop_dead_frame_stores(&mut ir);
    assert_eq!(ir.blocks[0].stmts.len(), 3, "{}", ir.render());
}

#[test]
fn a_link_register_restored_before_a_tail_call_is_a_save() {
    // sp -= 16; [sp] = x30; f(); x30 = [sp]; sp += 16; tail g(); ret
    const SP: u16 = 31;
    const X30: u16 = 30;
    let call = |kind| Stmt::Call {
        kind,
        target: Some(0x1000),
        through: None,
        convention: Convention::Aapcs64,
        args: Some(Vec::new()),
        floats_named: true,
        clobbers: None,
        outputs: vlk_ir::ir::fallback_call_outputs(
            Convention::Aapcs64,
            vlk_base::target::Isa::AArch64,
            None,
        ),
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    };
    let body = |tail: bool| {
        let mut stmts = vec![
            assign(
                SP,
                Expr::bin(BinOp::Sub, Expr::reg(SP, 64), Expr::Const(16)),
            ),
            Stmt::Store {
                addr: Expr::reg(SP, 64),
                value: Expr::reg(X30, 64),
                width: 8,
                at: None,
            },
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
                Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::Const(16)),
            ),
        ];
        // An ordinary call after the restore changes the register again.
        stmts.push(call(if tail {
            vlk_types::types::CallKind::Tail
        } else {
            vlk_types::types::CallKind::Invoke
        }));
        stmts.push(Stmt::Ret {
            value: Expr::reg(0, 64),
            at: None,
        });
        let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
        ir.convention = Convention::Aapcs64;
        elide_callee_saves(&mut ir);
        ir.blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(stmt, Stmt::Store { .. }))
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
            Expr::Const(0xfffffffffffffff0),
        )
    };
    let load = |addr| Expr::Load {
        addr: Box::new(addr),
        width: 4,
        signed: false,
    };
    let base = |index| Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value: frame(),
        at: None,
    };
    let body = |moved: bool| {
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![base(0)]);
        if moved {
            ir.blocks[0].stmts.push(Stmt::Assign {
                dest: RegRef {
                    index: RSP,
                    width: 64,
                },
                value: Expr::bin(BinOp::Add, Expr::reg(RSP, 64), Expr::Const(8)),
                at: None,
            });
        }
        ir.blocks.push(Block {
            start: 0x10,
            stmts: vec![Stmt::Ret {
                value: load(Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::Const(4))),
                at: None,
            }],
        });
        ir
    };
    let mut ir = body(false);
    fold_frame_address_registers(&mut ir);
    assert!(ir.blocks[0].stmts.is_empty(), "{:?}", ir.blocks[0].stmts);
    assert_eq!(
        ir.blocks[1].stmts,
        vec![Stmt::Ret {
            value: load(Expr::bin(BinOp::Add, frame(), Expr::Const(4))),
            at: None,
        }]
    );
    // Once the stack pointer moves, the address it named is another.
    let mut moved = body(true);
    let before: Vec<Vec<Stmt>> = moved
        .blocks
        .iter()
        .map(|block| block.stmts.clone())
        .collect();
    fold_frame_address_registers(&mut moved);
    assert_eq!(
        moved
            .blocks
            .iter()
            .map(|block| block.stmts.clone())
            .collect::<Vec<_>>(),
        before
    );
    // A second, different definition keeps the register.
    let mut two = body(false);
    two.blocks[0].stmts.push(Stmt::Assign {
        dest: RegRef {
            index: 0,
            width: 64,
        },
        value: Expr::reg(RSP, 64),
        at: None,
    });
    let before: Vec<Vec<Stmt>> = two.blocks.iter().map(|block| block.stmts.clone()).collect();
    fold_frame_address_registers(&mut two);
    assert_eq!(
        two.blocks
            .iter()
            .map(|block| block.stmts.clone())
            .collect::<Vec<_>>(),
        before
    );
}

/// `push fp; mov fp, sp; r0 = 1; pop fp; ret` in one block, with `sp` the
/// stack pointer and the push `word` bytes wide.
fn pushed_frame_pointer(isa: Isa, sp: u16, frame: u16, word: u8) -> FunctionIr {
    let bits = word * 8;
    let step = |delta: i64| Stmt::Assign {
        dest: RegRef {
            index: sp,
            width: bits,
        },
        value: Expr::bin(BinOp::Add, Expr::reg(sp, bits), Expr::Const(delta as u64)),
        at: None,
    };
    let set = |index, value| Stmt::Assign {
        dest: RegRef { index, width: bits },
        value,
        at: None,
    };
    FunctionIr::single_block(
        isa,
        vec![
            step(-i64::from(word)),
            Stmt::Store {
                addr: Expr::reg(sp, bits),
                value: Expr::reg(frame, bits),
                width: word,
                at: None,
            },
            set(frame, Expr::reg(sp, bits)),
            set(0, Expr::Const(1)),
            set(
                frame,
                Expr::Load {
                    addr: Box::new(Expr::reg(sp, bits)),
                    width: word,
                    signed: false,
                },
            ),
            step(i64::from(word)),
            Stmt::Ret {
                value: Expr::reg(0, bits),
                at: None,
            },
        ],
    )
}

#[test]
fn elides_a_frame_pointer_pushed_through_the_stack_pointer_of_the_isa() {
    for isa in [Isa::X86_64, Isa::I386, Isa::AArch64] {
        let word = vlk_arch::arch::pointer_bytes(isa);
        let mut ir = pushed_frame_pointer(isa, vlk_arch::arch::stack_pointer(isa), RBP, word);
        super::elide_frame_pointer(&mut ir);
        assert_eq!(ir.blocks[0].stmts.len(), 2, "{isa:?}: {}", ir.render());
    }
    // On AArch64, registers 4 and 5 are general registers: x4 is no stack
    // pointer, and storing x5 through it is no push.
    let mut ir = pushed_frame_pointer(Isa::AArch64, RSP, RBP, 8);
    super::elide_frame_pointer(&mut ir);
    assert_eq!(ir.blocks[0].stmts.len(), 7, "{}", ir.render());
    // A push is as wide as a pointer.
    let mut ir = pushed_frame_pointer(Isa::X86_64, RSP, RBP, 4);
    super::elide_frame_pointer(&mut ir);
    assert_eq!(ir.blocks[0].stmts.len(), 7, "{}", ir.render());
}

/// Loads and stores through a register that holds a frame address address
/// the frame by the stack pointer.
#[test]
fn accesses_through_a_frame_address_register_use_the_stack_pointer() {
    let base = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(RSP, 64), Expr::Const(offset as u64));
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            adjust(-0x20),
            assign(1, base(8)),
            Stmt::Store {
                addr: Expr::bin(BinOp::Add, Expr::reg(1, 64), Expr::Const(4)),
                value: Expr::reg(7, 32),
                width: 4,
                at: None,
            },
            Stmt::Ret {
                value: Expr::Load {
                    addr: Box::new(Expr::reg(1, 64)),
                    width: 8,
                    signed: false,
                },
                at: None,
            },
        ],
    );
    rebase_frame_accesses(&mut ir);
    let stmts = &ir.blocks[0].stmts;
    assert!(
        matches!(&stmts[2], Stmt::Store { addr, .. } if *addr == base(0xc)),
        "{}",
        ir.render()
    );
    assert!(
        matches!(&stmts[3], Stmt::Ret { value: Expr::Load { addr, .. }, .. } if **addr == base(8)),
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
            Stmt::Store {
                addr: Expr::reg(7, 64),
                value: Expr::Const(1),
                width: 4,
                at: None,
            },
            Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            },
        ],
    );
    let before = ir.render();
    rebase_frame_accesses(&mut ir);
    assert_eq!(ir.render(), before);
}

fn escaped_frame(between: Vec<Stmt>) -> FunctionIr {
    // [sp-16] = sp-32 lets the frame be read through the pointer in [sp-16].
    let mut stmts = vec![store(-16, slot(-32), 8), store(-8, Expr::reg(0, 64), 8)];
    stmts.extend(between);
    stmts.extend([
        store(-8, Expr::reg(1, 64), 8),
        Stmt::Ret {
            value: load(-8, 8),
            at: None,
        },
    ]);
    FunctionIr::single_block(Isa::AArch64, stmts)
}

#[test]
fn drops_a_store_overwritten_in_an_escaped_frame() {
    let mut ir = escaped_frame(vec![assign(2, load(-16, 8))]);
    drop_dead_frame_stores(&mut ir);
    assert_eq!(ir.blocks[0].stmts.len(), 4, "{}", ir.render());
}

#[test]
fn keeps_a_store_a_pointer_may_read_in_an_escaped_frame() {
    let mut ir = escaped_frame(vec![assign(
        2,
        Expr::Load {
            addr: Box::new(load(-16, 8)),
            width: 8,
            signed: false,
        },
    )]);
    drop_dead_frame_stores(&mut ir);
    assert_eq!(ir.blocks[0].stmts.len(), 5, "{}", ir.render());
}
