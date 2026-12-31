use super::settle;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, RegRef, Stmt, StmtKind};

/// How far the stack pointer is from its value on entry as each block is entered.
fn entries(ir: &FunctionIr) -> Vec<Option<i64>> {
    vlk_ir::ir::frame::displacements(ir)
        .iter()
        .map(|block| block[0])
        .collect()
}

#[test]
fn rounding_the_stack_pointer_moves_it_by_what_the_entry_alignment_fixes() {
    use vlk_ir::ir::frame::{Address, Rules};
    use vlk_types::types::EntryAlignment;
    let rules = |isa, alignment: Option<(u64, u64)>| {
        let mut ir = FunctionIr::single_block(isa, Vec::new());
        ir.frame.entry_alignment =
            alignment.map(|(residue, modulus)| EntryAlignment { residue, modulus });
        Rules::of(&ir)
    };
    let round = |rules: Rules, from: i64, mask: u64| {
        rules
            .with_bits(BinOp::And, Address::stack(from), mask)?
            .stack()
    };
    let down = |bytes: u64| bytes.wrapping_neg();
    let called = rules(Isa::X86_64, Some((8, 16)));
    // After `push rbp` the stack pointer is aligned already; one slot
    // lower it is 8 past a multiple of 16.
    assert_eq!(round(called, -8, down(16)), Some(-8));
    assert_eq!(round(called, -16, down(16)), Some(-24));
    // The kernel's entry leaves it aligned: past the argument count it is not.
    let entered = rules(Isa::X86_64, Some((0, 16)));
    assert_eq!(round(entered, 8, down(16)), Some(0));
    // A mask finer than what is known, or nothing known.
    assert_eq!(round(called, -8, down(32)), None);
    assert_eq!(round(rules(Isa::X86_64, None), -8, down(16)), None);
    // A 32-bit mask keeps a 32-bit address's high half.
    let i386 = rules(Isa::I386, Some((0, 4)));
    assert_eq!(round(i386, -6, 0xffff_fffc), Some(-8));
    assert_eq!(round(i386, -8, 0xffff_fff0), None);
}

#[test]
fn a_slot_is_the_stack_pointer_and_constants() {
    let sp = 31;
    for frame in [i64::MIN, -16, 0, 16, i64::MAX] {
        assert_eq!(
            vlk_ir::ir::frame::frame_slot(&Expr::reg(sp, 64), frame, sp),
            Some(frame)
        );
        for delta in [i64::MIN, -1, 0, 1, i64::MAX] {
            let constant = Expr::number(delta as u64);
            for (address, slot) in [
                (
                    Expr::bin(BinOp::Add, Expr::reg(sp, 64), constant.clone()),
                    frame.checked_add(delta),
                ),
                (
                    Expr::bin(BinOp::Add, constant.clone(), Expr::reg(sp, 64)),
                    frame.checked_add(delta),
                ),
                (
                    Expr::bin(BinOp::Sub, Expr::reg(sp, 64), constant),
                    frame.checked_sub(delta),
                ),
            ] {
                assert_eq!(
                    vlk_ir::ir::frame::frame_slot(&address, frame, sp),
                    slot,
                    "{address:?}"
                );
            }
        }
        for base in [Expr::reg(sp, 32), Expr::reg(0, 64), Expr::number(0)] {
            assert_eq!(vlk_ir::ir::frame::frame_slot(&base, frame, sp), None);
            for op in [BinOp::Add, BinOp::Sub] {
                let address = Expr::bin(op, base.clone(), Expr::number(8));
                assert_eq!(vlk_ir::ir::frame::frame_slot(&address, frame, sp), None);
            }
        }
        for address in [
            Expr::bin(BinOp::Sub, Expr::number(8), Expr::reg(sp, 64)),
            Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::reg(0, 64)),
        ] {
            assert_eq!(vlk_ir::ir::frame::frame_slot(&address, frame, sp), None);
        }
    }
}

#[test]
fn a_landing_pad_reads_its_call_sites_frame_through_the_frame_pointer() {
    const RSP: RegisterIndex = 4;
    const RBP: RegisterIndex = 5;
    let at = |base: RegisterIndex, offset: i64| {
        Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::number(offset as u64))
    };
    let assign = |index, value| Stmt::assign(RegRef::new(index, 64), value);
    let call = Stmt::from(Call {
        target: Some(0x1000),
        args: Some(Vec::new()),
        outputs: vlk_ir::ir::fallback_call_outputs(
            vlk_types::types::Convention::SysV,
            vlk_base::target::Isa::X86_64,
            None,
        ),
        ..Call::new(
            vlk_types::types::CallKind::Invoke,
            vlk_types::types::Convention::SysV,
        )
    });
    // push rbp; mov rbp, rsp; [rbp-8] = edi; call f; ... ret, and a pad
    // at 0x40 for the call that reads [rbp-8].
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(RSP, at(RSP, -8)),
            Stmt::store(Expr::reg(RSP, 64), Expr::reg(RBP, 64), 8),
            assign(RBP, Expr::reg(RSP, 64)),
            assign(RSP, at(RSP, -0x10)),
            Stmt::store(at(RBP, -8), Expr::reg(7, 64), 8),
            call,
            assign(RSP, at(RSP, 0x10)),
            assign(RBP, Expr::load(Expr::reg(RSP, 64), 8)),
            assign(RSP, at(RSP, 8)),
            Stmt::ret(Expr::number(0)),
        ],
    );
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 0x40,
        stmts: vec![Stmt::ret(Expr::load(at(RBP, -8), 8))],
    });
    ir.code.landing_pads = vec![(0x40, vec![(0x0, 0x10)])];

    settle(&mut ir);

    let reads_rbp = ir.code.blocks[1]
        .stmts
        .iter()
        .any(|stmt| vlk_ir::ir::visit::statement_reads(stmt).contains(&RBP));
    assert!(!reads_rbp, "{}", ir.render());
}

#[test]
fn code_after_a_landing_pad_reads_the_frame_through_the_frame_pointer() {
    const RSP: RegisterIndex = 4;
    const RBP: RegisterIndex = 5;
    let at = |base: RegisterIndex, offset: i64| {
        Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::number(offset as u64))
    };
    let assign = |index, value| Stmt::assign(RegRef::new(index, 64), value);
    let call = Stmt::from(Call {
        target: Some(0x1000),
        args: Some(Vec::new()),
        outputs: vlk_ir::ir::fallback_call_outputs(
            vlk_types::types::Convention::SysV,
            vlk_base::target::Isa::X86_64,
            None,
        ),
        ..Call::new(
            vlk_types::types::CallKind::Invoke,
            vlk_types::types::Convention::SysV,
        )
    });
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(RSP, at(RSP, -8)),
            Stmt::store(Expr::reg(RSP, 64), Expr::reg(RBP, 64), 8),
            assign(RBP, Expr::reg(RSP, 64)),
            assign(RSP, at(RSP, -0x10)),
            Stmt::store(at(RBP, -8), Expr::reg(7, 64), 8),
            call,
            assign(RSP, at(RSP, 0x10)),
            assign(RBP, Expr::load(Expr::reg(RSP, 64), 8)),
            assign(RSP, at(RSP, 8)),
            Stmt::ret(Expr::number(0)),
        ],
    );
    // The pad at 0x40 goes on to 0x50, which only the pad reaches.
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 0x40,
        stmts: vec![Stmt::branch(0x50)],
    });
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 0x50,
        stmts: vec![Stmt::ret(Expr::load(at(RBP, -8), 8))],
    });
    ir.code.landing_pads = vec![(0x40, vec![(0x0, 0x10)])];

    settle(&mut ir);

    let reads_rbp = ir.code.blocks[2]
        .stmts
        .iter()
        .any(|stmt| vlk_ir::ir::visit::statement_reads(stmt).contains(&RBP));
    assert!(!reads_rbp, "{}", ir.render());
}

#[test]
fn a_landing_pad_starts_in_the_frame_of_the_call_that_unwinds_into_it() {
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt {
                at: Some(0x0),
                kind: StmtKind::Assign {
                    dest: RegRef::new(sp, 64),
                    value: Expr::bin(
                        BinOp::Add,
                        Expr::reg(sp, 64),
                        Expr::number(-0x60_i64 as u64),
                    ),
                },
            },
            invoke(Isa::AArch64, 0x8, 0),
            Stmt {
                at: Some(0xc),
                kind: StmtKind::Ret {
                    instruction: None,
                    value: Expr::number(0),
                },
            },
        ],
    );
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 0x40,
        stmts: vec![Stmt {
            at: Some(0x40),
            kind: StmtKind::Ret {
                instruction: None,
                value: Expr::number(1),
            },
        }],
    });
    ir.code.landing_pads = vec![(0x40, vec![(0x8, 0xc)])];
    assert_eq!(entries(&ir), vec![Some(0), Some(-0x60)]);
}

fn invoke(isa: Isa, at: u64, pushed_args: u64) -> Stmt {
    let convention = match isa {
        Isa::AArch64 => vlk_types::types::Convention::Aapcs64,
        _ => vlk_types::types::Convention::SysV,
    };
    Stmt {
        at: Some(at),
        kind: StmtKind::Call(Box::new(Call {
            outputs: vlk_ir::ir::fallback_call_outputs(convention, isa, None),
            pushed_args,
            ..Call::to(0x1000, convention).with_args(Vec::new())
        })),
    }
}

#[test]
fn a_landing_pad_takes_the_frame_of_every_call_less_the_arguments_pushed_for_it() {
    // sub rsp, 0x20; call f; push; push; call g; add rsp, 0x10; ret, both calls
    // unwinding into the pad at 0x40, which the unwinder enters 0x20 below the entry
    // from either once it takes g's two pushed arguments off the stack.
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let moves = |by: i64, at: u64| Stmt {
        at: Some(at),
        kind: StmtKind::Assign {
            dest: RegRef::new(sp, 64),
            value: Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(by as u64)),
        },
    };
    let function = |pushed_args| {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                moves(-0x20, 0x0),
                invoke(Isa::X86_64, 0x4, 0),
                moves(-0x8, 0x9),
                moves(-0x8, 0xa),
                invoke(Isa::X86_64, 0xb, pushed_args),
                moves(0x10, 0x10),
                Stmt {
                    at: Some(0x14),
                    kind: StmtKind::Ret {
                        instruction: None,
                        value: Expr::number(0),
                    },
                },
            ],
        );
        ir.code.blocks.push(vlk_ir::ir::Block {
            start: 0x40,
            stmts: vec![Stmt {
                at: Some(0x40),
                kind: StmtKind::Ret {
                    instruction: None,
                    value: Expr::number(1),
                },
            }],
        });
        ir.code.landing_pads = vec![(0x40, vec![(0x4, 0x18)])];
        ir
    };
    assert_eq!(entries(&function(0x10)), vec![Some(0), Some(-0x20)]);
    // Calls that enter the pad at different depths leave its frame unknown.
    assert_eq!(entries(&function(0)), vec![Some(0), None]);
    // A tail call after the frame is taken down unwinds to the caller.
    let mut tail = function(0x10);
    let mut jump = invoke(Isa::X86_64, 0x12, 0);
    if let Some(Call { kind, .. }) = jump.call_mut() {
        *kind = vlk_types::types::CallKind::Tail;
    }
    tail.code.blocks[0].stmts.insert(6, moves(0x20, 0x11));
    tail.code.blocks[0].stmts.insert(7, jump);
    assert_eq!(entries(&tail), vec![Some(0), Some(-0x20)]);
    // Settling the frame keeps the stack pointer still, so nothing is pushed, and
    // each call keeps how far below the entry the stack pointer was when it was made.
    let mut settled = function(0x10);
    settle(&mut settled);
    let mut depths = Vec::new();
    for stmt in settled.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let Some(Call {
            pushed_args,
            stack_depth,
            ..
        }) = stmt.call()
        {
            assert_eq!(*pushed_args, 0, "{}", settled.render());
            depths.push(*stack_depth);
        }
    }
    assert_eq!(depths, [0x20, 0x30], "{}", settled.render());
}

#[test]
fn a_conflict_found_in_the_last_sweep_reaches_the_blocks_after_it() {
    // The block at 0x30 is entered only from 0x40, laid out after it, and branches back
    // to 0x10 with the stack pointer 8 lower; 0x10 and everything it reaches is unknown.
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let br = |target| Stmt::branch(target);
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    ir.code.blocks = [
        (0x00, vec![]),
        (0x10, vec![]),
        (0x20, vec![br(0x40)]),
        (
            0x30,
            vec![
                Stmt::assign(
                    RegRef::new(sp, 64),
                    Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(-8_i64 as u64)),
                ),
                br(0x10),
            ],
        ),
        (
            0x40,
            vec![Stmt::brif(
                vlk_ir::ir::Cond::Ne,
                Expr::reg(0, 64),
                Expr::number(0),
                0x30,
            )],
        ),
        (0x50, vec![Stmt::ret(Expr::number(0))]),
    ]
    .into_iter()
    .map(|(start, stmts)| vlk_ir::ir::Block { start, stmts })
    .collect();
    assert_eq!(entries(&ir), vec![Some(0), None, None, None, None, None]);
}

#[test]
fn a_stack_pointer_set_from_a_narrow_copy_moves_by_its_displacement() {
    let isa = Isa::Wasm32;
    let sp = vlk_arch::arch::stack_pointer(isa);
    let copy = vlk_ir::ir::VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        isa,
        vec![
            Stmt::assign(
                RegRef::new(copy, 32),
                Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(-16i64 as u64)),
            ),
            Stmt::assign(RegRef::new(sp, 64), Expr::reg(copy, 32)),
            Stmt::ret(Expr::number(0)),
        ],
    );
    settle(&mut ir);
    assert_eq!(
        ir.code.blocks[0].stmts,
        [Stmt::ret(Expr::number(0),)],
        "{}",
        ir.render()
    );
    assert_eq!(ir.frame.bottom, -16);
}

/// Code that a signal handler has another function call returns past what the handler pushed.
#[test]
fn a_return_that_leaves_the_stack_pointer_elsewhere_keeps_its_move() {
    let isa = Isa::AArch64;
    let sp = vlk_arch::arch::stack_pointer(isa);
    let at = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let moved = |by: i64| Stmt::assign(RegRef::new(sp, 64), at(by));
    let function = |up: i64| {
        let mut ir = FunctionIr::single_block(
            isa,
            vec![
                moved(-0xf0),
                Stmt::store(at(8), Expr::reg(0, 64), 8),
                Stmt::branch(0x10),
            ],
        );
        ir.code.blocks.push(vlk_ir::ir::Block {
            start: 0x10,
            stmts: vec![moved(up), Stmt::branch(0x20)],
        });
        ir.code.blocks.push(vlk_ir::ir::Block {
            start: 0x20,
            stmts: vec![Stmt::ret(Expr::load(at(8 - up), 8))],
        });
        ir.frame.returns_moved = vlk_ir::ir::frame::returns_moved(&ir);
        ir
    };
    for (up, left) in [(0x100, Some(moved(0x10))), (0xf0, None)] {
        let mut ir = function(up);
        assert_eq!(ir.frame.returns_moved, left.is_some());
        crate::passes::dce::dce(&mut ir);
        for _ in 0..2 {
            settle(&mut ir);
            let last = &ir.code.blocks[2].stmts;
            let stays = left.iter().any(|left| last.first() == Some(left));
            assert_eq!(stays, left.is_some(), "{}", ir.render());
            let place = if stays { -0xf8 } else { -0xe8 };
            assert_eq!(
                last.last(),
                Some(&Stmt::ret(Expr::load(at(place), 8))),
                "{}",
                ir.render()
            );
        }
    }
}

/// `push ebp; mov ebp, esp`, a local whose address leaves the function,
/// `mov esp, ebp; pop ebp`.
#[test]
fn a_saved_frame_pointer_goes_with_its_restore_where_a_local_escapes() {
    const ESP: RegisterIndex = 4;
    const EBP: RegisterIndex = 5;
    let word = |expr| Expr::bin(BinOp::And, expr, Expr::number(0xffff_ffff));
    let at = |base: RegisterIndex, offset: i64| {
        word(Expr::bin(
            BinOp::Add,
            Expr::reg(base, 64),
            Expr::number(offset as u64),
        ))
    };
    let assign = |index, value| Stmt::assign(RegRef::new(index, 64), value);
    let store = |addr, value| Stmt::store(addr, value, 4);
    let load = |addr| Expr::load(addr, 4);
    let mut ir = FunctionIr::single_block(
        Isa::I386,
        vec![
            assign(ESP, at(ESP, -4)),
            store(Expr::reg(ESP, 64), Expr::reg(EBP, 64)),
            assign(EBP, Expr::reg(ESP, 64)),
            assign(ESP, at(ESP, -8)),
            // The address of the local at -4(%ebp) goes to memory elsewhere.
            store(at(EBP, -4), Expr::number(5)),
            store(Expr::number(0x4000), at(EBP, -4)),
            assign(0, load(at(EBP, -4))),
            assign(ESP, Expr::reg(EBP, 64)),
            assign(EBP, load(Expr::reg(ESP, 64))),
            assign(ESP, at(ESP, 4)),
            Stmt::ret(Expr::reg(0, 64)),
        ],
    );
    settle(&mut ir);
    assert!(
        !ir.code.blocks[0]
            .stmts
            .iter()
            .any(|stmt| vlk_ir::ir::visit::statement_reads_register(stmt, EBP)),
        "{}",
        ir.render()
    );
}

/// `push ebp; mov ebp, esp; and esp, -8; sub esp, 8; mov [esp+4], eax;
/// mov eax, [esp+4]; leave; ret`: rounding leaves the local where the
/// alignment on entry puts it, and the function without its stack pointer.
#[test]
fn an_i386_frame_rounded_down_keeps_its_locals() {
    const EAX: RegisterIndex = 0;
    const ESP: RegisterIndex = 4;
    const EBP: RegisterIndex = 5;
    let assign = |index, value| Stmt::assign(RegRef::new(index, 64), value);
    let at = |base: RegisterIndex, offset: i64| {
        Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::number(offset as u64))
    };
    let store = |addr, value| Stmt::store(addr, value, 4);
    let load = |addr| Expr::load(addr, 4);
    let code = vec![
        assign(ESP, at(ESP, -4)),
        store(Expr::reg(ESP, 64), Expr::reg(EBP, 64)),
        assign(EBP, Expr::reg(ESP, 64)),
        assign(
            ESP,
            Expr::bin(BinOp::And, Expr::reg(ESP, 64), Expr::number(0xffff_fff8)),
        ),
        assign(ESP, at(ESP, -8)),
        store(at(ESP, 4), Expr::reg(EAX, 64)),
        assign(EAX, load(at(ESP, 4))),
        assign(ESP, Expr::reg(EBP, 64)),
        assign(EBP, load(Expr::reg(ESP, 64))),
        assign(ESP, at(ESP, 4)),
        Stmt::ret(Expr::reg(EAX, 64)),
    ];
    let settled = |alignment| {
        let mut ir = FunctionIr::single_block(Isa::I386, code.clone());
        ir.frame.entry_alignment = alignment;
        settle(&mut ir);
        ir.code.blocks[0]
            .stmts
            .iter()
            .all(|stmt| !matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == ESP))
    };
    let aligned = |residue, modulus| Some(vlk_types::types::EntryAlignment { residue, modulus });
    assert!(settled(aligned(12, 16)));
    assert!(!settled(aligned(0, 4)));
}
