use super::settle;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt};

#[test]
fn rounding_the_stack_pointer_moves_it_by_what_the_entry_alignment_fixes() {
    use super::{Stack, Step};
    use vlk_types::types::EntryAlignment;
    let stack = |isa, alignment: Option<(u64, u64)>| {
        let mut ir = FunctionIr::single_block(isa, Vec::new());
        ir.entry_alignment =
            alignment.map(|(residue, modulus)| EntryAlignment { residue, modulus });
        Stack::of(&ir)
    };
    let sp = |isa| vlk_arch::arch::stack_pointer(isa);
    let with =
        |isa, op, constant: u64| Expr::bin(op, Expr::reg(sp(isa), 64), Expr::Const(constant));
    let round = |isa, bytes: u64| with(isa, BinOp::And, bytes.wrapping_neg());
    let called = stack(Isa::X86_64, Some((8, 16)));
    // After `push rbp` the stack pointer is aligned already; one slot
    // lower it is 8 past a multiple of 16.
    assert_eq!(called.step(-8, &round(Isa::X86_64, 16)), Step::Moves(-8));
    assert_eq!(called.step(-16, &round(Isa::X86_64, 16)), Step::Moves(-24));
    // The kernel's entry leaves it aligned: past the argument count it is not.
    let entered = stack(Isa::X86_64, Some((0, 16)));
    assert_eq!(entered.step(8, &round(Isa::X86_64, 16)), Step::Moves(0));
    // A mask finer than what is known, or nothing known.
    assert_eq!(called.step(-8, &round(Isa::X86_64, 32)), Step::Unknown);
    assert_eq!(
        stack(Isa::X86_64, None).step(-8, &round(Isa::X86_64, 16)),
        Step::Unknown
    );
    assert_eq!(
        called.step(0, &with(Isa::X86_64, BinOp::Sub, 24)),
        Step::Moves(-24)
    );
    assert_eq!(
        called.step(0, &with(Isa::X86_64, BinOp::Add, 8)),
        Step::Moves(8)
    );
    assert_eq!(
        called.step(0, &with(Isa::X86_64, BinOp::Or, 8)),
        Step::Unknown
    );
    assert_eq!(called.step(0, &Expr::reg(5, 64)), Step::Other);
    // A 32-bit mask keeps a 32-bit address's high half.
    let i386 = stack(Isa::I386, Some((0, 4)));
    assert_eq!(
        i386.step(-6, &with(Isa::I386, BinOp::And, 0xffff_fffc)),
        Step::Moves(-8)
    );
    assert_eq!(
        i386.step(-8, &with(Isa::I386, BinOp::And, 0xffff_fff0)),
        Step::Unknown
    );
}

#[test]
fn a_landing_pad_reads_its_call_sites_frame_through_the_frame_pointer() {
    const RSP: u16 = 4;
    const RBP: u16 = 5;
    let at = |base: u16, offset: i64| {
        Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::Const(offset as u64))
    };
    let assign = |index, value| Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    };
    let call = Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention: vlk_types::types::Convention::SysV,
        args: Some(Vec::new()),
        floats_named: false,
        outputs: vlk_ir::ir::fallback_call_outputs(
            vlk_types::types::Convention::SysV,
            vlk_base::target::Isa::X86_64,
            None,
        ),
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    };
    // push rbp; mov rbp, rsp; [rbp-8] = edi; call f; ... ret, and a pad
    // at 0x40 for the call that reads [rbp-8].
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(RSP, at(RSP, -8)),
            Stmt::Store {
                addr: Expr::reg(RSP, 64),
                value: Expr::reg(RBP, 64),
                width: 8,
                at: None,
            },
            assign(RBP, Expr::reg(RSP, 64)),
            assign(RSP, at(RSP, -0x10)),
            Stmt::Store {
                addr: at(RBP, -8),
                value: Expr::reg(7, 64),
                width: 8,
                at: None,
            },
            call,
            assign(RSP, at(RSP, 0x10)),
            assign(
                RBP,
                Expr::Load {
                    addr: Box::new(Expr::reg(RSP, 64)),
                    width: 8,
                    signed: false,
                },
            ),
            assign(RSP, at(RSP, 8)),
            Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            },
        ],
    );
    ir.blocks.push(vlk_ir::ir::Block {
        start: 0x40,
        stmts: vec![Stmt::Ret {
            value: Expr::Load {
                addr: Box::new(at(RBP, -8)),
                width: 8,
                signed: false,
            },
            at: None,
        }],
    });
    ir.landing_pads = vec![(0x40, vec![(0x0, 0x10)])];

    settle(&mut ir);

    let reads_rbp = ir.blocks[1]
        .stmts
        .iter()
        .any(|stmt| vlk_ir::ir::visit::statement_reads(stmt).contains(&RBP));
    assert!(!reads_rbp, "{}", ir.render());
}

#[test]
fn code_after_a_landing_pad_reads_the_frame_through_the_frame_pointer() {
    const RSP: u16 = 4;
    const RBP: u16 = 5;
    let at = |base: u16, offset: i64| {
        Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::Const(offset as u64))
    };
    let assign = |index, value| Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    };
    let call = Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention: vlk_types::types::Convention::SysV,
        args: Some(Vec::new()),
        floats_named: false,
        outputs: vlk_ir::ir::fallback_call_outputs(
            vlk_types::types::Convention::SysV,
            vlk_base::target::Isa::X86_64,
            None,
        ),
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    };
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(RSP, at(RSP, -8)),
            Stmt::Store {
                addr: Expr::reg(RSP, 64),
                value: Expr::reg(RBP, 64),
                width: 8,
                at: None,
            },
            assign(RBP, Expr::reg(RSP, 64)),
            assign(RSP, at(RSP, -0x10)),
            Stmt::Store {
                addr: at(RBP, -8),
                value: Expr::reg(7, 64),
                width: 8,
                at: None,
            },
            call,
            assign(RSP, at(RSP, 0x10)),
            assign(
                RBP,
                Expr::Load {
                    addr: Box::new(Expr::reg(RSP, 64)),
                    width: 8,
                    signed: false,
                },
            ),
            assign(RSP, at(RSP, 8)),
            Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            },
        ],
    );
    // The pad at 0x40 goes on to 0x50, which only the pad reaches.
    ir.blocks.push(vlk_ir::ir::Block {
        start: 0x40,
        stmts: vec![Stmt::Br {
            target: Some(0x50),
            at: None,
        }],
    });
    ir.blocks.push(vlk_ir::ir::Block {
        start: 0x50,
        stmts: vec![Stmt::Ret {
            value: Expr::Load {
                addr: Box::new(at(RBP, -8)),
                width: 8,
                signed: false,
            },
            at: None,
        }],
    });
    ir.landing_pads = vec![(0x40, vec![(0x0, 0x10)])];

    settle(&mut ir);

    let reads_rbp = ir.blocks[2]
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
            Stmt::Assign {
                dest: RegRef {
                    index: sp,
                    width: 64,
                },
                value: Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(-0x60_i64 as u64)),
                at: Some(0x0),
            },
            invoke(Isa::AArch64, 0x8, 0),
            Stmt::Ret {
                value: Expr::Const(0),
                at: Some(0xc),
            },
        ],
    );
    ir.blocks.push(vlk_ir::ir::Block {
        start: 0x40,
        stmts: vec![Stmt::Ret {
            value: Expr::Const(1),
            at: Some(0x40),
        }],
    });
    ir.landing_pads = vec![(0x40, vec![(0x8, 0xc)])];
    assert_eq!(
        super::block_entry_frame_offsets(&ir, sp),
        vec![Some(0), Some(-0x60)]
    );
}

fn invoke(isa: Isa, at: u64, pushed_args: u64) -> Stmt {
    let convention = match isa {
        Isa::AArch64 => vlk_types::types::Convention::Aapcs64,
        _ => vlk_types::types::Convention::SysV,
    };
    Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention,
        args: Some(Vec::new()),
        floats_named: false,
        outputs: vlk_ir::ir::fallback_call_outputs(convention, isa, None),
        clobbers: None,
        via: None,
        pushed_args,
        stack_depth: 0,
        argument_bytes: None,
        at: Some(at),
    }
}

#[test]
fn a_landing_pad_takes_the_frame_of_every_call_less_the_arguments_pushed_for_it() {
    // sub rsp, 0x20; call f; push; push; call g; add rsp, 0x10; ret, both calls
    // unwinding into the pad at 0x40, which the unwinder enters 0x20 below the entry
    // from either once it takes g's two pushed arguments off the stack.
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let moves = |by: i64, at: u64| Stmt::Assign {
        dest: RegRef {
            index: sp,
            width: 64,
        },
        value: Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(by as u64)),
        at: Some(at),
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
                Stmt::Ret {
                    value: Expr::Const(0),
                    at: Some(0x14),
                },
            ],
        );
        ir.blocks.push(vlk_ir::ir::Block {
            start: 0x40,
            stmts: vec![Stmt::Ret {
                value: Expr::Const(1),
                at: Some(0x40),
            }],
        });
        ir.landing_pads = vec![(0x40, vec![(0x4, 0x18)])];
        ir
    };
    assert_eq!(
        super::block_entry_frame_offsets(&function(0x10), sp),
        vec![Some(0), Some(-0x20)]
    );
    // Calls that enter the pad at different depths leave its frame unknown.
    assert_eq!(
        super::block_entry_frame_offsets(&function(0), sp),
        vec![Some(0), None]
    );
    // A tail call after the frame is taken down unwinds to the caller.
    let mut tail = function(0x10);
    let mut jump = invoke(Isa::X86_64, 0x12, 0);
    if let Stmt::Call { kind, .. } = &mut jump {
        *kind = vlk_types::types::CallKind::Tail;
    }
    tail.blocks[0].stmts.insert(6, moves(0x20, 0x11));
    tail.blocks[0].stmts.insert(7, jump);
    assert_eq!(
        super::block_entry_frame_offsets(&tail, sp),
        vec![Some(0), Some(-0x20)]
    );
    // Settling the frame keeps the stack pointer still, so nothing is pushed, and
    // each call keeps how far below the entry the stack pointer was when it was made.
    let mut settled = function(0x10);
    settle(&mut settled);
    let mut depths = Vec::new();
    for stmt in settled.blocks.iter().flat_map(|block| &block.stmts) {
        if let Stmt::Call {
            pushed_args,
            stack_depth,
            ..
        } = stmt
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
    let br = |target| Stmt::Br {
        target: Some(target),
        at: None,
    };
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    ir.blocks = [
        (0x00, vec![]),
        (0x10, vec![]),
        (0x20, vec![br(0x40)]),
        (
            0x30,
            vec![
                Stmt::Assign {
                    dest: RegRef {
                        index: sp,
                        width: 64,
                    },
                    value: Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(-8_i64 as u64)),
                    at: None,
                },
                br(0x10),
            ],
        ),
        (
            0x40,
            vec![Stmt::Brif {
                cond: vlk_ir::ir::Cond::Ne,
                lhs: Expr::reg(0, 64),
                rhs: Expr::Const(0),
                target: 0x30,
                at: None,
            }],
        ),
        (
            0x50,
            vec![Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            }],
        ),
    ]
    .into_iter()
    .map(|(start, stmts)| vlk_ir::ir::Block { start, stmts })
    .collect();
    assert_eq!(
        super::block_entry_frame_offsets(&ir, sp),
        vec![Some(0), None, None, None, None, None]
    );
}

#[test]
fn a_stack_pointer_set_from_a_narrow_copy_moves_by_its_displacement() {
    let isa = Isa::Wasm32;
    let sp = vlk_arch::arch::stack_pointer(isa);
    let copy = vlk_ir::ir::VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        isa,
        vec![
            Stmt::Assign {
                dest: RegRef {
                    index: copy,
                    width: 32,
                },
                value: Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(-16i64 as u64)),
                at: None,
            },
            Stmt::Assign {
                dest: RegRef {
                    index: sp,
                    width: 64,
                },
                value: Expr::reg(copy, 32),
                at: None,
            },
            Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            },
        ],
    );
    super::restore_from_copies(&mut ir);
    assert_eq!(
        ir.blocks[0].stmts[1],
        Stmt::Assign {
            dest: RegRef {
                index: sp,
                width: 64
            },
            value: Expr::Bin {
                op: BinOp::Add,
                lhs: Box::new(Expr::reg(sp, 64)),
                rhs: Box::new(Expr::Const(-16i64 as u64)),
            },
            at: None,
        },
        "{}",
        ir.render()
    );
}

/// `push ebp; mov ebp, esp`, a local whose address leaves the function,
/// `mov esp, ebp; pop ebp`.
#[test]
fn a_saved_frame_pointer_goes_with_its_restore_where_a_local_escapes() {
    const ESP: u16 = 4;
    const EBP: u16 = 5;
    let word = |expr| Expr::bin(BinOp::And, expr, Expr::Const(0xffff_ffff));
    let at = |base: u16, offset: i64| {
        word(Expr::bin(
            BinOp::Add,
            Expr::reg(base, 64),
            Expr::Const(offset as u64),
        ))
    };
    let assign = |index, value| Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    };
    let store = |addr, value| Stmt::Store {
        addr,
        value,
        width: 4,
        at: None,
    };
    let load = |addr| Expr::Load {
        addr: Box::new(addr),
        width: 4,
        signed: false,
    };
    let mut ir = FunctionIr::single_block(
        Isa::I386,
        vec![
            assign(ESP, at(ESP, -4)),
            store(Expr::reg(ESP, 64), Expr::reg(EBP, 64)),
            assign(EBP, Expr::reg(ESP, 64)),
            assign(ESP, at(ESP, -8)),
            // The address of the local at -4(%ebp) goes to memory elsewhere.
            store(at(EBP, -4), Expr::Const(5)),
            store(Expr::Const(0x4000), at(EBP, -4)),
            assign(0, load(at(EBP, -4))),
            assign(ESP, Expr::reg(EBP, 64)),
            assign(EBP, load(Expr::reg(ESP, 64))),
            assign(ESP, at(ESP, 4)),
            Stmt::Ret {
                value: Expr::reg(0, 64),
                at: None,
            },
        ],
    );
    super::settle_i386(&mut ir);
    assert!(
        !ir.blocks[0]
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
    const EAX: u16 = 0;
    const ESP: u16 = 4;
    const EBP: u16 = 5;
    let assign = |index, value| Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    };
    let at = |base: u16, offset: i64| {
        Expr::bin(
            BinOp::Add,
            Expr::reg(base, 64),
            Expr::constant(offset as u64),
        )
    };
    let store = |addr, value| Stmt::Store {
        addr,
        value,
        width: 4,
        at: None,
    };
    let load = |addr| Expr::Load {
        addr: Box::new(addr),
        width: 4,
        signed: false,
    };
    let code = vec![
        assign(ESP, at(ESP, -4)),
        store(Expr::reg(ESP, 64), Expr::reg(EBP, 64)),
        assign(EBP, Expr::reg(ESP, 64)),
        assign(
            ESP,
            Expr::bin(BinOp::And, Expr::reg(ESP, 64), Expr::Const(0xffff_fff8)),
        ),
        assign(ESP, at(ESP, -8)),
        store(at(ESP, 4), Expr::reg(EAX, 64)),
        assign(EAX, load(at(ESP, 4))),
        assign(ESP, Expr::reg(EBP, 64)),
        assign(EBP, load(Expr::reg(ESP, 64))),
        assign(ESP, at(ESP, 4)),
        Stmt::Ret {
            value: Expr::reg(EAX, 64),
            at: None,
        },
    ];
    let settled = |alignment| {
        let mut ir = FunctionIr::single_block(Isa::I386, code.clone());
        ir.entry_alignment = alignment;
        settle(&mut ir);
        ir.blocks[0]
            .stmts
            .iter()
            .all(|stmt| !matches!(stmt, Stmt::Assign { dest, .. } if dest.index == ESP))
    };
    let aligned = |residue, modulus| Some(vlk_types::types::EntryAlignment { residue, modulus });
    assert!(settled(aligned(12, 16)));
    assert!(!settled(aligned(0, 4)));
}
