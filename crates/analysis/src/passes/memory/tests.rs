use super::{forward_stored_values, fuse_load_op_store};
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Block, Call, Cond, Expr, FunctionIr, Origin, RegRef, Stmt, StmtKind};

fn slot(offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::number(offset as u64))
}

fn store(offset: i64, value: Expr, width: u8) -> Stmt {
    Stmt::store(slot(offset), value, width)
}

fn load(offset: i64, width: u8) -> Expr {
    Expr::load(slot(offset), width)
}

#[test]
fn an_update_read_again_after_its_store_is_not_fused() {
    let assign = |value| Stmt::assign(RegRef::new(0, 64), value);
    // t = *p; t = t + 1; *p = t; t = t & 0xff; return t;
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            assign(load(-8, 8)),
            assign(Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::number(1))),
            store(-8, Expr::reg(0, 64), 8),
            assign(Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::number(0xff))),
            Stmt::ret(Expr::reg(0, 64)),
        ],
    );

    fuse_load_op_store(&mut ir);

    assert_eq!(ir.code.blocks[0].stmts.len(), 5, "{}", ir.render());
}

#[test]
fn a_value_that_loads_its_own_slot_is_not_forwarded() {
    // c = c + 1; return c;
    let increment = Expr::bin(BinOp::Add, load(-8, 8), Expr::number(1));
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![store(-8, increment, 8), Stmt::ret(load(-8, 8))],
    );

    forward_stored_values(&mut ir);

    assert!(
        matches!(&ir.code.blocks[0].stmts[1].kind, StmtKind::Ret { value, .. } if *value == load(-8, 8)),
        "{}",
        ir.render()
    );
}

#[test]
fn a_store_through_a_pointer_that_may_overwrite_the_pointer_is_not_forwarded() {
    // *p = v + 3; return *p; with p kept in a slot the store may overwrite.
    let through = Expr::load(load(24, 4), 4);
    let mut ir = FunctionIr::single_block(
        Isa::PowerPc,
        vec![
            store(24, Expr::reg(0, 32), 4),
            Stmt::store(
                load(24, 4),
                Expr::bin(BinOp::Add, Expr::reg(1, 32), Expr::number(3)),
                4,
            ),
            Stmt::ret(through.clone()),
        ],
    );

    forward_stored_values(&mut ir);

    assert!(
        matches!(&ir.code.blocks[0].stmts[2].kind, StmtKind::Ret { value, .. } if *value == through),
        "{}",
        ir.render()
    );
}

#[test]
fn a_store_through_an_address_outside_the_frame_leaves_the_frame_slots() {
    // *p = v + 3; return *p; with p spilled to a frame slot and reloaded.
    use vlk_arch::arch::mips32::{FP, SP};
    let reg = |index| Expr::reg(index, 64);
    let at = |base, offset: i64| Expr::bin(BinOp::Add, reg(base), Expr::number(offset as u64));
    let word = |addr| Expr::load(addr, 4);
    let assign = |index, value| Stmt::assign(RegRef::new(index, 64), value);
    let store = |addr, value| Stmt::store(addr, value, 4);
    let open = || assign(SP, at(SP, -16));
    // Only the slot is forwarded: `*p` lies outside the frame and may be volatile.
    let reloaded = |prologue: Vec<Stmt>, base: RegisterIndex, spilled: Expr| {
        let pointer = word(at(base, 4));
        let mut stmts = prologue;
        stmts.extend([
            store(at(base, 4), spilled),
            store(pointer.clone(), at(5, 3)),
            Stmt::ret(word(pointer)),
        ]);
        let mut ir = FunctionIr::single_block(Isa::Mips32, stmts);
        forward_stored_values(&mut ir);
        match ir.code.blocks[0].stmts.last().map(|stmt| &stmt.kind) {
            Some(StmtKind::Ret {
                value: Expr::Load { addr, .. },
                ..
            }) => addr.as_ref().clone(),
            _ => panic!("{}", ir.render()),
        }
    };
    let forwarded = |prologue, base, spilled| {
        !vlk_ir::ir::visit::reads_memory(&reloaded(prologue, base, spilled))
    };
    // The slot below the entry stack pointer, from the stack pointer or a
    // frame pointer holding it.
    assert!(forwarded(vec![open()], SP, reg(4)));
    assert!(forwarded(vec![open(), assign(FP, reg(SP))], FP, reg(4)));
    // A slot past the entry stack pointer, which an argument may point to.
    assert!(!forwarded(Vec::new(), SP, reg(4)));
    // A frame pointer holding an argument rather than the stack pointer.
    assert!(!forwarded(vec![open(), assign(FP, reg(6))], FP, reg(4)));
    // A slot holding its own address then holds what is stored through it.
    assert_eq!(
        reloaded(vec![open(), assign(FP, reg(SP))], FP, at(FP, 4)),
        Expr::bin(BinOp::And, at(5, 3), Expr::number(0xffff_ffff))
    );
    // One holding an address the function handed out and loads back.
    let handed_out = store(Expr::number(0x1000), at(FP, 4));
    assert!(!forwarded(
        vec![open(), assign(FP, reg(SP)), handed_out],
        FP,
        word(Expr::number(0x1000))
    ));

    // A frame slot written; *p = v; return the slot.
    let past = |slot: i64, pointer: Expr| {
        let mut ir = FunctionIr::single_block(
            Isa::Mips32,
            vec![
                open(),
                store(at(SP, slot), reg(7)),
                assign(6, pointer),
                store(reg(6), reg(5)),
                Stmt::ret(word(at(SP, slot))),
            ],
        );
        forward_stored_values(&mut ir);
        ir.code.blocks[0].stmts.pop()
    };
    let held = |index| Some(Stmt::ret(Expr::reg(index, 32)));
    assert_eq!(past(4, reg(4)), held(7));
    assert_eq!(past(16, reg(4)), Some(Stmt::ret(word(at(SP, 16)))));
    assert_eq!(past(4, at(SP, 4)), held(5));
}

#[test]
fn a_value_read_from_memory_moves_only_into_its_slot_s_one_reader() {
    // local = *p; return f(local);
    let returned = |stored: Expr, value: Expr| {
        let mut ir =
            FunctionIr::single_block(Isa::AArch64, vec![store(-8, stored, 8), Stmt::ret(value)]);
        forward_stored_values(&mut ir);
        match &ir.code.blocks[0].stmts[1] {
            Stmt {
                kind: StmtKind::Ret { value, .. },
                ..
            } => value.clone(),
            other => panic!("{other:?}"),
        }
    };
    let read = Expr::load(Expr::reg(0, 64), 8);
    let twice = |value: Expr| Expr::bin(BinOp::Add, value.clone(), value);
    assert_eq!(returned(read.clone(), load(-8, 8)), read);
    assert_eq!(returned(read, twice(load(-8, 8))), twice(load(-8, 8)));
    // A value read from another slot is a variable read either way.
    assert_eq!(
        returned(load(-16, 8), twice(load(-8, 8))),
        twice(load(-16, 8))
    );
    assert_eq!(
        returned(Expr::reg(1, 64), twice(load(-8, 8))),
        twice(Expr::reg(1, 64))
    );
}

#[test]
fn a_forwarded_byte_is_extended_like_the_load() {
    let byte = |signed| Expr::Load {
        addr: Box::new(slot(-1)),
        width: 1,
        signed,
    };
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(-1, Expr::reg(0, 64), 1),
            Stmt::ret(Expr::bin(BinOp::Add, byte(true), byte(false))),
        ],
    );

    forward_stored_values(&mut ir);

    let expected = Expr::bin(
        BinOp::Add,
        Expr::SignExtend {
            value: Box::new(Expr::reg(0, 64)),
            width: 1,
        },
        Expr::reg(0, 8),
    );
    assert!(
        matches!(&ir.code.blocks[0].stmts[1].kind, StmtKind::Ret { value, .. } if *value == expected),
        "{}",
        ir.render()
    );
}

#[test]
fn a_value_whose_register_changes_is_not_forwarded() {
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(-8, Expr::reg(0, 64), 8),
            Stmt::assign(RegRef::new(0, 64), Expr::number(1)),
            Stmt::ret(load(-8, 8)),
        ],
    );

    forward_stored_values(&mut ir);

    assert!(
        matches!(&ir.code.blocks[0].stmts[2].kind, StmtKind::Ret { value, .. } if *value == load(-8, 8)),
        "{}",
        ir.render()
    );
}

#[test]
fn a_store_over_part_of_a_slot_stops_forwarding_it() {
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(-8, Expr::reg(0, 64), 8),
            store(-4, Expr::number(5), 4),
            Stmt::ret(load(-8, 8)),
        ],
    );

    forward_stored_values(&mut ir);

    assert!(
        matches!(&ir.code.blocks[0].stmts[2].kind, StmtKind::Ret { value, .. } if *value == load(-8, 8)),
        "{}",
        ir.render()
    );
}

#[test]
fn a_variable_kept_in_a_slot_across_blocks_reads_as_itself() {
    // v1 = *x0; *(sp - 8) = v1; f(); if (x2 != 0) { return *(sp - 8) }, the frame
    // settled with the call made 16 bytes down.
    let v1 = vlk_ir::ir::VARIABLE_BASE;
    let call = |stack_depth| {
        Stmt::from(Call {
            target: Some(0x1000),
            args: Some(Vec::new()),
            outputs: vlk_ir::ir::fallback_call_outputs(
                vlk_types::types::Convention::Aapcs64,
                vlk_base::target::Isa::AArch64,
                None,
            ),
            stack_depth,
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        })
    };
    let build = |second_store: bool, stack_depth: u64| {
        let mut first = vec![
            Stmt::assign(RegRef::new(v1, 64), Expr::load(Expr::reg(0, 64), 8)),
            store(-8, Expr::reg(v1, 64), 8),
            call(stack_depth),
        ];
        if second_store {
            first.push(store(-8, Expr::number(0), 8));
        }
        first.push(Stmt::brif(
            vlk_ir::ir::Cond::Eq,
            Expr::reg(2, 64),
            Expr::number(0),
            0x20,
        ));
        let mut ir = FunctionIr::single_block(Isa::AArch64, first);
        ir.code.blocks.push(vlk_ir::ir::Block {
            start: 0x10,
            stmts: vec![Stmt::ret(Expr::load(slot(-8), 8))],
        });
        ir.code.blocks.push(vlk_ir::ir::Block {
            start: 0x20,
            stmts: vec![Stmt::ret(Expr::number(0))],
        });
        ir
    };
    let mut ir = build(false, 16);
    super::forward_stored_values(&mut ir);
    crate::passes::frame::drop_dead_frame_stores(&mut ir);
    assert!(
        matches!(&ir.code.blocks[1].stmts[0].kind, StmtKind::Ret { value: Expr::Reg { index, .. }, .. } if *index == v1),
        "{}",
        ir.render()
    );
    assert!(
        !ir.code.blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(&stmt.kind, StmtKind::Store { .. })),
        "{}",
        ir.render()
    );
    // A slot stored twice holds what the later store left, and one below where the call
    // was made, what the callee left.
    let left = Expr::load(slot(-8), 8);
    for (second_store, stack_depth, expected) in [(true, 16, Expr::number(0)), (false, 0, left)] {
        let mut ir = build(second_store, stack_depth);
        super::forward_stored_values(&mut ir);
        assert_eq!(
            ir.code.blocks[1].stmts,
            [Stmt::ret(expected)],
            "{}",
            ir.render()
        );
    }
}
#[test]
fn call_forwarding_uses_all_semantic_outputs_not_renamed_physical_output_registers() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let mut outputs = vlk_ir::ir::fallback_call_outputs(
        vlk_types::types::Convention::Aapcs64,
        vlk_base::target::Isa::AArch64,
        Some([1].into_iter().collect()),
    );
    outputs[0].dest.index = variable;
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(16, Expr::reg(variable, 64), 8),
            store(24, Expr::reg(1, 64), 8),
            Stmt::from(Call {
                target: Some(0x1000),
                args: Some(Vec::new()),
                floats_named: true,
                clobbers: Some([1].into_iter().collect()),
                outputs,
                ..Call::new(
                    vlk_types::types::CallKind::Invoke,
                    vlk_types::types::Convention::Aapcs64,
                )
            }),
            Stmt::ret(Expr::bin(vlk_ir::ir::BinOp::Xor, load(16, 8), load(24, 8))),
        ],
    );
    forward_stored_values(&mut ir);
    assert!(
        matches!(ir.code.blocks[0].stmts.last(), Some(Stmt { kind: StmtKind::Ret { value, .. }, .. }) if *value == Expr::bin(vlk_ir::ir::BinOp::Xor, load(16, 8), Expr::reg(1, 64))),
        "{}",
        ir.render()
    );
}
#[test]
fn a_stored_load_is_not_forwarded_past_a_call_that_may_change_what_it_loads() {
    let call = Stmt::from(Call {
        target: Some(0x1000),
        args: Some(Vec::new()),
        floats_named: true,
        clobbers: Some(Default::default()),
        ..Call::new(
            vlk_types::types::CallKind::Invoke,
            vlk_types::types::Convention::Aapcs64,
        )
    });
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(32, Expr::load(Expr::reg(3, 64), 8), 8),
            call,
            Stmt::ret(load(32, 8)),
        ],
    );
    forward_stored_values(&mut ir);
    assert!(
        matches!(ir.code.blocks[0].stmts.last(), Some(Stmt { kind: StmtKind::Ret { value, .. }, .. }) if *value == load(32, 8)),
        "{}",
        ir.render()
    );
}

#[test]
fn a_slot_is_not_forwarded_past_a_call_that_may_write_its_results_there() {
    let call = Stmt::from(Call {
        target: Some(0x1000),
        args: Some(vec![Expr::number(2)]),
        floats_named: true,
        clobbers: Some(Default::default()),
        ..Call::new(
            vlk_types::types::CallKind::Invoke,
            vlk_types::types::Convention::GoAbi0,
        )
    });
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![store(32, Expr::number(13), 8), call, Stmt::ret(load(32, 8))],
    );
    ir.declaration.convention = vlk_types::types::Convention::GoAmd64;
    forward_stored_values(&mut ir);
    assert!(
        matches!(ir.code.blocks[0].stmts.last(), Some(Stmt { kind: StmtKind::Ret { value, .. }, .. }) if *value == load(32, 8)),
        "{}",
        ir.render()
    );
}

#[test]
fn a_slot_is_not_forwarded_past_a_call_that_may_write_it_as_a_stack_argument() {
    // Four long long arguments take r3 to r10, so a fifth, one element of the
    // arguments, travels in the caller's frame at sp+8, high word first.
    let sp = vlk_arch::arch::stack_pointer(Isa::PowerPc);
    let at = |offset: u64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset));
    let word = |offset| Expr::load(at(offset), 4);
    let pair = |high, low| crate::conventions::words::join(low, high);
    let mut args: Vec<Expr> = (0..4)
        .map(|pair_index| {
            pair(
                Expr::reg(2 * pair_index, 32),
                Expr::reg(2 * pair_index + 1, 32),
            )
        })
        .collect();
    args.push(pair(word(8), word(12)));
    let stored = |offset| Stmt::store(at(offset), Expr::reg(20, 32), 4);
    let forwarded_past_call = |offset: u64, args: Vec<Expr>| {
        let call = Stmt::from(Call {
            target: Some(0x1000),
            args: Some(args),
            floats_named: true,
            clobbers: Some(Default::default()),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::PowerPc,
            )
        });
        let mut ir = FunctionIr::single_block(
            Isa::PowerPc,
            vec![stored(offset), call, Stmt::ret(word(offset))],
        );
        forward_stored_values(&mut ir);
        !matches!(ir.code.blocks[0].stmts.last(), Some(Stmt { kind: StmtKind::Ret { value, .. }, .. }) if *value == word(offset))
    };
    // The callee owns its stack arguments and saves its return address at
    // sp+4; the caller keeps what lies past them.
    assert!(!forwarded_past_call(12, args.clone()));
    assert!(!forwarded_past_call(4, Vec::new()));
    assert!(forwarded_past_call(16, args));
    assert!(forwarded_past_call(8, Vec::new()));
}

#[test]
fn a_slot_is_forwarded_past_a_call_beyond_its_stack_arguments() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let at = |offset: u64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset));
    let slot = |offset| Expr::load(at(offset), 8);
    let forwarded_past_call = |offset: u64, args: usize| {
        let call = Stmt::from(Call {
            target: Some(0x1000),
            args: Some(vec![Expr::number(0); args]),
            floats_named: true,
            clobbers: Some(Default::default()),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::SysV,
            )
        });
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                Stmt::store(at(offset), Expr::reg(3, 64), 8),
                call,
                Stmt::ret(slot(offset)),
            ],
        );
        forward_stored_values(&mut ir);
        !matches!(ir.code.blocks[0].stmts.last(), Some(Stmt { kind: StmtKind::Ret { value, .. }, .. }) if *value == slot(offset))
    };
    // Arguments in registers leave the caller's frame alone; a seventh
    // travels at sp, which the callee owns.
    assert!(forwarded_past_call(0, 2));
    assert!(forwarded_past_call(0, 6));
    assert!(!forwarded_past_call(0, 7));
    assert!(forwarded_past_call(8, 7));
}

#[test]
fn a_big_endian_load_inside_a_wider_store_reads_those_bytes_of_its_value() {
    let sp = vlk_arch::arch::stack_pointer(Isa::PowerPc);
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let part = |shift: u64, mask: u64| {
        Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Shr, Expr::reg(3, 64), Expr::number(shift)),
            Expr::number(mask),
        )
    };
    for (big_endian, offset, width, signed, expected) in [
        (true, 4, 4, false, Some(Expr::reg(3, 32))),
        (true, 0, 4, false, Some(part(32, 0xffff_ffff))),
        (true, 6, 2, false, Some(Expr::reg(3, 16))),
        (true, 1, 1, false, Some(part(48, 0xff))),
        (
            true,
            4,
            4,
            true,
            Some(Expr::SignExtend {
                value: Box::new(Expr::reg(3, 64)),
                width: 4,
            }),
        ),
        (true, 6, 4, false, None),
        // Little-endian, memory is read as the target reads it.
        (false, 4, 4, false, None),
    ] {
        let read = Expr::Load {
            addr: Box::new(slot(-16 + offset)),
            width,
            signed,
        };
        let mut ir = FunctionIr::single_block(
            Isa::PowerPc,
            vec![
                Stmt::store(slot(-16), Expr::reg(3, 64), 8),
                Stmt::ret(read.clone()),
            ],
        );
        ir.big_endian = big_endian;
        forward_stored_values(&mut ir);
        let Some(Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        }) = ir.code.blocks[0].stmts.last()
        else {
            panic!("return");
        };
        assert_eq!(*value, expected.unwrap_or(read), "{}", ir.render());
    }
}

#[test]
fn a_big_endian_load_over_narrower_stores_joins_their_values() {
    let sp = vlk_arch::arch::stack_pointer(Isa::PowerPc);
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let store = |offset: i64, register: RegisterIndex, width: u8| {
        Stmt::store(slot(offset), Expr::reg(register, 64), width)
    };
    let part = |register: RegisterIndex, mask: u64, shift: u64| {
        let part = Expr::bin(BinOp::And, Expr::reg(register, 64), Expr::number(mask));
        if shift == 0 {
            part
        } else {
            Expr::bin(BinOp::Shl, part, Expr::number(shift))
        }
    };
    let words = Expr::bin(BinOp::Or, part(4, 0xffff_ffff, 0), part(3, 0xffff_ffff, 32));
    for (big_endian, stores, width, signed, expected) in [
        (true, vec![(-16, 3, 4), (-12, 4, 4)], 8, false, Some(words)),
        (
            true,
            vec![(-14, 4, 1), (-13, 5, 1), (-16, 3, 2)],
            4,
            true,
            Some(Expr::SignExtend {
                value: Box::new(Expr::bin(
                    BinOp::Or,
                    part(5, 0xff, 0),
                    Expr::bin(BinOp::Or, part(4, 0xff, 8), part(3, 0xffff, 16)),
                )),
                width: 4,
            }),
        ),
        // Bytes no store wrote, and a store that reaches past the load.
        (true, vec![(-16, 3, 4)], 8, false, None),
        (true, vec![(-16, 3, 2), (-14, 4, 4)], 4, false, None),
        // The later store wrote over part of the first.
        (
            true,
            vec![(-16, 3, 4), (-12, 4, 4), (-14, 5, 1)],
            8,
            false,
            None,
        ),
        (false, vec![(-16, 3, 4), (-12, 4, 4)], 8, false, None),
    ] {
        let read = Expr::Load {
            addr: Box::new(slot(-16)),
            width,
            signed,
        };
        let mut stmts: Vec<Stmt> = stores
            .into_iter()
            .map(|(offset, register, width)| store(offset, register, width))
            .collect();
        stmts.push(Stmt::ret(read.clone()));
        let mut ir = FunctionIr::single_block(Isa::PowerPc, stmts);
        ir.big_endian = big_endian;
        forward_stored_values(&mut ir);
        let Some(Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        }) = ir.code.blocks[0].stmts.last()
        else {
            panic!("return");
        };
        assert_eq!(*value, expected.unwrap_or(read), "{}", ir.render());
    }
}

/// An atomic add of x6 at x2, or an atomic store there.
fn atomic(op: vlk_ir::ir::AtomicOp) -> Stmt {
    let observed = op != vlk_ir::ir::AtomicOp::Store;
    Stmt::machine(
        vlk_ir::ir::MachineInstruction::Atomic {
            op,
            width: 8,
            ordering: vlk_ir::ir::Ordering::SeqCst,
        },
        vec![Expr::reg(2, 64), Expr::reg(6, 64)],
        if observed {
            vec![RegRef::new(8, 64)]
        } else {
            Vec::new()
        },
    )
}

fn shared(width: u8) -> Expr {
    Expr::load(Expr::reg(7, 64), width)
}

/// Another thread may change shared memory at an atomic, whatever address
/// the atomic names; only the unescaped frame stays the function's own.
#[test]
fn a_stored_value_is_forwarded_only_in_the_frame_and_past_an_atomic_only_in_the_private_frame() {
    use vlk_ir::ir::AtomicOp::Add;
    let frame = |barrier: Option<Stmt>| {
        let mut stmts = vec![store(-8, Expr::reg(6, 64), 8)];
        stmts.extend(barrier);
        stmts.push(Stmt::ret(load(-8, 8)));
        stmts
    };
    let pointer = |barrier: Option<Stmt>| {
        let mut stmts = vec![Stmt::store(Expr::reg(7, 64), Expr::reg(6, 64), 8)];
        stmts.extend(barrier);
        stmts.push(Stmt::ret(shared(8)));
        stmts
    };
    for (name, stmts, forwarded) in [
        ("a pointer with no atomic between", pointer(None), false),
        (
            "a pointer across an atomic",
            pointer(Some(atomic(Add))),
            false,
        ),
        ("a frame slot with no atomic between", frame(None), true),
        (
            "a frame slot across an atomic",
            frame(Some(atomic(Add))),
            true,
        ),
    ] {
        let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
        forward_stored_values(&mut ir);
        let returned = match ir.code.blocks[0].stmts.last() {
            Some(Stmt {
                kind: StmtKind::Ret { value, .. },
                ..
            }) => value,
            other => panic!("{name}: {other:?}"),
        };
        assert_eq!(
            *returned == Expr::reg(6, 64),
            forwarded,
            "{name}: {}",
            ir.render()
        );
    }
}

#[test]
fn a_load_update_store_fuses_across_an_atomic_only_in_the_private_frame() {
    use vlk_ir::ir::AtomicOp::{Add, Store};
    let temporary = |value| Stmt::assign(RegRef::new(0, 64), value);
    // t = *p; [atomic;] t = t + 1; *p = t; return 0;
    let update = |addr: Expr, barrier: Option<Stmt>| {
        let mut stmts = vec![temporary(Expr::load(addr.clone(), 8))];
        stmts.extend(barrier);
        stmts.extend([
            temporary(Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::number(1))),
            Stmt::store(addr, Expr::reg(0, 64), 8),
            Stmt::ret(Expr::number(0)),
        ]);
        stmts
    };
    let pointer = || Expr::reg(7, 64);
    let frame = || slot(-8);
    let mut on_slot = atomic(Add);
    *on_slot.operands_mut().into_iter().next().unwrap() = frame();
    for (name, stmts, fused) in [
        (
            "a pointer with no atomic between",
            update(pointer(), None),
            true,
        ),
        (
            "a pointer across an atomic store",
            update(pointer(), Some(atomic(Store))),
            false,
        ),
        (
            "a frame slot across an atomic store",
            update(frame(), Some(atomic(Store))),
            true,
        ),
        (
            "a frame slot across an atomic that writes another register",
            update(frame(), Some(atomic(Add))),
            true,
        ),
        (
            "a frame slot across an atomic on that slot",
            update(frame(), Some(on_slot)),
            false,
        ),
    ] {
        let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
        fuse_load_op_store(&mut ir);
        let left = ir.code.blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == 0));
        assert_eq!(!left, fused, "{name}: {}", ir.render());
    }
}

#[test]
fn a_load_outside_the_frame_reads_memory_again_after_a_store() {
    // *g = x0; *(sp - 8) = x1; return *g + *(sp - 8): g may be volatile, the slot is not.
    let global = || Expr::load(Expr::number(0x1000), 4);
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt::store(Expr::number(0x1000), Expr::reg(0, 64), 4),
            store(-8, Expr::reg(1, 64), 8),
            Stmt::ret(Expr::bin(BinOp::Add, global(), load(-8, 8))),
        ],
    );

    forward_stored_values(&mut ir);

    let expected = Expr::bin(BinOp::Add, global(), Expr::reg(1, 64));
    assert!(
        matches!(&ir.code.blocks[0].stmts[2].kind, StmtKind::Ret { value, .. } if *value == expected),
        "{}",
        ir.render()
    );
}

#[test]
fn a_store_through_a_register_holding_a_stack_address_is_forwarded() {
    // x9 = sp - 32; *(x9 + 8) = x0; return *(x9 + 8);
    let at = || Expr::bin(BinOp::Add, Expr::reg(9, 64), Expr::number(8));
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt::assign(RegRef::new(9, 64), slot(-32)),
            Stmt::store(at(), Expr::reg(0, 64), 8),
            Stmt::ret(Expr::load(at(), 8)),
        ],
    );

    forward_stored_values(&mut ir);

    assert!(
        matches!(&ir.code.blocks[0].stmts[2].kind, StmtKind::Ret { value, .. } if *value == Expr::reg(0, 64)),
        "{}",
        ir.render()
    );
}

/// A store's value and address read the slot before the store writes, so
/// they take the value stored there earlier.
#[test]
fn a_store_reads_a_forwarded_slot_before_it_writes() {
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(-8, Expr::reg(0, 64), 8),
            store(-8, Expr::bin(BinOp::Add, load(-8, 8), Expr::number(1)), 8),
            Stmt::store(load(-8, 8), Expr::number(0), 4),
            Stmt::ret(Expr::number(0)),
        ],
    );

    forward_stored_values(&mut ir);

    let stmts = &ir.code.blocks[0].stmts;
    let sum = Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::number(1));
    assert!(
        matches!(&stmts[1].kind, StmtKind::Store { value, .. } if *value == sum),
        "{}",
        ir.render()
    );
    assert!(
        matches!(&stmts[2].kind, StmtKind::Store { addr, .. } if *addr == sum),
        "{}",
        ir.render()
    );
}

/// A signed shift of a forwarded word keeps the word's sign bit.
#[test]
fn a_signed_shift_of_a_stored_word_keeps_its_width() {
    let shifted = Expr::inferred(BinOp::Sar, load(-4, 4), Expr::number(1));
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(-4, Expr::number(0x8000_0000), 4),
            store(-4, shifted, 4),
            Stmt::ret(Expr::number(0)),
        ],
    );

    forward_stored_values(&mut ir);

    assert!(
        matches!(&ir.code.blocks[0].stmts[1].kind, StmtKind::Store { value, .. }
            if vlk_ir::ir::semantics::evaluate(value, &|_| None) == Some(0xc000_0000)),
        "{}",
        ir.render()
    );
}

/// Words copied from the caller's frame in two eight-byte moves are read
/// back where they came from, a word across the two moves too, while the
/// bytes there still hold them.
#[test]
fn a_load_of_copied_bytes_reads_them_where_they_came_from() {
    let sum = |a, b, c| Expr::bin(BinOp::Add, a, Expr::bin(BinOp::Add, b, c));
    let returned = |value| Stmt::ret(value);
    let copies = || vec![store(-24, load(4, 8), 8), store(-16, load(12, 8), 8)];
    let read = sum(load(-24, 4), load(-20, 8), load(-12, 4));

    let mut stmts = copies();
    stmts.push(returned(read.clone()));
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    forward_stored_values(&mut ir);
    assert!(
        matches!(&ir.code.blocks[0].stmts[2].kind, StmtKind::Ret { value, .. }
            if *value == sum(load(4, 4), load(8, 8), load(16, 4))),
        "{}",
        ir.render()
    );

    // Once a source byte changes, the copy alone holds what was there.
    let mut stmts = copies();
    stmts.push(store(16, Expr::number(7), 1));
    stmts.push(returned(read));
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    forward_stored_values(&mut ir);
    assert!(
        matches!(&ir.code.blocks[0].stmts[3].kind, StmtKind::Ret { value, .. }
            if *value == sum(load(4, 4), load(-20, 8), load(-12, 4))),
        "{}",
        ir.render()
    );

    // Bytes copied from places apart are no one run.
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(-24, load(4, 8), 8),
            store(-16, load(32, 8), 8),
            returned(load(-20, 8)),
        ],
    );
    forward_stored_values(&mut ir);
    assert!(
        matches!(&ir.code.blocks[0].stmts[2].kind, StmtKind::Ret { value, .. } if *value == load(-20, 8)),
        "{}",
        ir.render()
    );
}

#[test]
fn a_load_inside_a_wider_constant_store_reads_those_bytes_of_the_constant() {
    for (big_endian, offset, width, expected) in [
        (false, 0, 4, 0),
        (false, 4, 4, 0xc000_0000),
        (false, 6, 2, 0xc000),
        (true, 0, 4, 0xc000_0000),
        (true, 4, 4, 0),
    ] {
        let isa = if big_endian { Isa::PowerPc } else { Isa::I386 };
        let sp = vlk_arch::arch::stack_pointer(isa);
        let slot =
            |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
        let mut ir = FunctionIr::single_block(
            isa,
            vec![
                Stmt::store(slot(-16), Expr::number(0xc000_0000_0000_0000), 8),
                Stmt::ret(Expr::load(slot(-16 + offset), width)),
            ],
        );
        ir.big_endian = big_endian;
        forward_stored_values(&mut ir);
        crate::passes::simplify::simplify(&mut ir);
        let Some(Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        }) = ir.code.blocks[0].stmts.last()
        else {
            panic!("return");
        };
        assert_eq!(*value, Expr::number(expected), "{}", ir.render());
    }
}

#[test]
fn a_fused_update_keeps_the_mask_of_the_stored_temporary() {
    let assign = |value| Stmt::assign(RegRef::new(0, 64), value);
    let pointer = || Expr::reg(7, 64);
    let word = Expr::load(pointer(), 4);
    let bin = |op, lhs, rhs| Expr::bin(op, lhs, Expr::number(rhs));
    let sum = bin(BinOp::Add, word.clone(), 1);
    let apart = vec![assign(word), assign(bin(BinOp::Add, Expr::reg(0, 64), 1))];
    let inline = vec![assign(sum.clone())];
    for before in [apart, inline] {
        for (mask, stored) in [
            (0xff, bin(BinOp::And, sum.clone(), 0xff)),
            (0xffff_ffff, sum.clone()),
        ] {
            let mut stmts = before.clone();
            stmts.extend([
                Stmt::store(pointer(), bin(BinOp::And, Expr::reg(0, 64), mask), 4),
                Stmt::ret(Expr::number(0)),
            ]);
            let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
            fuse_load_op_store(&mut ir);
            assert!(
                matches!(&ir.code.blocks[0].stmts[..], [Stmt { kind: StmtKind::Store { value, .. }, .. }, _] if *value == stored),
                "{}",
                ir.render()
            );
        }
    }
}

#[test]
fn a_float_operation_is_not_forwarded_past_a_change_of_the_rounding_mode() {
    use vlk_ir::ir::{MachineInstruction, Operation};
    let sum = Expr::apply(
        Operation::FloatAdd(vlk_types::types::Precision::Double),
        vec![Expr::reg(0, 64), Expr::reg(1, 64)],
    );
    for (value, forwarded) in [(sum, false), (Expr::reg(0, 64), true)] {
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![
                store(-8, value.clone(), 8),
                Stmt::machine(
                    MachineInstruction::ArmSystem {
                        register: 0x5a20,
                        write: true,
                    },
                    vec![Expr::reg(2, 64)],
                    Vec::new(),
                ),
                Stmt::ret(load(-8, 8)),
            ],
        );
        forward_stored_values(&mut ir);
        let expected = if forwarded { value } else { load(-8, 8) };
        assert!(
            matches!(&ir.code.blocks[0].stmts[2].kind, StmtKind::Ret { value, .. } if *value == expected),
            "{}",
            ir.render()
        );
    }
}

#[test]
fn a_stored_value_is_not_forwarded_where_an_unknown_case_may_skip_the_store() {
    for open in [false, true] {
        let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
        let switch = Stmt::from(StmtKind::Switch {
            width: 64,
            index: Expr::reg(0, 64),
            cases: vec![(0, 0x10)],
            default: None,
            open,
        });
        let blocks = [
            vec![store(-8, Expr::number(1), 8), switch],
            vec![store(-8, Expr::number(2), 8)],
            vec![Stmt::ret(load(-8, 8))],
        ];
        ir.code.blocks = (0..)
            .zip(blocks)
            .map(|(index, stmts)| vlk_ir::ir::Block {
                start: 0x10 * index,
                stmts,
            })
            .collect();
        forward_stored_values(&mut ir);
        let returned = if open { load(-8, 8) } else { Expr::number(2) };
        assert_eq!(
            ir.code.blocks[2].stmts,
            [Stmt::ret(returned)],
            "{}",
            ir.render()
        );
    }
}

#[test]
fn a_slot_is_forwarded_past_a_masked_store_that_does_not_reach_it() {
    for (offset, forwarded) in [(-32, true), (-16, false), (-8, false), (0, true)] {
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![
                store(-8, Expr::reg(6, 64), 8),
                Stmt::machine(
                    vlk_ir::ir::MachineInstruction::StoreLanes { lanes: 4, bits: 32 },
                    vec![
                        slot(offset),
                        Expr::reg(1, 64),
                        Expr::number(5),
                        Expr::number(6),
                    ],
                    Vec::new(),
                ),
                Stmt::ret(load(-8, 8)),
            ],
        );
        forward_stored_values(&mut ir);
        let Some(Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        }) = ir.code.blocks[0].stmts.last()
        else {
            panic!("return");
        };
        let expected = if forwarded {
            Expr::reg(6, 64)
        } else {
            load(-8, 8)
        };
        assert_eq!(*value, expected, "at {offset}: {}", ir.render());
    }
}

#[test]
fn an_update_a_landing_pad_reads_is_not_fused() {
    // t = *p; t = t + 1; *p = t; f(); t = 0; return t; the pad returns t.
    let temporary = vlk_ir::ir::VARIABLE_BASE;
    let assign = |value| Stmt::assign(RegRef::new(temporary, 64), value);
    let read = || Expr::reg(temporary, 64);
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            assign(load(-8, 8)),
            assign(Expr::bin(BinOp::Add, read(), Expr::number(1))),
            store(-8, read(), 8),
            Stmt::from(Call::to(0x1000, vlk_types::types::Convention::Aapcs64)),
            assign(Expr::number(0)),
            Stmt::ret(read()),
        ],
    );
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 0x40,
        stmts: vec![Stmt::ret(read())],
    });
    ir.code.landing_pads = vec![(0x40, vec![(0, 0x10)])];

    fuse_load_op_store(&mut ir);

    assert_eq!(ir.code.blocks[0].stmts.len(), 6, "{}", ir.render());
}

#[test]
fn a_landing_pad_loads_what_a_register_held_that_the_unwinder_does_not_restore() {
    // The callee changes no register where it returns, as one that never does.
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let forwarded = |register| {
        let call = Call {
            args: Some(Vec::new()),
            clobbers: Some(Default::default()),
            ..Call::to(0x1000, vlk_types::types::Convention::Aapcs64)
        };
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![
                // The callee may write below the stack pointer.
                Stmt::assign(
                    RegRef::new(sp, 64),
                    Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(16)),
                ),
                store(8, Expr::reg(register, 64), 8),
                Stmt {
                    at: Some(4),
                    kind: StmtKind::Call(Box::new(call)),
                },
                Stmt::ret(load(8, 8)),
            ],
        );
        ir.code.blocks.push(Block {
            start: 0x40,
            stmts: vec![Stmt::ret(load(8, 8))],
        });
        ir.code.landing_pads = vec![(0x40, vec![(0, 0x10)])];
        forward_stored_values(&mut ir);
        let returned = |block: usize| ir.code.blocks[block].stmts.last().cloned();
        let held = Some(Stmt::ret(Expr::reg(register, 64)));
        [returned(0) == held, returned(1) == held]
    };
    assert_eq!(forwarded(0), [true, false]);
    assert_eq!(forwarded(19), [true, true]);
}

#[test]
fn a_slot_becomes_a_variable_unless_code_after_an_exception_reads_it() {
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let load = |offset| Expr::load(slot(offset), 8);
    let mut call = Call::to(0x1000, vlk_types::types::Convention::Aapcs64);
    call.args = Some(Vec::new());
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt::assign(RegRef::new(sp, 64), slot(-32)),
            Stmt::store(slot(24), Expr::reg(0, 64), 8),
            Stmt::store(slot(16), Expr::reg(1, 64), 8),
            Stmt {
                at: Some(4),
                kind: StmtKind::Call(Box::new(call)),
            },
            Stmt::store(slot(16), Expr::number(0), 8),
            Stmt::ret(Expr::bin(BinOp::Add, load(24), load(16))),
        ],
    );
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 0x40,
        stmts: vec![Stmt::ret(load(16))],
    });
    ir.code.landing_pads = vec![(0x40, vec![(0, 0x10)])];

    super::promote_frame_slots(&mut ir);

    let stored: Vec<Option<i64>> = ir.code.blocks[0]
        .stmts
        .iter()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Store { addr, .. } => Some(vlk_ir::ir::frame::frame_slot(addr, 0, sp)),
            _ => None,
        })
        .collect();
    assert!(!stored.contains(&Some(-8)), "{}", ir.render());
    assert!(stored.contains(&Some(-16)), "{}", ir.render());
}

/// The system may go on behind a trap, where no path of the code leads.
#[test]
fn a_slot_becomes_a_variable_beside_a_trap_unless_the_code_behind_it_uses_the_slot() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let slot = || Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(16));
    let left = |behind: Stmt| {
        let entry = vec![
            Stmt::store(slot(), Expr::reg(7, 64), 8),
            Stmt::brif(Cond::Eq, Expr::reg(6, 64), Expr::number(0), 0x30),
        ];
        let returned = Stmt::ret(Expr::load(slot(), 8));
        let blocks = vec![
            entry,
            vec![Stmt::trap()],
            vec![behind, Stmt::branch(0x30)],
            vec![returned],
        ];
        let mut ir = crate::testing::function(Isa::X86_64, blocks);
        super::promote_frame_slots(&mut ir);
        let stmts = ir.code.blocks[0].stmts.iter();
        stmts
            .filter(|stmt| matches!(stmt.kind, StmtKind::Store { .. }))
            .count()
    };
    let global = Expr::address(0x3000);
    assert_eq!(left(Stmt::store(global, Expr::number(1), 8)), 0);
    assert_eq!(left(Stmt::store(slot(), Expr::number(1), 8)), 1);
}

#[test]
fn a_counter_in_a_slot_has_the_sign_of_its_comparison() {
    // sp -= 32; i = 0; do { f(); i++; } while (i < 10); return i, with i at sp + 8.
    use vlk_types::types::{CType, Convention};
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let slot = || Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(8));
    let types = |less| {
        let frame = Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(32));
        let mut call = Call::to(0x1000, Convention::SysV);
        call.args = Some(Vec::new());
        let next = Expr::bin(BinOp::Add, Expr::load(slot(), 4), Expr::number(1));
        let blocks = vec![
            vec![
                Stmt::assign(RegRef::new(sp, 64), frame),
                Stmt::store(slot(), Expr::number(0), 4),
            ],
            vec![
                Stmt::from(call),
                Stmt::store(slot(), next, 4),
                Stmt::brif(less, Expr::load(slot(), 4), Expr::number(10), 0x10),
            ],
            vec![Stmt::ret(Expr::load(slot(), 4))],
        ];
        let mut ir = crate::testing::function(Isa::X86_64, blocks);
        super::promote_frame_slots(&mut ir);
        let mut types = crate::types::variables::types(&ir);
        types.remove(&sp);
        let mut types: Vec<CType> = types.into_values().collect();
        types.dedup();
        types
    };
    assert_eq!(types(Cond::Lt), [CType::I32]);
    assert_eq!(types(Cond::Cc), [CType::U32]);
}

#[test]
fn a_slot_whose_address_the_code_compares_stays_in_the_frame() {
    // if (r7 != sp - 16) *(sp - 16) = r6, with the address of the slot or of the next one.
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let slot = |below| Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(below));
    let left = |compared: Expr| {
        let blocks = vec![
            vec![
                Stmt::store(slot(16), Expr::number(0), 8),
                Stmt::brif(Cond::Eq, compared, Expr::reg(7, 64), 0x20),
            ],
            vec![Stmt::store(slot(16), Expr::reg(6, 64), 8)],
            vec![Stmt::ret(Expr::load(slot(16), 8))],
        ];
        let mut ir = crate::testing::function(Isa::X86_64, blocks);
        super::promote_frame_slots(&mut ir);
        let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        stmts
            .filter(|stmt| matches!(stmt.kind, StmtKind::Store { .. }))
            .count()
    };
    assert_eq!(left(slot(16)), 2);
    assert_eq!(left(slot(24)), 0);
}

#[test]
fn a_slot_stored_whole_becomes_a_variable_where_a_part_of_it_is_read() {
    // *(u32 *)(sp - 8) = r3; if (r4) *(u32 *)(sp - 8) = 5; return the byte at sp - 8 + n.
    let sp = vlk_arch::arch::stack_pointer(Isa::PowerPc);
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let byte = |within: i64, signed| Expr::Load {
        addr: Box::new(slot(-8 + within)),
        width: 1,
        signed,
    };
    let built = |value: Expr, second: Stmt, big_endian| {
        let mut ir = FunctionIr::single_block(
            Isa::PowerPc,
            vec![
                Stmt::store(slot(-8), Expr::reg(3, 32), 4),
                Stmt::brif(
                    vlk_ir::ir::Cond::Eq,
                    Expr::reg(4, 32),
                    Expr::number(0),
                    0x20,
                ),
            ],
        );
        ir.code.blocks.extend([
            vlk_ir::ir::Block {
                start: 0x10,
                stmts: vec![second],
            },
            vlk_ir::ir::Block {
                start: 0x20,
                stmts: vec![Stmt::ret(value)],
            },
        ]);
        ir.big_endian = big_endian;
        super::promote_frame_slots(&mut ir);
        ir
    };
    let whole = || Stmt::store(slot(-8), Expr::number(5), 4);
    for (big_endian, within, shift) in [
        (true, 3, 0_u32),
        (true, 0, 24),
        (false, 0, 0),
        (false, 2, 16),
    ] {
        for signed in [false, true] {
            let ir = built(byte(within, signed), whole(), big_endian);
            let StmtKind::Ret { value, .. } = &ir.code.blocks[2].stmts[0].kind else {
                panic!("{}", ir.render());
            };
            let read = vlk_ir::ir::semantics::evaluate(value, &|_| Some(0x8182_8384))
                .unwrap_or_else(|| panic!("{}", ir.render()));
            let byte = 0x8182_8384_u64 >> shift & 0xff;
            let expected = if signed {
                byte as u8 as i8 as u64
            } else {
                byte
            };
            assert_eq!(read, expected, "{}", ir.render());
        }
    }
    // A store of a part leaves the slot in memory.
    let ir = built(
        byte(3, false),
        Stmt::store(slot(-5), Expr::number(5), 1),
        true,
    );
    assert_eq!(ir.code.blocks[2].stmts, [Stmt::ret(byte(3, false))]);
}

#[test]
fn a_constant_stored_from_two_places_has_no_known_origin_where_they_meet() {
    let ends_at = |start, stmts| Block { start, stmts };
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    *ir.code.blocks = vec![
        ends_at(
            0,
            vec![Stmt::brif(Cond::Eq, Expr::reg(0, 64), Expr::number(0), 8)],
        ),
        ends_at(
            4,
            vec![store(-8, Expr::address(0x4000), 8), Stmt::branch(12)],
        ),
        ends_at(8, vec![store(-8, Expr::number(0x4000), 8)]),
        ends_at(12, vec![Stmt::ret(load(-8, 8))]),
    ];

    forward_stored_values(&mut ir);

    let StmtKind::Ret { value, .. } = &ir.code.blocks[3].stmts[0].kind else {
        panic!("{}", ir.render());
    };
    assert!(
        value.same_origins(&Expr::literal(0x4000, Origin::Unknown)),
        "{value:?}"
    );
}

/// A slot counted from a stack pointer the function was given lies in its caller's memory.
#[test]
fn a_store_through_a_stack_pointer_taken_from_an_argument_stays() {
    let sp = |value: Expr| Stmt::assign(RegRef::new(31, 64), value);
    for (switched, stores) in [(true, 1), (false, 0)] {
        let from = Expr::reg(if switched { 0 } else { 31 }, 64);
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![
                sp(Expr::bin(BinOp::Sub, from, Expr::number(16))),
                store(8, Expr::reg(1, 64), 8),
                Stmt::ret(load(8, 8)),
            ],
        );
        super::promote_frame_slots(&mut ir);
        let left = ir.code.blocks[0].stmts.iter();
        let left = left.filter(|stmt| matches!(&stmt.kind, StmtKind::Store { .. }));
        assert_eq!(left.count(), stores, "{}", ir.render());
    }
}

#[test]
fn every_slot_becomes_a_variable_however_many_there_are() {
    let slots = (1..=600).map(|slot| -8 * slot);
    let mut stmts: Vec<Stmt> = slots
        .clone()
        .map(|slot| store(slot, Expr::reg(0, 64), 8))
        .collect();
    stmts.extend(slots.map(|slot| Stmt::store(Expr::reg(1, 64), load(slot, 8), 8)));
    stmts.push(Stmt::ret(Expr::number(0)));
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    super::promote_frame_slots(&mut ir);
    let stores = ir.code.blocks[0]
        .stmts
        .iter()
        .filter(|stmt| matches!(&stmt.kind, StmtKind::Store { .. }))
        .count();
    assert_eq!(stores, 600, "{}", ir.render());
}
