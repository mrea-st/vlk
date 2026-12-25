use super::layout;
use crate::observer::ArgumentReach;
use vlk_base::target::Isa;
use vlk_ir::ir::frame::displacements;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};

const SP: u16 = 31;

fn slot(offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(offset as u64))
}

fn store(offset: i64, width: u8) -> Stmt {
    Stmt::store(slot(offset), Expr::number(0), width)
}

/// `memset(sp - 16, 0, n)` with a byte stored at `sp - 8`: the bytes the
/// call writes make one object of the slots inside them, and no more.
#[test]
fn a_buffer_a_call_fills_holds_the_slots_inside_it() {
    for isa in [Isa::AArch64, Isa::I386] {
        for (bytes, enclosing) in [(16, Some(&-16)), (8, None)] {
            let layout = filled(isa, bytes);
            assert_eq!(layout.objects[&-16].size, bytes, "{isa:?}");
            assert_eq!(layout.enclosing.get(&-8), enclosing, "{isa:?}");
        }
    }
}

/// `lock add dword [sp - 32], 1` beside a store at `sp - 8`: the instruction reaches the
/// four bytes it accesses, and not what lies above them.
#[test]
fn an_atomic_operation_reaches_the_bytes_it_accesses() {
    use vlk_ir::ir::{AtomicOp, MachineInstruction, Ordering, RegRef, VARIABLE_BASE};
    let add = Stmt::machine(
        MachineInstruction::Atomic {
            op: AtomicOp::Add,
            width: 4,
            ordering: Ordering::SeqCst,
        },
        vec![slot(-32), Expr::number(1)],
        vec![RegRef::new(VARIABLE_BASE, 32)],
    );
    let ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![store(-8, 8), add, Stmt::ret(Expr::number(0))],
    );
    let layout = layout(&ir, displacements(&ir), &|_| None);
    assert_eq!(layout.placement().objects, vec![(-32, 4), (-8, 8)]);
    assert!(layout.buffers.is_empty());
}

/// The placement records the outer objects, and the bytes the call reaches
/// through its buffer whether or not they make one object.
#[test]
fn the_placement_holds_the_outer_objects_and_the_reach_of_the_call() {
    let reach = |bytes| ArgumentReach {
        at: 0x200,
        argument: 0,
        bytes,
    };
    let placement = filled(Isa::AArch64, 16).placement();
    assert_eq!(placement.objects, vec![(-16, 16)]);
    assert_eq!(placement.reaches, vec![reach(16)]);
    let placement = filled(Isa::AArch64, 8).placement();
    assert_eq!(placement.objects, vec![(-16, 8), (-8, 1)]);
    assert_eq!(placement.reaches, vec![reach(8)]);
}

fn filled(isa: Isa, bytes: i64) -> super::Layout {
    let at = |offset: i64| {
        let address = vlk_ir::ir::memory::address(vlk_arch::arch::stack_pointer(isa), offset);
        if vlk_arch::arch::pointer_bytes(isa) == 4 {
            Expr::bin(BinOp::And, address, Expr::number(0xffff_ffff))
        } else {
            address
        }
    };
    let clear = |offset| Stmt::store(at(offset), Expr::number(0), 1);
    let call = Stmt {
        at: Some(0x200),
        kind: StmtKind::Call(Call {
            target: Some(0x100),
            args: Some(vec![at(-16), Expr::number(0), Expr::number(bytes as u64)]),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        }),
    };
    let ir = FunctionIr::single_block(
        isa,
        vec![clear(-8), call, clear(-16), Stmt::ret(Expr::number(0))],
    );
    let named = |stmt: &Stmt| {
        matches!(
            &stmt.kind,
            StmtKind::Call(Call {
                target: Some(0x100),
                ..
            })
        )
        .then(|| "memset".to_owned())
    };
    layout(&ir, displacements(&ir), &named)
}

/// The address at `sp - 48` passed whole, and one indexed from beside it: one object of
/// both, unless the index is accessed in place and has a range that keeps them apart.
#[test]
fn an_index_from_a_base_beside_an_array_is_in_the_object_of_the_array() {
    let call = |argument| Stmt {
        at: Some(0x200),
        kind: StmtKind::Call(Call {
            target: Some(0x100),
            args: Some(vec![argument]),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        }),
    };
    let indexed = |base, index| Expr::bin(BinOp::Add, slot(base), index);
    let any = || Expr::reg(1, 64);
    let few = || Expr::bin(BinOp::And, any(), Expr::number(3));
    let read = |address| {
        Stmt::ret(Expr::Load {
            addr: Box::new(address),
            width: 1,
            signed: false,
        })
    };
    for (base, last, together) in [
        (-52, call(indexed(-52, any())), true),
        (-44, call(indexed(-44, any())), true),
        (-52, read(indexed(-52, any())), true),
        // More may be added to an address that is only taken.
        (-52, call(indexed(-52, few())), true),
        (-52, read(indexed(-52, few())), false),
        (-48, call(indexed(-48, any())), true),
    ] {
        let mut stmts = vec![call(slot(-48)), last];
        if !matches!(stmts[1].kind, StmtKind::Ret { .. }) {
            stmts.push(Stmt::ret(Expr::number(0)));
        }
        let ir = FunctionIr::single_block(Isa::AArch64, stmts);
        let layout = layout(&ir, displacements(&ir), &|_| None);
        let object = |slot| *layout.enclosing.get(&slot).unwrap_or(&slot);
        assert_eq!(
            object(base) == object(-48),
            together,
            "{base}: {:?}",
            layout.objects
        );
    }
}

/// A scalar passed by address at `sp - 52` lies between the array at `sp - 48` and the
/// base its index is added to.
#[test]
fn an_index_counted_from_below_a_scalar_is_in_the_object_of_the_array() {
    let call = |argument| Stmt {
        at: Some(0x200),
        kind: StmtKind::Call(Call {
            target: Some(0x100),
            args: Some(vec![argument]),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        }),
    };
    let stmts = vec![
        call(slot(-48)),
        call(slot(-52)),
        call(Expr::bin(BinOp::Add, slot(-56), Expr::reg(1, 64))),
        Stmt::ret(Expr::number(0)),
    ];
    let ir = FunctionIr::single_block(Isa::AArch64, stmts);
    let layout = layout(&ir, displacements(&ir), &|_| None);
    let object = |slot| *layout.enclosing.get(&slot).unwrap_or(&slot);
    assert_eq!(object(-56), object(-48), "{:?}", layout.objects);
}

#[test]
fn a_pointer_takes_the_bytes_of_the_targets_addresses() {
    use vlk_types::types::CType;
    let pointer = CType::pointer_to(CType::Named("const char".into()));
    for (isa, bytes) in [(Isa::X86_64, 8), (Isa::Mips32, 4), (Isa::I386, 4)] {
        assert_eq!(super::scalar_storage_size(&pointer, isa), Some(bytes));
    }
    assert_eq!(
        super::scalar_storage_size(&CType::Named("double".into()), Isa::Mips32),
        Some(8)
    );
}

/// `sp - 24` is kept in `sp - 40` and loaded back, and 4 bytes written `offset` past it.
/// The slots at `sp - 24`, `sp - 20` and `sp - 16` are written by name too, the last of
/// them an object whose address is taken.
fn through_a_kept_address(offset: Expr) -> super::Layout {
    let pointer = Expr::reg(8, 64);
    let ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(-24, 4),
            store(-20, 4),
            store(-16, 8),
            Stmt::store(slot(-48), slot(-16), 8),
            Stmt::store(slot(-40), slot(-24), 8),
            Stmt::assign(
                vlk_ir::ir::RegRef {
                    index: 8,
                    width: 64,
                },
                Expr::Load {
                    addr: Box::new(slot(-40)),
                    width: 8,
                    signed: false,
                },
            ),
            Stmt::store(Expr::bin(BinOp::Add, pointer, offset), Expr::number(7), 4),
            Stmt::ret(Expr::number(0)),
        ],
    );
    layout(&ir, displacements(&ir), &|_| None)
}

#[test]
fn the_slots_reached_from_a_kept_address_are_one_object() {
    let objects = |offset| {
        let mut objects = through_a_kept_address(offset).placement().objects;
        assert_eq!(objects.drain(..2).collect::<Vec<_>>(), [(-48, 8), (-40, 8)]);
        objects
    };
    assert_eq!(objects(Expr::number(0)), [(-24, 4), (-20, 4), (-16, 16)]);
    assert_eq!(objects(Expr::number(4)), [(-24, 8), (-16, 16)]);
    assert_eq!(objects(Expr::number(8)), [(-24, 24)]);
    assert_eq!(objects(Expr::reg(1, 64)), [(-24, 8), (-16, 16)]);
}

/// Two words stored below a saved register, and the address of the first copied to a
/// register: what is done through the copy, not that it exists, makes one object of
/// both, or the scalar the debug information declares there.
/// An offset from the copy may cross any slot of the frame.
#[test]
fn slots_reached_through_a_copied_address_are_one_object() {
    use vlk_types::types::{CType, DebugLocal};
    let pointer = || Expr::reg(8, 64);
    let load = |addr, width| {
        Stmt::ret(Expr::Load {
            addr: Box::new(addr),
            width,
            signed: false,
        })
    };
    let past = |by| Expr::bin(BinOp::Add, pointer(), by);
    let escape = || Stmt::store(Expr::reg(1, 64), pointer(), 8);
    for (name, uses, declared, object) in [
        ("both words", load(pointer(), 8), false, (4, 8)),
        ("a declared scalar", load(pointer(), 8), true, (8, 0)),
        ("the first word", load(pointer(), 4), false, (4, 0)),
        (
            "the second word",
            load(past(Expr::number(4)), 4),
            false,
            (4, 24),
        ),
        ("any word", load(past(Expr::reg(1, 64)), 4), false, (4, 24)),
        ("unknown code", escape(), false, (4, 8)),
    ] {
        let copied = vlk_ir::ir::RegRef {
            index: 8,
            width: 64,
        };
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![
                Stmt::assign(copied, slot(-24)),
                store(-24, 4),
                store(-20, 4),
                uses,
            ],
        );
        ir.frame.saved_slots = vec![-16];
        if declared {
            ir.frame.debug_locals.push(DebugLocal {
                name: "sample".into(),
                ty: CType::int(8, false),
                slot: -24,
                size: 8,
            });
        }
        let layout = layout(&ir, displacements(&ir), &|_| None);
        let first = &layout.objects[&-24];
        assert_eq!((first.width, first.size), object, "{name}");
        let joined = (object != (4, 0)).then_some(&-24);
        assert_eq!(layout.enclosing.get(&-20), joined, "{name}");
    }
}

/// A pointer kept at `sp - 40` walks the sixteen bytes at `sp - 32` until it is the address
/// `sp - 16`, where another object starts whose address goes to a call.
#[test]
fn an_address_a_pointer_is_compared_with_ends_the_object_the_pointer_is_in() {
    for named in [false, true] {
        let end = vlk_ir::ir::RegRef::new(vlk_ir::ir::VARIABLE_BASE, 64);
        let pointer = || Expr::load(slot(-40), 8);
        let call = |argument| Stmt {
            at: Some(0x200),
            kind: StmtKind::Call(Call {
                target: Some(0x100),
                args: Some(vec![argument]),
                ..Call::new(
                    vlk_types::types::CallKind::Invoke,
                    vlk_types::types::Convention::Aapcs64,
                )
            }),
        };
        let block = |start, stmts| vlk_ir::ir::Block { start, stmts };
        let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
        ir.code.blocks = vec![
            block(
                0,
                vec![
                    Stmt::store(slot(-40), slot(-32), 8),
                    Stmt::assign(end, slot(-16)),
                ],
            ),
            block(
                0x10,
                vec![
                    Stmt::store(pointer(), Expr::number(1), 8),
                    Stmt::store(
                        slot(-40),
                        Expr::bin(BinOp::Add, pointer(), Expr::number(8)),
                        8,
                    ),
                    Stmt {
                        at: None,
                        kind: StmtKind::Brif {
                            cond: vlk_ir::ir::Cond::Ne,
                            width: 64,
                            lhs: pointer(),
                            rhs: if named {
                                Expr::reg(end.index, end.width)
                            } else {
                                slot(-16)
                            },
                            target: 0x10,
                        },
                    },
                ],
            ),
            block(0x20, vec![call(slot(-16)), Stmt::ret(Expr::number(0))]),
        ];
        let layout = layout(&ir, displacements(&ir), &|_| None);
        let ends = super::write_ends(&mut ir, &layout, &[]);
        let expected = super::End {
            slot: -32,
            start: -32,
            size: 16,
        };
        assert_eq!(ends, [expected], "{}", ir.render());
        let StmtKind::Assign { value, .. } = &ir.code.blocks[0].stmts[1].kind else {
            unreachable!("the variable is assigned");
        };
        let StmtKind::Brif { rhs, .. } = &ir.code.blocks[1].stmts[2].kind else {
            unreachable!("the loop ends in its test");
        };
        let written = if named { value } else { rhs };
        assert_eq!(super::end_parts(written, SP), Some((-32, 16)));
        assert_eq!(ir.code.blocks[2].stmts[0], call(slot(-16)));
    }
}

/// `p = sp; do { p[-1] = 1; p = p - 1; } while (x0 != 0); f(p)` in a frame of 128 bytes: `p`
/// starts at the end of the frame's one object, a buffer filled from its end. One that
/// moves up is into what the caller put there.
#[test]
fn a_pointer_that_moves_down_from_the_top_of_the_frame_starts_at_the_end_of_an_object() {
    for (step, expected) in [(-1, Some((-128, 128))), (1, None)] {
        let pointer = vlk_ir::ir::RegRef::new(vlk_ir::ir::VARIABLE_BASE, 64);
        let past = |by: i64| {
            Expr::bin(
                BinOp::Add,
                Expr::reg(pointer.index, 64),
                Expr::number(by as u64),
            )
        };
        let block = |start, stmts| vlk_ir::ir::Block { start, stmts };
        let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
        ir.frame.bottom = -128;
        ir.code.blocks = vec![
            block(0, vec![Stmt::assign(pointer, Expr::reg(SP, 64))]),
            block(
                0x10,
                vec![
                    Stmt::store(past(step.min(0)), Expr::number(1), 1),
                    Stmt::assign(pointer, past(step)),
                    Stmt {
                        at: None,
                        kind: StmtKind::Brif {
                            cond: vlk_ir::ir::Cond::Ne,
                            width: 64,
                            lhs: Expr::reg(0, 64),
                            rhs: Expr::number(0),
                            target: 0x10,
                        },
                    },
                ],
            ),
            block(0x20, vec![Stmt::ret(Expr::reg(pointer.index, 64))]),
        ];
        let layout = layout(&ir, displacements(&ir), &|_| None);
        super::write_ends(&mut ir, &layout, &[]);
        let StmtKind::Assign { value, .. } = &ir.code.blocks[0].stmts[0].kind else {
            unreachable!("the pointer is assigned");
        };
        assert_eq!(super::end_parts(value, SP), expected, "{}", ir.render());
        assert_eq!(layout.placement().objects.len(), usize::from(step < 0));
    }
}

/// `p = a + 4 * i` with `a` declared at `sp - 40` and `p` kept at `sp - 48`: an index from
/// where an array is declared leaves what lies beside the array alone.
#[test]
fn an_index_from_a_declared_array_stays_in_it() {
    let scaled = Expr::bin(BinOp::Shl, Expr::reg(1, 64), Expr::number(2));
    let sum = Expr::bin(BinOp::Add, Expr::reg(0, 64), scaled);
    let assign = |value| {
        Stmt::assign(
            vlk_ir::ir::RegRef {
                index: 0,
                width: 64,
            },
            value,
        )
    };
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            assign(slot(-40)),
            assign(sum),
            Stmt::store(slot(-48), Expr::reg(0, 64), 8),
            Stmt::ret(Expr::load(slot(-48), 8)),
        ],
    );
    let merged = layout(&ir, displacements(&ir), &|_| None);
    assert!(merged.frame_pointer_indexed);
    ir.frame.debug_locals.push(vlk_types::types::DebugLocal {
        name: "a".into(),
        ty: vlk_types::types::CType::Array(Box::new(vlk_types::types::CType::int(4, true))),
        slot: -40,
        size: 32,
    });
    let divided = layout(&ir, displacements(&ir), &|_| None);
    assert!(!divided.frame_pointer_indexed);
    assert_eq!(divided.placement().objects, vec![(-48, 8), (-40, 32)]);
}

/// `int a[8], b[8]` at `sp - 64` and `sp - 32`, one of them read at an index: where the code
/// shows that the index of an address in `a` may be one of `b`, they are one object.
#[test]
fn an_index_that_may_be_of_the_next_array_joins_both() {
    use vlk_ir::ir::RegRef;
    let passed = |offset| Stmt {
        at: Some(0x200),
        kind: StmtKind::Call(Call {
            target: Some(0x100),
            args: Some(vec![slot(offset)]),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        }),
    };
    let bin = |op, lhs, number| Expr::bin(op, lhs, Expr::number(number));
    let any = || bin(BinOp::Shl, Expr::reg(1, 64), 2);
    let below_eight = || bin(BinOp::And, Expr::reg(1, 64), 7);
    let first = || bin(BinOp::Shl, below_eight(), 2);
    // `for (i = 8; i < 16; i++) b[i - 8]`
    let second = || bin(BinOp::Shl, bin(BinOp::Add, below_eight(), 8), 2);
    let sum = |lhs, rhs| Expr::bin(BinOp::Add, lhs, rhs);
    let kept = || Expr::reg(2, 64);
    let bounded = || bin(BinOp::Shl, Expr::reg(3, 64), 2);
    for (name, address, passes_b, together) in [
        ("a[i]", sum(slot(-64), any()), true, false),
        ("a[i & 7]", sum(slot(-64), first()), true, false),
        ("8..16 from a", sum(slot(-64), second()), true, true),
        ("p[i]", sum(kept(), any()), true, false),
        ("p[i & 7]", sum(kept(), first()), true, false),
        ("8..16 from p", sum(kept(), second()), true, true),
        (
            "counted from b",
            bin(BinOp::Sub, sum(slot(-32), any()), 32),
            true,
            true,
        ),
        (
            "counted from the top",
            bin(BinOp::Sub, sum(slot(0), any()), 64),
            true,
            true,
        ),
        ("b is not reached", sum(slot(-64), any()), false, true),
        ("i < 16", sum(slot(-64), bounded()), true, true),
        ("p[i], i < 16", sum(kept(), bounded()), true, true),
    ] {
        let mut stmts = vec![passed(-64)];
        stmts.extend(passes_b.then(|| passed(-32)));
        stmts.push(Stmt::assign(RegRef::new(2, 64), slot(-64)));
        stmts.push(Stmt::brif(
            vlk_ir::ir::Cond::Eq,
            Expr::reg(3, 64),
            Expr::number(16),
            0x100,
        ));
        stmts.push(Stmt::ret(Expr::load(address, 4)));
        let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
        ir.frame.debug_locals = [("a", -64), ("b", -32)]
            .map(|(name, slot)| vlk_types::types::DebugLocal {
                name: name.into(),
                ty: vlk_types::types::CType::Array(Box::new(vlk_types::types::CType::int(4, true))),
                slot,
                size: 32,
            })
            .into();
        let objects = layout(&ir, displacements(&ir), &|_| None)
            .placement()
            .objects;
        let spans = |&(start, size): &(i64, u64)| start <= -64 && start + size as i64 >= -4;
        assert_eq!(objects.iter().any(spans), together, "{name}: {objects:?}");
    }
}

/// `t[0] = 0; t[1] = 0; h(t); use(p ? t : t + 1)`: whoever has the address of a slot may
/// reach what lies above it, whether it is passed, stored outside the frame or kept in
/// memory that is passed. How far a call is known to reach bounds it, and so does an address
/// handed out by itself, unless all before it may be the elements of one array.
#[test]
fn slots_above_an_address_handed_out_are_in_its_object() {
    let call = |target, argument: Expr| Stmt {
        at: Some(0x200),
        kind: StmtKind::Call(Call {
            target: Some(target),
            args: Some(vec![argument, Expr::number(0), Expr::number(4)]),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        }),
    };
    let placed = |stmts: Vec<Stmt>, above: i64| {
        let element = Expr::choice(
            vlk_ir::ir::Cond::Eq,
            Expr::reg(0, 32),
            Expr::number(0),
            slot(-12),
            slot(-16),
        );
        let chosen = Expr::Load {
            addr: Box::new(element),
            width: 4,
            signed: false,
        };
        let mut body = vec![store(-16, 4), store(-12, 4)];
        body.extend(stmts);
        body.push(Stmt::ret(chosen));
        let ir = FunctionIr::single_block(Isa::AArch64, body);
        let named = |stmt: &Stmt| {
            let target = match &stmt.kind {
                StmtKind::Call(call) => call.target,
                _ => None,
            };
            (target == Some(0x100)).then(|| "memset".to_owned())
        };
        layout(&ir, displacements(&ir), &named)
            .enclosing
            .get(&above)
            .copied()
    };
    let second = |stmts| placed(stmts, -12);
    let global = || Expr::number(0x1000);
    assert_eq!(second(vec![call(0x300, slot(-16))]), Some(-16));
    assert_eq!(second(vec![Stmt::store(global(), slot(-16), 8)]), Some(-16));
    let kept = Stmt::store(slot(-48), slot(-16), 8);
    let saved = store(-40, 8);
    assert!(second(vec![kept, saved, call(0x300, slot(-48))]).is_some());
    assert_eq!(second(vec![call(0x100, slot(-16))]), None);
    let both = |above, width| {
        let handed = vec![
            store(above, width),
            call(0x300, slot(-16)),
            call(0x300, slot(above)),
        ];
        placed(handed, above)
    };
    assert_eq!(both(-12, 4), Some(-16));
    assert_eq!(both(-8, 4), Some(-16));
    assert_eq!(both(-8, 8), None);
}

/// `use(x); use(y); v = sp + i * 4; use(v + 32)`, where `y` is 32 bytes past `sp` and `x`
/// lies between: the index may be one of `y`, though the code adds it to an address below.
#[test]
fn an_index_added_where_no_object_starts_may_be_of_any_above() {
    let use_of = |argument: Expr| Stmt {
        at: Some(0x200),
        kind: StmtKind::Call(Call {
            target: Some(0x300),
            args: Some(vec![argument]),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        }),
    };
    let index = Expr::bin(BinOp::Mul, Expr::reg(0, 64), Expr::number(4));
    let joined = |before: Vec<Stmt>| {
        let mut body = before;
        body.extend([
            use_of(slot(-32)),
            use_of(slot(-16)),
            Stmt::assign(
                vlk_ir::ir::RegRef::new(9, 64),
                Expr::bin(BinOp::Add, slot(-48), index.clone()),
            ),
            use_of(Expr::bin(BinOp::Add, Expr::reg(9, 64), Expr::number(32))),
        ]);
        let ir = FunctionIr::single_block(Isa::AArch64, body);
        let layout = layout(&ir, displacements(&ir), &|_| None);
        layout.enclosing.get(&-16).copied()
    };
    assert_eq!(joined(vec![store(-48, 4)]), Some(-48));
    assert_eq!(joined(vec![use_of(slot(-48))]), None);
}

/// `*x0 = &a - a + 0x400` with `a` at `sp - 32`: the constant is no part of an address in
/// the frame, whose objects end where it does.
#[test]
fn a_constant_added_past_the_frame_is_no_part_of_an_address_in_it() {
    let read = Expr::load(slot(-32), 8);
    let below = Expr::bin(BinOp::Sub, slot(-32), read);
    let stmts = vec![
        store(-48, 8),
        store(-32, 8),
        Stmt::store(Expr::reg(1, 64), slot(-32), 8),
        Stmt::store(
            Expr::reg(0, 64),
            Expr::bin(BinOp::Add, below, Expr::number(0x400)),
            8,
        ),
        Stmt::ret(Expr::number(0)),
    ];
    let ir = FunctionIr::single_block(Isa::AArch64, stmts);
    let placement = layout(&ir, displacements(&ir), &|_| None).placement();
    let ends = placement.objects.iter();
    let mut ends = ends.map(|(slot, size)| slot.saturating_add_unsigned(*size));
    assert!(ends.all(|end| end <= 0), "{:?}", placement.objects);
}

/// `x0 - (sp - 64) < 64` asks whether `x0` points into the frame, as Go does before it
/// returns a slice that may still use a local array: all it may point into is one object.
#[test]
fn the_bytes_a_pointer_is_tested_to_be_in_are_one_object() {
    for (cond, last) in [(vlk_ir::ir::Cond::Cs, 64), (vlk_ir::ir::Cond::Hi, 63)] {
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![
                store(-48, 8),
                Stmt::store(Expr::reg(1, 64), slot(-32), 8),
                Stmt {
                    at: None,
                    kind: StmtKind::Brif {
                        cond,
                        width: 64,
                        lhs: Expr::bin(BinOp::Sub, Expr::reg(0, 64), slot(-64)),
                        rhs: Expr::number(last),
                        target: 0x10,
                    },
                },
            ],
        );
        ir.code.blocks.push(vlk_ir::ir::Block {
            start: 0x10,
            stmts: vec![Stmt::ret(Expr::number(0))],
        });
        let placement = layout(&ir, displacements(&ir), &|_| None).placement();
        assert_eq!(placement.objects, vec![(-64, 64)], "{cond:?}");
    }
}
