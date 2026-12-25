use super::stack_locals;
use vlk_base::target::Isa;
use vlk_ir::ir::frame::displacements;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE};
use vlk_types::types::{CType, Convention, Param, StackParam};

#[test]
fn extended_frame_bounds_exclude_incoming_parameter_addresses() {
    let address = |slot: i64| Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(slot as u64));
    let mut stmts = Vec::new();
    let values = [
        address(-32),
        Expr::bin(BinOp::Add, Expr::reg(VARIABLE_BASE, 64), Expr::number(8)),
        address(32),
        address(8),
    ];
    let assignments = values.into_iter().enumerate();
    for (index, value) in assignments {
        stmts.push(Stmt::assign(
            RegRef {
                index: VARIABLE_BASE + index as u16,
                width: 64,
            },
            value,
        ));
    }
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.declaration.stack_params.push(StackParam {
        offset: 8,
        size: 8,
        name: "incoming".to_owned(),
        ty: CType::U64,
        position: 0,
    });
    let locals = stack_locals(
        &ir,
        &displacements(&ir),
        &Default::default(),
        &Default::default(),
    );
    assert_eq!(locals.declarations.len(), 1);
    let local = &locals.declarations[0];
    let parameter = local.byte_address(8);
    let places = || locals.places.values();
    assert!(!places().any(|place| place.address.as_ref() == Some(&parameter)));
    assert!(!places().any(|place| place.bound.as_ref() == Some(&parameter)));
    let end = local.byte_address(32);
    assert!(places().any(|place| place.bound.as_ref() == Some(&end)));
}

fn scalar_stack_binding(adjustment: Option<Expr>, slots: i64) -> FunctionIr {
    let loaded = || Expr::Load {
        addr: Box::new(Expr::reg(31, 64)),
        width: 8,
        signed: false,
    };
    let mut stmts = vec![Stmt::assign(
        RegRef {
            index: VARIABLE_BASE,
            width: 64,
        },
        loaded(),
    )];
    if let Some(value) = adjustment {
        stmts.push(Stmt::assign(
            RegRef {
                index: 31,
                width: 64,
            },
            value,
        ));
    }
    stmts.push(Stmt::ret(Expr::bin(
        BinOp::Xor,
        Expr::reg(VARIABLE_BASE, 64),
        loaded(),
    )));
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    ir.declaration.convention = Convention::Aapcs64;
    ir.declaration.ret_type = CType::U64;
    ir.declaration.params = vec![Param {
        index: 0,
        name: "adjustment".to_owned(),
        ty: CType::U64,
    }];
    ir.declaration.stack_params = (0..slots)
        .map(|slot| StackParam {
            offset: slot * 8,
            size: 8,
            name: format!("incoming_{slot}"),
            ty: CType::U64,
            position: slot as usize + 1,
        })
        .collect();
    ir
}

fn set_access_widths(mut ir: FunctionIr, first: u8, second: u8) -> FunctionIr {
    let StmtKind::Assign {
        value: Expr::Load { width, .. },
        ..
    } = &mut ir.code.blocks[0].stmts[0].kind
    else {
        panic!("expected initial load");
    };
    *width = first;
    let StmtKind::Ret {
        value: Expr::Bin { rhs, .. },
        ..
    } = &mut ir.code.blocks[0].stmts.last_mut().unwrap().kind
    else {
        panic!("expected return expression");
    };
    let Expr::Load { width, .. } = rhs.as_mut() else {
        panic!("expected final load");
    };
    *width = second;
    ir
}

enum FrameBase {
    Dynamic,
    Fixed,
}

/// Reads `incoming_2` and returns its address, or an address indexed from
/// four bytes past it.
fn address_value_binding(base: FrameBase, indexed: bool) -> FunctionIr {
    let dynamic = matches!(base, FrameBase::Dynamic);
    let mut ir = scalar_stack_binding(
        dynamic.then(|| Expr::bin(BinOp::Sub, Expr::reg(31, 64), Expr::reg(0, 64))),
        3,
    );
    let StmtKind::Assign {
        value: Expr::Load { addr, .. },
        ..
    } = &mut ir.code.blocks[0].stmts[0].kind
    else {
        panic!("expected initial load");
    };
    **addr = Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::number(16));
    let address = if indexed {
        Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::number(20)),
            Expr::reg(0, 64),
        )
    } else {
        Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::number(16))
    };
    *ir.code.blocks[0].stmts.last_mut().unwrap() = Stmt::ret(address);
    ir
}

fn indirect_exit() -> FunctionIr {
    let mut ir = scalar_stack_binding(None, 1);
    *ir.code.blocks[0].stmts.last_mut().unwrap() = Stmt::jump(Expr::reg(0, 64));
    ir
}

/// The indirect exit can reach a second block whose frame height is unknown.
fn invariant_unknown_entry() -> FunctionIr {
    let mut ir = indirect_exit();
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 8,
        stmts: vec![Stmt::ret(Expr::Load {
            addr: Box::new(Expr::reg(31, 64)),
            width: 8,
            signed: false,
        })],
    });
    ir
}

fn binding_call(clobbers: Option<vlk_types::types::Registers>) -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x1000),
            args: Some(Vec::new()),
            outputs: vlk_ir::ir::fallback_call_outputs(
                Convention::Aapcs64,
                vlk_base::target::Isa::AArch64,
                clobbers,
            ),
            clobbers,
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::Aapcs64)
        }),
    }
}

#[test]
fn legacy_stack_binding_requires_a_stable_frame_origin() {
    let set_sp = |value| {
        Stmt::assign(
            RegRef {
                index: 31,
                width: 64,
            },
            value,
        )
    };
    let mut narrower = scalar_stack_binding(None, 1);
    narrower.declaration.stack_params[0].ty = CType::U32;
    let mut exception_entry = invariant_unknown_entry();
    exception_entry.code.blocks[0]
        .stmts
        .insert(1, binding_call(None));
    *exception_entry.code.blocks[0].stmts.last_mut().unwrap() =
        Stmt::ret(Expr::reg(VARIABLE_BASE, 64));
    exception_entry.code.landing_pads = vec![(8, vec![(0, 4)])];
    let mut opaque_entry = invariant_unknown_entry();
    opaque_entry.code.blocks[1].stmts.insert(
        0,
        Stmt {
            at: None,
            kind: StmtKind::Unsupported {
                text: "opaque".to_owned(),
                writes: Some(Vec::new()),
            },
        },
    );
    let mut transient_entry = invariant_unknown_entry();
    transient_entry.code.blocks[1].stmts.splice(
        0..0,
        [
            set_sp(Expr::bin(BinOp::Sub, Expr::reg(31, 64), Expr::number(16))),
            set_sp(Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::number(16))),
        ],
    );
    let mut clobbering_entry = invariant_unknown_entry();
    clobbering_entry.code.blocks[1]
        .stmts
        .insert(0, binding_call(Some([31].into_iter().collect())));
    // The slot kept, and the widths its parameter addresses are read at.
    let kept = |slot, widths: &'static [u8]| Some((slot, widths));
    for (case, ir, expected) in [
        (
            "a dynamic sp origin",
            scalar_stack_binding(
                Some(Expr::bin(BinOp::Sub, Expr::reg(31, 64), Expr::reg(0, 64))),
                1,
            ),
            None,
        ),
        (
            "different constant sp origins",
            scalar_stack_binding(
                Some(Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::number(16))),
                3,
            ),
            None,
        ),
        (
            "a stable sp origin",
            scalar_stack_binding(None, 1),
            kept("incoming_0", &[]),
        ),
        (
            "a compatible partial view",
            set_access_widths(scalar_stack_binding(None, 1), 8, 4),
            kept("incoming_0", &[4]),
        ),
        (
            "an unsupported width at the same address",
            set_access_widths(scalar_stack_binding(None, 1), 8, 16),
            None,
        ),
        (
            "an access past the scalar's storage",
            set_access_widths(narrower, 4, 8),
            None,
        ),
        (
            "a dynamic address value origin",
            address_value_binding(FrameBase::Dynamic, /* indexed */ false),
            None,
        ),
        (
            "a stable address value origin",
            address_value_binding(FrameBase::Fixed, /* indexed */ false),
            kept("incoming_2", &[]),
        ),
        (
            "a dynamic indexed address origin",
            address_value_binding(FrameBase::Dynamic, /* indexed */ true),
            kept("incoming_2", &[]),
        ),
        (
            "a stable indexed address origin",
            address_value_binding(FrameBase::Fixed, /* indexed */ true),
            kept("incoming_2", &[]),
        ),
        (
            "an invariant sp with an indirect exit",
            indirect_exit(),
            kept("incoming_0", &[]),
        ),
        (
            "an invariant unknown entry",
            invariant_unknown_entry(),
            kept("incoming_0", &[]),
        ),
        (
            "an invariant exception entry",
            exception_entry,
            kept("incoming_0", &[]),
        ),
        ("an opaque unknown entry", opaque_entry, None),
        (
            "a transient adjustment at an unknown entry",
            transient_entry,
            None,
        ),
        ("a call that clobbers sp", clobbering_entry, None),
    ] {
        let frames = displacements(&ir);
        let locals = stack_locals(&ir, &frames, &Default::default(), &Default::default());
        let slots: Vec<_> = locals
            .places
            .values()
            .filter_map(|place| {
                Some((
                    place.variable.as_ref()?.name.as_str(),
                    place.variable.as_ref()?.width,
                ))
            })
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .collect();
        let mut widths: Vec<_> = locals
            .places
            .values()
            .flat_map(|place| &place.parts)
            .map(|part| part.width)
            .collect();
        widths.sort_unstable();
        let found = format!("{:?}", locals.places);
        match expected {
            Some((slot, expected_widths)) => {
                assert_eq!(slots, [(slot, 8)], "{case}: {found}");
                assert_eq!(widths, expected_widths, "{case}: {found}");
            }
            None => {
                assert!(slots.is_empty(), "{case}: {found}");
                assert!(
                    locals.places.values().all(|place| place.address.is_none()),
                    "{case}: {found}"
                );
                assert!(widths.is_empty(), "{case}: {found}");
            }
        }
    }
}

/// The slot of a parameter narrower than it is a variable of its own, which starts
/// as the caller extended the parameter to the slot.
#[test]
fn a_slot_written_whole_starts_with_its_narrow_parameter() {
    let char = CType::Named("char".to_owned());
    for (isa, convention, big_endian, ty, declaration) in [
        (
            Isa::Mips32,
            Convention::O32,
            false,
            CType::int(1, false),
            "uint32_t arg_10 = last;",
        ),
        (
            Isa::Mips32,
            Convention::O32,
            true,
            CType::int(1, false),
            "uint32_t arg_10 = last;",
        ),
        (
            Isa::Mips32,
            Convention::O32,
            true,
            char,
            "uint32_t arg_10 = (int8_t)last;",
        ),
        (
            Isa::Mips64,
            Convention::N64,
            true,
            CType::U32,
            "uint64_t arg_10 = (int32_t)last;",
        ),
        (
            Isa::X86_64,
            Convention::SysV,
            false,
            CType::U32,
            "uint64_t arg_10 = last;",
        ),
    ] {
        let word = convention.stack_slot_bytes();
        let width = word as u8;
        let bytes = i64::from(ty.integer().unwrap().0 / 8);
        let sp = vlk_arch::arch::stack_pointer(isa);
        let at =
            |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
        let load = |offset, width| Expr::Load {
            addr: Box::new(at(offset)),
            width,
            signed: false,
        };
        let within = if big_endian { 16 + word - bytes } else { 16 };
        let place = |store: bool| {
            let mut stmts = vec![Stmt::ret(load(within, bytes as u8))];
            if store {
                // Nothing is read of the bytes the ABI leaves undefined.
                let read = match convention.argument_extension(&ty) {
                    Some(_) => width,
                    None => bytes as u8,
                };
                let next = Expr::bin(BinOp::Add, load(16, read), Expr::number(1));
                stmts.insert(0, Stmt::store(at(16), next, width));
            }
            let mut ir = FunctionIr::single_block(isa, stmts);
            ir.declaration.convention = convention;
            ir.big_endian = big_endian;
            ir.declaration.stack_params.push(StackParam {
                offset: within,
                size: if big_endian { bytes } else { word } as u64,
                name: "last".to_owned(),
                ty: ty.clone(),
                position: 0,
            });
            stack_locals(
                &ir,
                &displacements(&ir),
                &Default::default(),
                &Default::default(),
            )
        };
        let locals = place(true);
        assert_eq!(locals.argument_slots.len(), 1);
        assert_eq!(locals.argument_slots[0].declaration, declaration);
        assert!(locals.caller_argument.is_none());
        let read = locals.places.get((sp, within)).unwrap();
        assert!(
            read.address
                .as_ref()
                .unwrap()
                .starts_with("(uint8_t *)&arg_10")
        );
        assert!(read.parts.is_empty());
        if big_endian {
            let whole = locals.places.get((sp, 16)).unwrap();
            assert_eq!(whole.variable.as_ref().unwrap().name, "arg_10");
        }
        assert!(place(false).argument_slots.is_empty());
    }
}

/// The System V ABI of x86-64 leaves the bytes above a narrow argument undefined, so what
/// the function reads there before it writes them is not the parameter.
#[test]
fn a_slot_is_no_variable_where_its_undefined_bytes_are_read() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let slot = || Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(16));
    let read = || {
        Stmt::ret(Expr::Load {
            addr: Box::new(slot()),
            width: 8,
            signed: false,
        })
    };
    for (stmts, bound) in [
        (vec![read()], false),
        (vec![Stmt::store(slot(), Expr::number(1), 4), read()], false),
        (vec![Stmt::store(slot(), Expr::number(1), 8), read()], true),
    ] {
        let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
        ir.declaration.stack_params.push(StackParam {
            offset: 16,
            size: 8,
            name: "last".to_owned(),
            ty: CType::U32,
            position: 0,
        });
        let locals = stack_locals(
            &ir,
            &displacements(&ir),
            &Default::default(),
            &Default::default(),
        );
        assert_eq!(!locals.argument_slots.is_empty(), bound);
    }
}

#[test]
fn an_import_called_through_a_slot_has_its_name_on_every_target() {
    let symbols = crate::render::Symbols {
        import_slots: rustc_hash::FxHashMap::from_iter([(0x80, "read".to_owned())]),
        ..Default::default()
    };
    for (isa, width) in [(Isa::I386, 4), (Isa::X86_64, 8)] {
        let call = Stmt::from(StmtKind::Call(Call {
            through: Some(Expr::Load {
                addr: Box::new(Expr::number(0x80)),
                width,
                signed: false,
            }),
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
        }));
        let name = super::call_names(isa, &symbols)(&call);
        assert_eq!(name.as_deref(), Some("read"), "{isa:?}");
    }
}

#[test]
fn the_address_of_a_go_parameter_the_body_reads_is_that_of_the_parameter() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let slot = || Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(8));
    let call = Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x1000),
            args: Some(vec![slot()]),
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::GoAbi0)
        }),
    };
    let load = Expr::Load {
        addr: Box::new(slot()),
        width: 8,
        signed: false,
    };
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![call, Stmt::ret(load)]);
    ir.declaration.convention = Convention::GoAbi0;
    ir.declaration.stack_params = vec![StackParam {
        offset: 8,
        size: 8,
        name: "a0".to_owned(),
        ty: CType::U64,
        position: 0,
    }];
    let text = crate::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("&a0"), "{text}");
    assert!(!text.contains("vlk_return_address_slot"), "{text}");
}

#[test]
fn a_local_after_the_saved_registers_keeps_its_own_address() {
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let at = |slot: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(slot as u64));
    let mut stmts: Vec<Stmt> = (1..8)
        .map(|index| {
            let slot = -128 + 8 * i64::from(index);
            Stmt::store(at(slot), Expr::reg(index, 64), 8)
        })
        .collect();
    stmts.push(Stmt::store(Expr::reg(0, 64), at(-64), 8));
    stmts.push(Stmt::store(at(-64), Expr::number(5), 8));
    stmts.push(Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x1000),
            args: Some(vec![at(-64), at(-120)]),
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::Aapcs64)
        }),
    });
    stmts.push(Stmt::ret(Expr::Load {
        addr: Box::new(at(-64)),
        width: 8,
        signed: false,
    }));
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    ir.declaration.variadic = true;
    ir.declaration.params = vec![Param {
        index: 0,
        name: "a0".to_owned(),
        ty: CType::U64,
    }];
    let text = crate::render::render(&ir, &[], &Default::default(), &[]);
    // Only what the list keeps is the end of the saves.
    let (stored, rest) = text.split_once("+ 0x38").expect("the end of the saves");
    assert!(stored.contains("*(uint64_t *)a0 = "), "{text}");
    assert!(!rest.contains("+ 0x38"), "{text}");
}
