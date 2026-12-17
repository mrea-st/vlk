use super::stack_locals;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt, VARIABLE_BASE};
use vlk_types::types::{CType, Convention, Param, StackParam};

#[test]
fn spilled_pointer_evidence_requires_the_native_width() {
    for isa in [Isa::X86_64, Isa::AArch64, Isa::I386, Isa::Arm32] {
        let sp = vlk_arch::arch::stack_pointer(isa);
        let ir = FunctionIr::single_block(
            isa,
            vec![Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x1000),
                through: None,
                convention: Convention::of(isa, vlk_base::target::Format::Elf, false),
                args: Some(vec![Expr::Load {
                    addr: Box::new(Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::Const(8))),
                    width: 8,
                    signed: false,
                }]),
                floats_named: false,
                outputs: Vec::new(),
                clobbers: Some(Default::default()),
                via: None,
                pushed_args: 0,
                stack_depth: 0,
                argument_bytes: None,
                at: None,
            }],
        );
        let symbols = crate::render::Symbols {
            function_parameters: [(0x1000, vec![CType::pointer_to(CType::Void)])]
                .into_iter()
                .collect(),
            ..Default::default()
        };
        let (types, _, _) = super::slot_types(&ir, sp, &[Some(0)], &Default::default(), &symbols);
        assert_eq!(
            types.contains_key(&-8),
            vlk_arch::arch::pointer_bytes(isa) == 8
        );
    }
}

#[test]
fn pointer_parameters_retype_spilled_words_without_integer_uses() {
    for integer_use in [false, true] {
        let isa = Isa::X86_64;
        let sp = vlk_arch::arch::stack_pointer(isa);
        let slot = Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::Const(8));
        let mut stmts = vec![
            Stmt::Store {
                addr: slot.clone(),
                value: Expr::reg(7, 64),
                width: 8,
                at: None,
            },
            Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x1000),
                through: None,
                convention: Convention::GoAmd64,
                args: Some(vec![
                    Expr::Load {
                        addr: Box::new(slot.clone()),
                        width: 8,
                        signed: false,
                    },
                    Expr::Const(7),
                ]),
                floats_named: false,
                outputs: Vec::new(),
                clobbers: Some(Default::default()),
                via: None,
                pushed_args: 0,
                stack_depth: 0,
                argument_bytes: None,
                at: None,
            },
        ];
        if integer_use {
            stmts.push(Stmt::Assign {
                dest: RegRef {
                    index: VARIABLE_BASE,
                    width: 64,
                },
                value: Expr::Load {
                    addr: Box::new(slot),
                    width: 8,
                    signed: false,
                },
                at: None,
            });
        }
        let mut ir = FunctionIr::single_block(isa, stmts);
        ir.params.push(Param {
            index: 7,
            name: "word".to_owned(),
            ty: CType::U64,
        });
        let symbols = crate::render::Symbols {
            function_parameters: [(0x1000, vec![CType::pointer_to(CType::Void)])]
                .into_iter()
                .collect(),
            ..Default::default()
        };
        let (types, _, _) = super::slot_types(&ir, sp, &[Some(0)], &Default::default(), &symbols);
        assert_eq!(
            types.get(&-8).is_some_and(CType::is_pointer),
            !integer_use,
            "integer use: {integer_use}, inferred type: {:?}",
            types.get(&-8)
        );
    }
}

#[test]
fn extended_frame_bounds_exclude_incoming_parameter_addresses() {
    let address = |slot: i64| Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::Const(slot as u64));
    let mut stmts = Vec::new();
    let values = [
        address(-32),
        Expr::bin(BinOp::Add, Expr::reg(VARIABLE_BASE, 64), Expr::Const(8)),
        address(32),
        address(8),
    ];
    let assignments = values.into_iter().enumerate();
    for (index, value) in assignments {
        stmts.push(Stmt::Assign {
            dest: RegRef {
                index: VARIABLE_BASE + index as u16,
                width: 64,
            },
            value,
            at: None,
        });
    }
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.stack_params.push(StackParam {
        offset: 8,
        size: 8,
        name: "incoming".to_owned(),
        ty: CType::U64,
        position: 0,
    });
    let locals = stack_locals(&ir, &[Some(0)], &Default::default(), &Default::default());
    assert_eq!(locals.declarations.len(), 1);
    let local = &locals.declarations[0];
    let parameter = local.byte_address(8);
    assert!(!locals.parts.values().any(|address| *address == parameter));
    assert!(!locals.bounds.values().any(|address| *address == parameter));
    assert!(
        locals
            .bounds
            .values()
            .any(|address| *address == local.byte_address(32))
    );
}

fn scalar_stack_binding(adjustment: Option<Expr>, slots: i64) -> FunctionIr {
    let loaded = || Expr::Load {
        addr: Box::new(Expr::reg(31, 64)),
        width: 8,
        signed: false,
    };
    let mut stmts = vec![Stmt::Assign {
        dest: RegRef {
            index: VARIABLE_BASE,
            width: 64,
        },
        value: loaded(),
        at: None,
    }];
    if let Some(value) = adjustment {
        stmts.push(Stmt::Assign {
            dest: RegRef {
                index: 31,
                width: 64,
            },
            value,
            at: None,
        });
    }
    stmts.push(Stmt::Ret {
        value: Expr::bin(BinOp::Xor, Expr::reg(VARIABLE_BASE, 64), loaded()),
        at: None,
    });
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    ir.convention = Convention::Aapcs64;
    ir.ret_type = CType::U64;
    ir.params = vec![Param {
        index: 0,
        name: "adjustment".to_owned(),
        ty: CType::U64,
    }];
    ir.stack_params = (0..slots)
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
    let Stmt::Assign {
        value: Expr::Load { width, .. },
        ..
    } = &mut ir.blocks[0].stmts[0]
    else {
        panic!("expected initial load");
    };
    *width = first;
    let Stmt::Ret {
        value: Expr::Bin { rhs, .. },
        ..
    } = ir.blocks[0].stmts.last_mut().unwrap()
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
    let Stmt::Assign {
        value: Expr::Load { addr, .. },
        ..
    } = &mut ir.blocks[0].stmts[0]
    else {
        panic!("expected initial load");
    };
    **addr = Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::Const(16));
    let address = if indexed {
        Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::Const(20)),
            Expr::reg(0, 64),
        )
    } else {
        Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::Const(16))
    };
    *ir.blocks[0].stmts.last_mut().unwrap() = Stmt::Ret {
        value: address,
        at: None,
    };
    ir
}

fn indirect_exit() -> FunctionIr {
    let mut ir = scalar_stack_binding(None, 1);
    *ir.blocks[0].stmts.last_mut().unwrap() = Stmt::BrIndirect {
        target: Expr::reg(0, 64),
        at: None,
    };
    ir
}

/// The indirect exit can reach a second block whose frame height is unknown.
fn invariant_unknown_entry() -> FunctionIr {
    let mut ir = indirect_exit();
    ir.blocks.push(vlk_ir::ir::Block {
        start: 8,
        stmts: vec![Stmt::Ret {
            value: Expr::Load {
                addr: Box::new(Expr::reg(31, 64)),
                width: 8,
                signed: false,
            },
            at: None,
        }],
    });
    ir
}

fn binding_call(clobbers: Option<vlk_types::types::Registers>) -> Stmt {
    Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention: Convention::Aapcs64,
        args: Some(Vec::new()),
        floats_named: false,
        outputs: vlk_ir::ir::fallback_call_outputs(
            Convention::Aapcs64,
            vlk_base::target::Isa::AArch64,
            clobbers,
        ),
        clobbers,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    }
}

enum Frames {
    /// The frame heights the analysis derives at each block entry.
    Derived,
    Given(&'static [Option<i64>]),
}

#[test]
fn legacy_stack_binding_requires_a_stable_frame_origin() {
    let set_sp = |value| Stmt::Assign {
        dest: RegRef {
            index: 31,
            width: 64,
        },
        value,
        at: None,
    };
    let mut narrower = scalar_stack_binding(None, 1);
    narrower.stack_params[0].ty = CType::U32;
    let mut exception_entry = invariant_unknown_entry();
    exception_entry.blocks[0]
        .stmts
        .insert(1, binding_call(None));
    *exception_entry.blocks[0].stmts.last_mut().unwrap() = Stmt::Ret {
        value: Expr::reg(VARIABLE_BASE, 64),
        at: None,
    };
    exception_entry.landing_pads = vec![(8, vec![(0, 4)])];
    let mut opaque_entry = invariant_unknown_entry();
    opaque_entry.blocks[1].stmts.insert(
        0,
        Stmt::Unsupported {
            at: None,
            text: "opaque".to_owned(),
            writes: Some(Vec::new()),
        },
    );
    let mut transient_entry = invariant_unknown_entry();
    transient_entry.blocks[1].stmts.splice(
        0..0,
        [
            set_sp(Expr::bin(BinOp::Sub, Expr::reg(31, 64), Expr::Const(16))),
            set_sp(Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::Const(16))),
        ],
    );
    let mut clobbering_entry = invariant_unknown_entry();
    clobbering_entry.blocks[1]
        .stmts
        .insert(0, binding_call(Some([31].into_iter().collect())));
    let one = &[Some(0)][..];
    let unknown = &[Some(0), None][..];
    // The slot kept, and the widths its parameter addresses are read at.
    let kept = |slot, widths: &'static [u8]| Some((slot, widths));
    for (case, ir, frames, expected) in [
        (
            "a dynamic sp origin",
            scalar_stack_binding(
                Some(Expr::bin(BinOp::Sub, Expr::reg(31, 64), Expr::reg(0, 64))),
                1,
            ),
            Frames::Derived,
            None,
        ),
        (
            "different constant sp origins",
            scalar_stack_binding(
                Some(Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::Const(16))),
                3,
            ),
            Frames::Derived,
            None,
        ),
        (
            "a stable sp origin",
            scalar_stack_binding(None, 1),
            Frames::Derived,
            kept("incoming_0", &[]),
        ),
        (
            "a compatible partial view",
            set_access_widths(scalar_stack_binding(None, 1), 8, 4),
            Frames::Given(one),
            kept("incoming_0", &[4]),
        ),
        (
            "an unsupported width at the same address",
            set_access_widths(scalar_stack_binding(None, 1), 8, 16),
            Frames::Given(one),
            None,
        ),
        (
            "an access past the scalar's storage",
            set_access_widths(narrower, 4, 8),
            Frames::Given(one),
            None,
        ),
        (
            "a dynamic address value origin",
            address_value_binding(FrameBase::Dynamic, /* indexed */ false),
            Frames::Derived,
            None,
        ),
        (
            "a stable address value origin",
            address_value_binding(FrameBase::Fixed, /* indexed */ false),
            Frames::Derived,
            kept("incoming_2", &[]),
        ),
        (
            "a dynamic indexed address origin",
            address_value_binding(FrameBase::Dynamic, /* indexed */ true),
            Frames::Derived,
            None,
        ),
        (
            "a stable indexed address origin",
            address_value_binding(FrameBase::Fixed, /* indexed */ true),
            Frames::Derived,
            kept("incoming_2", &[]),
        ),
        (
            "an invariant sp with an indirect exit",
            indirect_exit(),
            Frames::Given(one),
            kept("incoming_0", &[]),
        ),
        (
            "an invariant unknown entry",
            invariant_unknown_entry(),
            Frames::Given(unknown),
            kept("incoming_0", &[]),
        ),
        (
            "an invariant exception entry",
            exception_entry,
            Frames::Given(unknown),
            kept("incoming_0", &[]),
        ),
        (
            "a contradictory known entry",
            invariant_unknown_entry(),
            Frames::Given(&[Some(0), Some(16)]),
            None,
        ),
        (
            "an opaque unknown entry",
            opaque_entry,
            Frames::Given(unknown),
            None,
        ),
        (
            "a transient adjustment at an unknown entry",
            transient_entry,
            Frames::Given(unknown),
            None,
        ),
        (
            "a call that clobbers sp",
            clobbering_entry,
            Frames::Given(unknown),
            None,
        ),
    ] {
        let frames = match frames {
            Frames::Derived => {
                vlk_analysis::passes::frame_slots::block_entry_frame_offsets(&ir, 31)
            }
            Frames::Given(frames) => frames.to_vec(),
        };
        let locals = stack_locals(&ir, &frames, &Default::default(), &Default::default());
        let slots: Vec<_> = locals
            .slots
            .values()
            .map(String::as_str)
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .collect();
        let mut widths: Vec<_> = locals
            .parameter_addresses
            .keys()
            .map(|(_, width)| *width)
            .collect();
        widths.sort_unstable();
        let found = format!(
            "slots {:?}, parts {:?}, parameter widths {widths:?}",
            locals.slots, locals.parts
        );
        match expected {
            Some((slot, expected_widths)) => {
                assert_eq!(slots, [slot], "{case}: {found}");
                assert_eq!(locals.widths.get(slot), Some(&8), "{case}: {found}");
                assert_eq!(widths, expected_widths, "{case}: {found}");
            }
            None => {
                assert!(locals.slots.is_empty(), "{case}: {found}");
                assert!(locals.parts.is_empty(), "{case}: {found}");
                assert!(widths.is_empty(), "{case}: {found}");
            }
        }
    }
}
