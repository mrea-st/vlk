use super::{apply_partial_return, apply_void_return, apply_width_types};
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt};
use vlk_types::types::CType;

/// `x0 = f(x1 & 0xffffffff); return x0 & 0xffffffff;` with `x1` the
/// parameter, changed by `change`.
fn call_width_case(change: impl FnOnce(&mut FunctionIr)) -> FunctionIr {
    let mut outputs = vlk_ir::ir::fallback_call_outputs(
        vlk_types::types::Convention::Aapcs64,
        vlk_base::target::Isa::AArch64,
        None,
    );
    outputs[0].dest.index = vlk_ir::ir::VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x1000),
                through: None,
                convention: vlk_types::types::Convention::Aapcs64,
                args: Some(vec![Expr::bin(
                    BinOp::And,
                    Expr::reg(1, 64),
                    Expr::Const(0xffff_ffff),
                )]),
                floats_named: true,
                outputs,
                clobbers: None,
                via: None,
                pushed_args: 0,
                stack_depth: 0,
                argument_bytes: None,
                at: None,
            },
            Stmt::Ret {
                value: Expr::bin(
                    BinOp::And,
                    Expr::reg(vlk_ir::ir::VARIABLE_BASE, 64),
                    Expr::Const(0xffff_ffff),
                ),
                at: None,
            },
        ],
    );
    ir.params = vec![vlk_types::types::Param {
        index: 1,
        name: "a1".to_owned(),
        ty: CType::U64,
    }];
    change(&mut ir);
    ir
}

/// A store of all of `x1` at `addr`.
fn store_x1(addr: u64) -> Stmt {
    Stmt::Store {
        addr: Expr::Const(addr),
        value: Expr::reg(1, 64),
        width: 8,
        at: None,
    }
}

/// `w1 = 7`, which clears the high half of `x1`.
fn narrow_x1() -> Stmt {
    Stmt::Assign {
        dest: vlk_ir::ir::RegRef {
            index: 1,
            width: 32,
        },
        value: Expr::Const(7),
        at: None,
    }
}

fn other_call(args: Option<Vec<Expr>>, outputs: Vec<vlk_ir::ir::CallOutput>) -> Stmt {
    Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x2000),
        through: None,
        convention: vlk_types::types::Convention::Aapcs64,
        args,
        floats_named: true,
        outputs,
        clobbers: Some(Default::default()),
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    }
}

fn returns_x1() -> Stmt {
    Stmt::Ret {
        value: Expr::reg(1, 64),
        at: None,
    }
}

/// Whether the parameter `x1`, whose low word is passed to a call, keeps
/// 64 bits because its high half is still read after the call or may be.
/// Width typing changes only types, never the blocks.
#[test]
fn call_output_width_follows_the_reads_of_the_high_half() {
    use vlk_ir::ir::Block;
    let block = |start, stmts| Block { start, stmts };
    let saved = vlk_ir::ir::VARIABLE_BASE + 1;
    let rows: Vec<(&str, FunctionIr, CType, Option<CType>)> = vec![
        (
            "only the low word is read",
            call_width_case(|_| {}),
            CType::I32,
            None,
        ),
        (
            "a store of x1 after the call",
            call_width_case(|ir| ir.blocks[0].stmts.insert(1, store_x1(0x4000_0000))),
            CType::I64,
            None,
        ),
        (
            "a call with unnamed arguments after the call",
            call_width_case(|ir| ir.blocks[0].stmts.insert(1, other_call(None, Vec::new()))),
            CType::I64,
            None,
        ),
        (
            "a store of x1 where two paths join",
            call_width_case(|ir| {
                let returned = ir.blocks[0].stmts.pop().unwrap();
                ir.blocks[0].stmts.push(Stmt::Brif {
                    cond: vlk_ir::ir::Cond::Eq,
                    lhs: Expr::reg(2, 64),
                    rhs: Expr::Const(0),
                    target: 20,
                    at: None,
                });
                let to_join = || {
                    vec![Stmt::Br {
                        target: Some(30),
                        at: None,
                    }]
                };
                ir.blocks.extend([
                    block(10, to_join()),
                    block(20, to_join()),
                    block(30, vec![store_x1(0x4000_0000), returned]),
                ]);
            }),
            CType::I64,
            None,
        ),
        (
            "a store of x1 in a loop",
            call_width_case(|ir| {
                let returned = ir.blocks[0].stmts.pop().unwrap();
                ir.blocks[0].stmts.push(Stmt::Br {
                    target: Some(10),
                    at: None,
                });
                ir.blocks.extend([
                    block(
                        10,
                        vec![
                            store_x1(0x4000_0000),
                            Stmt::Assign {
                                dest: vlk_ir::ir::RegRef {
                                    index: 2,
                                    width: 64,
                                },
                                value: Expr::bin(BinOp::Sub, Expr::reg(2, 64), Expr::Const(1)),
                                at: None,
                            },
                            Stmt::Brif {
                                cond: vlk_ir::ir::Cond::Eq,
                                lhs: Expr::reg(2, 64),
                                rhs: Expr::Const(0),
                                target: 10,
                                at: None,
                            },
                        ],
                    ),
                    block(20, vec![returned]),
                ]);
            }),
            CType::I64,
            None,
        ),
        (
            "x1 narrowed before it is stored",
            call_width_case(|ir| {
                ir.blocks[0].stmts.insert(1, narrow_x1());
                ir.blocks[0].stmts.insert(2, store_x1(0x4000_0000));
            }),
            CType::I32,
            None,
        ),
        (
            "x1 preserved by the call",
            call_width_case(|ir| {
                let Stmt::Call { clobbers, .. } = &mut ir.blocks[0].stmts[0] else {
                    unreachable!()
                };
                *clobbers = Some([0].into_iter().collect());
            }),
            CType::I32,
            None,
        ),
        (
            "x1 preserved by the call and stored after it",
            call_width_case(|ir| {
                let Stmt::Call { clobbers, .. } = &mut ir.blocks[0].stmts[0] else {
                    unreachable!()
                };
                *clobbers = Some([0].into_iter().collect());
                ir.blocks[0].stmts.insert(1, store_x1(0x4000_0000));
            }),
            CType::I64,
            None,
        ),
        (
            "x1 stored whole before the call",
            call_width_case(|ir| {
                ir.blocks[0].stmts.insert(0, store_x1(0x4000_0000));
                ir.blocks[0].stmts.insert(2, narrow_x1());
                ir.blocks[0].stmts.insert(3, store_x1(0x4000_0008));
            }),
            CType::I64,
            None,
        ),
        (
            "x1 read by an earlier call with unnamed arguments",
            call_width_case(|ir| {
                ir.blocks[0].stmts.insert(0, other_call(None, Vec::new()));
                ir.blocks[0].stmts.insert(2, narrow_x1());
            }),
            CType::I64,
            None,
        ),
        (
            "x1 passed whole to an earlier call",
            call_width_case(|ir| {
                let call = other_call(Some(vec![Expr::reg(1, 64)]), Vec::new());
                ir.blocks[0].stmts.insert(0, call);
                ir.blocks[0].stmts.insert(2, narrow_x1());
            }),
            CType::I64,
            None,
        ),
        (
            "x1 kept by an earlier call's output and stored",
            call_width_case(|ir| {
                let output = vlk_ir::ir::CallOutput {
                    register: 1,
                    dest: vlk_ir::ir::RegRef {
                        index: saved,
                        width: 64,
                    },
                };
                ir.blocks[0]
                    .stmts
                    .insert(0, other_call(Some(Vec::new()), vec![output]));
                ir.blocks[0].stmts.insert(2, narrow_x1());
                ir.blocks[0].stmts.insert(
                    3,
                    Stmt::Store {
                        addr: Expr::Const(0x4000_0000),
                        value: Expr::reg(saved, 64),
                        width: 8,
                        at: None,
                    },
                );
            }),
            CType::I64,
            None,
        ),
        (
            "x1 narrowed before a store without a call",
            call_width_case(|ir| {
                ir.blocks[0].stmts = vec![
                    narrow_x1(),
                    store_x1(0x4000_0000),
                    Stmt::Ret {
                        value: Expr::Const(0),
                        at: None,
                    },
                ];
            }),
            CType::I32,
            None,
        ),
        (
            "x1 returned from the call",
            call_width_case(|ir| {
                let Stmt::Call { outputs, .. } = &mut ir.blocks[0].stmts[0] else {
                    unreachable!()
                };
                outputs.retain(|output| output.register == 1);
                ir.blocks[0].stmts[1] = returns_x1();
            }),
            CType::I64,
            None,
        ),
        (
            "x1 stored to a stack argument the call reads the low half of",
            call_width_case(|ir| {
                let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
                let slot = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(-8i64 as u64));
                ir.blocks[0].stmts[0] = other_call(
                    Some(vec![Expr::Load {
                        addr: Box::new(slot.clone()),
                        width: 4,
                        signed: true,
                    }]),
                    Vec::new(),
                );
                ir.blocks[0].stmts.insert(
                    0,
                    Stmt::Store {
                        addr: slot,
                        value: Expr::reg(1, 64),
                        width: 8,
                        at: None,
                    },
                );
                ir.blocks[0].stmts[2] = Stmt::Ret {
                    value: Expr::Const(0),
                    at: None,
                };
            }),
            CType::I32,
            None,
        ),
        (
            "x1 stored to a stack argument the call reads whole",
            call_width_case(|ir| {
                let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
                let slot = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(-8i64 as u64));
                ir.blocks[0].stmts[0] = other_call(
                    Some(vec![Expr::Load {
                        addr: Box::new(slot.clone()),
                        width: 8,
                        signed: false,
                    }]),
                    Vec::new(),
                );
                ir.blocks[0].stmts.insert(
                    0,
                    Stmt::Store {
                        addr: slot,
                        value: Expr::reg(1, 64),
                        width: 8,
                        at: None,
                    },
                );
                ir.blocks[0].stmts[2] = Stmt::Ret {
                    value: Expr::Const(0),
                    at: None,
                };
            }),
            CType::I64,
            None,
        ),
        (
            "an instruction of unknown effect",
            call_width_case(|ir| {
                ir.blocks[0].stmts.insert(
                    1,
                    Stmt::Unsupported {
                        at: None,
                        text: "unknown".to_owned(),
                        writes: Some(vec![1]),
                    },
                );
            }),
            CType::I64,
            None,
        ),
        (
            "a branch out of the function",
            call_width_case(|ir| {
                ir.blocks[0].stmts[1] = Stmt::Br {
                    target: Some(0xffff),
                    at: None,
                };
            }),
            CType::I64,
            None,
        ),
        (
            "an indirect branch",
            call_width_case(|ir| {
                ir.blocks[0].stmts[1] = Stmt::BrIndirect {
                    target: Expr::reg(2, 64),
                    at: None,
                };
            }),
            CType::I64,
            None,
        ),
        (
            "a switch without targets",
            call_width_case(|ir| {
                ir.blocks[0].stmts[1] = Stmt::Switch {
                    index: Expr::reg(2, 64),
                    cases: Vec::new(),
                    default: None,
                    at: None,
                };
            }),
            CType::I64,
            None,
        ),
        (
            "a landing pad of the call",
            call_width_case(|ir| {
                ir.landing_pads.push((10, vec![(0, 1)]));
                ir.blocks.push(block(
                    10,
                    vec![Stmt::Ret {
                        value: Expr::Const(0),
                        at: None,
                    }],
                ));
            }),
            CType::I64,
            None,
        ),
        (
            "x1 returned whole under a 32-bit return type",
            call_width_case(|ir| {
                ir.ret_type = CType::U32;
                ir.blocks[0].stmts[1] = returns_x1();
                ir.blocks[0].stmts.insert(
                    1,
                    Stmt::Store {
                        addr: Expr::Const(0x4000_0000),
                        value: Expr::Const(0),
                        width: 8,
                        at: None,
                    },
                );
            }),
            CType::I64,
            Some(CType::I64),
        ),
        (
            "x1 narrowed before it is returned",
            call_width_case(|ir| {
                ir.blocks[0].stmts[1] = returns_x1();
                ir.blocks[0].stmts.insert(1, narrow_x1());
            }),
            CType::I32,
            Some(CType::I32),
        ),
    ];
    for (name, mut ir, param, ret) in rows {
        let blocks = format!("{:?}", ir.blocks);
        apply_width_types(&mut ir, &Default::default(), &|_| false);
        let typed = &ir.params.iter().find(|param| param.index == 1).unwrap().ty;
        assert_eq!(*typed, param, "{name}");
        if let Some(ret) = ret {
            assert_eq!(ir.ret_type, ret, "{name}");
        }
        assert_eq!(format!("{:?}", ir.blocks), blocks, "{name}");
    }
}

#[test]
fn a_register_the_machine_code_uses_only_at_32_bits_is_a_32_bit_parameter() {
    // The optimized body reads all of x1, but every instruction that
    // touched it before optimization read or wrote w1.
    for (uniform, expected) in [(&[][..], CType::I64), (&[1][..], CType::I32)] {
        let mut ir = call_width_case(|ir| ir.blocks[0].stmts.insert(1, store_x1(0x4000_0000)));
        apply_width_types(&mut ir, &uniform.iter().copied().collect(), &|_| false);
        assert_eq!(ir.params[0].ty, expected, "{uniform:?}");
    }
}

fn pointer_case(stmts: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    ir.ret_type = CType::I64;
    ir.params = vec![
        vlk_types::types::Param {
            index: 0,
            name: "dst".to_owned(),
            ty: CType::pointer_to(CType::Void),
        },
        vlk_types::types::Param {
            index: 1,
            name: "src".to_owned(),
            ty: CType::pointer_to(CType::Void),
        },
        vlk_types::types::Param {
            index: 2,
            name: "n".to_owned(),
            ty: CType::U64,
        },
        vlk_types::types::Param {
            index: 3,
            name: "count".to_owned(),
            ty: CType::pointer_to(CType::U64),
        },
    ];
    ir
}

fn pointer_copy(dest: u16, index: u16) -> Stmt {
    Stmt::Assign {
        dest: vlk_ir::ir::RegRef {
            index: dest,
            width: 64,
        },
        value: Expr::reg(index, 64),
        at: None,
    }
}

fn pointer_import(dest: u16) -> Stmt {
    Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: None,
        through: Some(Expr::Load {
            addr: Box::new(Expr::Const(0x1000)),
            width: 8,
            signed: false,
        }),
        convention: vlk_types::types::Convention::Aapcs64,
        args: Some(vec![Expr::reg(0, 64), Expr::reg(1, 64), Expr::reg(2, 64)]),
        floats_named: true,
        outputs: vec![vlk_ir::ir::CallOutput {
            register: 0,
            dest: vlk_ir::ir::RegRef {
                index: dest,
                width: 64,
            },
        }],
        clobbers: Some([0].into_iter().collect()),
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    }
}

fn check_pointer_return(mut ir: FunctionIr, expected: CType) -> FunctionIr {
    let mut image = vlk_loader::loader::Image::from_code(Isa::AArch64, 0, Vec::new());
    image.imports.insert(0x1000, "memcpy".to_owned());
    let before = ir.clone();
    super::apply_pointer_return_with(&mut ir, &|stmt| {
        vlk_prototypes::prototypes::called(&image, stmt)
    });
    assert_eq!(ir.ret_type, expected);
    let mut restored = ir.clone();
    restored.ret_type = before.ret_type.clone();
    assert_eq!(format!("{restored:?}"), format!("{before:?}"));
    ir
}

#[test]
fn pointer_returns_follow_parameter_copies_and_same_type_selects() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let ir = pointer_case(vec![
        pointer_copy(variable, 0),
        Stmt::Store {
            addr: Expr::reg(3, 64),
            value: Expr::reg(2, 64),
            width: 8,
            at: None,
        },
        Stmt::Ret {
            value: Expr::reg(variable, 64),
            at: None,
        },
    ]);
    let inferred = check_pointer_return(ir, CType::pointer_to(CType::Void));
    assert!(inferred.value_types.is_empty());
    let selected = Expr::Select {
        cond: vlk_ir::ir::Cond::Eq,
        lhs: Box::new(Expr::reg(2, 64)),
        rhs: Box::new(Expr::Const(0)),
        then: Box::new(Expr::reg(0, 64)),
        els: Box::new(Expr::reg(1, 64)),
    };
    check_pointer_return(
        pointer_case(vec![Stmt::Ret {
            value: selected,
            at: None,
        }]),
        CType::pointer_to(CType::Void),
    );
}

/// A null pointer returned on one path has the type of the pointer returned
/// on the other; null alone, or beside another number, stays an integer.
#[test]
fn a_null_pointer_has_the_type_of_the_pointer_returned_beside_it() {
    use vlk_ir::ir::Block;
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let null_unless_called = |given: Vec<Stmt>, constant| {
        let mut ir = pointer_case(vec![Stmt::Brif {
            cond: vlk_ir::ir::Cond::Eq,
            lhs: Expr::reg(2, 64),
            rhs: Expr::Const(0),
            target: 8,
            at: None,
        }]);
        let mut called = given;
        called.push(Stmt::Br {
            target: Some(12),
            at: None,
        });
        let null = assign(variable, Expr::Const(constant));
        for (start, stmts) in [
            (4, called),
            (8, vec![null]),
            (12, returned(Expr::reg(variable, 64))),
        ] {
            ir.blocks.push(Block { start, stmts });
        }
        ir
    };
    for (name, ir, expected) in [
        (
            "a call's pointer beside null",
            null_unless_called(vec![pointer_import(variable)], 0),
            CType::pointer_to(CType::Void),
        ),
        (
            "a call's pointer beside a number",
            null_unless_called(vec![pointer_import(variable)], 1),
            CType::I64,
        ),
        (
            "null on both paths",
            null_unless_called(vec![assign(variable, Expr::Const(0))], 0),
            CType::I64,
        ),
    ] {
        eprintln!("{name}");
        check_pointer_return(ir, expected);
    }
}

fn pointer_join(second: CType) -> FunctionIr {
    use vlk_ir::ir::Block;
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let mut ir = pointer_case(Vec::new());
    ir.params[0].ty = CType::pointer_to(CType::I32);
    ir.params[1].ty = second;
    ir.blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt::Brif {
                cond: vlk_ir::ir::Cond::Eq,
                lhs: Expr::reg(2, 64),
                rhs: Expr::Const(0),
                target: 20,
                at: None,
            }],
        },
        Block {
            start: 10,
            stmts: vec![
                pointer_copy(variable, 0),
                Stmt::Br {
                    target: Some(30),
                    at: None,
                },
            ],
        },
        Block {
            start: 20,
            stmts: vec![
                pointer_copy(variable, 1),
                Stmt::Br {
                    target: Some(30),
                    at: None,
                },
            ],
        },
        Block {
            start: 30,
            stmts: vec![Stmt::Ret {
                value: Expr::reg(variable, 64),
                at: None,
            }],
        },
    ];
    ir
}

#[test]
fn pointer_return_phis_require_every_incoming_type_to_match() {
    check_pointer_return(
        pointer_join(CType::pointer_to(CType::I32)),
        CType::pointer_to(CType::I32),
    );
    check_pointer_return(pointer_join(CType::pointer_to(CType::U64)), CType::I64);
    check_pointer_return(pointer_join(CType::U64), CType::I64);
    check_pointer_return(pointer_join(CType::Array(Box::new(CType::I32))), CType::I64);
}

#[test]
fn pointer_return_inference_does_not_reuse_an_overwritten_type() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let constant = |index| Stmt::Assign {
        dest: vlk_ir::ir::RegRef { index, width: 64 },
        value: Expr::Const(7),
        at: None,
    };
    check_pointer_return(
        pointer_case(vec![
            constant(0),
            Stmt::Ret {
                value: Expr::reg(0, 64),
                at: None,
            },
        ]),
        CType::I64,
    );
    let mut ir = pointer_case(vec![
        pointer_import(variable),
        constant(variable),
        Stmt::Ret {
            value: Expr::reg(variable, 64),
            at: None,
        },
    ]);
    ir.value_types
        .insert(variable, CType::pointer_to(CType::Void));
    check_pointer_return(ir, CType::I64);
    let mut unknown = pointer_import(variable);
    let Stmt::Call {
        through, target, ..
    } = &mut unknown
    else {
        unreachable!()
    };
    *through = None;
    *target = Some(0x3000);
    check_pointer_return(
        pointer_case(vec![
            unknown,
            Stmt::Ret {
                value: Expr::reg(variable, 64),
                at: None,
            },
        ]),
        CType::I64,
    );
}

#[test]
fn pointer_return_inference_rejects_truncation_arithmetic_and_missing_outputs() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    for (dest_width, read_width) in [(32, 64), (64, 32)] {
        check_pointer_return(
            pointer_case(vec![
                Stmt::Assign {
                    dest: vlk_ir::ir::RegRef {
                        index: variable,
                        width: dest_width,
                    },
                    value: Expr::reg(0, read_width),
                    at: None,
                },
                Stmt::Ret {
                    value: Expr::reg(variable, 64),
                    at: None,
                },
            ]),
            CType::I64,
        );
    }
    check_pointer_return(
        pointer_case(vec![Stmt::Ret {
            value: Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::Const(1)),
            at: None,
        }]),
        CType::I64,
    );
    for missing in [false, true] {
        let mut call = pointer_import(variable);
        if missing {
            call.call_outputs_mut()[0].register = 1;
        } else {
            call.call_outputs_mut()[0].dest.width = 32;
        }
        check_pointer_return(
            pointer_case(vec![
                call,
                Stmt::Ret {
                    value: Expr::reg(variable, 64),
                    at: None,
                },
            ]),
            CType::I64,
        );
    }
}

#[test]
fn pointer_return_inference_respects_declarations_and_pointee_identity() {
    let returned = Stmt::Ret {
        value: Expr::reg(0, 64),
        at: None,
    };
    let mut declared = pointer_case(vec![returned.clone()]);
    declared.declared_signature = Some(vlk_types::types::DeclaredSignature {
        params: Vec::new(),
        ret: CType::U64,
        variadic: false,
        abi: Err(vlk_types::types::AbiIssue::UnknownLayout),
    });
    check_pointer_return(declared, CType::I64);
    let mut typed = pointer_case(vec![returned.clone()]);
    typed.ret_type = CType::pointer_to(CType::U64);
    check_pointer_return(typed, CType::pointer_to(CType::U64));
    let mut structure = pointer_case(vec![returned.clone()]);
    let pointer = CType::pointer_to(CType::Named("struct item".to_owned()));
    structure.params[0].ty = pointer.clone();
    check_pointer_return(structure, pointer);
    let mut pointer_to_array = pointer_case(vec![returned.clone()]);
    let pointer = CType::pointer_to(CType::Array(Box::new(CType::I32)));
    pointer_to_array.params[0].ty = pointer.clone();
    check_pointer_return(pointer_to_array, pointer);
    let mut array = pointer_case(vec![returned]);
    array.params[0].ty = CType::Array(Box::new(CType::I32));
    check_pointer_return(array, CType::I64);
}

#[test]
fn pointer_return_inference_refuses_unknown_exceptional_and_cyclic_edges() {
    use vlk_ir::ir::Block;
    let returned = Stmt::Ret {
        value: Expr::reg(0, 64),
        at: None,
    };
    check_pointer_return(
        pointer_case(vec![Stmt::unsupported("unknown"), returned.clone()]),
        CType::I64,
    );
    check_pointer_return(
        pointer_case(vec![
            Stmt::Brif {
                cond: vlk_ir::ir::Cond::Eq,
                lhs: Expr::reg(2, 64),
                rhs: Expr::Const(0),
                target: 0xffff,
                at: None,
            },
            returned.clone(),
        ]),
        CType::I64,
    );
    let mut exceptional = pointer_case(vec![
        pointer_import(vlk_ir::ir::VARIABLE_BASE),
        returned.clone(),
    ]);
    exceptional.landing_pads.push((10, vec![(0, 1)]));
    exceptional.blocks.push(Block {
        start: 10,
        stmts: vec![returned.clone()],
    });
    check_pointer_return(exceptional, CType::I64);
    let mut cyclic = pointer_case(Vec::new());
    cyclic.blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt::Brif {
                cond: vlk_ir::ir::Cond::Eq,
                lhs: Expr::reg(2, 64),
                rhs: Expr::Const(0),
                target: 20,
                at: None,
            }],
        },
        Block {
            start: 10,
            stmts: vec![Stmt::Br {
                target: Some(0),
                at: None,
            }],
        },
        Block {
            start: 20,
            stmts: vec![returned],
        },
    ];
    check_pointer_return(cyclic, CType::I64);
}

#[test]
fn inferred_pointer_returns_keep_local_pointer_types_in_generated_c() {
    // The result of memcpy is kept across a store and another call.
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let saved = variable + 1;
    let mut other = pointer_import(variable + 2);
    let Stmt::Call {
        through,
        args,
        outputs,
        clobbers,
        ..
    } = &mut other
    else {
        unreachable!()
    };
    *through = None;
    *args = Some(Vec::new());
    outputs.clear();
    *clobbers = Some(Default::default());
    let mut ir = pointer_case(vec![
        pointer_import(variable),
        pointer_copy(saved, variable),
        other,
        Stmt::Store {
            addr: Expr::reg(3, 64),
            value: Expr::reg(2, 64),
            width: 8,
            at: None,
        },
        Stmt::Ret {
            value: Expr::reg(saved, 64),
            at: None,
        },
    ]);
    ir.name = Some("copy_and_note".to_owned());
    let ir = check_pointer_return(ir, CType::pointer_to(CType::Void));
    let mut symbols = vlk_render::render::Symbols::default();
    symbols.import_slots.insert(0x1000, "memcpy".to_owned());
    symbols
        .import_returns
        .insert(0x1000, CType::pointer_to(CType::Void));
    let rendered = vlk_render::render::render(&ir, &[], &symbols, &[]);
    assert!(rendered.contains("void *copy_and_note("), "{rendered}");
    assert!(
        rendered.lines().any(|line| line.trim() == "return v1;"),
        "{rendered}"
    );
    assert!(!rendered.contains("return (void *)"), "{rendered}");
    assert!(ir.value_types.is_empty());
}

fn parameter_through(op: BinOp) -> CType {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::Ret {
            value: Expr::bin(op, Expr::reg(7, 32), Expr::Const(3)),
            at: None,
        }],
    );
    ir.params = vec![vlk_types::types::Param {
        index: 7,
        name: "a0".to_owned(),
        ty: CType::U32,
    }];
    apply_width_types(&mut ir, &Default::default(), &|_| false);
    ir.params[0].ty.clone()
}

#[test]
fn wrapping_parameters_are_unsigned_unless_signed_operations_read_them() {
    assert_eq!(parameter_through(BinOp::Add), CType::U32);
    assert_eq!(parameter_through(BinOp::DivU), CType::U32);
    assert_eq!(parameter_through(BinOp::Shr), CType::U32);
    assert_eq!(parameter_through(BinOp::DivS), CType::I32);
}

fn returns_register(isa: Isa) -> CType {
    let mut ir = FunctionIr::single_block(
        isa,
        vec![Stmt::Ret {
            value: Expr::reg(0, 64),
            at: None,
        }],
    );
    apply_void_return(&mut ir);
    ir.ret_type
}

#[test]
fn a_return_of_only_the_low_byte_is_a_byte() {
    // sete al; ret: the rest of rax is whatever the caller left.
    let flag = Expr::Select {
        cond: vlk_ir::ir::Cond::Eq,
        lhs: Box::new(Expr::reg(7, 32)),
        rhs: Box::new(Expr::Const(4)),
        then: Box::new(Expr::Const(1)),
        els: Box::new(Expr::Const(0)),
    };
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::Ret {
            value: Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::Const(!0xff)),
                flag.clone(),
            ),
            at: None,
        }],
    );
    apply_partial_return(&mut ir);
    assert_eq!(ir.ret_type, CType::int(1, false));
    assert!(matches!(
        &ir.blocks[0].stmts[0],
        Stmt::Ret { value, .. } if *value == Expr::bin(BinOp::And, flag, Expr::Const(0xff))
    ));
}

fn returns_r15(whole: bool) -> FunctionIr {
    const R15: u16 = 15;
    let one = if whole {
        Expr::Const(0x100)
    } else {
        Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::And, Expr::reg(R15, 64), Expr::Const(!0xff)),
            Expr::Const(1),
        )
    };
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::Assign {
                dest: vlk_ir::ir::RegRef {
                    index: R15,
                    width: 64,
                },
                value: one,
                at: None,
            },
            Stmt::Assign {
                dest: vlk_ir::ir::RegRef {
                    index: 0,
                    width: 64,
                },
                value: Expr::bin(BinOp::And, Expr::reg(R15, 64), Expr::Const(0xffff_ffff)),
                at: None,
            },
            Stmt::Ret {
                value: Expr::reg(0, 64),
                at: None,
            },
        ],
    );
    ir.ret_type = CType::U32;
    apply_partial_return(&mut ir);
    ir
}

#[test]
fn a_return_copied_from_a_byte_of_another_register_is_a_byte() {
    let ir = returns_r15(false);
    assert_eq!(ir.ret_type, CType::int(1, false));
    assert!(matches!(
        &ir.blocks[0].stmts[2],
        Stmt::Ret { value, .. } if *value == Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::Const(0xff))
    ));
    assert_eq!(returns_r15(true).ret_type, CType::U32);
}

#[test]
fn a_risc_v_function_with_effects_may_return_its_first_argument_at_either_width() {
    for isa in [Isa::RiscV64, Isa::RiscV32] {
        let mut ir = FunctionIr::single_block(
            isa,
            vec![
                Stmt::Store {
                    addr: Expr::reg(11, 64),
                    value: Expr::Const(1),
                    width: 4,
                    at: None,
                },
                Stmt::Ret {
                    value: Expr::reg(0, 64),
                    at: None,
                },
            ],
        );
        apply_void_return(&mut ir);
        assert_ne!(ir.ret_type, CType::Void, "{isa:?}");
    }
}

#[test]
fn a_bare_return_holds_a_result_only_where_the_first_argument_is_in_it() {
    // x86-64 returns in rax, which nothing has written.
    assert_eq!(returns_register(Isa::X86_64), CType::Void);
    // AArch64 `int id(int x) { return x; }` is a bare `ret`.
    assert_ne!(returns_register(Isa::AArch64), CType::Void);
}

#[test]
fn scalar_float_prototypes_type_only_the_matching_fp_output() {
    use vlk_ir::ir::VARIABLE_BASE;
    use vlk_types::types::Convention;
    for (isa, convention, output_register) in [
        (Isa::X86_64, Convention::SysV, vlk_arch::arch::x86::XMM0),
        (Isa::X86_64, Convention::Win64, vlk_arch::arch::x86::XMM0),
        (
            Isa::AArch64,
            Convention::Aapcs64,
            vlk_arch::arch::aarch64::V0,
        ),
    ] {
        for (name, ret) in [("strtof", "float"), ("strtod", "double")] {
            for present in [false, true] {
                let mut image = vlk_loader::loader::Image::from_code(isa, 0, Vec::new());
                image.imports.insert(0x1000, name.to_owned());
                let mut outputs = vlk_ir::ir::fallback_call_outputs(convention, isa, None);
                outputs.retain(|output| present || output.register != output_register);
                outputs.reverse();
                for output in &mut outputs {
                    output.dest.index = VARIABLE_BASE + output.register;
                }
                let mut ir = FunctionIr::single_block(
                    isa,
                    vec![Stmt::Call {
                        kind: vlk_types::types::CallKind::Invoke,
                        target: None,
                        through: Some(Expr::Load {
                            addr: Box::new(Expr::Const(0x1000)),
                            width: 8,
                            signed: false,
                        }),
                        convention,
                        args: Some(Vec::new()),
                        floats_named: true,
                        outputs,
                        clobbers: None,
                        via: None,
                        pushed_args: 0,
                        stack_depth: 0,
                        argument_bytes: None,
                        at: None,
                    }],
                );
                super::apply_prototypes(&mut ir, &image);
                assert_eq!(
                    ir.value_types.get(&(VARIABLE_BASE + output_register)),
                    present.then(|| CType::Named(ret.to_owned())).as_ref()
                );
                assert!(!ir.value_types.contains_key(&VARIABLE_BASE));
                assert_eq!(ir.value_types.len(), usize::from(present));
            }
        }
    }
}

#[test]
fn a_defined_call_output_keeps_an_integer_return_nonvoid() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x1000),
                through: None,
                convention: vlk_types::types::Convention::SysV,
                args: Some(Vec::new()),
                floats_named: true,
                outputs: vlk_ir::ir::fallback_call_outputs(
                    vlk_types::types::Convention::SysV,
                    vlk_base::target::Isa::X86_64,
                    Some([0].into_iter().collect()),
                ),
                clobbers: Some([0].into_iter().collect()),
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
    ir.ret_type = CType::U64;
    apply_void_return(&mut ir);
    assert_eq!(ir.ret_type, CType::U64);
}

#[test]
fn a_register_reads_as_signed_unless_more_unsigned_operations_read_it() {
    use vlk_ir::ir::Cond;
    let compare = |cond: Cond| Stmt::Brif {
        cond,
        lhs: Expr::reg(7, 64),
        rhs: Expr::Const(0),
        target: 0,
        at: None,
    };
    let evidence = |conds: &[Cond]| {
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            conds.iter().map(|cond| compare(*cond)).collect(),
        );
        super::SignEvidence::of(&ir).mostly_signed(7)
    };
    assert!(evidence(&[]));
    assert!(evidence(&[Cond::Lt, Cond::Cc]));
    assert!(!evidence(&[Cond::Lt, Cond::Cc, Cond::Hi]));
}

#[test]
fn wrapping_parameters_are_signed_only_with_signed_evidence() {
    use vlk_ir::ir::{RegRef, VARIABLE_BASE};
    let sum = |width| Expr::bin(BinOp::Add, Expr::reg(7, width), Expr::Const(1));
    for (name, isa, width, returned, signed_param, expected) in [
        ("a 32-bit sum", Isa::I386, 32, None, false, CType::U32),
        ("a 64-bit sum", Isa::X86_64, 64, None, false, CType::U64),
        (
            "a 64-bit sum beside a signed division",
            Isa::X86_64,
            64,
            Some(Expr::bin(BinOp::DivS, Expr::reg(7, 64), Expr::Const(2))),
            false,
            CType::I64,
        ),
        (
            "a 64-bit sum of a signed parameter",
            Isa::X86_64,
            64,
            None,
            true,
            CType::I64,
        ),
    ] {
        let ty = CType::int(width / 8, true);
        let mut ir = FunctionIr::single_block(
            isa,
            vec![
                Stmt::Assign {
                    dest: RegRef {
                        index: VARIABLE_BASE,
                        width,
                    },
                    value: sum(width),
                    at: None,
                },
                Stmt::Ret {
                    value: returned.unwrap_or(Expr::reg(VARIABLE_BASE, width)),
                    at: None,
                },
            ],
        );
        ir.params.push(vlk_types::types::Param {
            index: 7,
            name: "input".to_owned(),
            ty: ty.clone(),
        });
        ir.ret_type = ty;
        if signed_param {
            ir.signed_params.insert(7);
        }
        apply_width_types(&mut ir, &Default::default(), &|_| false);
        assert_eq!(ir.params[0].ty, expected, "{name}");
    }
}

#[test]
fn library_prototypes_type_the_arguments_at_their_positions() {
    use vlk_ir::ir::VARIABLE_BASE;
    use vlk_types::types::Convention;
    let mut image = vlk_loader::loader::Image::from_code(Isa::AArch64, 0, Vec::new());
    image.imports.insert(0x1000, "free".to_owned());
    let mut call = crate::lift::call_through(
        vlk_types::types::CallKind::Invoke,
        &image,
        Expr::Load {
            addr: Box::new(Expr::Const(0x1000)),
            width: 8,
            signed: false,
        },
    );
    let Stmt::Call { args, .. } = &mut call else {
        unreachable!()
    };
    *args = Some(vec![Expr::reg(VARIABLE_BASE, 64)]);
    let mut ir = FunctionIr::single_block(Isa::AArch64, vec![call]);
    ir.convention = Convention::Aapcs64;
    let before = format!("{:?}", ir.blocks);
    super::apply_prototypes(&mut ir, &image);
    assert_eq!(
        ir.value_types.get(&VARIABLE_BASE),
        Some(&CType::pointer_to(CType::Void))
    );
    assert_eq!(format!("{:?}", ir.blocks), before);
}

#[test]
fn format_argument_written_by_body_is_mutable() {
    let mut image = vlk_loader::loader::Image::from_code(Isa::X86_64, 0x2000, b"%s\0".to_vec());
    image.imports.insert(0x1000, "printf".into());
    for writes in [false, true] {
        let mut call = crate::lift::call_through(
            vlk_types::types::CallKind::Invoke,
            &image,
            Expr::Load {
                addr: Box::new(Expr::Const(0x1000)),
                width: 8,
                signed: false,
            },
        );
        if let Stmt::Call { args, .. } = &mut call {
            *args = Some(vec![Expr::Const(0x2000), Expr::reg(7, 64)]);
        }
        let mut statements = vec![call];
        if writes {
            statements.push(Stmt::Store {
                addr: Expr::reg(7, 64),
                value: Expr::Const(65),
                width: 1,
                at: None,
            });
        }
        let mut ir = FunctionIr::single_block(Isa::X86_64, statements);
        ir.params.push(vlk_types::types::Param {
            index: 7,
            name: "a0".into(),
            ty: CType::U64,
        });
        super::apply_prototypes(&mut ir, &image);
        let expected = if writes { "char" } else { "const char" };
        assert_eq!(
            ir.params[0].ty,
            CType::pointer_to(CType::Named(expected.into()))
        );
        let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
        assert!(text.contains(&format!("{expected} *a0")), "{text}");
    }
}

#[test]
fn a_local_string_the_body_writes_through_is_mutable() {
    let mut image = vlk_loader::loader::Image::from_code(Isa::X86_64, 0x2000, Vec::new());
    image.imports.insert(0x1000, "strlen".into());
    let local = vlk_ir::ir::TEMP_BASE;
    for writes in [false, true] {
        let mut call = crate::lift::call_through(
            vlk_types::types::CallKind::Invoke,
            &image,
            Expr::Load {
                addr: Box::new(Expr::Const(0x1000)),
                width: 8,
                signed: false,
            },
        );
        if let Stmt::Call { args, .. } = &mut call {
            *args = Some(vec![Expr::reg(local, 64)]);
        }
        let mut statements = vec![call];
        if writes {
            statements.push(Stmt::Store {
                addr: Expr::bin(BinOp::Add, Expr::reg(local, 64), Expr::Const(4)),
                value: Expr::Const(0),
                width: 1,
                at: None,
            });
        }
        let mut ir = FunctionIr::single_block(Isa::X86_64, statements);
        super::apply_prototypes(&mut ir, &image);
        let expected = if writes { "char" } else { "const char" };
        assert_eq!(
            ir.value_types.get(&local),
            Some(&CType::pointer_to(CType::Named(expected.into())))
        );
    }
}

#[test]
fn a_constant_return_does_not_narrow_another_returning_a_wide_load() {
    // if (rdi == 0) return 0; return *(uint64_t *)rsi;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::Brif {
            cond: vlk_ir::ir::Cond::Eq,
            lhs: Expr::reg(7, 64),
            rhs: Expr::Const(0),
            target: 2,
            at: None,
        }],
    );
    ir.blocks.push(vlk_ir::ir::Block {
        start: 1,
        stmts: vec![Stmt::Ret {
            value: Expr::Load {
                addr: Box::new(Expr::reg(6, 64)),
                width: 8,
                signed: false,
            },
            at: None,
        }],
    });
    ir.blocks.push(vlk_ir::ir::Block {
        start: 2,
        stmts: vec![Stmt::Ret {
            value: Expr::Const(0),
            at: None,
        }],
    });
    ir.ret_type = CType::U64;
    apply_width_types(&mut ir, &Default::default(), &|_| false);
    assert_eq!(ir.ret_type.integer().map(|(bits, _)| bits), Some(64));
}

/// Whether width typing gives a 32-bit return type 64 bits.
fn wide_return(stmts: Vec<Stmt>) -> bool {
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    ir.ret_type = CType::U32;
    apply_width_types(&mut ir, &Default::default(), &|_| false);
    ir.ret_type.integer().is_some_and(|(bits, _)| bits == 64)
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: vlk_ir::ir::RegRef { index, width: 64 },
        value,
        at: None,
    }
}

/// Registers 1 and 2 each hold a 32-bit load, then `value` is returned.
fn of_words(value: Expr) -> Vec<Stmt> {
    let word = |address| Expr::Load {
        addr: Box::new(Expr::Const(address)),
        width: 4,
        signed: false,
    };
    vec![
        assign(1, word(0x1000)),
        assign(2, word(0x1004)),
        assign(9, value),
        Stmt::Ret {
            value: Expr::reg(9, 64),
            at: None,
        },
    ]
}

#[test]
fn a_return_is_wide_where_its_value_may_need_more_than_32_bits() {
    let (a, b) = (Expr::reg(1, 64), Expr::reg(2, 64));
    let sum = Expr::bin(BinOp::Add, a.clone(), b.clone());
    let load = |width| Expr::Load {
        addr: Box::new(Expr::Const(0x1000)),
        width,
        signed: false,
    };
    let choice = |compared: Expr, then: Expr| Expr::Select {
        cond: vlk_ir::ir::Cond::Lt,
        lhs: Box::new(compared),
        rhs: Box::new(Expr::Const(0)),
        then: Box::new(then),
        els: Box::new(Expr::Const(1)),
    };
    let returns_nine = |values: Vec<Expr>| {
        let mut stmts: Vec<_> = values.into_iter().map(|value| assign(9, value)).collect();
        stmts.push(Stmt::Ret {
            value: Expr::reg(9, 64),
            at: None,
        });
        stmts
    };
    let step = || Expr::bin(BinOp::Add, Expr::reg(9, 64), Expr::Const(1));
    for (name, stmts, wide) in [
        ("a sum of two words", of_words(sum.clone()), true),
        (
            "a difference of two words",
            of_words(Expr::bin(BinOp::Sub, a.clone(), b)),
            true,
        ),
        (
            "a masked sum of two words",
            of_words(Expr::bin(BinOp::And, sum, Expr::Const(0xffff_ffff))),
            false,
        ),
        (
            "a sum of a word and a parameter's low word",
            of_words(Expr::bin(
                BinOp::Add,
                Expr::reg(3, 32),
                Expr::bin(BinOp::And, Expr::reg(4, 64), Expr::Const(0xffff_ffff)),
            )),
            true,
        ),
        (
            "a product of two words shifted right by less than a word",
            of_words(Expr::bin(
                BinOp::Shr,
                Expr::bin(BinOp::Mul, Expr::reg(3, 32), Expr::reg(4, 32)),
                Expr::Const(16),
            )),
            true,
        ),
        (
            "the high word of a product",
            of_words(Expr::bin(
                BinOp::Shr,
                Expr::bin(BinOp::Mul, Expr::reg(3, 32), Expr::reg(4, 32)),
                Expr::Const(32),
            )),
            false,
        ),
        (
            "a sum of two halves",
            of_words(Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::And, Expr::reg(3, 32), Expr::Const(0xffff)),
                Expr::bin(BinOp::And, Expr::reg(4, 32), Expr::Const(0xffff)),
            )),
            false,
        ),
        // What the shift right leaves fits whatever the shift left carried.
        (
            "a shift left then right",
            of_words(Expr::bin(
                BinOp::Shr,
                Expr::bin(BinOp::Shl, a.clone(), Expr::Const(60)),
                Expr::Const(61),
            )),
            false,
        ),
        (
            "a byte plus one",
            of_words(Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::And, a, Expr::Const(0xff)),
                Expr::Const(1),
            )),
            false,
        ),
        (
            "two words joined",
            of_words(Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::Const(0xffff_ffff)),
                Expr::bin(
                    BinOp::Shl,
                    Expr::bin(BinOp::And, Expr::reg(2, 64), Expr::Const(0xffff_ffff)),
                    Expr::Const(32),
                ),
            )),
            true,
        ),
        (
            "two halves joined",
            of_words(Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::Const(0xffff)),
                Expr::bin(
                    BinOp::Shl,
                    Expr::bin(BinOp::And, Expr::reg(2, 64), Expr::Const(0xffff)),
                    Expr::Const(16),
                ),
            )),
            false,
        ),
        (
            "a word chosen by a wide comparison",
            of_words(choice(load(8), Expr::reg(1, 64))),
            false,
        ),
        (
            "a wide value chosen by a comparison of words",
            of_words(choice(Expr::reg(1, 64), load(8))),
            true,
        ),
        (
            "a wide sum overwritten by a constant",
            returns_nine(vec![
                Expr::bin(BinOp::Add, load(8), Expr::reg(9, 64)),
                Expr::Const(0),
            ]),
            true,
        ),
        (
            "a word overwritten by a constant",
            returns_nine(vec![load(4), Expr::Const(0)]),
            false,
        ),
        (
            "a counter beside a negative word",
            returns_nine(vec![Expr::Const(0), step(), Expr::Const(0xffff_ffff)]),
            false,
        ),
        // Nothing says the count stays below bit 32.
        (
            "a counter beside zero",
            returns_nine(vec![Expr::Const(0), step(), Expr::Const(0)]),
            true,
        ),
        // An accumulation of words is no counter.
        (
            "an accumulation of words",
            returns_nine(vec![
                Expr::Const(0xffff_ffff),
                Expr::bin(BinOp::Add, Expr::reg(9, 64), Expr::reg(1, 64)),
            ]),
            true,
        ),
    ] {
        assert_eq!(wide_return(stmts), wide, "{name}");
    }
}

#[test]
fn a_bare_return_of_the_pointer_argument_is_a_pointer_of_the_machine_width() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let returning = |register, width| Stmt::Ret {
        value: Expr::reg(register, width),
        at: None,
    };
    for (name, isa, ret, stmts, expected) in [
        (
            "x0 returned as it came",
            Isa::AArch64,
            CType::I64,
            vec![returning(0, 64)],
            CType::pointer_to(CType::Void),
        ),
        // The renderer infers the copy's pointer type itself.
        (
            "a copy of x0 returned",
            Isa::AArch64,
            CType::I64,
            vec![pointer_copy(variable, 0), returning(variable, 64)],
            CType::I64,
        ),
        (
            "r0 returned as it came",
            Isa::Arm32,
            CType::I32,
            vec![returning(0, 32)],
            CType::pointer_to(CType::Void),
        ),
        // A 32-bit machine's pointer is no 64-bit integer, nor the other way.
        (
            "r0 returned at 64 bits",
            Isa::Arm32,
            CType::I32,
            vec![returning(0, 64)],
            CType::I32,
        ),
        (
            "w0 returned on a 64-bit machine",
            Isa::AArch64,
            CType::I64,
            vec![returning(0, 32)],
            CType::I64,
        ),
    ] {
        let mut ir = pointer_case(stmts);
        ir.isa = isa;
        ir.ret_type = ret;
        super::apply_pointer_return(&mut ir);
        assert_eq!(ir.ret_type, expected, "{name}");
    }
}

/// What the statements say of the sign of register 7: whether something
/// reads it as unsigned, and whether wrapping arithmetic carries it.
fn sign_of_seven(stmts: Vec<Stmt>) -> (bool, bool) {
    let ir = FunctionIr::single_block(Isa::Arm32, stmts);
    let evidence = super::SignEvidence::of(&ir);
    (
        evidence.unsigned.contains(&7),
        evidence.wrapping.contains(&7),
    )
}

fn returned(value: Expr) -> Vec<Stmt> {
    vec![Stmt::Ret { value, at: None }]
}

fn stored(value: Expr, width: u8) -> Vec<Stmt> {
    vec![Stmt::Store {
        addr: Expr::reg(1, 32),
        value,
        width,
        at: None,
    }]
}

#[test]
fn a_field_shifted_down_from_the_top_of_a_word_says_nothing_of_its_sign() {
    let word = || Expr::reg(7, 32);
    let shifted = |count| Expr::bin(BinOp::Shr, word(), Expr::Const(count));
    // The top byte or halfword, as a big-endian word holds a structure's
    // first member, is the same whether the shift is arithmetic or not.
    assert_eq!(
        sign_of_seven(stored(
            Expr::bin(BinOp::And, shifted(24), Expr::Const(0xff)),
            1
        )),
        (false, false)
    );
    assert_eq!(sign_of_seven(stored(shifted(24), 1)), (false, false));
    assert_eq!(
        sign_of_seven(returned(Expr::SignExtend {
            value: Box::new(shifted(16)),
            width: 2,
        })),
        (false, false)
    );
    // Moved up again past the top of the word, where C shifts it unsigned.
    assert_eq!(
        sign_of_seven(returned(Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Shl, shifted(24), Expr::Const(24)),
            Expr::Const(0xffff_ffff),
        ))),
        (false, true)
    );
    // Where the bits shifted in are used, the shift is a logical one.
    assert_eq!(sign_of_seven(returned(shifted(24))), (true, false));
    assert_eq!(
        sign_of_seven(stored(
            Expr::bin(BinOp::And, shifted(4), Expr::Const(0xffff_ffff)),
            4
        )),
        (true, false)
    );
}

#[test]
fn a_rotation_says_nothing_of_the_sign_of_what_it_turns() {
    let word = || Expr::reg(7, 32);
    let rotated = Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::Shr, word(), Expr::Const(16)),
        Expr::bin(BinOp::Shl, word(), Expr::Const(16)),
    );
    assert_eq!(
        sign_of_seven(returned(Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Add, Expr::Const(0x10000), rotated),
            Expr::Const(0xffff_ffff),
        ))),
        (false, true)
    );
    // Shifts by counts that do not make a whole turn are no rotation.
    let partial = Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::Shr, word(), Expr::Const(16)),
        Expr::bin(BinOp::Shl, word(), Expr::Const(8)),
    );
    assert_eq!(sign_of_seven(returned(partial)), (true, true));
}

#[test]
fn arithmetic_wraps_a_register_unless_a_narrow_mask_takes_its_bits() {
    let sum = || Expr::bin(BinOp::Add, Expr::reg(7, 32), Expr::reg(8, 32));
    // C computes the sum unsigned however few of its bits are used.
    for value in [
        Expr::bin(BinOp::And, sum(), Expr::Const(0xffff_ffff)),
        Expr::bin(BinOp::And, sum(), Expr::Const(0xff)),
        Expr::bin(BinOp::Shl, Expr::reg(7, 32), Expr::Const(1)),
    ] {
        assert_eq!(sign_of_seven(returned(value)), (false, true));
    }
    assert_eq!(sign_of_seven(stored(sum(), 2)), (false, true));
    // A byte taken from the register is the same whatever its sign.
    let byte = Expr::bin(BinOp::And, Expr::reg(7, 32), Expr::Const(0xff));
    assert_eq!(
        sign_of_seven(returned(Expr::bin(BinOp::Add, byte, Expr::reg(8, 32)))),
        (false, false)
    );
    // A shift right takes bits C shifts in unsigned.
    let high = Expr::bin(BinOp::Shr, Expr::reg(7, 32), Expr::Const(24));
    assert_eq!(
        sign_of_seven(returned(Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Add, high, Expr::reg(8, 32)),
            Expr::Const(0xff),
        ))),
        (false, true)
    );
}

#[test]
fn an_offset_compared_unsigned_with_a_constant_says_nothing_of_the_sign_of_what_it_offsets() {
    let offset = || {
        assign(
            8,
            Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Sub, Expr::reg(7, 32), Expr::Const(10)),
                Expr::Const(0xffff_ffff),
            ),
        )
    };
    let checked = |rhs: Expr| {
        vec![
            offset(),
            Stmt::Brif {
                cond: vlk_ir::ir::Cond::Ls,
                lhs: Expr::reg(8, 32),
                rhs,
                target: 0x10,
                at: None,
            },
        ]
    };
    // `x - 10 <=u 15` tests `10 <= x <= 25`, whatever the sign of `x`.
    assert_eq!(sign_of_seven(checked(Expr::Const(15))), (false, false));
    // Compared with another value, or used otherwise, the offset wraps `x`.
    assert_eq!(sign_of_seven(checked(Expr::reg(9, 32))), (false, true));
    let mut returned = vec![offset()];
    returned.extend(self::returned(Expr::reg(8, 32)));
    assert_eq!(sign_of_seven(returned), (false, true));
}

/// Under o32 a caller passes on a `long long` parameter in its register
/// pair and a string from its stack: the format types both, and a write
/// through the string's pointer makes it mutable.
#[test]
fn a_format_types_the_pair_and_stack_parameters_passed_on() {
    let format = b"%d %lld %s\0".to_vec();
    let mut image = vlk_loader::loader::Image::from_code(Isa::Mips32, 0x2000, format);
    image.imports.insert(0x1000, "printf".into());
    let sp = vlk_arch::arch::stack_pointer(Isa::Mips32);
    let pair = vlk_ir::ir::PARAMETER_BASE + 6;
    let string = Expr::Load {
        addr: Box::new(Expr::bin(
            vlk_ir::ir::BinOp::Add,
            Expr::reg(sp, 64),
            Expr::Const(16),
        )),
        width: 4,
        signed: false,
    };
    for writes in [false, true] {
        let mut call = crate::lift::call_through(
            vlk_types::types::CallKind::Invoke,
            &image,
            Expr::Load {
                addr: Box::new(Expr::Const(0x1000)),
                width: 4,
                signed: false,
            },
        );
        if let Stmt::Call { args, .. } = &mut call {
            *args = Some(vec![
                Expr::Const(0x2000),
                Expr::reg(4, 64),
                Expr::reg(pair, 64),
                string.clone(),
            ]);
        }
        let mut statements = vec![call];
        if writes {
            statements.push(Stmt::Store {
                addr: string.clone(),
                value: Expr::Const(65),
                width: 1,
                at: None,
            });
        }
        let mut ir = FunctionIr::single_block(Isa::Mips32, statements);
        ir.convention = vlk_types::types::Convention::O32;
        ir.params = vec![
            vlk_types::types::Param {
                index: 4,
                name: "a0".into(),
                ty: CType::U32,
            },
            vlk_types::types::Param {
                index: pair,
                name: "a1".into(),
                ty: CType::U64,
            },
        ];
        ir.stack_params = vec![vlk_types::types::StackParam {
            offset: 16,
            size: 4,
            name: "a2".into(),
            ty: CType::U32,
            position: 2,
        }];
        super::apply_prototypes(&mut ir, &image);
        assert_eq!(ir.params[1].ty, CType::Named("long long".into()));
        let expected = if writes { "char" } else { "const char" };
        assert_eq!(
            ir.stack_params[0].ty,
            CType::pointer_to(CType::Named(expected.into()))
        );
    }
}

/// A stack parameter the body writes before it passes the slot on is no
/// longer what the caller passed.
#[test]
fn a_stack_parameter_written_first_is_not_typed_by_the_format() {
    let mut image = vlk_loader::loader::Image::from_code(Isa::Mips32, 0x2000, b"%s\0".to_vec());
    image.imports.insert(0x1000, "printf".into());
    let sp = vlk_arch::arch::stack_pointer(Isa::Mips32);
    let slot = Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(sp, 64), Expr::Const(16));
    let mut call = crate::lift::call_through(
        vlk_types::types::CallKind::Invoke,
        &image,
        Expr::Load {
            addr: Box::new(Expr::Const(0x1000)),
            width: 4,
            signed: false,
        },
    );
    if let Stmt::Call { args, .. } = &mut call {
        *args = Some(vec![
            Expr::Const(0x2000),
            Expr::Load {
                addr: Box::new(slot.clone()),
                width: 4,
                signed: false,
            },
        ]);
    }
    let store = Stmt::Store {
        addr: slot,
        value: Expr::Const(7),
        width: 4,
        at: None,
    };
    let mut ir = FunctionIr::single_block(Isa::Mips32, vec![store, call]);
    ir.convention = vlk_types::types::Convention::O32;
    ir.stack_params = vec![vlk_types::types::StackParam {
        offset: 16,
        size: 4,
        name: "a0".into(),
        ty: CType::U32,
        position: 0,
    }];
    super::apply_prototypes(&mut ir, &image);
    assert_eq!(ir.stack_params[0].ty, CType::U32);
}

#[test]
fn a_stack_parameter_read_only_to_be_passed_on_takes_the_parameter_type() {
    let mut image = vlk_loader::loader::Image::from_code(Isa::I386, 0, Vec::new());
    image.imports.insert(0x1000, "free".to_owned());
    let slot = Expr::Load {
        addr: Box::new(Expr::Bin {
            op: vlk_ir::ir::BinOp::Add,
            lhs: Box::new(Expr::reg(vlk_arch::arch::stack_pointer(Isa::I386), 64)),
            rhs: Box::new(Expr::Const(4)),
        }),
        width: 4,
        signed: false,
    };
    for read_elsewhere in [false, true] {
        let mut call = crate::lift::call_through(
            vlk_types::types::CallKind::Invoke,
            &image,
            Expr::Load {
                addr: Box::new(Expr::Const(0x1000)),
                width: 4,
                signed: false,
            },
        );
        let Stmt::Call { args, .. } = &mut call else {
            unreachable!()
        };
        *args = Some(vec![slot.clone()]);
        let mut stmts = vec![call];
        if read_elsewhere {
            stmts.push(Stmt::Ret {
                value: slot.clone(),
                at: None,
            });
        }
        let mut ir = FunctionIr::single_block(Isa::I386, stmts);
        ir.stack_params.push(vlk_types::types::StackParam {
            offset: 4,
            size: 4,
            name: "a0".to_owned(),
            ty: CType::U32,
            position: 0,
        });
        super::apply_prototypes(&mut ir, &image);
        // A value the body also uses itself keeps the type it is read as.
        let expected = if read_elsewhere {
            CType::U32
        } else {
            CType::pointer_to(CType::Void)
        };
        assert_eq!(ir.stack_params[0].ty, expected, "{read_elsewhere}");
    }
}

/// A mask within 32 bits reads at most the low half of what a sum or product
/// is made of, but every bit of what is shifted right or divided.
#[test]
fn a_masked_right_shift_reads_the_high_half() {
    let parameter = |value: Expr| {
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![
                Stmt::Store {
                    addr: Expr::reg(0, 64),
                    value: Expr::bin(BinOp::And, value, Expr::Const(0xff)),
                    width: 8,
                    at: None,
                },
                Stmt::Ret {
                    value: Expr::Const(0),
                    at: None,
                },
            ],
        );
        ir.params.push(vlk_types::types::Param {
            index: 1,
            name: "a1".into(),
            ty: CType::U64,
        });
        super::apply_width_types(&mut ir, &Default::default(), &|_| false);
        ir.params[0].ty.integer().expect("an integer").0
    };
    let whole = || Expr::reg(1, 64);
    for (op, bits) in [
        (BinOp::Add, 32),
        (BinOp::Mul, 32),
        (BinOp::Shl, 32),
        (BinOp::Shr, 64),
        (BinOp::Sar, 64),
        (BinOp::DivU, 64),
        (BinOp::ModU, 64),
    ] {
        assert_eq!(
            parameter(Expr::bin(op, whole(), Expr::Const(40))),
            bits,
            "{op:?}"
        );
    }
    // A shift of the low half alone reads no more than that.
    let low = Expr::bin(BinOp::Shr, Expr::reg(1, 32), Expr::Const(8));
    assert_eq!(parameter(low), 32);
}

#[test]
fn a_call_result_returned_beside_a_constant_keeps_its_width() {
    let saved = vlk_ir::ir::VARIABLE_BASE;
    // One path returns what the call gave, the other a constant.
    let returned = |value, constant| {
        call_width_case(|ir| {
            ir.ret_type = CType::U64;
            ir.blocks[0].stmts[1] = Stmt::Brif {
                cond: vlk_ir::ir::Cond::Eq,
                lhs: Expr::reg(2, 64),
                rhs: Expr::Const(0),
                target: 20,
                at: None,
            };
            ir.blocks.push(vlk_ir::ir::Block {
                start: 10,
                stmts: vec![assign(saved, Expr::Const(constant))],
            });
            ir.blocks.push(vlk_ir::ir::Block {
                start: 20,
                stmts: vec![Stmt::Ret { value, at: None }],
            });
        })
    };
    let low = Expr::bin(BinOp::And, Expr::reg(saved, 64), Expr::Const(0xffff_ffff));
    for (name, mut ir, bits) in [
        ("the whole result", returned(Expr::reg(saved, 64), 0), 64),
        ("its low word", returned(low, 0), 32),
        // -1 written to a 32-bit register: the function returns an int.
        (
            "beside a negative word",
            returned(Expr::reg(saved, 64), 0xffff_ffff),
            32,
        ),
    ] {
        apply_width_types(&mut ir, &Default::default(), &|_| false);
        assert_eq!(
            ir.ret_type.integer().map(|(bits, _)| bits),
            Some(bits),
            "{name}"
        );
    }
    // A callee returning an int leaves the bits above it undefined.
    let mut ir = returned(Expr::reg(saved, 64), 0);
    apply_width_types(&mut ir, &Default::default(), &|target| target == 0x1000);
    assert!(ir.ret_type.is_32_bit_int());
}

#[test]
fn a_value_computed_from_the_call_just_before_the_return_keeps_its_width() {
    let saved = vlk_ir::ir::VARIABLE_BASE;
    let result = || Expr::reg(saved, 64);
    let next = || Expr::bin(BinOp::Add, result(), Expr::Const(1));
    let low = Expr::bin(BinOp::And, next(), Expr::Const(0xffff_ffff));
    for (name, value, bits) in [
        ("the next number", next(), 64),
        (
            "twice the result",
            Expr::bin(BinOp::Mul, result(), Expr::Const(2)),
            64,
        ),
        ("the low word of the next number", low, 32),
        ("a constant", Expr::Const(1), 32),
    ] {
        let mut ir = call_width_case(|ir| {
            ir.ret_type = CType::U64;
            ir.blocks[0].stmts[1] = Stmt::Ret { value, at: None };
        });
        apply_width_types(&mut ir, &Default::default(), &|_| false);
        assert_eq!(
            ir.ret_type.integer().map(|(bits, _)| bits),
            Some(bits),
            "{name}"
        );
    }
}

#[test]
fn a_result_passed_on_beside_a_constant_is_as_wide_as_the_callee_makes_it() {
    let width = |narrow: bool| {
        let mut ir = call_width_case(|ir| {
            ir.ret_type = CType::U64;
            ir.blocks[0].stmts[1] = Stmt::Ret {
                value: Expr::reg(vlk_ir::ir::VARIABLE_BASE, 64),
                at: None,
            };
            ir.blocks.push(vlk_ir::ir::Block {
                start: 10,
                stmts: vec![Stmt::Ret {
                    value: Expr::Const(0),
                    at: None,
                }],
            });
        });
        apply_width_types(&mut ir, &Default::default(), &|_| narrow);
        ir.ret_type.integer().map(|(bits, _)| bits)
    };
    assert_eq!(width(false), Some(64));
    assert_eq!(width(true), Some(32));
}

/// The address of a string is returned whole though it fits 32 bits, and a
/// number of the same size is not.
#[test]
fn a_returned_address_has_the_width_of_a_pointer() {
    let register = vlk_ir::ir::VARIABLE_BASE;
    let returned = |isa, stmts: Vec<Stmt>, addresses: &[u64]| {
        let mut ir = FunctionIr::single_block(isa, stmts);
        ir.ret_type = CType::I32;
        ir.addresses = addresses.iter().copied().collect();
        super::widen_returned_address(&mut ir);
        ir.ret_type
    };
    let direct = || {
        vec![Stmt::Ret {
            value: Expr::Const(0x15da0),
            at: None,
        }]
    };
    let assigned = vec![
        assign(register, Expr::Const(0x15da0)),
        Stmt::Ret {
            value: Expr::reg(register, 64),
            at: None,
        },
    ];
    assert_eq!(returned(Isa::AArch64, direct(), &[0x15da0]), CType::U64);
    assert_eq!(returned(Isa::AArch64, assigned, &[0x15da0]), CType::U64);
    assert_eq!(returned(Isa::AArch64, direct(), &[]), CType::I32);
    assert_eq!(returned(Isa::Arm32, direct(), &[0x15da0]), CType::I32);
}
