use super::{apply_partial_return_with, apply_void_return};
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};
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
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(0x1000),
                    args: Some(vec![Expr::bin(
                        BinOp::And,
                        Expr::reg(1, 64),
                        Expr::number(0xffff_ffff),
                    )]),
                    floats_named: true,
                    outputs,
                    ..Call::new(
                        vlk_types::types::CallKind::Invoke,
                        vlk_types::types::Convention::Aapcs64,
                    )
                }),
            },
            Stmt::ret(Expr::bin(
                BinOp::And,
                Expr::reg(vlk_ir::ir::VARIABLE_BASE, 64),
                Expr::number(0xffff_ffff),
            )),
        ],
    );
    ir.declaration.params = vec![vlk_types::types::Param {
        index: 1,
        name: "a1".to_owned(),
        ty: CType::U64,
    }];
    change(&mut ir);
    ir
}

/// A store of all of `x1` at `addr`.
fn store_x1(addr: u64) -> Stmt {
    Stmt::store(Expr::number(addr), Expr::reg(1, 64), 8)
}

/// `w1 = 7`, which clears the high half of `x1`.
fn narrow_x1() -> Stmt {
    Stmt::assign(
        vlk_ir::ir::RegRef {
            index: 1,
            width: 32,
        },
        Expr::number(7),
    )
}

fn other_call(args: Option<Vec<Expr>>, outputs: Vec<vlk_ir::ir::CallOutput>) -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x2000),
            args,
            floats_named: true,
            outputs,
            clobbers: Some(Default::default()),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        }),
    }
}

fn returns_x1() -> Stmt {
    Stmt::ret(Expr::reg(1, 64))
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
            call_width_case(|ir| ir.code.blocks[0].stmts.insert(1, store_x1(0x4000_0000))),
            CType::I64,
            None,
        ),
        (
            "a call with unnamed arguments after the call",
            call_width_case(|ir| {
                ir.code.blocks[0]
                    .stmts
                    .insert(1, other_call(None, Vec::new()))
            }),
            CType::I64,
            None,
        ),
        (
            "a store of x1 where two paths join",
            call_width_case(|ir| {
                let returned = ir.code.blocks[0].stmts.pop().unwrap();
                ir.code.blocks[0].stmts.push(Stmt::brif(
                    vlk_ir::ir::Cond::Eq,
                    Expr::reg(2, 64),
                    Expr::number(0),
                    20,
                ));
                let to_join = || vec![Stmt::branch(30)];
                ir.code.blocks.extend([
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
                let returned = ir.code.blocks[0].stmts.pop().unwrap();
                ir.code.blocks[0].stmts.push(Stmt::branch(10));
                ir.code.blocks.extend([
                    block(
                        10,
                        vec![
                            store_x1(0x4000_0000),
                            Stmt::assign(
                                vlk_ir::ir::RegRef {
                                    index: 2,
                                    width: 64,
                                },
                                Expr::bin(BinOp::Sub, Expr::reg(2, 64), Expr::number(1)),
                            ),
                            Stmt::brif(vlk_ir::ir::Cond::Eq, Expr::reg(2, 64), Expr::number(0), 10),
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
                ir.code.blocks[0].stmts.insert(1, narrow_x1());
                ir.code.blocks[0].stmts.insert(2, store_x1(0x4000_0000));
            }),
            CType::I32,
            None,
        ),
        (
            "x1 preserved by the call",
            call_width_case(|ir| {
                let StmtKind::Call(Call { clobbers, .. }) = &mut ir.code.blocks[0].stmts[0].kind
                else {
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
                let StmtKind::Call(Call { clobbers, .. }) = &mut ir.code.blocks[0].stmts[0].kind
                else {
                    unreachable!()
                };
                *clobbers = Some([0].into_iter().collect());
                ir.code.blocks[0].stmts.insert(1, store_x1(0x4000_0000));
            }),
            CType::I64,
            None,
        ),
        (
            "x1 stored whole before the call",
            call_width_case(|ir| {
                ir.code.blocks[0].stmts.insert(0, store_x1(0x4000_0000));
                ir.code.blocks[0].stmts.insert(2, narrow_x1());
                ir.code.blocks[0].stmts.insert(3, store_x1(0x4000_0008));
            }),
            CType::I64,
            None,
        ),
        (
            "x1 read by an earlier call with unnamed arguments",
            call_width_case(|ir| {
                ir.code.blocks[0]
                    .stmts
                    .insert(0, other_call(None, Vec::new()));
                ir.code.blocks[0].stmts.insert(2, narrow_x1());
            }),
            CType::I64,
            None,
        ),
        (
            "x1 passed whole to an earlier call",
            call_width_case(|ir| {
                let call = other_call(Some(vec![Expr::reg(1, 64)]), Vec::new());
                ir.code.blocks[0].stmts.insert(0, call);
                ir.code.blocks[0].stmts.insert(2, narrow_x1());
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
                ir.code.blocks[0]
                    .stmts
                    .insert(0, other_call(Some(Vec::new()), vec![output]));
                ir.code.blocks[0].stmts.insert(2, narrow_x1());
                ir.code.blocks[0].stmts.insert(
                    3,
                    Stmt::store(Expr::number(0x4000_0000), Expr::reg(saved, 64), 8),
                );
            }),
            CType::I64,
            None,
        ),
        (
            "x1 narrowed before a store without a call",
            call_width_case(|ir| {
                ir.code.blocks[0].stmts = vec![
                    narrow_x1(),
                    store_x1(0x4000_0000),
                    Stmt::ret(Expr::number(0)),
                ];
            }),
            CType::I32,
            None,
        ),
        (
            "x1 returned from the call",
            call_width_case(|ir| {
                let StmtKind::Call(Call { outputs, .. }) = &mut ir.code.blocks[0].stmts[0].kind
                else {
                    unreachable!()
                };
                outputs.retain(|output| output.register == 1);
                ir.code.blocks[0].stmts[1] = returns_x1();
            }),
            CType::I64,
            None,
        ),
        (
            "x1 stored to a stack argument the call reads the low half of",
            call_width_case(|ir| {
                let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
                let slot = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(-8i64 as u64));
                ir.code.blocks[0].stmts[0] = other_call(
                    Some(vec![Expr::Load {
                        addr: Box::new(slot.clone()),
                        width: 4,
                        signed: true,
                    }]),
                    Vec::new(),
                );
                ir.code.blocks[0]
                    .stmts
                    .insert(0, Stmt::store(slot, Expr::reg(1, 64), 8));
                ir.code.blocks[0].stmts[2] = Stmt::ret(Expr::number(0));
            }),
            CType::I32,
            None,
        ),
        (
            "x1 stored to a stack argument the call reads whole",
            call_width_case(|ir| {
                let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
                let slot = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(-8i64 as u64));
                ir.code.blocks[0].stmts[0] = other_call(
                    Some(vec![Expr::Load {
                        addr: Box::new(slot.clone()),
                        width: 8,
                        signed: false,
                    }]),
                    Vec::new(),
                );
                ir.code.blocks[0]
                    .stmts
                    .insert(0, Stmt::store(slot, Expr::reg(1, 64), 8));
                ir.code.blocks[0].stmts[2] = Stmt::ret(Expr::number(0));
            }),
            CType::I64,
            None,
        ),
        (
            "an instruction of unknown effect",
            call_width_case(|ir| {
                ir.code.blocks[0].stmts.insert(
                    1,
                    Stmt {
                        at: None,
                        kind: StmtKind::Unsupported {
                            text: "unknown".to_owned(),
                            writes: Some(vec![1]),
                        },
                    },
                );
            }),
            CType::I64,
            None,
        ),
        (
            "a branch out of the function",
            call_width_case(|ir| {
                ir.code.blocks[0].stmts[1] = Stmt::branch(0xffff);
            }),
            CType::I64,
            None,
        ),
        (
            "an indirect branch",
            call_width_case(|ir| {
                ir.code.blocks[0].stmts[1] = Stmt::jump(Expr::reg(2, 64));
            }),
            CType::I64,
            None,
        ),
        (
            "a switch without targets",
            call_width_case(|ir| {
                ir.code.blocks[0].stmts[1] = Stmt {
                    at: None,
                    kind: StmtKind::Switch {
                        width: 64,
                        index: Expr::reg(2, 64),
                        cases: Vec::new(),
                        default: None,
                        open: false,
                    },
                };
            }),
            CType::I64,
            None,
        ),
        (
            "a landing pad of the call",
            call_width_case(|ir| {
                ir.code.landing_pads.push((10, vec![(0, 1)]));
                ir.code
                    .blocks
                    .push(block(10, vec![Stmt::ret(Expr::number(0))]));
            }),
            CType::I64,
            None,
        ),
        (
            "x1 returned whole under a 32-bit return type",
            call_width_case(|ir| {
                ir.declaration.ret_type = CType::U32;
                ir.code.blocks[0].stmts[1] = returns_x1();
                ir.code.blocks[0].stmts.insert(
                    1,
                    Stmt::store(Expr::number(0x4000_0000), Expr::number(0), 8),
                );
            }),
            CType::I64,
            Some(CType::I64),
        ),
        (
            "x1 stored whole by an atomic instruction",
            call_width_case(|ir| {
                ir.code.blocks[0].stmts.insert(
                    1,
                    Stmt::machine(
                        vlk_ir::ir::MachineInstruction::Atomic {
                            op: vlk_ir::ir::AtomicOp::Store,
                            width: 8,
                            ordering: vlk_ir::ir::Ordering::SeqCst,
                        },
                        vec![Expr::reg(2, 64), Expr::reg(1, 64)],
                        Vec::new(),
                    ),
                );
            }),
            CType::I64,
            None,
        ),
        (
            "x1 narrowed before it is returned",
            call_width_case(|ir| {
                ir.code.blocks[0].stmts[1] = returns_x1();
                ir.code.blocks[0].stmts.insert(1, narrow_x1());
            }),
            CType::I32,
            Some(CType::I32),
        ),
    ];
    for (name, mut ir, param, ret) in rows {
        let blocks = format!("{:?}", ir.code.blocks);
        apply_width_types(&mut ir, &Default::default(), &|_| false);
        let typed = &ir
            .declaration
            .params
            .iter()
            .find(|param| param.index == 1)
            .unwrap()
            .ty;
        assert_eq!(*typed, param, "{name}");
        if let Some(ret) = ret {
            assert_eq!(ir.declaration.ret_type, ret, "{name}");
        }
        assert_eq!(format!("{:?}", ir.code.blocks), blocks, "{name}");
    }
}

#[test]
fn a_register_the_machine_code_uses_only_at_32_bits_is_a_32_bit_parameter() {
    // The optimized body reads all of x1, but every instruction that
    // touched it before optimization read or wrote w1.
    for (uniform, expected) in [(&[][..], CType::I64), (&[1][..], CType::I32)] {
        let mut ir = call_width_case(|ir| ir.code.blocks[0].stmts.insert(1, store_x1(0x4000_0000)));
        apply_width_types(&mut ir, &uniform.iter().copied().collect(), &|_| false);
        assert_eq!(ir.declaration.params[0].ty, expected, "{uniform:?}");
    }
}

#[test]
fn a_parameter_divided_as_a_word_stays_one() {
    let register = || Expr::reg(6, 64);
    let word = |value| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
    let extended = Expr::SignExtend {
        value: Box::new(register()),
        width: 4,
    };
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::assign(
                vlk_ir::ir::RegRef::new(6, 64),
                Expr::op(BinOp::DivS, 32, word(extended), Expr::number(12)),
            ),
            Stmt::ret(word(Expr::bin(BinOp::Mul, register(), Expr::number(5)))),
        ],
    );
    ir.declaration.params = vec![vlk_types::types::Param::new(6, "a1", CType::U64)];
    apply_width_types(&mut ir, &rustc_hash::FxHashSet::default(), &|_| false);
    assert_eq!(ir.declaration.params[0].ty, CType::I32);
}

#[test]
fn a_register_that_holds_a_sign_extended_load_is_not_a_word() {
    let load = |signed| Expr::Load {
        addr: Box::new(Expr::reg(7, 64)),
        width: 4,
        signed,
    };
    for (signed, ty) in [(true, CType::I64), (false, CType::I32)] {
        let register = vlk_ir::ir::RegRef::new(6, 64);
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                vlk_ir::ir::StmtKind::Store {
                    addr: Expr::reg(7, 64),
                    value: Expr::reg(6, 32),
                    width: 4,
                }
                .into(),
                Stmt::assign(register, load(signed)),
                Stmt::ret(Expr::reg(6, 64)),
            ],
        );
        ir.declaration.params = vec![vlk_types::types::Param::new(6, "a1", CType::U64)];
        apply_width_types(&mut ir, &rustc_hash::FxHashSet::default(), &|_| false);
        assert_eq!(ir.declaration.params[0].ty, ty, "signed: {signed}");
    }
}

#[test]
fn a_parameter_an_instruction_reads_or_writes_whole_is_64_bits() {
    use vlk_ir::ir::{AtomicOp, MachineInstruction, Ordering, RegRef};
    let machine = |instruction, inputs, outputs| Stmt {
        at: None,
        kind: StmtKind::Machine {
            instruction,
            inputs,
            outputs,
        },
    };
    let add = MachineInstruction::Atomic {
        op: AtomicOp::Add,
        width: 8,
        ordering: Ordering::SeqCst,
    };
    let store = |width| Stmt::store(Expr::reg(2, 64), Expr::reg(6, width * 8), width);
    for stmts in [
        // mov [rdx], esi; lock add [rdi], rsi
        vec![
            store(4),
            machine(add, vec![Expr::reg(7, 64), Expr::reg(6, 64)], Vec::new()),
        ],
        // The low half is stored, then the register takes a whole one.
        vec![
            store(4),
            machine(
                MachineInstruction::Xgetbv,
                vec![Expr::number(0)],
                vec![RegRef::new(6, 64)],
            ),
            store(8),
        ],
    ] {
        let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
        ir.declaration.params = vec![vlk_types::types::Param::new(6, "a1", CType::U64)];
        apply_width_types(&mut ir, &Default::default(), &|_| false);
        assert_eq!(
            ir.declaration.params[0].ty.integer().map(|(bits, _)| bits),
            Some(64)
        );
    }
}

fn apply_width_types(
    ir: &mut FunctionIr,
    uniform_32: &rustc_hash::FxHashSet<u16>,
    narrow_return: &dyn Fn(u64) -> bool,
) {
    let image = vlk_loader::loader::Image::from_code(ir.isa, 0, Vec::new());
    let program = vlk_program::program::Program::new(image);
    let returned =
        crate::analysis::returned_width::returned_width(ir, narrow_return).map(|returned| {
            crate::analysis::returned_width::with_words(&program, ir, ir.addr, returned)
        });
    super::apply_width_types(ir, uniform_32, returned.as_ref());
}

fn pointer_case(stmts: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    ir.declaration.ret_type = CType::I64;
    ir.declaration.params = vec![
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
    Stmt::assign(
        vlk_ir::ir::RegRef {
            index: dest,
            width: 64,
        },
        Expr::reg(index, 64),
    )
}

fn pointer_import(dest: u16) -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            through: Some(Expr::Load {
                addr: Box::new(Expr::number(0x1000)),
                width: 8,
                signed: false,
            }),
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
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        }),
    }
}

fn check_pointer_return(mut ir: FunctionIr, expected: CType) -> FunctionIr {
    let mut image = vlk_loader::loader::Image::from_code(Isa::AArch64, 0, Vec::new());
    image.imports.insert(0x1000, "memcpy".to_owned());
    let before = ir.clone();
    crate::types::pointer_return::apply_pointer_return_with(&mut ir, &|stmt| {
        vlk_prototypes::prototypes::called(&image, stmt)
    });
    assert_eq!(ir.declaration.ret_type, expected);
    let mut restored = ir.clone();
    restored.declaration.ret_type = before.declaration.ret_type.clone();
    assert_eq!(format!("{restored:?}"), format!("{before:?}"));
    ir
}

#[test]
fn pointer_returns_follow_parameter_copies_and_same_type_selects() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let ir = pointer_case(vec![
        pointer_copy(variable, 0),
        Stmt::store(Expr::reg(3, 64), Expr::reg(2, 64), 8),
        Stmt::ret(Expr::reg(variable, 64)),
    ]);
    let inferred = check_pointer_return(ir, CType::pointer_to(CType::Void));
    assert!(inferred.types.value_types.is_empty());
    let selected = Expr::choice(
        vlk_ir::ir::Cond::Eq,
        Expr::reg(2, 64),
        Expr::number(0),
        Expr::reg(0, 64),
        Expr::reg(1, 64),
    );
    check_pointer_return(
        pointer_case(vec![Stmt::ret(selected)]),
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
        let mut ir = pointer_case(vec![Stmt::brif(
            vlk_ir::ir::Cond::Eq,
            Expr::reg(2, 64),
            Expr::number(0),
            8,
        )]);
        let mut called = given;
        called.push(Stmt::branch(12));
        let null = assign(variable, Expr::number(constant));
        for (start, stmts) in [
            (4, called),
            (8, vec![null]),
            (12, returned(Expr::reg(variable, 64))),
        ] {
            ir.code.blocks.push(Block { start, stmts });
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
            null_unless_called(vec![assign(variable, Expr::number(0))], 0),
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
    ir.declaration.params[0].ty = CType::pointer_to(CType::I32);
    ir.declaration.params[1].ty = second;
    ir.code.blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt::brif(
                vlk_ir::ir::Cond::Eq,
                Expr::reg(2, 64),
                Expr::number(0),
                20,
            )],
        },
        Block {
            start: 10,
            stmts: vec![pointer_copy(variable, 0), Stmt::branch(30)],
        },
        Block {
            start: 20,
            stmts: vec![pointer_copy(variable, 1), Stmt::branch(30)],
        },
        Block {
            start: 30,
            stmts: vec![Stmt::ret(Expr::reg(variable, 64))],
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
    let constant = |index| Stmt::assign(vlk_ir::ir::RegRef { index, width: 64 }, Expr::number(7));
    check_pointer_return(
        pointer_case(vec![constant(0), Stmt::ret(Expr::reg(0, 64))]),
        CType::I64,
    );
    let mut ir = pointer_case(vec![
        pointer_import(variable),
        constant(variable),
        Stmt::ret(Expr::reg(variable, 64)),
    ]);
    ir.types
        .value_types
        .insert(variable, CType::pointer_to(CType::Void));
    check_pointer_return(ir, CType::I64);
    let mut unknown = pointer_import(variable);
    let StmtKind::Call(Call {
        through, target, ..
    }) = &mut unknown.kind
    else {
        unreachable!()
    };
    *through = None;
    *target = Some(0x3000);
    check_pointer_return(
        pointer_case(vec![unknown, Stmt::ret(Expr::reg(variable, 64))]),
        CType::I64,
    );
}

#[test]
fn pointer_return_inference_rejects_truncation_arithmetic_and_missing_outputs() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    for (dest_width, read_width) in [(32, 64), (64, 32)] {
        check_pointer_return(
            pointer_case(vec![
                Stmt::assign(
                    vlk_ir::ir::RegRef {
                        index: variable,
                        width: dest_width,
                    },
                    Expr::reg(0, read_width),
                ),
                Stmt::ret(Expr::reg(variable, 64)),
            ]),
            CType::I64,
        );
    }
    check_pointer_return(
        pointer_case(vec![Stmt::ret(Expr::bin(
            BinOp::Add,
            Expr::reg(0, 64),
            Expr::number(1),
        ))]),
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
            pointer_case(vec![call, Stmt::ret(Expr::reg(variable, 64))]),
            CType::I64,
        );
    }
}

#[test]
fn pointer_return_inference_respects_declarations_and_pointee_identity() {
    let returned = Stmt::ret(Expr::reg(0, 64));
    let mut declared = pointer_case(vec![returned.clone()]);
    declared.declaration.signature = Some(vlk_types::types::DeclaredSignature {
        params: Vec::new(),
        ret: CType::U64,
        variadic: false,
        abi: Err(vlk_types::types::AbiIssue::UnknownLayout),
    });
    check_pointer_return(declared, CType::I64);
    let mut typed = pointer_case(vec![returned.clone()]);
    typed.declaration.ret_type = CType::pointer_to(CType::U64);
    check_pointer_return(typed, CType::pointer_to(CType::U64));
    let mut structure = pointer_case(vec![returned.clone()]);
    let pointer = CType::pointer_to(CType::Named("struct item".to_owned()));
    structure.declaration.params[0].ty = pointer.clone();
    check_pointer_return(structure, pointer);
    let mut pointer_to_array = pointer_case(vec![returned.clone()]);
    let pointer = CType::pointer_to(CType::Array(Box::new(CType::I32)));
    pointer_to_array.declaration.params[0].ty = pointer.clone();
    check_pointer_return(pointer_to_array, pointer);
    let mut array = pointer_case(vec![returned]);
    array.declaration.params[0].ty = CType::Array(Box::new(CType::I32));
    check_pointer_return(array, CType::I64);
}

#[test]
fn pointer_return_inference_refuses_unknown_exceptional_and_cyclic_edges() {
    use vlk_ir::ir::Block;
    let returned = Stmt::ret(Expr::reg(0, 64));
    check_pointer_return(
        pointer_case(vec![Stmt::unsupported("unknown"), returned.clone()]),
        CType::I64,
    );
    let mut leaving = pointer_case(vec![Stmt::brif(
        vlk_ir::ir::Cond::Eq,
        Expr::reg(2, 64),
        Expr::number(0),
        0xffff,
    )]);
    leaving.code.blocks.push(Block {
        start: 10,
        stmts: vec![returned.clone()],
    });
    check_pointer_return(leaving, CType::I64);
    let mut exceptional = pointer_case(vec![
        pointer_import(vlk_ir::ir::VARIABLE_BASE),
        returned.clone(),
    ]);
    exceptional.code.landing_pads.push((10, vec![(0, 1)]));
    exceptional.code.blocks.push(Block {
        start: 10,
        stmts: vec![returned.clone()],
    });
    check_pointer_return(exceptional, CType::I64);
    let mut cyclic = pointer_case(Vec::new());
    cyclic.code.blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt::brif(
                vlk_ir::ir::Cond::Eq,
                Expr::reg(2, 64),
                Expr::number(0),
                20,
            )],
        },
        Block {
            start: 10,
            stmts: vec![Stmt::branch(0)],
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
    let StmtKind::Call(Call {
        through,
        args,
        outputs,
        clobbers,
        ..
    }) = &mut other.kind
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
        Stmt::store(Expr::reg(3, 64), Expr::reg(2, 64), 8),
        Stmt::ret(Expr::reg(saved, 64)),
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
    assert!(ir.types.value_types.is_empty());
}

fn parameter_through(op: BinOp) -> CType {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::ret(Expr::inferred(
            op,
            Expr::reg(7, 32),
            Expr::number(3),
        ))],
    );
    ir.declaration.params = vec![vlk_types::types::Param {
        index: 7,
        name: "a0".to_owned(),
        ty: CType::U32,
    }];
    apply_width_types(&mut ir, &Default::default(), &|_| false);
    ir.declaration.params[0].ty.clone()
}

#[test]
fn wrapping_parameters_are_unsigned_unless_signed_operations_read_them() {
    assert_eq!(parameter_through(BinOp::Add), CType::U32);
    assert_eq!(parameter_through(BinOp::DivU), CType::U32);
    assert_eq!(parameter_through(BinOp::Shr), CType::U32);
    assert_eq!(parameter_through(BinOp::DivS), CType::I32);
}

fn returns_register(isa: Isa) -> CType {
    let mut ir = FunctionIr::single_block(isa, vec![Stmt::ret(Expr::reg(0, 64))]);
    apply_void_return(&mut ir, false);
    ir.declaration.ret_type
}

#[test]
fn a_function_that_never_returns_is_void() {
    let ty = |stmt, never_returns| {
        let mut ir = FunctionIr::single_block(Isa::AArch64, vec![stmt]);
        let before = ir.declaration.ret_type.clone();
        apply_void_return(&mut ir, never_returns);
        (ir.declaration.ret_type != before).then_some(ir.declaration.ret_type)
    };
    let store = || Stmt::store(Expr::reg(1, 64), Expr::number(1), 8);
    assert_eq!(ty(store(), true), Some(CType::Void));
    // What it leaves for is not known.
    assert_eq!(ty(store(), false), None);
    assert_eq!(ty(Stmt::ret(Expr::number(1)), true), None);
}

#[test]
fn a_return_of_only_the_low_byte_is_a_byte() {
    // sete al; ret: the rest of rax is whatever the caller left.
    let flag = Expr::choice(
        vlk_ir::ir::Cond::Eq,
        Expr::reg(7, 32),
        Expr::number(4),
        Expr::number(1),
        Expr::number(0),
    );
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::ret(Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::number(!0xff)),
            flag.clone(),
        ))],
    );
    apply_partial_return_with(&mut ir, &|_, _| false);
    assert_eq!(ir.declaration.ret_type, CType::int(1, false));
    assert!(matches!(
        &ir.code.blocks[0].stmts[0].kind,
        StmtKind::Ret { value, .. } if *value == Expr::bin(BinOp::And, flag, Expr::number(0xff))
    ));
}

fn returns_r15(whole: bool) -> FunctionIr {
    const R15: u16 = 15;
    let one = if whole {
        Expr::number(0x100)
    } else {
        Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::And, Expr::reg(R15, 64), Expr::number(!0xff)),
            Expr::number(1),
        )
    };
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::assign(
                vlk_ir::ir::RegRef {
                    index: R15,
                    width: 64,
                },
                one,
            ),
            Stmt::assign(
                vlk_ir::ir::RegRef {
                    index: 0,
                    width: 64,
                },
                Expr::bin(BinOp::And, Expr::reg(R15, 64), Expr::number(0xffff_ffff)),
            ),
            Stmt::ret(Expr::reg(0, 64)),
        ],
    );
    ir.declaration.ret_type = CType::U32;
    apply_partial_return_with(&mut ir, &|_, _| false);
    ir
}

#[test]
fn a_return_copied_from_a_byte_of_another_register_is_a_byte() {
    let ir = returns_r15(false);
    assert_eq!(ir.declaration.ret_type, CType::int(1, false));
    assert!(matches!(
        &ir.code.blocks[0].stmts[2].kind,
        StmtKind::Ret { value, .. } if *value == Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::number(0xff))
    ));
    assert_eq!(returns_r15(true).declaration.ret_type, CType::U32);
}

#[test]
fn a_byte_put_into_a_value_that_is_returned_leaves_the_return_whole() {
    let set = |index, value| Stmt::assign(vlk_ir::ir::RegRef::new(index, 64), value);
    let low_byte_set = || {
        Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::number(!0xff)),
            Expr::number(5),
        )
    };
    let returned = |isa, start: Vec<Stmt>| {
        let mut stmts = start;
        stmts.push(set(0, low_byte_set()));
        stmts.push(Stmt::ret(Expr::reg(0, 64)));
        let mut ir = FunctionIr::single_block(isa, stmts);
        ir.declaration.ret_type = CType::U64;
        apply_partial_return_with(&mut ir, &|_, _| false);
        ir.declaration.ret_type
    };
    let byte = CType::int(1, false);
    // mov rax, rdi; mov al, 5; ret
    let copied = || set(0, Expr::reg(7, 64));
    assert_eq!(returned(Isa::X86_64, vec![copied()]), CType::U64);
    // and x0, x0, #~0xff; orr x0, x0, #5; ret
    assert_eq!(returned(Isa::AArch64, Vec::new()), CType::U64);
    // mov rax, [rdi]; mov [rsi], rax; mov al, 5; ret
    let loaded = vec![
        set(0, Expr::load(Expr::reg(7, 64), 8)),
        Stmt::store(Expr::reg(6, 64), Expr::reg(0, 64), 8),
    ];
    assert_eq!(returned(Isa::X86_64, loaded), byte);
}

/// `lea r14, [rsp-0x58]; ...; mov r14b, 1; mov eax, r14d; ret` beside a call
/// whose result is returned: no function returns an address of its own frame.
#[test]
fn a_byte_put_over_a_frame_address_is_all_that_is_returned() {
    use vlk_types::types::Convention;
    const R14: u16 = 14;
    const RSP: u16 = 4;
    const RBP: u16 = 5;
    let set = |index, value| Stmt::assign(vlk_ir::ir::RegRef::new(index, 64), value);
    let returned = |kept: Expr, read_alone: &dyn Fn(bool) -> bool| {
        let merge = Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::And, Expr::reg(R14, 64), Expr::number(!0xff)),
            Expr::number(1),
        );
        let call = Stmt {
            at: None,
            kind: StmtKind::Call(Call {
                outputs: vlk_ir::ir::fallback_call_outputs(Convention::SysV, Isa::X86_64, None),
                ..Call::to(0x1000, Convention::SysV)
            }),
        };
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                set(
                    RBP,
                    Expr::bin(BinOp::Sub, Expr::reg(RSP, 64), Expr::number(8)),
                ),
                set(R14, kept),
                Stmt::brif(vlk_ir::ir::Cond::Eq, Expr::reg(7, 64), Expr::number(0), 2),
            ],
        );
        let ret = || Stmt::ret(Expr::reg(0, 64));
        for (start, stmts) in [
            (
                1,
                vec![
                    call,
                    set(R14, Expr::reg(0, 64)),
                    set(0, Expr::reg(R14, 64)),
                    ret(),
                ],
            ),
            (2, vec![set(R14, merge), set(0, Expr::reg(R14, 64)), ret()]),
        ] {
            ir.code.blocks.push(vlk_ir::ir::Block { start, stmts });
        }
        ir.declaration.ret_type = CType::U64;
        apply_partial_return_with(&mut ir, &|bits, unknown| {
            bits == 0xff && read_alone(unknown)
        });
        ir.declaration.ret_type
    };
    let address = |base| Expr::bin(BinOp::Sub, Expr::reg(base, 64), Expr::number(0x58));
    for base in [RSP, RBP] {
        assert_eq!(returned(address(base), &|_| true), CType::int(1, false));
        // Callers that are not known do not speak for a wider result.
        assert_eq!(
            returned(address(base), &|unknown| !unknown),
            CType::int(1, false)
        );
        // A caller that reads more of the callee's result needs all of it.
        assert_eq!(returned(address(base), &|_| false), CType::U64);
    }
    assert_eq!(
        returned(Expr::load(Expr::reg(7, 64), 8), &|_| true),
        CType::U64
    );
}

/// `and ebx, ~0xff | 1; mov eax, ebx; ret` with the copy folded into the return: the
/// other bits are those of a frame address, or of a value computed as a whole.
#[test]
fn a_byte_cleared_over_a_frame_address_is_returned_through_a_copy() {
    const RBX: u16 = 3;
    let set = |index, value| Stmt::assign(vlk_ir::ir::RegRef::new(index, 64), value);
    let returned = |kept: Expr| {
        let masked = |mask| Expr::bin(BinOp::And, Expr::reg(RBX, 64), Expr::number(mask));
        let merge = Expr::bin(BinOp::Or, masked(!0xff), masked(1));
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                set(RBX, kept),
                Stmt::store(Expr::reg(7, 64), Expr::reg(RBX, 64), 8),
                Stmt::ret(Expr::bin(BinOp::And, merge, Expr::number(0xffff_ffff))),
            ],
        );
        ir.declaration.ret_type = CType::U64;
        apply_partial_return_with(&mut ir, &|bits, _| bits == 0xff);
        ir.declaration.ret_type
    };
    let address = Expr::bin(BinOp::Sub, Expr::reg(4, 64), Expr::number(0x40));
    assert_eq!(returned(address), CType::int(1, false));
    assert_eq!(returned(Expr::load(Expr::reg(7, 64), 8)), CType::U64);
}

/// `(rsp - 0x40) & ~0xff | 1`: the address stands in the merge itself, whether the return
/// or a copy it returns holds that.
#[test]
fn a_byte_put_over_a_frame_address_written_out_is_all_that_is_returned() {
    const RBX: u16 = 3;
    let returned = |base: u16, copied: bool| {
        let address = Expr::bin(BinOp::Sub, Expr::reg(base, 64), Expr::number(0x40));
        let merge = Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::And, address, Expr::number(!0xff)),
            Expr::number(1),
        );
        let stmts = if copied {
            vec![
                Stmt::assign(vlk_ir::ir::RegRef::new(RBX, 64), merge),
                Stmt::ret(Expr::reg(RBX, 64)),
            ]
        } else {
            vec![Stmt::ret(merge)]
        };
        let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
        ir.declaration.ret_type = CType::U64;
        apply_partial_return_with(&mut ir, &|_, _| true);
        ir.declaration.ret_type
    };
    for copied in [false, true] {
        assert_eq!(returned(4, copied), CType::int(1, false));
        assert_eq!(returned(7, copied), CType::U64);
    }
}

/// `sete al; setnp cl; and eax, ecx; ret`: what `cl` leaves of `rcx` came from no argument.
#[test]
fn bytes_joined_over_what_a_register_held_on_entry_are_returned_as_a_byte() {
    use vlk_types::types::Convention;
    let returned = |params: &[u16]| {
        let merge = |register, byte: i64| {
            Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::And, Expr::reg(register, 64), Expr::number(!0xff)),
                Expr::load(
                    Expr::bin(BinOp::Add, Expr::reg(3, 64), Expr::number(byte as u64)),
                    1,
                ),
            )
        };
        let both = Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::reg(1, 64));
        let set = |index, value| Stmt::assign(vlk_ir::ir::RegRef::new(index, 64), value);
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                set(0, merge(0, 0)),
                set(1, merge(1, 1)),
                set(0, Expr::bin(BinOp::And, both, Expr::number(0xffff_ffff))),
                Stmt::ret(Expr::reg(0, 64)),
            ],
        );
        ir.declaration.convention = Convention::GoAmd64;
        ir.declaration.params = params
            .iter()
            .map(|register| vlk_types::types::Param {
                index: *register,
                name: format!("a{register}"),
                ty: CType::U64,
            })
            .collect();
        ir.declaration.ret_type = CType::U64;
        apply_partial_return_with(&mut ir, &|_, _| false);
        ir.declaration.ret_type
    };
    assert_eq!(returned(&[0, 3]), CType::int(1, false));
    assert_eq!(returned(&[0, 1, 3]), CType::U64);
}

/// As above on two paths, of which one alone has the frame address.
#[test]
fn a_frame_address_on_one_path_shows_the_width_on_the_others() {
    const RBX: u16 = 3;
    let set = |value| Stmt::assign(vlk_ir::ir::RegRef::new(RBX, 64), value);
    let ret = || {
        let masked = |mask| Expr::bin(BinOp::And, Expr::reg(RBX, 64), Expr::number(mask));
        let merge = Expr::bin(BinOp::Or, masked(!0xff), masked(1));
        Stmt::ret(Expr::bin(BinOp::And, merge, Expr::number(0xffff_ffff)))
    };
    let returned = |other: Expr| {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![Stmt::brif(
                vlk_ir::ir::Cond::Eq,
                Expr::reg(7, 64),
                Expr::number(0),
                2,
            )],
        );
        let loaded = Expr::load(Expr::reg(7, 64), 8);
        for (start, value) in [(1, loaded), (2, other)] {
            let stmts = vec![set(value), ret()];
            ir.code.blocks.push(vlk_ir::ir::Block { start, stmts });
        }
        ir.declaration.ret_type = CType::U64;
        apply_partial_return_with(&mut ir, &|bits, _| bits == 0xff);
        ir.declaration.ret_type
    };
    let address = Expr::bin(BinOp::Sub, Expr::reg(4, 64), Expr::number(0x40));
    assert_eq!(returned(address), CType::int(1, false));
    assert_eq!(returned(Expr::load(Expr::reg(6, 64), 8)), CType::U64);
}

#[test]
fn a_risc_v_function_with_effects_may_return_its_first_argument_at_either_width() {
    for isa in [Isa::RiscV64, Isa::RiscV32] {
        let mut ir = FunctionIr::single_block(
            isa,
            vec![
                Stmt::store(Expr::reg(11, 64), Expr::number(1), 4),
                Stmt::ret(Expr::reg(0, 64)),
            ],
        );
        apply_void_return(&mut ir, false);
        assert_ne!(ir.declaration.ret_type, CType::Void, "{isa:?}");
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
                    vec![Stmt {
                        at: None,
                        kind: StmtKind::Call(Call {
                            through: Some(Expr::Load {
                                addr: Box::new(Expr::number(0x1000)),
                                width: 8,
                                signed: false,
                            }),
                            args: Some(Vec::new()),
                            floats_named: true,
                            outputs,
                            ..Call::new(vlk_types::types::CallKind::Invoke, convention)
                        }),
                    }],
                );
                super::apply_prototypes(&mut ir, &image);
                assert_eq!(
                    ir.types.value_types.get(&(VARIABLE_BASE + output_register)),
                    present.then(|| CType::Named(ret.to_owned())).as_ref()
                );
                assert!(!ir.types.value_types.contains_key(&VARIABLE_BASE));
                assert_eq!(ir.types.value_types.len(), usize::from(present));
            }
        }
    }
}

#[test]
fn a_defined_call_output_keeps_an_integer_return_nonvoid() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(0x1000),
                    args: Some(Vec::new()),
                    floats_named: true,
                    outputs: vlk_ir::ir::fallback_call_outputs(
                        vlk_types::types::Convention::SysV,
                        vlk_base::target::Isa::X86_64,
                        Some([0].into_iter().collect()),
                    ),
                    clobbers: Some([0].into_iter().collect()),
                    ..Call::new(
                        vlk_types::types::CallKind::Invoke,
                        vlk_types::types::Convention::SysV,
                    )
                }),
            },
            Stmt::ret(Expr::reg(0, 64)),
        ],
    );
    ir.declaration.ret_type = CType::U64;
    apply_void_return(&mut ir, false);
    assert_eq!(ir.declaration.ret_type, CType::U64);
}

/// C widens such an index with its sign before it is scaled, so the scale shifts no
/// negative number.
#[test]
fn an_index_into_memory_of_a_32_bit_target_is_signed_unless_compared_without_a_sign() {
    use vlk_ir::ir::Cond;
    let scaled = Expr::bin(BinOp::Shl, Expr::reg(7, 32), Expr::number(2));
    let element = Expr::load(Expr::bin(BinOp::Add, Expr::reg(8, 32), scaled.clone()), 4);
    let evidence = |isa, more: Vec<Stmt>| {
        let mut stmts = more;
        stmts.push(Stmt::ret(element.clone()));
        let ir = FunctionIr::single_block(isa, stmts);
        let evidence = crate::types::signs::SignEvidence::of_variables(&ir);
        (evidence.signed.contains(&7), evidence.mostly_signed(7))
    };
    assert_eq!(evidence(Isa::Arm32, vec![]), (true, true));
    assert_eq!(evidence(Isa::X86_64, vec![]), (false, false));
    let below = Stmt::brif(Cond::Cc, Expr::reg(7, 32), Expr::reg(9, 32), 0);
    assert_eq!(evidence(Isa::Arm32, vec![below]), (true, false));
    let shifted = Stmt::assign(vlk_ir::ir::RegRef::new(10, 32), scaled);
    assert_eq!(evidence(Isa::Arm32, vec![shifted]), (true, false));
}

#[test]
fn a_register_reads_as_signed_unless_more_unsigned_operations_read_it() {
    use vlk_ir::ir::Cond;
    let compare = |cond: Cond| Stmt::brif(cond, Expr::reg(7, 64), Expr::number(0), 0);
    let evidence = |conds: &[Cond]| {
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            conds.iter().map(|cond| compare(*cond)).collect(),
        );
        crate::types::signs::SignEvidence::of(&ir).mostly_signed(7)
    };
    assert!(evidence(&[]));
    assert!(evidence(&[Cond::Lt, Cond::Cc]));
    assert!(!evidence(&[Cond::Lt, Cond::Cc, Cond::Hi]));
}

#[test]
fn wrapping_parameters_are_signed_only_with_signed_evidence() {
    use vlk_ir::ir::{RegRef, VARIABLE_BASE};
    let sum = |width| Expr::bin(BinOp::Add, Expr::reg(7, width), Expr::number(1));
    for (name, isa, width, returned, signed_param, expected) in [
        ("a 32-bit sum", Isa::I386, 32, None, false, CType::U32),
        ("a 64-bit sum", Isa::X86_64, 64, None, false, CType::U64),
        (
            "a 64-bit sum beside a signed division",
            Isa::X86_64,
            64,
            Some(Expr::inferred(
                BinOp::DivS,
                Expr::reg(7, 64),
                Expr::number(2),
            )),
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
                Stmt::assign(
                    RegRef {
                        index: VARIABLE_BASE,
                        width,
                    },
                    sum(width),
                ),
                Stmt::ret(returned.unwrap_or(Expr::reg(VARIABLE_BASE, width))),
            ],
        );
        ir.declaration.params.push(vlk_types::types::Param {
            index: 7,
            name: "input".to_owned(),
            ty: ty.clone(),
        });
        ir.declaration.ret_type = ty;
        if signed_param {
            ir.types.signed_params.insert(7);
        }
        apply_width_types(&mut ir, &Default::default(), &|_| false);
        assert_eq!(ir.declaration.params[0].ty, expected, "{name}");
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
            addr: Box::new(Expr::number(0x1000)),
            width: 8,
            signed: false,
        },
    );
    let StmtKind::Call(Call { args, .. }) = &mut call.kind else {
        unreachable!()
    };
    *args = Some(vec![Expr::reg(VARIABLE_BASE, 64)]);
    let mut ir = FunctionIr::single_block(Isa::AArch64, vec![call]);
    ir.declaration.convention = Convention::Aapcs64;
    let before = format!("{:?}", ir.code.blocks);
    super::apply_prototypes(&mut ir, &image);
    assert_eq!(
        ir.types.value_types.get(&VARIABLE_BASE),
        Some(&CType::pointer_to(CType::Void))
    );
    assert_eq!(format!("{:?}", ir.code.blocks), before);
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
                addr: Box::new(Expr::number(0x1000)),
                width: 8,
                signed: false,
            },
        );
        if let StmtKind::Call(Call { args, .. }) = &mut call.kind {
            *args = Some(vec![Expr::number(0x2000), Expr::reg(7, 64)]);
        }
        let mut statements = vec![call];
        if writes {
            statements.push(Stmt::store(Expr::reg(7, 64), Expr::number(65), 1));
        }
        let mut ir = FunctionIr::single_block(Isa::X86_64, statements);
        ir.declaration.params.push(vlk_types::types::Param {
            index: 7,
            name: "a0".into(),
            ty: CType::U64,
        });
        super::apply_prototypes(&mut ir, &image);
        let expected = if writes { "char" } else { "const char" };
        assert_eq!(
            ir.declaration.params[0].ty,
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
                addr: Box::new(Expr::number(0x1000)),
                width: 8,
                signed: false,
            },
        );
        if let StmtKind::Call(Call { args, .. }) = &mut call.kind {
            *args = Some(vec![Expr::reg(local, 64)]);
        }
        let mut statements = vec![call];
        if writes {
            statements.push(Stmt::store(
                Expr::bin(BinOp::Add, Expr::reg(local, 64), Expr::number(4)),
                Expr::number(0),
                1,
            ));
        }
        let mut ir = FunctionIr::single_block(Isa::X86_64, statements);
        super::apply_prototypes(&mut ir, &image);
        let expected = if writes { "char" } else { "const char" };
        assert_eq!(
            ir.types.value_types.get(&local),
            Some(&CType::pointer_to(CType::Named(expected.into())))
        );
    }
}

#[test]
fn a_constant_return_does_not_narrow_another_returning_a_wide_load() {
    // if (rdi == 0) return 0; return *(uint64_t *)rsi;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::brif(
            vlk_ir::ir::Cond::Eq,
            Expr::reg(7, 64),
            Expr::number(0),
            2,
        )],
    );
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 1,
        stmts: vec![Stmt::ret(Expr::Load {
            addr: Box::new(Expr::reg(6, 64)),
            width: 8,
            signed: false,
        })],
    });
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 2,
        stmts: vec![Stmt::ret(Expr::number(0))],
    });
    ir.declaration.ret_type = CType::U64;
    apply_width_types(&mut ir, &Default::default(), &|_| false);
    assert_eq!(
        ir.declaration.ret_type.integer().map(|(bits, _)| bits),
        Some(64)
    );
}

/// Whether width typing gives a 32-bit return type 64 bits.
fn wide_return(stmts: Vec<Stmt>) -> bool {
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    ir.declaration.ret_type = CType::U32;
    apply_width_types(&mut ir, &Default::default(), &|_| false);
    ir.declaration
        .ret_type
        .integer()
        .is_some_and(|(bits, _)| bits == 64)
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::assign(vlk_ir::ir::RegRef { index, width: 64 }, value)
}

/// Registers 1 and 2 each hold a 32-bit load, then `value` is returned.
fn of_words(value: Expr) -> Vec<Stmt> {
    let word = |address| Expr::Load {
        addr: Box::new(Expr::number(address)),
        width: 4,
        signed: false,
    };
    vec![
        assign(1, word(0x1000)),
        assign(2, word(0x1004)),
        assign(9, value),
        Stmt::ret(Expr::reg(9, 64)),
    ]
}

#[test]
fn a_return_is_wide_where_its_value_may_need_more_than_32_bits() {
    let (a, b) = (Expr::reg(1, 64), Expr::reg(2, 64));
    let sum = Expr::bin(BinOp::Add, a.clone(), b.clone());
    let load = |width| Expr::Load {
        addr: Box::new(Expr::number(0x1000)),
        width,
        signed: false,
    };
    let choice = |compared: Expr, then: Expr| {
        Expr::choice(
            vlk_ir::ir::Cond::Lt,
            compared,
            Expr::number(0),
            then,
            Expr::number(1),
        )
    };
    let returns_nine = |values: Vec<Expr>| {
        let mut stmts: Vec<_> = values.into_iter().map(|value| assign(9, value)).collect();
        stmts.push(Stmt::ret(Expr::reg(9, 64)));
        stmts
    };
    for (name, stmts, wide) in [
        ("a sum of two words", of_words(sum.clone()), true),
        (
            "a difference of two words",
            of_words(Expr::bin(BinOp::Sub, a.clone(), b)),
            true,
        ),
        (
            "a masked sum of two words",
            of_words(Expr::bin(BinOp::And, sum, Expr::number(0xffff_ffff))),
            false,
        ),
        (
            "a sum of a word and a parameter's low word",
            of_words(Expr::bin(
                BinOp::Add,
                Expr::reg(3, 32),
                Expr::bin(BinOp::And, Expr::reg(4, 64), Expr::number(0xffff_ffff)),
            )),
            true,
        ),
        (
            "a product of two words shifted right by less than a word",
            of_words(Expr::bin(
                BinOp::Shr,
                Expr::bin(BinOp::Mul, Expr::reg(3, 32), Expr::reg(4, 32)),
                Expr::number(16),
            )),
            true,
        ),
        (
            "the high word of a product",
            of_words(Expr::bin(
                BinOp::Shr,
                Expr::bin(BinOp::Mul, Expr::reg(3, 32), Expr::reg(4, 32)),
                Expr::number(32),
            )),
            false,
        ),
        (
            "a sum of two halves",
            of_words(Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::And, Expr::reg(3, 32), Expr::number(0xffff)),
                Expr::bin(BinOp::And, Expr::reg(4, 32), Expr::number(0xffff)),
            )),
            false,
        ),
        // What the shift right leaves fits whatever the shift left carried.
        (
            "a shift left then right",
            of_words(Expr::bin(
                BinOp::Shr,
                Expr::bin(BinOp::Shl, a.clone(), Expr::number(60)),
                Expr::number(61),
            )),
            false,
        ),
        (
            "a byte plus one",
            of_words(Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::And, a, Expr::number(0xff)),
                Expr::number(1),
            )),
            false,
        ),
        (
            "two words joined",
            of_words(Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::number(0xffff_ffff)),
                Expr::bin(
                    BinOp::Shl,
                    Expr::bin(BinOp::And, Expr::reg(2, 64), Expr::number(0xffff_ffff)),
                    Expr::number(32),
                ),
            )),
            true,
        ),
        (
            "two halves joined",
            of_words(Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::number(0xffff)),
                Expr::bin(
                    BinOp::Shl,
                    Expr::bin(BinOp::And, Expr::reg(2, 64), Expr::number(0xffff)),
                    Expr::number(16),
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
        // Only what reaches the return counts.
        (
            "a wide sum overwritten by a constant",
            returns_nine(vec![
                Expr::bin(BinOp::Add, load(8), Expr::reg(9, 64)),
                Expr::number(0),
            ]),
            false,
        ),
        (
            "a word overwritten by a constant",
            returns_nine(vec![load(4), Expr::number(0)]),
            false,
        ),
    ] {
        assert_eq!(wide_return(stmts), wide, "{name}");
    }
}

#[test]
fn a_counter_is_as_wide_as_what_it_counts_from_and_to() {
    let one = Expr::number(1);
    let word = Expr::Load {
        addr: Box::new(Expr::number(0x1000)),
        width: 4,
        signed: false,
    };
    // Register 9 starts at zero, changes in a loop, and is returned after it
    // or in the place of a constant.
    let looping = |moved: Expr, other: u64| {
        let block = |start, stmts| vlk_ir::ir::Block { start, stmts };
        let branch = |register, target| {
            Stmt::brif(
                vlk_ir::ir::Cond::Eq,
                Expr::reg(register, 64),
                Expr::number(0),
                target,
            )
        };
        let mut ir =
            FunctionIr::single_block(Isa::AArch64, vec![assign(9, Expr::number(0)), branch(3, 3)]);
        ir.code.blocks.extend([
            block(
                1,
                vec![
                    assign(9, Expr::bin(BinOp::Add, Expr::reg(9, 64), moved)),
                    branch(4, 1),
                ],
            ),
            block(2, vec![Stmt::branch(4)]),
            block(3, vec![assign(9, Expr::number(other))]),
            block(4, vec![Stmt::ret(Expr::reg(9, 64))]),
        ]);
        ir.declaration.ret_type = CType::U32;
        apply_width_types(&mut ir, &Default::default(), &|_| false);
        ir.declaration
            .ret_type
            .integer()
            .is_some_and(|(bits, _)| bits == 64)
    };
    assert!(!looping(one.clone(), 0xffff_ffff), "beside a negative word");
    // Nothing says the count stays below bit 32.
    assert!(looping(one, 0), "beside zero");
    assert!(looping(word, 0xffff_ffff), "an accumulation of words");
}

#[test]
fn a_bare_return_of_the_pointer_argument_is_a_pointer_of_the_machine_width() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let returning = |register, width| Stmt::ret(Expr::reg(register, width));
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
        ir.declaration.ret_type = ret;
        crate::types::pointer_return::apply_pointer_return(&mut ir);
        assert_eq!(ir.declaration.ret_type, expected, "{name}");
    }
}

/// What the statements say of the sign of register 7: whether something
/// reads it as unsigned, and whether wrapping arithmetic carries it.
fn sign_of_seven(stmts: Vec<Stmt>) -> (bool, bool) {
    let ir = FunctionIr::single_block(Isa::Arm32, stmts);
    let evidence = crate::types::signs::SignEvidence::of(&ir);
    (
        evidence.unsigned.contains(&7),
        evidence.wrapping.contains(&7),
    )
}

fn returned(value: Expr) -> Vec<Stmt> {
    vec![Stmt::ret(value)]
}

fn stored(value: Expr, width: u8) -> Vec<Stmt> {
    vec![Stmt::store(Expr::reg(1, 32), value, width)]
}

/// The conversion to a float reads the sign, unless it reads a part of the word or, at
/// twice its width, the word with its upper half clear.
#[test]
fn a_conversion_to_a_float_tells_the_sign_of_what_it_reads() {
    let converted = |signed, bits, value| {
        let op = vlk_ir::ir::Operation::IntToFloat {
            signed,
            bits,
            to: vlk_types::types::Precision::Double,
        };
        let ir = FunctionIr::single_block(Isa::Arm32, returned(Expr::apply(op, vec![value])));
        let evidence = crate::types::signs::SignEvidence::of(&ir);
        (evidence.signed.contains(&7), evidence.unsigned.contains(&7))
    };
    let word = || Expr::reg(7, 32);
    let byte = Expr::bin(BinOp::And, word(), Expr::number(0xff));
    assert_eq!(converted(true, 32, word()), (true, false));
    assert_eq!(converted(false, 32, word()), (false, true));
    assert_eq!(converted(true, 64, word()), (false, true));
    assert_eq!(converted(false, 32, byte), (false, false));
    assert_eq!(converted(true, 32, Expr::reg(7, 64)), (false, false));
}

#[test]
fn a_field_shifted_down_from_the_top_of_a_word_says_nothing_of_its_sign() {
    let word = || Expr::reg(7, 32);
    let shifted = |count| Expr::bin(BinOp::Shr, word(), Expr::number(count));
    // The top byte or halfword, as a big-endian word holds a structure's
    // first member, is the same whether the shift is arithmetic or not.
    assert_eq!(
        sign_of_seven(stored(
            Expr::bin(BinOp::And, shifted(24), Expr::number(0xff)),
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
            Expr::bin(BinOp::Shl, shifted(24), Expr::number(24)),
            Expr::number(0xffff_ffff),
        ))),
        (false, true)
    );
    // Where the bits shifted in are used, the shift is a logical one.
    assert_eq!(sign_of_seven(returned(shifted(24))), (true, false));
    assert_eq!(
        sign_of_seven(stored(
            Expr::bin(BinOp::And, shifted(4), Expr::number(0xffff_ffff)),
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
        Expr::bin(BinOp::Shr, word(), Expr::number(16)),
        Expr::bin(BinOp::Shl, word(), Expr::number(16)),
    );
    assert_eq!(
        sign_of_seven(returned(Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Add, Expr::number(0x10000), rotated),
            Expr::number(0xffff_ffff),
        ))),
        (false, true)
    );
    // Shifts by counts that do not make a whole turn are no rotation.
    let partial = Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::Shr, word(), Expr::number(16)),
        Expr::bin(BinOp::Shl, word(), Expr::number(8)),
    );
    assert_eq!(sign_of_seven(returned(partial)), (true, true));
}

#[test]
fn arithmetic_wraps_a_register_unless_a_narrow_mask_takes_its_bits() {
    let sum = || Expr::bin(BinOp::Add, Expr::reg(7, 32), Expr::reg(8, 32));
    // C computes the sum unsigned however few of its bits are used.
    for value in [
        Expr::bin(BinOp::And, sum(), Expr::number(0xffff_ffff)),
        Expr::bin(BinOp::And, sum(), Expr::number(0xff)),
        Expr::bin(BinOp::Shl, Expr::reg(7, 32), Expr::number(1)),
    ] {
        assert_eq!(sign_of_seven(returned(value)), (false, true));
    }
    assert_eq!(sign_of_seven(stored(sum(), 2)), (false, true));
    // A byte taken from the register is the same whatever its sign.
    let byte = Expr::bin(BinOp::And, Expr::reg(7, 32), Expr::number(0xff));
    assert_eq!(
        sign_of_seven(returned(Expr::bin(BinOp::Add, byte, Expr::reg(8, 32)))),
        (false, false)
    );
    // A shift right takes bits C shifts in unsigned.
    let high = Expr::bin(BinOp::Shr, Expr::reg(7, 32), Expr::number(24));
    assert_eq!(
        sign_of_seven(returned(Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Add, high, Expr::reg(8, 32)),
            Expr::number(0xff),
        ))),
        (false, true)
    );
}

#[test]
fn an_offset_compared_unsigned_with_a_constant_says_nothing_of_the_sign_of_what_it_offsets() {
    let value = || {
        Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Sub, Expr::reg(7, 32), Expr::number(10)),
            Expr::number(0xffff_ffff),
        )
    };
    let offset = || assign(8, value());
    let checked = |rhs: Expr| {
        vec![
            offset(),
            Stmt::brif(vlk_ir::ir::Cond::Ls, Expr::reg(8, 32), rhs, 0x10),
        ]
    };
    // `x - 10 <=u 15` tests `10 <= x <= 25`, whatever the sign of `x`.
    assert_eq!(sign_of_seven(checked(Expr::number(15))), (false, false));
    // So it does where the offset has no name, and where the answer is a value.
    let unnamed = |rhs: Expr| vec![Stmt::brif(vlk_ir::ir::Cond::Ls, value(), rhs, 0x10)];
    assert_eq!(sign_of_seven(unnamed(Expr::number(15))), (false, false));
    let answer = Expr::truth(vlk_ir::ir::Cond::Ls, value(), Expr::number(15));
    assert_eq!(sign_of_seven(self::returned(answer)), (false, false));
    assert_eq!(sign_of_seven(unnamed(Expr::reg(9, 32))), (true, true));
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
            Expr::number(16),
        )),
        width: 4,
        signed: false,
    };
    for writes in [false, true] {
        let mut call = crate::lift::call_through(
            vlk_types::types::CallKind::Invoke,
            &image,
            Expr::Load {
                addr: Box::new(Expr::number(0x1000)),
                width: 4,
                signed: false,
            },
        );
        if let StmtKind::Call(Call { args, .. }) = &mut call.kind {
            *args = Some(vec![
                Expr::number(0x2000),
                Expr::reg(4, 64),
                Expr::reg(pair, 64),
                string.clone(),
            ]);
        }
        let mut statements = vec![call];
        if writes {
            statements.push(Stmt::store(string.clone(), Expr::number(65), 1));
        }
        let mut ir = FunctionIr::single_block(Isa::Mips32, statements);
        ir.declaration.convention = vlk_types::types::Convention::O32;
        ir.declaration.params = vec![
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
        ir.declaration.stack_params = vec![vlk_types::types::StackParam {
            offset: 16,
            size: 4,
            name: "a2".into(),
            ty: CType::U32,
            position: 2,
        }];
        super::apply_prototypes(&mut ir, &image);
        assert_eq!(
            ir.declaration.params[1].ty,
            CType::Named("long long".into())
        );
        let expected = if writes { "char" } else { "const char" };
        assert_eq!(
            ir.declaration.stack_params[0].ty,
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
    let slot = Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(sp, 64), Expr::number(16));
    let mut call = crate::lift::call_through(
        vlk_types::types::CallKind::Invoke,
        &image,
        Expr::Load {
            addr: Box::new(Expr::number(0x1000)),
            width: 4,
            signed: false,
        },
    );
    if let StmtKind::Call(Call { args, .. }) = &mut call.kind {
        *args = Some(vec![
            Expr::number(0x2000),
            Expr::Load {
                addr: Box::new(slot.clone()),
                width: 4,
                signed: false,
            },
        ]);
    }
    let store = Stmt::store(slot, Expr::number(7), 4);
    let mut ir = FunctionIr::single_block(Isa::Mips32, vec![store, call]);
    ir.declaration.convention = vlk_types::types::Convention::O32;
    ir.declaration.stack_params = vec![vlk_types::types::StackParam {
        offset: 16,
        size: 4,
        name: "a0".into(),
        ty: CType::U32,
        position: 0,
    }];
    super::apply_prototypes(&mut ir, &image);
    assert_eq!(ir.declaration.stack_params[0].ty, CType::U32);
}

#[test]
fn a_stack_parameter_read_only_to_be_passed_on_takes_the_parameter_type() {
    let mut image = vlk_loader::loader::Image::from_code(Isa::I386, 0, Vec::new());
    image.imports.insert(0x1000, "free".to_owned());
    let slot = Expr::Load {
        addr: Box::new(Expr::unfolded(
            vlk_ir::ir::BinOp::Add,
            Expr::reg(vlk_arch::arch::stack_pointer(Isa::I386), 64),
            Expr::number(4),
        )),
        width: 4,
        signed: false,
    };
    for read_elsewhere in [false, true] {
        let mut call = crate::lift::call_through(
            vlk_types::types::CallKind::Invoke,
            &image,
            Expr::Load {
                addr: Box::new(Expr::number(0x1000)),
                width: 4,
                signed: false,
            },
        );
        let StmtKind::Call(Call { args, .. }) = &mut call.kind else {
            unreachable!()
        };
        *args = Some(vec![slot.clone()]);
        let mut stmts = vec![call];
        if read_elsewhere {
            stmts.push(Stmt::ret(slot.clone()));
        }
        let mut ir = FunctionIr::single_block(Isa::I386, stmts);
        ir.declaration
            .stack_params
            .push(vlk_types::types::StackParam {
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
        assert_eq!(
            ir.declaration.stack_params[0].ty, expected,
            "{read_elsewhere}"
        );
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
                Stmt::store(
                    Expr::reg(0, 64),
                    Expr::bin(BinOp::And, value, Expr::number(0xff)),
                    8,
                ),
                Stmt::ret(Expr::number(0)),
            ],
        );
        ir.declaration.params.push(vlk_types::types::Param {
            index: 1,
            name: "a1".into(),
            ty: CType::U64,
        });
        apply_width_types(&mut ir, &Default::default(), &|_| false);
        ir.declaration.params[0].ty.integer().expect("an integer").0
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
            parameter(Expr::inferred(op, whole(), Expr::number(40))),
            bits,
            "{op:?}"
        );
    }
    // A shift of the low half alone reads no more than that.
    let low = Expr::bin(BinOp::Shr, Expr::reg(1, 32), Expr::number(8));
    assert_eq!(parameter(low), 32);
}

#[test]
fn a_call_result_returned_beside_a_constant_keeps_its_width() {
    let saved = vlk_ir::ir::VARIABLE_BASE;
    // One path returns what the call gave, the other a constant.
    let returned = |value, constant| {
        call_width_case(|ir| {
            ir.declaration.ret_type = CType::U64;
            ir.code.blocks[0].stmts[1] =
                Stmt::brif(vlk_ir::ir::Cond::Eq, Expr::reg(2, 64), Expr::number(0), 20);
            ir.code.blocks.push(vlk_ir::ir::Block {
                start: 10,
                stmts: vec![assign(saved, Expr::number(constant))],
            });
            ir.code.blocks.push(vlk_ir::ir::Block {
                start: 20,
                stmts: vec![Stmt::ret(value)],
            });
        })
    };
    let low = Expr::bin(BinOp::And, Expr::reg(saved, 64), Expr::number(0xffff_ffff));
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
            ir.declaration.ret_type.integer().map(|(bits, _)| bits),
            Some(bits),
            "{name}"
        );
    }
    // A callee returning an int leaves the bits above it undefined.
    let mut ir = returned(Expr::reg(saved, 64), 0);
    apply_width_types(&mut ir, &Default::default(), &|target| target == 0x1000);
    assert!(ir.declaration.ret_type.is_32_bit_int());
}

#[test]
fn a_value_computed_from_the_call_just_before_the_return_keeps_its_width() {
    let saved = vlk_ir::ir::VARIABLE_BASE;
    let result = || Expr::reg(saved, 64);
    let next = || Expr::bin(BinOp::Add, result(), Expr::number(1));
    let low = Expr::bin(BinOp::And, next(), Expr::number(0xffff_ffff));
    for (name, value, bits) in [
        ("the next number", next(), 64),
        (
            "twice the result",
            Expr::bin(BinOp::Mul, result(), Expr::number(2)),
            64,
        ),
        ("the low word of the next number", low, 32),
        ("a constant", Expr::number(1), 32),
    ] {
        let mut ir = call_width_case(|ir| {
            ir.declaration.ret_type = CType::U64;
            ir.code.blocks[0].stmts[1] = Stmt::ret(value);
        });
        apply_width_types(&mut ir, &Default::default(), &|_| false);
        assert_eq!(
            ir.declaration.ret_type.integer().map(|(bits, _)| bits),
            Some(bits),
            "{name}"
        );
    }
}

#[test]
fn a_result_passed_on_beside_a_constant_is_as_wide_as_the_callee_makes_it() {
    let width = |narrow: bool| {
        let mut ir = call_width_case(|ir| {
            ir.declaration.ret_type = CType::U64;
            ir.code.blocks[0].stmts[1] = Stmt::ret(Expr::reg(vlk_ir::ir::VARIABLE_BASE, 64));
            ir.code.blocks.push(vlk_ir::ir::Block {
                start: 10,
                stmts: vec![Stmt::ret(Expr::number(0))],
            });
        });
        apply_width_types(&mut ir, &Default::default(), &|_| narrow);
        ir.declaration.ret_type.integer().map(|(bits, _)| bits)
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
        ir.declaration.ret_type = CType::I32;
        ir.code.addresses = addresses.iter().copied().collect();
        super::widen_returned_address(&mut ir);
        ir.declaration.ret_type
    };
    let direct = || {
        vec![Stmt::ret(Expr::literal(
            0x15da0,
            vlk_ir::ir::Origin::Unknown,
        ))]
    };
    let assigned = vec![
        assign(
            register,
            Expr::literal(0x15da0, vlk_ir::ir::Origin::Unknown),
        ),
        Stmt::ret(Expr::reg(register, 64)),
    ];
    assert_eq!(returned(Isa::AArch64, direct(), &[0x15da0]), CType::U64);
    assert_eq!(returned(Isa::AArch64, assigned, &[0x15da0]), CType::U64);
    assert_eq!(returned(Isa::AArch64, direct(), &[]), CType::I32);
    assert_eq!(returned(Isa::Arm32, direct(), &[0x15da0]), CType::I32);
    // The code says that it is one, or that it is none.
    let told = |value| vec![Stmt::ret(value)];
    let address = told(Expr::address(0x15da0));
    assert_eq!(returned(Isa::AArch64, address, &[]), CType::U64);
    let number = told(Expr::number(0x15da0));
    assert_eq!(returned(Isa::AArch64, number, &[0x15da0]), CType::I32);
}

/// The types of register 7, a 64-bit parameter of which `ir` reads a word, and of the result.
fn typed(stmts: Vec<Stmt>) -> (CType, CType) {
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.declaration.ret_type = CType::U32;
    ir.declaration.params = vec![vlk_types::types::Param {
        index: 7,
        name: "a0".into(),
        ty: CType::U32,
    }];
    apply_width_types(&mut ir, &Default::default(), &|_| false);
    (
        ir.declaration.params[0].ty.clone(),
        ir.declaration.ret_type.clone(),
    )
}

#[test]
fn a_named_value_tells_the_sign_of_what_it_is_computed_from() {
    let name = vlk_ir::ir::VARIABLE_BASE;
    let word = |register| Expr::reg(register, 32);
    let assign = |value| {
        Stmt::assign(
            vlk_ir::ir::RegRef {
                index: name,
                width: 32,
            },
            value,
        )
    };
    let choice = |cond, bound| {
        Stmt::ret(Expr::choice(
            cond,
            word(name),
            Expr::number(bound),
            word(7),
            word(name),
        ))
    };
    use vlk_ir::ir::Cond;
    let negated = || Expr::bin(BinOp::Sub, Expr::number(0), word(7));
    let offset = || Expr::bin(BinOp::Sub, word(7), Expr::number(5));
    for (stmts, expected) in [
        (vec![assign(negated()), choice(Cond::Lt, 0)], CType::I32),
        (vec![assign(negated())], CType::U32),
        (
            vec![
                assign(word(7)),
                Stmt::ret(Expr::bin(BinOp::ModU, word(name), Expr::number(3))),
            ],
            CType::U32,
        ),
        // What another value of the same name tells is not known to be of this one.
        (
            vec![
                assign(word(7)),
                assign(Expr::number(1)),
                choice(Cond::Hi, 3),
            ],
            CType::I32,
        ),
        // A range is tested the same way for either sign.
        (
            vec![
                assign(offset()),
                choice(Cond::Hi, 3),
                Stmt::ret(Expr::inferred(BinOp::DivS, word(7), Expr::number(3))),
            ],
            CType::I32,
        ),
    ] {
        assert_eq!(typed(stmts.clone()).0, expected, "{stmts:?}");
    }
}

#[test]
fn a_result_is_unsigned_only_where_the_bits_returned_say_so() {
    let word = || Expr::reg(7, 32);
    let whole = || Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::number(0xffff_ffff));
    let halved = |value| Expr::bin(BinOp::Shr, value, Expr::number(1));
    for (value, expected) in [
        // The bit shifted into the product of two words is above the result.
        (halved(Expr::bin(BinOp::Mul, whole(), whole())), CType::I32),
        (halved(word()), CType::U32),
        (Expr::bin(BinOp::DivU, word(), Expr::number(3)), CType::U32),
        (Expr::number(0xffff_ffff), CType::I32),
        (Expr::number(0xffff_fff2), CType::I32),
        (Expr::number(0x8000_0000), CType::U32),
        (Expr::number(0xdead_beef), CType::U32),
    ] {
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(value)]);
        ir.declaration.ret_type = CType::U32;
        super::apply_width_types(&mut ir, &Default::default(), None);
        assert_eq!(ir.declaration.ret_type, expected, "{}", ir.render());
    }
}

#[test]
fn a_register_passed_at_32_bits_is_a_32_bit_parameter() {
    for (width, expected) in [(32, CType::I32), (64, CType::I64)] {
        let passed = other_call(Some(vec![Expr::reg(7, width)]), Vec::new());
        let mut ir = FunctionIr::single_block(Isa::AArch64, vec![passed]);
        ir.declaration.params = vec![vlk_types::types::Param {
            index: 7,
            name: "a0".into(),
            ty: CType::U64,
        }];
        apply_width_types(&mut ir, &Default::default(), &|_| false);
        assert_eq!(ir.declaration.params[0].ty, expected, "{width}");
    }
}

#[test]
fn a_sum_with_a_signed_parameter_is_signed_whatever_is_shifted_beside_it() {
    use vlk_ir::ir::Cond;
    let word = || Expr::reg(7, 32);
    let low = |value| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
    let halved = Expr::bin(
        BinOp::Shr,
        low(Expr::bin(BinOp::Mul, word(), word())),
        Expr::number(1),
    );
    let sum = low(Expr::bin(BinOp::Add, halved.clone(), word()));
    let tested = |cond| {
        Stmt::assign(
            vlk_ir::ir::RegRef {
                index: 0,
                width: 32,
            },
            Expr::choice(
                cond,
                word(),
                Expr::number(5),
                Expr::number(1),
                Expr::number(2),
            ),
        )
    };
    for (cond, value, expected) in [
        (Cond::Lt, sum.clone(), CType::I32),
        (Cond::Cc, sum, CType::U32),
        (Cond::Lt, halved, CType::U32),
    ] {
        let (_, result) = typed(vec![tested(cond), Stmt::ret(value)]);
        assert_eq!(result, expected, "{cond:?}");
    }
}

#[test]
fn a_signed_operation_tells_the_sign_of_a_stack_parameter() {
    use vlk_ir::ir::Cond;
    let sp = vlk_arch::arch::stack_pointer(Isa::I386);
    let name = vlk_ir::ir::VARIABLE_BASE;
    let load = |offset| Expr::Load {
        addr: Box::new(Expr::bin(
            BinOp::Add,
            Expr::reg(sp, 32),
            Expr::number(offset),
        )),
        width: 4,
        signed: false,
    };
    let compared = |cond, value| {
        Stmt::ret(Expr::choice(
            cond,
            value,
            Expr::number(9),
            Expr::number(1),
            Expr::number(2),
        ))
    };
    let named = |value| Stmt::assign(vlk_ir::ir::RegRef::new(name, 32), value);
    let through = Expr::Load {
        addr: Box::new(load(4)),
        width: 4,
        signed: false,
    };
    for (stmts, expected) in [
        (vec![compared(Cond::Lt, load(4))], CType::I32),
        (
            vec![named(load(4)), compared(Cond::Lt, Expr::reg(name, 32))],
            CType::I32,
        ),
        (vec![compared(Cond::Cc, load(4))], CType::U32),
        (vec![compared(Cond::Lt, load(8))], CType::U32),
        // What is read through the parameter is signed, not the parameter.
        (vec![compared(Cond::Lt, through)], CType::U32),
    ] {
        let mut ir = FunctionIr::single_block(Isa::I386, stmts);
        ir.declaration.stack_params = vec![vlk_types::types::StackParam {
            offset: 4,
            size: 4,
            name: "a0".to_owned(),
            ty: CType::U32,
            position: 0,
        }];
        let body = format!("{:?}", ir.code.blocks);
        apply_width_types(&mut ir, &Default::default(), &|_| false);
        assert_eq!(ir.declaration.stack_params[0].ty, expected, "{body}");
    }
}

#[test]
fn an_extension_that_words_of_either_sign_get_tells_no_sign() {
    for (isa, signed) in [
        (Isa::Mips64, false),
        (Isa::RiscV64, false),
        (Isa::PowerPc64, true),
        (Isa::X86_64, true),
    ] {
        let extended = |value, width| Expr::SignExtend {
            value: Box::new(value),
            width,
        };
        let reads = |value| {
            let ir = FunctionIr::single_block(isa, returned(value));
            crate::types::signs::SignEvidence::of(&ir)
                .signed
                .contains(&7)
        };
        assert_eq!(reads(extended(Expr::reg(7, 64), 4)), signed, "{isa:?}");
        assert!(reads(extended(Expr::reg(7, 64), 2)), "{isa:?}");
        let quotient = Expr::op(BinOp::DivS, 32, Expr::reg(7, 32), Expr::number(3));
        assert!(reads(extended(quotient, 4)), "{isa:?}");
    }
}

/// PowerPC code extends the word it returns as the type says.
#[test]
fn the_extension_of_a_powerpc_result_tells_its_sign() {
    let difference = || Expr::op(BinOp::Sub, 64, Expr::reg(7, 64), Expr::reg(8, 64));
    for (value, expected) in [
        (
            Expr::bin(BinOp::And, difference(), Expr::number(0xffff_ffff)),
            CType::U32,
        ),
        (
            Expr::SignExtend {
                value: Box::new(difference()),
                width: 4,
            },
            CType::I32,
        ),
    ] {
        let mut ir = FunctionIr::single_block(Isa::PowerPc64, returned(value));
        ir.declaration.ret_type = CType::U32;
        let width = crate::analysis::returned_width::returned_width(&ir, &|_| false);
        super::apply_width_types(&mut ir, &Default::default(), width.as_ref());
        assert_eq!(ir.declaration.ret_type, expected, "{:?}", ir.code.blocks);
    }
}

#[test]
fn the_operation_that_gives_a_result_tells_its_sign() {
    // `x / 16` as a shift, with the bias a negative `x` needs taken from its sign.
    let biased = |width| {
        let bias = Expr::op(
            BinOp::Shr,
            width,
            Expr::reg(7, width),
            Expr::number(u64::from(width) - 4),
        );
        Expr::op(BinOp::Add, width, Expr::reg(7, width), bias)
    };
    let shifted = |op, width| Expr::op(op, width, biased(width), Expr::number(4));
    for (value, expected) in [
        (shifted(BinOp::Sar, 32), CType::I32),
        (shifted(BinOp::Shr, 32), CType::U32),
        (shifted(BinOp::Sar, 64), CType::U32),
    ] {
        let mut ir = FunctionIr::single_block(Isa::RiscV64, returned(value));
        ir.declaration.ret_type = CType::U32;
        super::apply_width_types(&mut ir, &Default::default(), None);
        assert_eq!(ir.declaration.ret_type, expected, "{:?}", ir.code.blocks);
    }
}
