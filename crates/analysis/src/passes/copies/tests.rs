use super::{copy_propagate, inline_local_copies, read_stack_parameters, truncated};
use vlk_base::target::Isa;
use vlk_eval::eval::{self, Outcome};
use vlk_ir::ir::{
    BinOp, Block, Call, Cond, Expr, FunctionIr, Operation, RegRef, Stmt, StmtKind, VARIABLE_BASE,
};
use vlk_types::types::{CType, Convention, Param, Precision};

fn run(ir: &FunctionIr, address: u64, word: u64) -> Outcome {
    let registers = [(7, 0x3000_0000_2000), (1, 0xffff_ffff), (2, 0xffff_ffff)];
    let memory = [(address, word)];
    let outcome = eval::run(
        ir,
        &eval::Setup {
            seed: 0,
            convention: eval::Convention {
                arguments: &[7],
                clobbered: &[],
            },
            registers: &registers,
            memory: &memory,
            step_limit: 100,
        },
    );
    assert!(matches!(&outcome, Outcome::Return { .. }), "{outcome:?}");
    outcome
}

fn copy_passes() -> [fn(&mut FunctionIr); 2] {
    [inline_local_copies, copy_propagate]
}

fn stack_load(bytes: u8, signed: bool) -> Expr {
    Expr::Load {
        addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(8))),
        width: bytes,
        signed,
    }
}

fn with_copy(value: Expr, width: u8, consumer: Stmt) -> FunctionIr {
    FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::assign(
                RegRef {
                    index: VARIABLE_BASE,
                    width,
                },
                value,
            ),
            consumer,
        ],
    )
}

enum Folds {
    /// The copy goes into its consumer, which is all that is left.
    Yes,
    /// The same, and the consumer then reads exactly this.
    To(Expr),
    /// Either way, as long as the result is the same.
    Either,
}

fn returns(value: Expr) -> Stmt {
    Stmt::ret(value)
}

/// `return cond ? 1 : 2` as a branch.
fn branch_on(cond: Cond, lhs: Expr, rhs: Expr) -> FunctionIr {
    let mut ir = with_copy(stack_load(1, true), 32, Stmt::brif(cond, lhs, rhs, 0x20));
    ir.code.blocks.extend([
        Block {
            start: 0x10,
            stmts: vec![returns(Expr::number(2))],
        },
        Block {
            start: 0x20,
            stmts: vec![returns(Expr::number(1))],
        },
    ]);
    ir
}

fn select(cond: Cond, lhs: Expr, rhs: Expr) -> Expr {
    Expr::choice(cond, lhs, rhs, Expr::number(1), Expr::number(2))
}

/// A folded copy keeps the truncation its assignment made and the width
/// each reader read it at.
#[test]
fn a_folded_copy_reads_as_the_assigned_register_did() {
    type Pass = fn(&mut FunctionIr);
    let all: &[Pass] = &copy_passes();
    let stack = eval::entry_stack(Isa::X86_64) + 8;
    let v = |width| Expr::reg(VARIABLE_BASE, width);
    /// A name, the function, the passes, the address and the words it
    /// loads, and whether the copy folds.
    type Row<'a> = (String, FunctionIr, &'a [Pass], u64, Vec<u64>, Folds);
    let mut rows: Vec<Row<'_>> = vec![
        (
            "a sign-extended word read at 32 bits".into(),
            with_copy(stack_load(4, true), 64, returns(v(32))),
            all,
            stack,
            vec![0x8000_0080],
            Folds::Yes,
        ),
        (
            "a sum read at 32 bits".into(),
            with_copy(
                Expr::bin(BinOp::Add, stack_load(4, false), Expr::number(1)),
                64,
                returns(v(32)),
            ),
            all,
            stack,
            vec![0xffff_ffff],
            Folds::Yes,
        ),
        (
            "a sign-extended word read at 8 bits under a wider mask".into(),
            with_copy(
                stack_load(4, true),
                64,
                returns(Expr::bin(BinOp::And, v(8), Expr::number(0xffff))),
            ),
            all,
            stack,
            vec![0x8000_1280],
            Folds::Yes,
        ),
        (
            "a 32-bit copy read at 64 and 16 bits".into(),
            with_copy(
                Expr::reg(7, 32),
                32,
                returns(Expr::bin(BinOp::Add, v(64), v(16))),
            ),
            all,
            stack,
            vec![0],
            Folds::To(Expr::bin(
                BinOp::Add,
                Expr::reg(7, 32),
                Expr::bin(BinOp::And, Expr::reg(7, 32), Expr::number(0xffff)),
            )),
        ),
        (
            "the sum of two words".into(),
            FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    Stmt::assign(
                        RegRef {
                            index: 0,
                            width: 32,
                        },
                        Expr::bin(BinOp::Add, Expr::reg(1, 32), Expr::reg(2, 32)),
                    ),
                    returns(Expr::reg(0, 32)),
                ],
            ),
            &[copy_propagate as Pass],
            stack,
            vec![0],
            Folds::Yes,
        ),
        (
            "a byte compare read at 8 bits".into(),
            with_copy(
                select(Cond::Lt, stack_load(4, true), Expr::number(0)),
                32,
                returns(v(8)),
            ),
            &[inline_local_copies as Pass],
            stack,
            vec![5, 0x8000_0000],
            Folds::Yes,
        ),
        (
            "a word read at 8 bits".into(),
            with_copy(stack_load(4, false), 32, returns(v(8))),
            &[inline_local_copies as Pass],
            stack,
            vec![0x1234],
            Folds::Yes,
        ),
    ];
    for op in [BinOp::Sar, BinOp::DivS, BinOp::ModS] {
        for rhs in [
            Expr::number(3),
            Expr::bin(BinOp::Add, Expr::reg(7, 8), Expr::number(3)),
        ] {
            rows.push((
                format!("a signed {op:?} by {rhs:?} of a sign-extended byte"),
                with_copy(
                    stack_load(1, true),
                    32,
                    returns(Expr::inferred(op, v(64), rhs)),
                ),
                all,
                stack,
                vec![0x80],
                Folds::Either,
            ));
        }
    }
    for (cond, rhs) in [
        (Cond::Lt, Expr::number(0)),
        (Cond::Eq, Expr::number(0x1_ffff_ff80)),
    ] {
        rows.push((
            format!("a {cond:?} select on a sign-extended byte"),
            with_copy(
                stack_load(1, true),
                32,
                returns(select(cond, v(64), rhs.clone())),
            ),
            all,
            stack,
            vec![0x80],
            Folds::Either,
        ));
        rows.push((
            format!("a {cond:?} branch on a sign-extended byte"),
            branch_on(cond, v(64), rhs),
            all,
            stack,
            vec![0x80],
            Folds::Either,
        ));
    }
    for cond in [Cond::Eq, Cond::Ne] {
        rows.push((
            format!("a {cond:?} test of a bit both widths hold"),
            with_copy(
                stack_load(1, true),
                32,
                returns(select(
                    cond,
                    Expr::bin(BinOp::And, v(64), Expr::number(4)),
                    Expr::number(0),
                )),
            ),
            all,
            stack,
            vec![0x80, 0x84],
            Folds::Yes,
        ));
    }
    for bytes in [1u8, 2, 4] {
        let sign = 1u64 << (bytes * 8 - 1);
        let source_mask = (1u64 << (bytes * 8)) - 1;
        let words = vec![5, sign | 5, source_mask];
        let signed_load = |addr| {
            with_copy(
                Expr::Load {
                    addr: Box::new(addr),
                    width: bytes,
                    signed: true,
                },
                32,
                returns(v(64)),
            )
        };
        rows.push((
            format!("a signed {bytes}-byte load from the frame read at 64 bits"),
            signed_load(Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(8))),
            &[copy_propagate as Pass],
            stack,
            words.clone(),
            Folds::Yes,
        ));
        let mut through = signed_load(Expr::reg(7, 64));
        through.declaration.params = vec![Param {
            index: 7,
            name: "p".to_owned(),
            ty: CType::pointer_to(CType::int(bytes, false)),
        }];
        rows.push((
            format!("a signed {bytes}-byte load through a parameter read at 64 bits"),
            through,
            &[inline_local_copies as Pass],
            0x3000_0000_2000,
            words,
            Folds::Yes,
        ));
    }
    let sum = Expr::apply(
        Operation::FloatAdd(Precision::Single),
        vec![Expr::number(0x3f80_0000), Expr::number(0x3f00_0000)],
    );
    let mut float = with_copy(sum.clone(), 32, returns(v(32)));
    float.declaration.ret_type = CType::Named("float".to_owned());
    rows.push((
        "a single-precision sum".into(),
        float,
        all,
        stack,
        vec![0],
        Folds::To(sum),
    ));
    for (name, before, passes, address, words, folds) in rows {
        for pass in passes {
            let mut after = before.clone();
            pass(&mut after);
            let stmts = after.code.blocks[0].stmts.as_slice();
            match &folds {
                Folds::Yes => assert!(
                    matches!(
                        stmts,
                        [Stmt {
                            kind: StmtKind::Ret { .. },
                            ..
                        }]
                    ),
                    "{name}: {}",
                    after.render()
                ),
                Folds::To(value) => assert!(
                    matches!(stmts, [Stmt { kind: StmtKind::Ret { value: returned, .. }, .. }] if returned == value),
                    "{name}: {}",
                    after.render()
                ),
                Folds::Either => {}
            }
            for word in &words {
                assert_eq!(
                    run(&after, address, *word),
                    run(&before, address, *word),
                    "{name}: word {word:#x}\n{}",
                    after.render()
                );
            }
        }
    }
}

#[test]
fn load_truncation_retains_bits_without_changing_full_width_values() {
    let address = 0x3000_0000_2000;
    for bytes in [1u8, 2, 4, 8] {
        let source_bits = u32::from(bytes) * 8;
        let source_mask = u64::MAX >> (64 - source_bits);
        let sign = 1u64 << (source_bits - 1);
        for signed in [false, true] {
            let value = Expr::Load {
                addr: Box::new(Expr::number(address)),
                width: bytes,
                signed,
            };
            for width in [8u8, 16, 32, 64] {
                let retained = truncated(&value, width);
                if width == 64 || (!signed && source_bits <= u32::from(width)) {
                    assert_eq!(retained, value);
                } else {
                    assert_ne!(retained, value);
                }
                for word in [5, sign | 5, source_mask] {
                    let before = FunctionIr::single_block(
                        Isa::X86_64,
                        vec![
                            Stmt::assign(
                                RegRef {
                                    index: VARIABLE_BASE,
                                    width,
                                },
                                value.clone(),
                            ),
                            Stmt::ret(Expr::reg(VARIABLE_BASE, 64)),
                        ],
                    );
                    let after =
                        FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(retained.clone())]);
                    assert_eq!(run(&before, address, word), run(&after, address, word));
                }
            }
        }
    }
}

#[test]
fn shifted_signed_loads_still_need_the_assignment_mask() {
    let address = 0x3000_0000_2000;
    for bytes in [1u8, 2, 4] {
        for count in [0, 1, 63, 64, 65] {
            let value = Expr::bin(
                BinOp::Shr,
                Expr::Load {
                    addr: Box::new(Expr::number(address)),
                    width: bytes,
                    signed: true,
                },
                Expr::number(count),
            );
            let before = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    Stmt::assign(
                        RegRef {
                            index: VARIABLE_BASE,
                            width: 32,
                        },
                        value.clone(),
                    ),
                    Stmt::ret(Expr::reg(VARIABLE_BASE, 64)),
                ],
            );
            let after =
                FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(truncated(&value, 32))]);
            let word = 1u64 << (bytes * 8 - 1);
            assert_eq!(run(&before, address, word), run(&after, address, word));
        }
    }
}

#[test]
fn a_further_result_in_a_parameter_register_stays_in_its_variable() {
    // v1 = f(rbx); v2 = rbx; return v2; with rbx the parameter.
    let (first, second) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(0x1000),
                    args: Some(vec![Expr::reg(3, 64)]),
                    outputs: vlk_ir::ir::fallback_call_outputs(
                        Convention::GoAmd64,
                        vlk_base::target::Isa::X86_64,
                        None,
                    ),
                    ..Call::new(vlk_types::types::CallKind::Invoke, Convention::GoAmd64)
                }),
            },
            Stmt::assign(
                RegRef {
                    index: first,
                    width: 64,
                },
                Expr::reg(0, 64),
            ),
            Stmt::assign(
                RegRef {
                    index: second,
                    width: 64,
                },
                Expr::reg(3, 64),
            ),
            Stmt::ret(Expr::reg(second, 64)),
        ],
    );
    ir.declaration.params = vec![Param {
        index: 3,
        name: "a0".to_owned(),
        ty: CType::I64,
    }];

    copy_propagate(&mut ir);

    assert!(
        matches!(ir.code.blocks[0].stmts.as_slice(), [Stmt { kind: StmtKind::Call(_), .. }, Stmt { kind: StmtKind::Assign { dest, value: copied, .. }, .. }, Stmt { kind: StmtKind::Assign { .. }, .. }, Stmt { kind: StmtKind::Ret { value, .. }, .. }] if dest.index == first && *copied == Expr::reg(0, 64) && *value == Expr::reg(second, 64)),
        "{}",
        ir.render()
    );
}

#[test]
fn copies_keep_a_precise_calls_preserved_output_source() {
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt::assign(
                RegRef {
                    index: 1,
                    width: 64,
                },
                Expr::number(17),
            ),
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(0x1000),
                    args: Some(Vec::new()),
                    floats_named: true,
                    clobbers: Some(Default::default()),
                    outputs: vec![vlk_ir::ir::CallOutput {
                        register: 1,
                        dest: RegRef {
                            index: VARIABLE_BASE,
                            width: 64,
                        },
                    }],
                    ..Call::new(vlk_types::types::CallKind::Invoke, Convention::Aapcs64)
                }),
            },
            Stmt::ret(Expr::reg(VARIABLE_BASE, 64)),
        ],
    );
    let before = ir.clone();
    for pass in [copy_propagate, inline_local_copies] {
        ir = before.clone();
        pass(&mut ir);
        assert!(
            matches!(ir.code.blocks[0].stmts.first(), Some(Stmt { kind: StmtKind::Assign { dest, value: Expr::Const(17, _), .. }, .. }) if dest.index == 1),
            "{}",
            ir.render()
        );
        let setup = eval::Setup {
            seed: 5,
            convention: eval::Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers: &[],
            memory: &[],
            step_limit: 32,
        };
        let expected = eval::run(&before, &setup);
        assert!(matches!(&expected, Outcome::Return { value: 17, .. }));
        assert_eq!(eval::run(&ir, &setup), expected);
    }
}

#[test]
fn a_consumer_that_redefines_the_copy_takes_it_whatever_reads_its_own_value() {
    // v = rdi + 1; v = f(v); return v: the return reads the call's result.
    let v = VARIABLE_BASE;
    let call = Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x1000),
            args: Some(vec![Expr::reg(v, 64)]),
            floats_named: true,
            outputs: vec![vlk_ir::ir::CallOutput {
                register: 0,
                dest: RegRef {
                    index: v,
                    width: 64,
                },
            }],
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
        }),
    };
    let mut ir = with_copy(
        Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(1)),
        64,
        call,
    );
    ir.code.blocks[0].stmts.push(Stmt::ret(Expr::reg(v, 64)));
    copy_propagate(&mut ir);
    assert!(
        matches!(
            ir.code.blocks[0].stmts.as_slice(),
            [Stmt { kind: StmtKind::Call(Call { args: Some(args), .. }), .. }, Stmt { kind: StmtKind::Ret { .. }, .. }]
                if args[0] == Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(1))
        ),
        "{}",
        ir.render()
    );
}

#[test]
fn a_stack_pointer_move_only_a_call_reads_stays() {
    let isa = Isa::X86_64;
    let sp = vlk_arch::arch::stack_pointer(isa);
    let moved = |by: i64| {
        Stmt::assign(
            RegRef {
                index: sp,
                width: 64,
            },
            Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(by as u64)),
        )
    };
    let call = |kind, args| Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x1000),
            args,
            outputs: vlk_ir::ir::fallback_call_outputs(Convention::SysV, isa, None),
            ..Call::new(kind, Convention::SysV)
        }),
    };
    for args in [None, Some(Vec::new()), Some(vec![Expr::reg(sp, 64)])] {
        let ir = FunctionIr::single_block(
            isa,
            vec![
                moved(-24),
                call(vlk_types::types::CallKind::Invoke, args.clone()),
                moved(24),
                call(vlk_types::types::CallKind::Tail, args),
                returns(Expr::reg(0, 64)),
            ],
        );
        for pass in [copy_propagate, inline_local_copies] {
            let mut rewritten = ir.clone();
            pass(&mut rewritten);
            let moves = rewritten.code.blocks[0]
                .stmts
                .iter()
                .filter(
                    |stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == sp),
                )
                .count();
            assert_eq!(moves, 2, "{}", rewritten.render());
        }
    }
}

#[test]
fn a_stack_pointer_move_stays_before_the_call_entered_with_it() {
    let isa = Isa::Mips32;
    let sp = vlk_arch::arch::stack_pointer(isa);
    let base = VARIABLE_BASE;
    let slot = Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::number(20));
    let ir = FunctionIr::single_block(
        isa,
        vec![
            Stmt::assign(
                RegRef {
                    index: sp,
                    width: 64,
                },
                Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(-32i64 as u64)),
            ),
            Stmt::assign(
                RegRef {
                    index: base,
                    width: 64,
                },
                Expr::reg(sp, 64),
            ),
            Stmt::store(slot.clone(), Expr::reg(4, 32), 4),
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(0x1000),
                    args: Some(vec![Expr::reg(4, 32)]),
                    floats_named: true,
                    outputs: vlk_ir::ir::fallback_call_outputs(Convention::O32, isa, None),
                    ..Call::new(vlk_types::types::CallKind::Invoke, Convention::O32)
                }),
            },
            returns(Expr::Load {
                addr: Box::new(slot),
                width: 4,
                signed: false,
            }),
        ],
    );
    let passes: [fn(&mut FunctionIr); 3] = [
        inline_local_copies,
        crate::passes::dce::dce,
        crate::passes::frame::elide_callee_saves,
    ];
    for pass in passes {
        let mut rewritten = ir.clone();
        pass(&mut rewritten);
        let stmts = &rewritten.code.blocks[0].stmts;
        let call = stmts
            .iter()
            .position(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
            .expect("the call");
        assert!(
            stmts[..call].iter().any(
                |stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == sp)
            ),
            "{}",
            rewritten.render()
        );
    }
}

#[test]
fn a_comparison_result_moves_into_its_one_reader() {
    // x1 = *(x8 + 4) < x3 ? 1 : 0; if (x1 == 0) goto 0x10. A value with no width
    // of its own reads at the width of its register.
    for width in [64, 32] {
        let flag = Expr::choice(
            Cond::Lt,
            Expr::Load {
                addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(8, 64), Expr::number(4))),
                width: 4,
                signed: true,
            },
            Expr::reg(3, 64),
            Expr::number(1),
            Expr::number(0),
        );
        let mut ir = FunctionIr::single_block(
            Isa::Mips64,
            vec![
                Stmt::assign(RegRef { index: 1, width }, flag.clone()),
                Stmt::brif(Cond::Eq, Expr::reg(1, width), Expr::number(0), 0x10),
            ],
        );
        ir.code.blocks.push(Block {
            start: 0x10,
            stmts: vec![Stmt::ret(Expr::number(0))],
        });
        inline_local_copies(&mut ir);
        assert!(
            matches!(
                ir.code.blocks[0].stmts.as_slice(),
                [Stmt { kind: StmtKind::Brif { lhs, .. }, .. }] if *lhs == flag
            ),
            "{}",
            ir.render()
        );
    }
}

#[test]
fn a_switch_counts_as_a_reader_of_the_value_it_chooses_by() {
    let value = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(3));
    let named = || Expr::reg(VARIABLE_BASE, 64);
    let assign = |register: u16, value: Expr| {
        Stmt::assign(
            RegRef {
                index: register,
                width: 64,
            },
            value,
        )
    };
    let switch = |index: Expr| Stmt {
        at: None,
        kind: StmtKind::Switch {
            width: 64,
            index,
            cases: vec![(0, 0x10)],
            default: Some(0x10),
            open: false,
        },
    };
    let other = VARIABLE_BASE + 1;
    for reads_twice in [true, false] {
        let mut stmts = vec![assign(VARIABLE_BASE, value.clone())];
        if reads_twice {
            stmts.push(assign(
                other,
                Expr::bin(BinOp::Mul, named(), Expr::number(5)),
            ));
        }
        stmts.push(switch(named()));
        let mut ir = FunctionIr::single_block(Isa::X86_64, stmts.clone());
        ir.code.blocks.push(Block {
            start: 0x10,
            stmts: vec![returns(if reads_twice {
                Expr::reg(other, 64)
            } else {
                Expr::number(0)
            })],
        });
        inline_local_copies(&mut ir);
        if reads_twice {
            assert_eq!(ir.code.blocks[0].stmts, stmts);
        } else {
            assert_eq!(ir.code.blocks[0].stmts, [switch(value.clone())]);
        }
    }
}

#[test]
fn an_argument_computed_from_its_own_register_stays_for_the_call_that_does_not_name_it() {
    // rsi = rsi & 0xff; call f, whose arguments are not known.
    let rsi = Convention::SysV.arguments()[1];
    let argument = Stmt::assign(
        RegRef {
            index: rsi,
            width: 64,
        },
        Expr::bin(BinOp::And, Expr::reg(rsi, 64), Expr::number(0xff)),
    );
    let call = Stmt::from(Call {
        target: Some(0x1000),
        ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
    });
    for pass in copy_passes() {
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![argument.clone(), call.clone()]);
        pass(&mut ir);
        assert_eq!(ir.code.blocks[0].stmts[0], argument, "{}", ir.render());
    }
}

#[test]
fn the_address_of_an_updated_object_stays_in_the_accesses() {
    let place = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(0x18));
    let named = Expr::reg(VARIABLE_BASE, 64);
    let update = |place: &Expr, added: &Expr| {
        let load = Expr::Load {
            addr: Box::new(place.clone()),
            width: 8,
            signed: false,
        };
        Stmt::store(place.clone(), Expr::bin(BinOp::Add, load, added.clone()), 8)
    };
    let folded = |consumer: Stmt| {
        let mut ir = with_copy(place.clone(), 64, consumer);
        copy_propagate(&mut ir);
        ir.code.blocks.remove(0).stmts
    };
    let one = Expr::number(1);
    assert_eq!(folded(update(&named, &one)), [update(&place, &one)]);
    // Read as a number as well, the sum keeps its name.
    assert_eq!(folded(update(&named, &named)).len(), 2);
}

#[test]
fn a_volatile_value_is_read_where_the_program_reads_it() {
    let (value, sum) = (6, VARIABLE_BASE);
    let read = || Expr::bin(BinOp::Add, Expr::reg(value, 64), Expr::number(1));
    let given = |value| {
        Stmt::assign(
            RegRef {
                index: sum,
                width: 64,
            },
            value,
        )
    };
    let store = || Stmt::store(Expr::reg(7, 64), Expr::number(7), 8);
    let returned = |value| Stmt::ret(value);
    for (ty, moves) in [("volatile uint64_t", false), ("uint64_t", true)] {
        for between in [false, true] {
            let mut stmts = vec![given(read())];
            stmts.extend(between.then(store));
            stmts.push(returned(Expr::reg(sum, 64)));
            let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
            ir.declaration.params.push(Param {
                index: value,
                name: "value".to_owned(),
                ty: CType::Named(ty.to_owned()),
            });
            for pass in [
                super::copy_propagate,
                super::inline_local_copies,
                crate::passes::read_once::fold_values_read_once,
            ] {
                let mut folded = ir.clone();
                pass(&mut folded);
                assert!(
                    moves || !between || folded.code.blocks[0].stmts == ir.code.blocks[0].stmts,
                    "{ty}: {}",
                    folded.render()
                );
            }
            super::copy_propagate(&mut ir);
            assert_eq!(
                ir.code.blocks[0].stmts.last() == Some(&returned(read())),
                moves || !between,
                "{ty}: {}",
                ir.render()
            );
        }
        // Read twice, it may have changed between.
        let copy = given(Expr::reg(value, 64));
        let named = Expr::reg(sum, 64);
        let doubled = returned(Expr::bin(BinOp::Add, named.clone(), named));
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![copy.clone(), doubled]);
        ir.declaration.params.push(Param {
            index: value,
            name: "value".to_owned(),
            ty: CType::Named(ty.to_owned()),
        });
        super::copy_propagate(&mut ir);
        assert_eq!(
            ir.code.blocks[0].stmts[0] != copy,
            moves,
            "{ty}: {}",
            ir.render()
        );
    }
}

#[test]
fn an_offset_moves_into_each_address_it_starts() {
    let register = 64;
    let word = |base: Expr, offset| Expr::Load {
        addr: Box::new(Expr::bin(BinOp::Add, base, Expr::number(offset))),
        width: 8,
        signed: false,
    };
    let offset = || Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(16));
    let base = || Expr::reg(register, 64);
    for (reader, moves) in [
        (
            Expr::bin(BinOp::Xor, word(base(), 0), word(base(), 8)),
            true,
        ),
        (Expr::bin(BinOp::Xor, word(base(), 0), base()), false),
    ] {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                Stmt::assign(
                    RegRef {
                        index: register,
                        width: 64,
                    },
                    offset(),
                ),
                returns(reader),
            ],
        );
        copy_propagate(&mut ir);
        assert_eq!(ir.code.blocks[0].stmts.len() == 1, moves, "{}", ir.render());
    }
}

#[test]
fn a_division_that_may_fault_stays_before_what_is_seen_outside() {
    let (x, y, quotient) = (VARIABLE_BASE, VARIABLE_BASE + 1, VARIABLE_BASE + 2);
    let store = |addr| Stmt::store(addr, Expr::number(1), 8);
    let outside = || store(Expr::reg(7, 64));
    let read = Stmt::assign(
        RegRef::new(VARIABLE_BASE + 3, 64),
        Expr::load(Expr::reg(7, 64), 8),
    );
    let call = Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            args: Some(Vec::new()),
            ..Call::to(0x1000, Convention::SysV)
        }),
    };
    let frame = store(vlk_ir::ir::memory::address(4, -8));
    for (isa, divisor, between, moves) in [
        (Isa::X86_64, Expr::reg(y, 64), outside(), false),
        (Isa::X86_64, Expr::reg(y, 64), call, false),
        (Isa::X86_64, Expr::reg(y, 64), read, false),
        (Isa::X86_64, Expr::reg(y, 64), frame, true),
        (Isa::X86_64, Expr::number(10), outside(), true),
        // The processor gives a quotient for every divisor.
        (Isa::AArch64, Expr::reg(y, 64), outside(), true),
    ] {
        let mut ir = FunctionIr::single_block(
            isa,
            vec![
                Stmt::assign(
                    RegRef::new(quotient, 64),
                    Expr::bin(BinOp::DivU, Expr::reg(x, 64), divisor),
                ),
                between.clone(),
                returns(Expr::reg(quotient, 64)),
            ],
        );
        inline_local_copies(&mut ir);
        let first = &ir.code.blocks[0].stmts[0];
        assert_eq!(*first == between, moves, "{}", ir.render());
    }
}

#[test]
fn a_parameter_on_the_stack_is_read_at_each_use_like_one_in_a_register() {
    let v = || Expr::reg(VARIABLE_BASE, 32);
    let twice = |value: Expr| Expr::bin(BinOp::Mul, value.clone(), value);
    let folds = |param: bool, before: Option<Stmt>| {
        let mut ir = with_copy(stack_load(4, false), 32, returns(twice(v())));
        if param {
            ir.declaration.stack_params = vec![vlk_types::types::StackParam {
                offset: 8,
                size: 4,
                name: "x".into(),
                ty: CType::I32,
                position: 0,
            }];
        }
        ir.code.blocks[0].stmts.splice(0..0, before);
        read_stack_parameters(&mut ir);
        ir.code.blocks[0].stmts.last() == Some(&returns(twice(stack_load(4, false))))
    };
    assert!(folds(true, None));
    // A word of other memory would be read twice.
    assert!(!folds(false, None));
    let slot = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(8));
    assert!(!folds(true, Some(Stmt::store(slot, Expr::number(1), 4))));
}
