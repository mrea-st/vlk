use super::{copy_propagate, copy_propagate_guarded, inline_local_copies, truncated};
use vlk_base::target::Isa;
use vlk_eval::eval::{self, Outcome};
use vlk_ir::ir::{BinOp, Block, Cond, Expr, FunctionIr, Operation, RegRef, Stmt, VARIABLE_BASE};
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

fn copy_passes() -> [fn(&mut FunctionIr); 3] {
    [inline_local_copies, copy_propagate, copy_propagate_guarded]
}

fn stack_load(bytes: u8, signed: bool) -> Expr {
    Expr::Load {
        addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::Const(8))),
        width: bytes,
        signed,
    }
}

fn with_copy(value: Expr, width: u8, consumer: Stmt) -> FunctionIr {
    FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::Assign {
                dest: RegRef {
                    index: VARIABLE_BASE,
                    width,
                },
                value,
                at: None,
            },
            consumer,
        ],
    )
}

enum Folds {
    /// The copy goes into its consumer, which is all that is left.
    Yes,
    /// The same, and the consumer then reads exactly this.
    To(Expr),
    /// The substitution would change the consumer, which stays as it was.
    No,
    /// Either way, as long as the result is the same.
    Either,
}

fn returns(value: Expr) -> Stmt {
    Stmt::Ret { value, at: None }
}

/// `return cond ? 1 : 2` as a branch.
fn branch_on(cond: Cond, lhs: Expr, rhs: Expr) -> FunctionIr {
    let mut ir = with_copy(
        stack_load(1, true),
        32,
        Stmt::Brif {
            cond,
            lhs,
            rhs,
            target: 0x20,
            at: None,
        },
    );
    ir.blocks.extend([
        Block {
            start: 0x10,
            stmts: vec![returns(Expr::Const(2))],
        },
        Block {
            start: 0x20,
            stmts: vec![returns(Expr::Const(1))],
        },
    ]);
    ir
}

fn select(cond: Cond, lhs: Expr, rhs: Expr) -> Expr {
    Expr::Select {
        cond,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
        then: Box::new(Expr::Const(1)),
        els: Box::new(Expr::Const(2)),
    }
}

/// A folded copy keeps the truncation its assignment made and the width
/// each reader read it at.
#[test]
fn a_folded_copy_reads_as_the_assigned_register_did() {
    type Pass = fn(&mut FunctionIr);
    let all: &[Pass] = &copy_passes();
    let stack = eval::STACK_TOP + 8;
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
                Expr::bin(BinOp::Add, stack_load(4, false), Expr::Const(1)),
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
                returns(Expr::bin(BinOp::And, v(8), Expr::Const(0xffff))),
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
            Folds::No,
        ),
        (
            "the sum of two words".into(),
            FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    Stmt::Assign {
                        dest: RegRef {
                            index: 0,
                            width: 32,
                        },
                        value: Expr::bin(BinOp::Add, Expr::reg(1, 32), Expr::reg(2, 32)),
                        at: None,
                    },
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
                select(Cond::Lt, stack_load(4, true), Expr::Const(0)),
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
            Folds::No,
        ),
    ];
    for op in [BinOp::Sar, BinOp::DivS, BinOp::ModS] {
        for rhs in [
            Expr::Const(3),
            Expr::bin(BinOp::Add, Expr::reg(7, 8), Expr::Const(3)),
        ] {
            rows.push((
                format!("a signed {op:?} by {rhs:?} of a sign-extended byte"),
                with_copy(stack_load(1, true), 32, returns(Expr::bin(op, v(64), rhs))),
                all,
                stack,
                vec![0x80],
                Folds::Either,
            ));
        }
    }
    for (cond, rhs) in [
        (Cond::Lt, Expr::Const(0)),
        (Cond::Eq, Expr::Const(0x1_ffff_ff80)),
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
                    Expr::bin(BinOp::And, v(64), Expr::Const(4)),
                    Expr::Const(0),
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
            signed_load(Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::Const(8))),
            &[copy_propagate as Pass, copy_propagate_guarded],
            stack,
            words.clone(),
            Folds::Yes,
        ));
        let mut through = signed_load(Expr::reg(7, 64));
        through.params = vec![Param {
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
        vec![Expr::Const(0x3f80_0000), Expr::Const(0x3f00_0000)],
    );
    let mut float = with_copy(sum.clone(), 32, returns(v(32)));
    float.ret_type = CType::Named("float".to_owned());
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
            let stmts = after.blocks[0].stmts.as_slice();
            match &folds {
                Folds::Yes => assert!(
                    matches!(stmts, [Stmt::Ret { .. }]),
                    "{name}: {}",
                    after.render()
                ),
                Folds::To(value) => assert!(
                    matches!(stmts, [Stmt::Ret { value: returned, .. }] if returned == value),
                    "{name}: {}",
                    after.render()
                ),
                Folds::No => assert_eq!(after.render(), before.render(), "{name}"),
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
                addr: Box::new(Expr::Const(address)),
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
                            Stmt::Assign {
                                dest: RegRef {
                                    index: VARIABLE_BASE,
                                    width,
                                },
                                value: value.clone(),
                                at: None,
                            },
                            Stmt::Ret {
                                value: Expr::reg(VARIABLE_BASE, 64),
                                at: None,
                            },
                        ],
                    );
                    let after = FunctionIr::single_block(
                        Isa::X86_64,
                        vec![Stmt::Ret {
                            value: retained.clone(),
                            at: None,
                        }],
                    );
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
                    addr: Box::new(Expr::Const(address)),
                    width: bytes,
                    signed: true,
                },
                Expr::Const(count),
            );
            let before = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    Stmt::Assign {
                        dest: RegRef {
                            index: VARIABLE_BASE,
                            width: 32,
                        },
                        value: value.clone(),
                        at: None,
                    },
                    Stmt::Ret {
                        value: Expr::reg(VARIABLE_BASE, 64),
                        at: None,
                    },
                ],
            );
            let after = FunctionIr::single_block(
                Isa::X86_64,
                vec![Stmt::Ret {
                    value: truncated(&value, 32),
                    at: None,
                }],
            );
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
            Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x1000),
                through: None,
                convention: Convention::GoAmd64,
                args: Some(vec![Expr::reg(3, 64)]),
                floats_named: false,
                clobbers: None,
                outputs: vlk_ir::ir::fallback_call_outputs(
                    Convention::GoAmd64,
                    vlk_base::target::Isa::X86_64,
                    None,
                ),
                via: None,
                pushed_args: 0,
                stack_depth: 0,
                argument_bytes: None,
                at: None,
            },
            Stmt::Assign {
                dest: RegRef {
                    index: first,
                    width: 64,
                },
                value: Expr::reg(0, 64),
                at: None,
            },
            Stmt::Assign {
                dest: RegRef {
                    index: second,
                    width: 64,
                },
                value: Expr::reg(3, 64),
                at: None,
            },
            Stmt::Ret {
                value: Expr::reg(second, 64),
                at: None,
            },
        ],
    );
    ir.params = vec![Param {
        index: 3,
        name: "a0".to_owned(),
        ty: CType::I64,
    }];

    copy_propagate(&mut ir);

    assert!(
        matches!(ir.blocks[0].stmts.as_slice(), [Stmt::Call { .. }, Stmt::Assign { dest, value: copied, .. }, Stmt::Assign { .. }, Stmt::Ret { value, .. }] if dest.index == first && *copied == Expr::reg(0, 64) && *value == Expr::reg(second, 64)),
        "{}",
        ir.render()
    );
}

#[test]
fn copies_keep_a_precise_calls_preserved_output_source() {
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt::Assign {
                dest: RegRef {
                    index: 1,
                    width: 64,
                },
                value: Expr::Const(17),
                at: None,
            },
            Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x1000),
                through: None,
                convention: Convention::Aapcs64,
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
                via: None,
                pushed_args: 0,
                stack_depth: 0,
                argument_bytes: None,
                at: None,
            },
            Stmt::Ret {
                value: Expr::reg(VARIABLE_BASE, 64),
                at: None,
            },
        ],
    );
    let before = ir.clone();
    for pass in [copy_propagate, inline_local_copies] {
        ir = before.clone();
        pass(&mut ir);
        assert!(
            matches!(ir.blocks[0].stmts.first(), Some(Stmt::Assign { dest, value: Expr::Const(17), .. }) if dest.index == 1),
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
    let call = Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention: Convention::SysV,
        args: Some(vec![Expr::reg(v, 64)]),
        floats_named: true,
        clobbers: None,
        outputs: vec![vlk_ir::ir::CallOutput {
            register: 0,
            dest: RegRef {
                index: v,
                width: 64,
            },
        }],
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    };
    let mut ir = with_copy(
        Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::Const(1)),
        64,
        call,
    );
    ir.blocks[0].stmts.push(Stmt::Ret {
        value: Expr::reg(v, 64),
        at: None,
    });
    copy_propagate(&mut ir);
    assert!(
        matches!(
            ir.blocks[0].stmts.as_slice(),
            [Stmt::Call { args: Some(args), .. }, Stmt::Ret { .. }]
                if args[0] == Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::Const(1))
        ),
        "{}",
        ir.render()
    );
}

#[test]
fn a_stack_pointer_move_stays_before_the_call_entered_with_it() {
    let isa = Isa::Mips32;
    let sp = vlk_arch::arch::stack_pointer(isa);
    let base = VARIABLE_BASE;
    let slot = Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::Const(20));
    let ir = FunctionIr::single_block(
        isa,
        vec![
            Stmt::Assign {
                dest: RegRef {
                    index: sp,
                    width: 64,
                },
                value: Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(-32i64 as u64)),
                at: None,
            },
            Stmt::Assign {
                dest: RegRef {
                    index: base,
                    width: 64,
                },
                value: Expr::reg(sp, 64),
                at: None,
            },
            Stmt::Store {
                addr: slot.clone(),
                value: Expr::reg(4, 32),
                width: 4,
                at: None,
            },
            Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x1000),
                through: None,
                convention: Convention::O32,
                args: Some(vec![Expr::reg(4, 32)]),
                floats_named: true,
                outputs: vlk_ir::ir::fallback_call_outputs(Convention::O32, isa, None),
                clobbers: None,
                via: None,
                pushed_args: 0,
                stack_depth: 0,
                argument_bytes: None,
                at: None,
            },
            returns(Expr::Load {
                addr: Box::new(slot),
                width: 4,
                signed: false,
            }),
        ],
    );
    let passes: [fn(&mut FunctionIr); 4] = [
        inline_local_copies,
        crate::passes::dce::dce,
        crate::passes::dce::dce_flow,
        crate::passes::frame::elide_callee_saves,
    ];
    for pass in passes {
        let mut rewritten = ir.clone();
        pass(&mut rewritten);
        let stmts = &rewritten.blocks[0].stmts;
        let call = stmts
            .iter()
            .position(|stmt| matches!(stmt, Stmt::Call { .. }))
            .expect("the call");
        assert!(
            stmts[..call]
                .iter()
                .any(|stmt| matches!(stmt, Stmt::Assign { dest, .. } if dest.index == sp)),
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
        let flag = Expr::Select {
            cond: Cond::Lt,
            lhs: Box::new(Expr::Load {
                addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(8, 64), Expr::Const(4))),
                width: 4,
                signed: true,
            }),
            rhs: Box::new(Expr::reg(3, 64)),
            then: Box::new(Expr::Const(1)),
            els: Box::new(Expr::Const(0)),
        };
        let mut ir = FunctionIr::single_block(
            Isa::Mips64,
            vec![
                Stmt::Assign {
                    dest: RegRef { index: 1, width },
                    value: flag.clone(),
                    at: None,
                },
                Stmt::Brif {
                    cond: Cond::Eq,
                    lhs: Expr::reg(1, width),
                    rhs: Expr::Const(0),
                    target: 0x10,
                    at: None,
                },
            ],
        );
        ir.blocks.push(Block {
            start: 0x10,
            stmts: vec![Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            }],
        });
        inline_local_copies(&mut ir);
        assert!(
            matches!(
                ir.blocks[0].stmts.as_slice(),
                [Stmt::Brif { lhs, .. }] if *lhs == flag
            ),
            "{}",
            ir.render()
        );
    }
}
