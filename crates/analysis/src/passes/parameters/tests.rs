use super::*;
use vlk_arch::arch::stack_pointer;
use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::{BinOp, CallOutput, RegRef};
use vlk_types::types::{CType, Convention, Param, StackParam};

const OLD: u64 = 0x0706_0504_0302_0100;
const NEW: u64 = 0x96a5_3cc3_f00f_5a69;
const OTHER: u64 = 0xfedc_ba98_7654_3210;

#[test]
fn caller_frame_parameter_spills_preserve_memory() {
    use vlk_smt::smt::Proofs;

    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for isa in [Isa::X86_64, Isa::I386, Isa::AArch64, Isa::Arm32] {
        let sp = stack_pointer(isa);
        for width in [1, 2, 4, 8] {
            for offset in [0, 8, u64::MAX] {
                if width == 1 && offset == u64::MAX {
                    continue;
                }
                let mut before = FunctionIr::single_block(
                    isa,
                    vec![
                        Stmt::store(
                            Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset)),
                            Expr::reg(0, 64),
                            width,
                        ),
                        Stmt::ret(Expr::number(0)),
                    ],
                );
                before.declaration.params.push(Param {
                    index: 0,
                    name: "value".into(),
                    ty: CType::int(width, false),
                });
                let mut after = before.clone();
                fold_saved_parameters(&mut after);
                proofs.function(
                    format!("parameter store/{isa:?}/{width}/{offset}"),
                    &before,
                    &after,
                );
            }
        }
    }
    proofs.check();
}

#[test]
fn parameter_result_bindings_stay_when_a_successor_reads_them() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt {
            at: None,
            kind: StmtKind::Call(Call {
                target: Some(0x1000),
                args: Some(Vec::new()),
                outputs: vec![vlk_ir::ir::CallOutput {
                    register: 3,
                    dest: RegRef {
                        index: 3,
                        width: 64,
                    },
                }],
                ..Call::new(vlk_types::types::CallKind::Invoke, Convention::GoAmd64)
            }),
        }],
    );
    ir.declaration.params.push(Param {
        index: 3,
        name: "input".into(),
        ty: CType::U64,
    });
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 1,
        stmts: vec![Stmt::ret(Expr::reg(3, 64))],
    });
    drop_unused_parameter_outputs(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts[0].call_outputs().len(), 1);
    ir.code.blocks[1].stmts[0] = Stmt::ret(Expr::number(0));
    drop_unused_parameter_outputs(&mut ir);
    assert!(ir.code.blocks[0].stmts[0].call_outputs().is_empty());
}

fn address(offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::number(offset as u64))
}

fn load(offset: i64) -> Expr {
    Expr::Load {
        addr: Box::new(address(offset)),
        width: 8,
        signed: false,
    }
}

fn function(input: i64, stmts: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    ir.declaration.convention = Convention::Aapcs64;
    ir.declaration.params = [0, 1]
        .into_iter()
        .map(|index| Param {
            index,
            name: format!("a{index}"),
            ty: CType::U64,
        })
        .collect();
    ir.declaration.stack_params = vec![StackParam {
        offset: input,
        size: 8,
        name: "incoming".to_owned(),
        ty: CType::U64,
        position: 2,
    }];
    ir
}

fn outcome(ir: &FunctionIr, initialized: i64) -> eval::Outcome {
    eval::run(
        ir,
        &eval::Setup {
            seed: 29,
            convention: eval::Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers: &[(0, NEW), (1, OTHER)],
            memory: &[(eval::STACK_TOP.wrapping_add_signed(initialized), OLD)],
            step_limit: 1000,
        },
    )
}

#[test]
fn incoming_reads_before_spills_keep_the_original_value() {
    for (input, slot) in [(0, 0), (8, 4), (8, 12), (-8, -4)] {
        let mut ir = function(
            input,
            vec![
                Stmt::assign(
                    RegRef {
                        index: VARIABLE_BASE,
                        width: 64,
                    },
                    load(slot),
                ),
                Stmt::store(address(slot), Expr::reg(0, 64), 8),
                Stmt::store(Expr::number(0x1000), load(slot), 8),
                Stmt::ret(Expr::reg(VARIABLE_BASE, 64)),
            ],
        );
        let expected = eval::Outcome::Return {
            value: OLD,
            calls: Vec::new(),
            memory: NEW
                .to_le_bytes()
                .into_iter()
                .enumerate()
                .map(|(byte, value)| (0x1000 + byte as u64, value))
                .collect(),
        };
        assert_eq!(outcome(&ir, slot), expected);
        fold_saved_parameters(&mut ir);
        assert_eq!(outcome(&ir, slot), expected);
    }
}

#[test]
fn only_private_spills_fold() {
    for (input, slot) in [(8, 0), (8, 16), (0, -8)] {
        let mut ir = function(
            input,
            vec![
                Stmt::store(address(slot), Expr::reg(0, 64), 8),
                Stmt::ret(load(slot)),
            ],
        );
        let expected = eval::Outcome::Return {
            value: NEW,
            calls: Vec::new(),
            memory: Default::default(),
        };
        assert_eq!(outcome(&ir, slot), expected);
        fold_saved_parameters(&mut ir);
        assert_eq!(outcome(&ir, slot), expected);
        if slot >= 0 {
            assert!(matches!(
                ir.code.blocks[0].stmts.first(),
                Some(Stmt {
                    kind: StmtKind::Store { .. },
                    ..
                })
            ));
            continue;
        }
        assert!(matches!(
            ir.code.blocks[0].stmts.as_slice(),
            [Stmt {
                kind: StmtKind::Ret {
                    value: Expr::Reg {
                        index: 0,
                        width: 64
                    },
                    ..
                },
                ..
            }]
        ));
    }
}

#[test]
fn overlapping_incoming_accesses_still_invalidate_adjacent_spills() {
    // The second store starts past the greatest offset in the last case.
    for slot in [0, -8, i64::MAX - 3] {
        let mut ir = function(
            8,
            vec![
                Stmt::store(address(slot), Expr::reg(0, 64), 8),
                Stmt::store(address(slot.wrapping_add(4)), Expr::reg(1, 64), 8),
                Stmt::ret(load(slot)),
            ],
        );
        let expected = outcome(&ir, slot);
        assert!(
            matches!(&expected, eval::Outcome::Return { value, .. }
                if *value == (NEW & 0xffff_ffff) | ((OTHER & 0xffff_ffff) << 32)),
            "{expected:?}"
        );
        fold_saved_parameters(&mut ir);
        assert_eq!(outcome(&ir, slot), expected, "{slot}");
    }
}

#[test]
fn a_landing_pad_reads_no_parameter_in_a_register_the_unwinder_does_not_restore() {
    let copy = vlk_ir::ir::VARIABLE_BASE;
    let call = Call {
        args: Some(Vec::new()),
        clobbers: Some(Default::default()),
        ..Call::to(0x1000, Convention::SysV)
    };
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::assign(
                RegRef {
                    index: copy,
                    width: 64,
                },
                Expr::reg(7, 64),
            ),
            Stmt {
                at: Some(4),
                kind: StmtKind::Call(call),
            },
            Stmt::ret(Expr::reg(copy, 64)),
        ],
    );
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 0x40,
        stmts: vec![Stmt::ret(Expr::reg(copy, 64))],
    });
    ir.code.landing_pads = vec![(0x40, vec![(0, 0x10)])];
    ir.declaration.params.push(Param {
        index: 7,
        name: "value".into(),
        ty: CType::U64,
    });
    ir.types.value_types.insert(copy, CType::U64);
    fold_saved_parameters(&mut ir);
    assert!(
        !vlk_ir::ir::visit::statement_reads(&ir.code.blocks[1].stmts[0]).contains(&7),
        "{}",
        ir.render()
    );
}

/// How far a stack argument reaches says nothing of a slot no statement writes in between.
#[test]
fn a_reload_reads_its_spill_beside_an_argument_of_any_extent() {
    for (input, size, slot) in [
        (i64::MAX - 3, 8, -8),
        // Reaches the first byte of the slot, half the address space further.
        (i64::MAX - 3, i64::MAX as u64 - 2, -8),
        (0, u64::MAX, -8),
        (8, 0, 0),
        (0, 8, i64::MAX - 3),
    ] {
        let mut ir = function(
            input,
            vec![
                Stmt::store(address(slot), Expr::reg(0, 64), 8),
                Stmt::ret(load(slot)),
            ],
        );
        ir.declaration.stack_params[0].size = size;
        let expected = outcome(&ir, slot);
        fold_saved_parameters(&mut ir);
        assert_eq!(outcome(&ir, slot), expected, "{slot}");
        let (last, before) = ir.code.blocks[0].stmts.split_last().unwrap();
        assert_eq!(last, &Stmt::ret(Expr::reg(0, 64)), "{slot}");
        // The caller may read what lies above the stack pointer it calls with.
        assert_eq!(before.len(), usize::from(slot >= 0), "{slot}");
    }
}

/// A reload of a parameter's spill after a call that clobbers its register
/// reads the parameter, which the call then leaves unchanged.
#[test]
fn a_parameter_folded_across_a_call_is_kept_by_the_call() {
    let isa = Isa::Arm32;
    let sp = stack_pointer(isa);
    let above = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let slot = above(8);
    let mut ir = FunctionIr::single_block(
        isa,
        vec![
            Stmt::assign(
                RegRef {
                    index: sp,
                    width: 64,
                },
                above(-16),
            ),
            Stmt::store(slot.clone(), Expr::reg(0, 32), 4),
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(0x100),
                    args: Some(Vec::new()),
                    floats_named: true,
                    ..Call::new(vlk_types::types::CallKind::Invoke, Convention::Aapcs32)
                }),
            },
            Stmt::ret(Expr::Load {
                addr: Box::new(slot),
                width: 4,
                signed: false,
            }),
        ],
    );
    ir.declaration.params.push(Param {
        index: 0,
        name: "value".into(),
        ty: CType::int(4, false),
    });
    fold_saved_parameters(&mut ir);
    // The call may change r0, so the reload reads a variable set from r0 on
    // entry, and the call keeps the registers its convention lets it change.
    let [
        Stmt {
            kind: StmtKind::Assign {
                dest, value: entry, ..
            },
            ..
        },
        _,
        Stmt {
            kind: StmtKind::Call(Call { clobbers: None, .. }),
            ..
        },
        Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        },
    ] = ir.code.blocks[0].stmts.as_slice()
    else {
        panic!("{}", ir.render());
    };
    assert!(
        dest.index >= VARIABLE_BASE && dest.width == 64,
        "{}",
        ir.render()
    );
    assert_eq!(entry, &Expr::reg(0, 64), "{}", ir.render());
    assert_eq!(value, &Expr::reg(dest.index, 32), "{}", ir.render());
}

#[test]
fn a_parameter_no_call_changes_is_read_in_its_register() {
    let isa = Isa::Arm32;
    let sp = stack_pointer(isa);
    let slot = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number((-8i64) as u64));
    let mut ir = FunctionIr::single_block(
        isa,
        vec![
            Stmt::store(slot.clone(), Expr::reg(0, 32), 4),
            Stmt::ret(Expr::Load {
                addr: Box::new(slot),
                width: 4,
                signed: false,
            }),
        ],
    );
    ir.declaration.params.push(Param {
        index: 0,
        name: "value".into(),
        ty: CType::int(4, false),
    });
    fold_saved_parameters(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts, [Stmt::ret(Expr::reg(0, 32),)]);
}

#[test]
fn a_copy_of_a_parameter_read_after_a_call_reads_its_entry_variable() {
    let isa = Isa::Arm32;
    let copy = VARIABLE_BASE + 4;
    let mut ir = FunctionIr::single_block(
        isa,
        vec![
            Stmt::assign(
                RegRef {
                    index: copy,
                    width: 32,
                },
                Expr::reg(0, 32),
            ),
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(0x100),
                    args: Some(Vec::new()),
                    floats_named: true,
                    ..Call::new(vlk_types::types::CallKind::Invoke, Convention::Aapcs32)
                }),
            },
            Stmt::ret(Expr::reg(copy, 32)),
        ],
    );
    ir.declaration.params.push(Param {
        index: 0,
        name: "value".into(),
        ty: CType::int(4, false),
    });
    // A copy of another type stays a variable of its own.
    ir.types.value_types.insert(copy, CType::int(4, true));
    fold_saved_parameters(&mut ir);
    // The copy reads a variable set from r0 on entry, which the call cannot
    // change, so it is read where it is used.
    let [
        Stmt {
            kind: StmtKind::Assign {
                dest, value: entry, ..
            },
            ..
        },
        Stmt {
            kind: StmtKind::Call(_),
            ..
        },
        Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        },
    ] = ir.code.blocks[0].stmts.as_slice()
    else {
        panic!("{}", ir.render());
    };
    assert_eq!(entry, &Expr::reg(0, 64), "{}", ir.render());
    assert_eq!(value, &Expr::reg(dest.index, 32), "{}", ir.render());
    assert_eq!(
        parameter_variables(&ir).get(&dest.index),
        Some(&0),
        "{}",
        ir.render()
    );
}

#[test]
fn a_second_fold_keeps_the_entry_variable_set_from_the_register() {
    let isa = Isa::Arm32;
    let sp = stack_pointer(isa);
    let slot = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number((-8i64) as u64));
    let copy = VARIABLE_BASE + 4;
    let mut ir = FunctionIr::single_block(
        isa,
        vec![
            Stmt::store(slot.clone(), Expr::reg(0, 32), 4),
            Stmt::assign(
                RegRef {
                    index: copy,
                    width: 32,
                },
                Expr::reg(0, 32),
            ),
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(0x100),
                    args: Some(Vec::new()),
                    floats_named: true,
                    ..Call::new(vlk_types::types::CallKind::Invoke, Convention::Aapcs32)
                }),
            },
            Stmt::ret(Expr::bin(
                BinOp::Add,
                Expr::Load {
                    addr: Box::new(slot),
                    width: 4,
                    signed: false,
                },
                Expr::reg(copy, 32),
            )),
        ],
    );
    ir.declaration.params.push(Param {
        index: 0,
        name: "value".into(),
        ty: CType::int(4, false),
    });
    ir.types.value_types.insert(copy, CType::int(4, true));
    fold_saved_parameters(&mut ir);
    let candidate = integer_copy_candidate(&ir).unwrap_or(ir);
    let Some(Stmt {
        kind: StmtKind::Assign { dest, value, .. },
        ..
    }) = candidate.code.blocks[0].stmts.first()
    else {
        panic!("{}", candidate.render());
    };
    assert_eq!(value, &Expr::reg(0, 64), "{}", candidate.render());
    assert_eq!(
        parameter_variables(&candidate).get(&dest.index),
        Some(&0),
        "{}",
        candidate.render()
    );
}

/// A narrow parameter's copy, zero-extended and spilled whole, reads back as
/// the parameter's 32 bits, not its whole register.
#[test]
fn a_wide_spill_of_a_narrow_parameter_copy_reads_its_32_bits() {
    let isa = Isa::X86_64;
    let sp = stack_pointer(isa);
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let copy = VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        isa,
        vec![
            Stmt::store(slot(-12), Expr::reg(7, 32), 4),
            Stmt::assign(
                RegRef {
                    index: copy,
                    width: 64,
                },
                Expr::Load {
                    addr: Box::new(slot(-12)),
                    width: 4,
                    signed: false,
                },
            ),
            Stmt::store(slot(-24), Expr::reg(copy, 64), 8),
            Stmt::ret(Expr::Load {
                addr: Box::new(slot(-24)),
                width: 8,
                signed: false,
            }),
        ],
    );
    ir.declaration.params.push(Param {
        index: 7,
        name: "value".into(),
        ty: CType::int(4, false),
    });
    fold_saved_parameters(&mut ir);
    assert_eq!(
        ir.code.blocks[0].stmts.last(),
        Some(&Stmt::ret(Expr::reg(7, 32),)),
        "{}",
        ir.render()
    );
}

#[test]
fn a_narrow_parameter_copy_in_wider_arithmetic_keeps_its_width() {
    let isa = Isa::X86_64;
    let copy = VARIABLE_BASE;
    let original = FunctionIr::single_block(
        isa,
        vec![
            Stmt::assign(
                RegRef {
                    index: copy,
                    width: 64,
                },
                Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::number(0xffff_ffff)),
            ),
            Stmt::ret(Expr::bin(
                BinOp::Shr,
                Expr::bin(BinOp::Add, Expr::reg(copy, 64), Expr::number(u64::MAX)),
                Expr::number(32),
            )),
        ],
    );
    let mut ir = original.clone();
    ir.declaration.params.push(Param {
        index: 7,
        name: "value".into(),
        ty: CType::int(4, false),
    });
    fold_saved_parameters(&mut ir);
    let returned = |ir: &FunctionIr| {
        eval::run(
            ir,
            &eval::Setup {
                seed: 0,
                convention: eval::Convention {
                    arguments: &[7],
                    clobbered: &[],
                },
                registers: &[(7, 0)],
                memory: &[],
                step_limit: 100,
            },
        )
    };
    assert_eq!(returned(&ir), returned(&original), "{}", ir.render());
}

const PASSED: u16 = vlk_arch::arch::x86::XMM0 + 2;

/// `f(register); return value;`, the call returning in `outputs`.
fn passed_on(outputs: Vec<CallOutput>, value: Expr) -> FunctionIr {
    let call = Stmt {
        at: Some(0),
        kind: StmtKind::Call(Call {
            target: Some(0x2000),
            args: Some(vec![Expr::reg(PASSED, 64)]),
            floats_named: true,
            outputs,
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
        }),
    };
    FunctionIr::single_block(
        Isa::X86_64,
        vec![
            call,
            Stmt {
                at: Some(4),
                kind: StmtKind::Ret {
                    instruction: None,
                    value,
                },
            },
        ],
    )
}

#[test]
fn a_register_a_call_may_change_holds_its_parameter_until_it_is_read_again() {
    let replaced = |outputs, value| {
        super::replaced(&passed_on(outputs, value), &[PASSED].into_iter().collect())
            .contains(&PASSED)
    };
    let output = CallOutput {
        register: PASSED,
        dest: RegRef {
            index: PASSED,
            width: 64,
        },
    };
    assert!(!replaced(Vec::new(), Expr::number(0)));
    assert!(replaced(Vec::new(), Expr::reg(PASSED, 64)));
    assert!(replaced(vec![output], Expr::number(0)));
}

#[test]
fn a_call_in_a_loop_replaces_a_parameter_the_next_turn_passes_again() {
    let mut ir = passed_on(Vec::new(), Expr::number(0));
    let entry = ir.code.blocks[0].start;
    let after = ir.code.blocks[0].stmts.split_off(1);
    ir.code.blocks[0].stmts.push(Stmt::brif(
        vlk_ir::ir::Cond::Ne,
        Expr::reg(0, 64),
        Expr::number(0),
        entry,
    ));
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: entry + 0x10,
        stmts: after,
    });
    let parameters = [PASSED].into_iter().collect();
    assert!(super::replaced(&ir, &parameters).contains(&PASSED));
}

#[test]
fn a_parameter_reloaded_in_a_loop_is_read_through_its_entry_variable_there() {
    let isa = Isa::X86_64;
    let sp = stack_pointer(isa);
    let above = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let low = Expr::bin(BinOp::And, Expr::reg(PASSED, 64), Expr::number(0xffff_ffff));
    let block = |start, stmts| vlk_ir::ir::Block { start, stmts };
    let mut ir = FunctionIr::single_block(isa, Vec::new());
    ir.code.blocks = vec![
        block(
            0,
            vec![
                Stmt::assign(RegRef::new(sp, 64), above(-24)),
                Stmt::store(above(8), Expr::reg(PASSED, 32), 4),
            ],
        ),
        block(
            0x10,
            vec![
                Stmt::from(StmtKind::Call(Call {
                    target: Some(0x100),
                    args: Some(vec![low]),
                    floats_named: true,
                    ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
                })),
                Stmt::assign(RegRef::new(PASSED, 64), Expr::load(above(8), 4)),
                Stmt::brif(
                    vlk_ir::ir::Cond::Ne,
                    Expr::load(Expr::number(0x4000), 8),
                    Expr::number(0),
                    0x10,
                ),
            ],
        ),
        block(0x20, vec![Stmt::ret(Expr::number(0))]),
    ];
    ir.declaration.params.push(Param {
        index: PASSED,
        name: "value".into(),
        ty: CType::U32,
    });
    fold_saved_parameters(&mut ir);
    let holder = parameter_variables(&ir)
        .into_iter()
        .find_map(|(variable, param)| (param == PASSED).then_some(variable))
        .unwrap_or_else(|| panic!("{}", ir.render()));
    // The register holds the whole parameter on the first turn and its low word on the
    // next, and nothing on the way back after the call.
    assert_eq!(
        ir.code.blocks[1].stmts[0]
            .call()
            .and_then(|call| call.args.clone()),
        Some(vec![Expr::bin(
            BinOp::And,
            Expr::reg(holder, 64),
            Expr::number(0xffff_ffff)
        )]),
        "{}",
        ir.render()
    );
}
