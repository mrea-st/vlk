use super::*;
use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::RegRef;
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
                        Stmt::Store {
                            addr: Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(offset)),
                            value: Expr::reg(0, 64),
                            width,
                            at: None,
                        },
                        Stmt::Ret {
                            value: Expr::Const(0),
                            at: None,
                        },
                    ],
                );
                before.params.push(Param {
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
        vec![Stmt::Call {
            kind: vlk_types::types::CallKind::Invoke,
            target: Some(0x1000),
            through: None,
            convention: Convention::GoAmd64,
            args: Some(Vec::new()),
            floats_named: false,
            outputs: vec![vlk_ir::ir::CallOutput {
                register: 3,
                dest: RegRef {
                    index: 3,
                    width: 64,
                },
            }],
            clobbers: None,
            via: None,
            pushed_args: 0,
            stack_depth: 0,
            argument_bytes: None,
            at: None,
        }],
    );
    ir.params.push(Param {
        index: 3,
        name: "input".into(),
        ty: CType::U64,
    });
    ir.blocks.push(vlk_ir::ir::Block {
        start: 1,
        stmts: vec![Stmt::Ret {
            value: Expr::reg(3, 64),
            at: None,
        }],
    });
    drop_unused_parameter_outputs(&mut ir);
    assert_eq!(ir.blocks[0].stmts[0].call_outputs().len(), 1);
    ir.blocks[1].stmts[0] = Stmt::Ret {
        value: Expr::Const(0),
        at: None,
    };
    drop_unused_parameter_outputs(&mut ir);
    assert!(ir.blocks[0].stmts[0].call_outputs().is_empty());
}

fn address(offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::Const(offset as u64))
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
    ir.convention = Convention::Aapcs64;
    ir.params = [0, 1]
        .into_iter()
        .map(|index| Param {
            index,
            name: format!("a{index}"),
            ty: CType::U64,
        })
        .collect();
    ir.stack_params = vec![StackParam {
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
                Stmt::Assign {
                    dest: RegRef {
                        index: VARIABLE_BASE,
                        width: 64,
                    },
                    value: load(slot),
                    at: None,
                },
                Stmt::Store {
                    addr: address(slot),
                    value: Expr::reg(0, 64),
                    width: 8,
                    at: None,
                },
                Stmt::Store {
                    addr: Expr::Const(0x1000),
                    value: load(slot),
                    width: 8,
                    at: None,
                },
                Stmt::Ret {
                    value: Expr::reg(VARIABLE_BASE, 64),
                    at: None,
                },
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
                Stmt::Store {
                    addr: address(slot),
                    value: Expr::reg(0, 64),
                    width: 8,
                    at: None,
                },
                Stmt::Ret {
                    value: load(slot),
                    at: None,
                },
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
                ir.blocks[0].stmts.first(),
                Some(Stmt::Store { .. })
            ));
            continue;
        }
        assert!(matches!(
            ir.blocks[0].stmts.as_slice(),
            [Stmt::Ret {
                value: Expr::Reg {
                    index: 0,
                    width: 64
                },
                ..
            }]
        ));
    }
}

#[test]
fn overlapping_incoming_accesses_still_invalidate_adjacent_spills() {
    let mut ir = function(
        8,
        vec![
            Stmt::Store {
                addr: address(0),
                value: Expr::reg(0, 64),
                width: 8,
                at: None,
            },
            Stmt::Store {
                addr: address(4),
                value: Expr::reg(1, 64),
                width: 8,
                at: None,
            },
            Stmt::Ret {
                value: load(0),
                at: None,
            },
        ],
    );
    let expected = eval::Outcome::Return {
        value: (NEW & 0xffff_ffff) | ((OTHER & 0xffff_ffff) << 32),
        calls: Vec::new(),
        memory: Default::default(),
    };
    assert_eq!(outcome(&ir, 0), expected);
    fold_saved_parameters(&mut ir);
    assert_eq!(outcome(&ir, 0), expected);
}

#[test]
fn unbounded_storage_does_not_become_a_spill_alias() {
    for (input, size, slot) in [
        (i64::MAX - 3, 8, -8),
        (0, u64::MAX, -8),
        (8, 0, 0),
        (0, 8, i64::MAX - 3),
    ] {
        let mut ir = function(
            input,
            vec![
                Stmt::Store {
                    addr: address(slot),
                    value: Expr::reg(0, 64),
                    width: 8,
                    at: None,
                },
                Stmt::Ret {
                    value: load(slot),
                    at: None,
                },
            ],
        );
        ir.stack_params[0].size = size;
        let before = format!("{ir:?}");
        fold_saved_parameters(&mut ir);
        assert_eq!(format!("{ir:?}"), before);
    }
}

/// A reload of a parameter's spill after a call that clobbers its register
/// reads the parameter, which the call then leaves unchanged.
#[test]
fn a_parameter_folded_across_a_call_is_kept_by_the_call() {
    let isa = Isa::Arm32;
    let sp = stack_pointer(isa);
    let slot = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const((-8i64) as u64));
    let mut ir = FunctionIr::single_block(
        isa,
        vec![
            Stmt::Store {
                addr: slot.clone(),
                value: Expr::reg(0, 32),
                width: 4,
                at: None,
            },
            Stmt::Call {
                at: None,
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x100),
                through: None,
                convention: Convention::Aapcs32,
                args: Some(Vec::new()),
                floats_named: true,
                outputs: Vec::new(),
                clobbers: None,
                via: None,
                pushed_args: 0,
                stack_depth: 0,
                argument_bytes: None,
            },
            Stmt::Ret {
                value: Expr::Load {
                    addr: Box::new(slot),
                    width: 4,
                    signed: false,
                },
                at: None,
            },
        ],
    );
    ir.params.push(Param {
        index: 0,
        name: "value".into(),
        ty: CType::int(4, false),
    });
    fold_saved_parameters(&mut ir);
    // The call may change r0, so the reload reads a variable set from r0 on
    // entry, and the call keeps the registers its convention lets it change.
    let [
        Stmt::Assign {
            dest, value: entry, ..
        },
        Stmt::Call { clobbers: None, .. },
        Stmt::Ret { value, .. },
    ] = ir.blocks[0].stmts.as_slice()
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
    let slot = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const((-8i64) as u64));
    let mut ir = FunctionIr::single_block(
        isa,
        vec![
            Stmt::Store {
                addr: slot.clone(),
                value: Expr::reg(0, 32),
                width: 4,
                at: None,
            },
            Stmt::Ret {
                value: Expr::Load {
                    addr: Box::new(slot),
                    width: 4,
                    signed: false,
                },
                at: None,
            },
        ],
    );
    ir.params.push(Param {
        index: 0,
        name: "value".into(),
        ty: CType::int(4, false),
    });
    fold_saved_parameters(&mut ir);
    assert_eq!(
        ir.blocks[0].stmts,
        [Stmt::Ret {
            value: Expr::reg(0, 32),
            at: None,
        }]
    );
}

#[test]
fn a_copy_of_a_parameter_read_after_a_call_reads_its_entry_variable() {
    let isa = Isa::Arm32;
    let copy = VARIABLE_BASE + 4;
    let mut ir = FunctionIr::single_block(
        isa,
        vec![
            Stmt::Assign {
                dest: RegRef {
                    index: copy,
                    width: 32,
                },
                value: Expr::reg(0, 32),
                at: None,
            },
            Stmt::Call {
                at: None,
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x100),
                through: None,
                convention: Convention::Aapcs32,
                args: Some(Vec::new()),
                floats_named: true,
                outputs: Vec::new(),
                clobbers: None,
                via: None,
                pushed_args: 0,
                stack_depth: 0,
                argument_bytes: None,
            },
            Stmt::Ret {
                value: Expr::reg(copy, 32),
                at: None,
            },
        ],
    );
    ir.params.push(Param {
        index: 0,
        name: "value".into(),
        ty: CType::int(4, false),
    });
    // A copy of another type stays a variable of its own.
    ir.value_types.insert(copy, CType::int(4, true));
    fold_saved_parameters(&mut ir);
    // The copy reads a variable set from r0 on entry, which the call cannot
    // change, so it is read where it is used.
    let [
        Stmt::Assign {
            dest, value: entry, ..
        },
        Stmt::Call { .. },
        Stmt::Ret { value, .. },
    ] = ir.blocks[0].stmts.as_slice()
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
    let slot = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const((-8i64) as u64));
    let copy = VARIABLE_BASE + 4;
    let mut ir = FunctionIr::single_block(
        isa,
        vec![
            Stmt::Store {
                addr: slot.clone(),
                value: Expr::reg(0, 32),
                width: 4,
                at: None,
            },
            Stmt::Assign {
                dest: RegRef {
                    index: copy,
                    width: 32,
                },
                value: Expr::reg(0, 32),
                at: None,
            },
            Stmt::Call {
                at: None,
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x100),
                through: None,
                convention: Convention::Aapcs32,
                args: Some(Vec::new()),
                floats_named: true,
                outputs: Vec::new(),
                clobbers: None,
                via: None,
                pushed_args: 0,
                stack_depth: 0,
                argument_bytes: None,
            },
            Stmt::Ret {
                value: Expr::bin(
                    BinOp::Add,
                    Expr::Load {
                        addr: Box::new(slot),
                        width: 4,
                        signed: false,
                    },
                    Expr::reg(copy, 32),
                ),
                at: None,
            },
        ],
    );
    ir.params.push(Param {
        index: 0,
        name: "value".into(),
        ty: CType::int(4, false),
    });
    ir.value_types.insert(copy, CType::int(4, true));
    fold_saved_parameters(&mut ir);
    let candidate = integer_copy_candidate(&ir).unwrap_or(ir);
    let Some(Stmt::Assign { dest, value, .. }) = candidate.blocks[0].stmts.first() else {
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
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(offset as u64));
    let copy = VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        isa,
        vec![
            Stmt::Store {
                addr: slot(-12),
                value: Expr::reg(7, 32),
                width: 4,
                at: None,
            },
            Stmt::Assign {
                dest: RegRef {
                    index: copy,
                    width: 64,
                },
                value: Expr::Load {
                    addr: Box::new(slot(-12)),
                    width: 4,
                    signed: false,
                },
                at: None,
            },
            Stmt::Store {
                addr: slot(-24),
                value: Expr::reg(copy, 64),
                width: 8,
                at: None,
            },
            Stmt::Ret {
                value: Expr::Load {
                    addr: Box::new(slot(-24)),
                    width: 8,
                    signed: false,
                },
                at: None,
            },
        ],
    );
    ir.params.push(Param {
        index: 7,
        name: "value".into(),
        ty: CType::int(4, false),
    });
    fold_saved_parameters(&mut ir);
    assert_eq!(
        ir.blocks[0].stmts.last(),
        Some(&Stmt::Ret {
            value: Expr::reg(7, 32),
            at: None,
        }),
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
            Stmt::Assign {
                dest: RegRef {
                    index: copy,
                    width: 64,
                },
                value: Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::Const(0xffff_ffff)),
                at: None,
            },
            Stmt::Ret {
                value: Expr::bin(
                    BinOp::Shr,
                    Expr::bin(BinOp::Add, Expr::reg(copy, 64), Expr::Const(u64::MAX)),
                    Expr::Const(32),
                ),
                at: None,
            },
        ],
    );
    let mut ir = original.clone();
    ir.params.push(Param {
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
