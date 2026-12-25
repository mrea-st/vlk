use super::{coalesce_copies, coalesce_render_copies};
use crate::testing::assign;
use std::collections::BTreeMap;
use vlk_base::target::Isa;
use vlk_ir::ir::{
    BinOp, Block, Call, Cond, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE,
};
use vlk_types::types::CType;

/// v1 = load; v4 = v1; loop: { v4 = v4 >> 4; v5 = v1 & 0xf; v1 = v4;
/// if (v4 != 0) loop } return v5.
fn shifting_loop() -> FunctionIr {
    let (v1, v4, v5) = (VARIABLE_BASE, VARIABLE_BASE + 3, VARIABLE_BASE + 4);
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(
                v1,
                Expr::Load {
                    addr: Box::new(Expr::reg(7, 64)),
                    width: 4,
                    signed: false,
                },
            ),
            assign(v4, Expr::reg(v1, 64)),
        ],
    );
    ir.code.blocks.push(Block {
        start: 0x10,
        stmts: vec![
            assign(
                v4,
                Expr::bin(BinOp::Shr, Expr::reg(v4, 64), Expr::number(4)),
            ),
            assign(
                v5,
                Expr::bin(BinOp::And, Expr::reg(v1, 64), Expr::number(0xf)),
            ),
            assign(v1, Expr::reg(v4, 64)),
            Stmt::brif(Cond::Ne, Expr::reg(v4, 64), Expr::number(0), 0x10),
        ],
    });
    ir.code.blocks.push(Block {
        start: 0x20,
        stmts: vec![Stmt::ret(Expr::reg(v5, 64))],
    });
    ir
}

#[test]
fn a_loop_value_and_its_next_one_become_one_variable() {
    let before = shifting_loop();
    let mut ir = before.clone();
    coalesce_copies(&mut ir);
    let text = ir.render();
    let copies = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Assign {
                    value: Expr::Reg { .. },
                    ..
                }
            )
        })
        .count();
    assert_eq!(copies, 0, "{text}");
    for word in [0, 0xf, 0x1234_5678, 0xffff_ffff] {
        let run = |ir: &FunctionIr| {
            vlk_eval::eval::run(
                ir,
                &vlk_eval::eval::Setup {
                    seed: 0,
                    convention: vlk_eval::eval::Convention {
                        arguments: &[],
                        clobbered: &[],
                    },
                    registers: &[(7, 0x3000_0000_2000)],
                    memory: &[(0x3000_0000_2000, word)],
                    step_limit: 256,
                },
            )
        };
        assert_eq!(run(&ir), run(&before), "{word:#x}: {text}");
    }
}

#[test]
fn renderer_copy_coalescing_preserves_the_returned_value_smt() {
    if !vlk_smt::smt::Proofs::available() {
        return;
    }
    let (source, copy, next, last, result) = (
        VARIABLE_BASE,
        VARIABLE_BASE + 1,
        VARIABLE_BASE + 2,
        VARIABLE_BASE + 3,
        VARIABLE_BASE + 4,
    );
    let before = [
        assign(source, Expr::reg(7, 64)),
        assign(copy, Expr::reg(source, 64)),
        assign(next, Expr::reg(copy, 64)),
        assign(last, Expr::reg(next, 64)),
        assign(
            result,
            Expr::bin(BinOp::Add, Expr::reg(last, 64), Expr::number(0x101)),
        ),
        Stmt::ret(Expr::reg(result, 64)),
    ];
    let mut after = FunctionIr::single_block(Isa::X86_64, before.to_vec());
    let types = BTreeMap::from([
        (source, CType::U64),
        (copy, CType::U64),
        (next, CType::U64),
        (last, CType::U64),
        (result, CType::U64),
    ]);
    let Some(removable) = coalesce_render_copies(&mut after, &types) else {
        panic!("the copy must be a renderer candidate");
    };
    assert!(
        removable[0].iter().any(|remove| *remove),
        "the copies must be coalesced"
    );
    let after = after.code.blocks[0]
        .stmts
        .iter()
        .zip(&removable[0])
        .filter_map(|(stmt, remove)| (!remove).then_some(stmt.clone()))
        .collect::<Vec<_>>();
    let mut proofs = vlk_smt::smt::Proofs::default();
    proofs.program("renderer copy coalescing".to_owned(), &before, &after);
    for bits in [8, 16, 32, 64] {
        let mask = if bits == 64 {
            u64::MAX
        } else {
            (1u64 << bits) - 1
        };
        let before = [
            assign(source, Expr::reg(7, bits)),
            assign(
                copy,
                Expr::bin(BinOp::And, Expr::reg(source, 64), Expr::number(mask)),
            ),
            assign(next, Expr::reg(copy, 64)),
            assign(last, Expr::reg(next, 64)),
            assign(
                result,
                Expr::bin(BinOp::Add, Expr::reg(last, 64), Expr::number(0x101)),
            ),
            Stmt::ret(Expr::reg(result, 64)),
        ];
        let mut after = FunctionIr::single_block(Isa::X86_64, before.to_vec());
        let types = BTreeMap::from([
            (source, CType::U64),
            (copy, CType::U64),
            (next, CType::U64),
            (last, CType::U64),
            (result, CType::U64),
        ]);
        let Some(removable) = coalesce_render_copies(&mut after, &types) else {
            panic!("the masked copies must be renderer candidates");
        };
        assert!(
            removable[0].iter().any(|remove| *remove),
            "the masked copies must be coalesced at {bits} bits"
        );
        let after = after.code.blocks[0]
            .stmts
            .iter()
            .zip(&removable[0])
            .filter_map(|(stmt, remove)| (!remove).then_some(stmt.clone()))
            .collect::<Vec<_>>();
        proofs.program(
            format!("renderer masked copy coalescing at {bits} bits"),
            &before,
            &after,
        );
    }
    proofs.check();
}

#[test]
fn values_a_register_held_one_after_another_become_one_variable() {
    // v1 = a0 + 1; v2 = v1 * 2; v3 = a1 + 3; return v2 + v3, with v1 and
    // v3 from one register: v1 is dead before v3 is set.
    let (v1, v2, v3) = (VARIABLE_BASE, VARIABLE_BASE + 1, VARIABLE_BASE + 2);
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(v1, Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(1))),
            assign(
                v2,
                Expr::bin(BinOp::Mul, Expr::reg(v1, 64), Expr::number(2)),
            ),
            assign(v3, Expr::bin(BinOp::Add, Expr::reg(6, 64), Expr::number(3))),
            Stmt::ret(Expr::bin(BinOp::Add, Expr::reg(v2, 64), Expr::reg(v3, 64))),
        ],
    );
    ir.code.variable_registers = [(v1, 0), (v2, 1), (v3, 0)].into_iter().collect();
    let mut addressed = ir.clone();
    coalesce_copies(&mut ir);
    let written: Vec<u16> = ir.code.blocks[0]
        .stmts
        .iter()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, .. } => Some(dest.index),
            _ => None,
        })
        .collect();
    assert_eq!(written, [v1, v2, v1], "{}", ir.render());
    addressed.code.blocks[0].stmts[3] = Stmt::ret(Expr::Load {
        addr: Box::new(Expr::reg(v3, 64)),
        width: 8,
        signed: false,
    });
    coalesce_copies(&mut addressed);
    assert!(
        matches!(&addressed.code.blocks[0].stmts[2].kind, StmtKind::Assign { dest, .. } if dest.index == v3),
        "{}",
        addressed.render()
    );
}

#[test]
fn a_joined_variable_keeps_only_a_type_that_holds_the_values_of_all() {
    // v1 = a0 & 0xffff; if (a1 != 0) v2 = v1; else v2 = a2 & high; return v2.
    let (v1, v2) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let masked =
        |register, mask| Expr::bin(BinOp::And, Expr::reg(register, 64), Expr::number(mask));
    let (short, word) = (CType::int(2, false), CType::int(4, false));
    let jump = Stmt {
        at: None,
        kind: StmtKind::Br { target: 0x30 },
    };
    for (high, given, kept) in [
        (0xffff_ffff, vec![(v1, short.clone())], None),
        (
            0xffff_ffff,
            vec![(v1, short.clone()), (v2, word.clone())],
            None,
        ),
        (0xff, vec![(v1, short.clone())], Some(short)),
        (0xffff_ffff, vec![(v1, word.clone())], Some(word)),
    ] {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                assign(v1, masked(7, 0xffff)),
                Stmt::brif(Cond::Eq, Expr::reg(6, 64), Expr::number(0), 0x20),
            ],
        );
        for (start, stmts) in [
            (0x10, vec![assign(v2, Expr::reg(v1, 64)), jump.clone()]),
            (0x20, vec![assign(v2, masked(2, high))]),
            (0x30, vec![Stmt::ret(Expr::reg(v2, 64))]),
        ] {
            ir.code.blocks.push(Block { start, stmts });
        }
        ir.types.value_types = given.into_iter().collect();
        coalesce_copies(&mut ir);
        assert!(
            matches!(&ir.code.blocks[2].stmts[0].kind, StmtKind::Assign { dest, .. } if dest.index == v1),
            "{}",
            ir.render()
        );
        assert_eq!(
            ir.types.value_types.get(&v1),
            kept.as_ref(),
            "{}",
            ir.render()
        );
    }
}

#[test]
fn a_register_reused_for_a_pointer_copy_keeps_the_values_apart() {
    // v1 = a0 + 1; v2 = v1 * 2; v3 = a1 + 3; v4 = v3; return *v4 + v2,
    // with v1 and v3 from one register: v3 moves on to an address, so
    // the integer before it in the register stays its own variable.
    let (v1, v2, v3, v4) = (
        VARIABLE_BASE,
        VARIABLE_BASE + 1,
        VARIABLE_BASE + 2,
        VARIABLE_BASE + 3,
    );
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(v1, Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(1))),
            assign(
                v2,
                Expr::bin(BinOp::Mul, Expr::reg(v1, 64), Expr::number(2)),
            ),
            assign(v3, Expr::bin(BinOp::Add, Expr::reg(6, 64), Expr::number(3))),
            assign(v4, Expr::reg(v3, 64)),
            Stmt::ret(Expr::bin(
                BinOp::Add,
                Expr::Load {
                    addr: Box::new(Expr::reg(v4, 64)),
                    width: 8,
                    signed: false,
                },
                Expr::reg(v2, 64),
            )),
        ],
    );
    ir.code.variable_registers = [(v1, 0), (v2, 1), (v3, 0), (v4, 2)].into_iter().collect();
    coalesce_copies(&mut ir);
    let written: Vec<u16> = ir.code.blocks[0]
        .stmts
        .iter()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, .. } => Some(dest.index),
            _ => None,
        })
        .collect();
    assert_eq!(written, [v1, v2, v3], "{}", ir.render());
}
#[test]
fn coalesces_every_call_output_without_renaming_physical_sources() {
    let output_registers = [32, 34, 36, 38];
    let mut outputs = vlk_ir::ir::fallback_call_outputs(
        vlk_types::types::Convention::Aapcs64,
        vlk_base::target::Isa::AArch64,
        None,
    );
    outputs.retain(|output| matches!(output.register, 32 | 34));
    outputs.extend([36, 38].into_iter().map(|register| vlk_ir::ir::CallOutput {
        register,
        dest: RegRef {
            index: register,
            width: 64,
        },
    }));
    for (index, output) in outputs.iter_mut().enumerate() {
        output.dest.index = VARIABLE_BASE + 4 + index as u16;
    }
    let mut stmts = vec![Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x1000),
            args: Some(Vec::new()),
            floats_named: true,
            outputs,
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        }),
    }];
    for index in 0..4u16 {
        stmts.push(Stmt::assign(
            RegRef {
                index: VARIABLE_BASE + index,
                width: 64,
            },
            Expr::reg(VARIABLE_BASE + 4 + index, 64),
        ));
    }
    for index in 0..4u16 {
        stmts.push(Stmt::store(
            Expr::number(0x1000 + u64::from(index) * 8),
            Expr::reg(VARIABLE_BASE + index, 64),
            8,
        ));
    }
    stmts.push(Stmt::ret(Expr::number(0)));
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    let before = ir.clone();
    coalesce_copies(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts.len(), 6, "{}", ir.render());
    assert_eq!(
        ir.code.blocks[0].stmts[0]
            .call_outputs()
            .iter()
            .map(|output| output.register)
            .collect::<Vec<_>>(),
        output_registers
    );
    assert_eq!(
        ir.code.blocks[0].stmts[0]
            .call_outputs()
            .iter()
            .map(|output| output.dest.index)
            .collect::<Vec<_>>(),
        [
            VARIABLE_BASE,
            VARIABLE_BASE + 1,
            VARIABLE_BASE + 2,
            VARIABLE_BASE + 3
        ]
    );
    for seed in [0, 1, 0x1234_5678] {
        let setup = vlk_eval::eval::Setup {
            seed,
            convention: vlk_eval::eval::Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers: &[],
            memory: &[],
            step_limit: 64,
        };
        let expected = vlk_eval::eval::run(&before, &setup);
        assert!(
            matches!(&expected, vlk_eval::eval::Outcome::Return { memory, .. } if memory.len() == 32)
        );
        assert_eq!(vlk_eval::eval::run(&ir, &setup), expected);
    }
}

#[test]
fn a_loaded_definition_stays_before_what_may_write_memory() {
    let (v1, v4) = (VARIABLE_BASE, VARIABLE_BASE + 3);
    let load = Expr::Load {
        addr: Box::new(Expr::reg(7, 64)),
        width: 8,
        signed: false,
    };
    let same_value = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Assign {
            dest,
            value: Expr::Reg { index, .. },
            ..
        } => Some((dest.index, *index)),
        _ => None,
    };
    let moves = super::Moves::of(&FunctionIr::single_block(Isa::AArch64, Vec::new()));
    let writers = [
        Stmt::machine(
            vlk_ir::ir::MachineInstruction::ArmCacheZero,
            vec![Expr::reg(7, 64)],
            vec![],
        ),
        Stmt {
            at: None,
            kind: StmtKind::Unsupported {
                text: "unknown".into(),
                writes: Some(Vec::new()),
            },
        },
    ];
    for writer in writers.clone() {
        let mut stmts = vec![
            assign(v4, load.clone()),
            writer.clone(),
            assign(v1, Expr::reg(v4, 64)),
        ];
        let before = stmts.clone();
        super::sink_copied_definitions(&mut stmts, &same_value, &moves, &|_| false);
        assert_eq!(stmts, before, "{writer:?}");
    }
    let mut stmts = vec![
        assign(v4, Expr::reg(7, 64)),
        writers[0].clone(),
        assign(v1, Expr::reg(v4, 64)),
    ];
    super::sink_copied_definitions(&mut stmts, &same_value, &moves, &|_| false);
    assert_eq!(stmts[0], writers[0]);
}

#[test]
fn a_mask_of_a_wide_machine_result_is_no_copy() {
    // if (x7 == 0) v0 = rdtsc(); else v0 = 1; v1 = v0 & 0xffffffff; return v1;
    let (v0, v1) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
    ir.code.blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt::brif(
                Cond::Eq,
                Expr::reg(7, 64),
                Expr::number(0),
                0x20,
            )],
        },
        Block {
            start: 0x10,
            stmts: vec![assign(v0, Expr::number(1)), Stmt::branch(0x30)],
        },
        Block {
            start: 0x20,
            stmts: vec![Stmt::machine(
                vlk_ir::ir::MachineInstruction::Rdtsc,
                Vec::new(),
                vec![RegRef {
                    index: v0,
                    width: 64,
                }],
            )],
        },
        Block {
            start: 0x30,
            stmts: vec![
                assign(
                    v1,
                    Expr::bin(BinOp::And, Expr::reg(v0, 64), Expr::number(0xffff_ffff)),
                ),
                Stmt::ret(Expr::reg(v1, 64)),
            ],
        },
    ];
    coalesce_copies(&mut ir);
    let text = ir.render();
    assert!(text.contains("& #0xffffffff"), "{text}");
}

#[test]
fn a_variable_a_landing_pad_reads_is_not_joined_with_a_changed_copy() {
    // v1 = x; v2 = v1 + 0; v2 = v2 + 1; f(v2); v1 = 0; return v1; the pad returns v1.
    let (v1, v2) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(v1, Expr::reg(7, 64)),
            assign(v2, Expr::reg(v1, 64)),
            assign(
                v2,
                Expr::bin(BinOp::Add, Expr::reg(v2, 64), Expr::number(1)),
            ),
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    args: Some(vec![Expr::reg(v2, 64)]),
                    ..Call::to(0x1000, vlk_types::types::Convention::SysV)
                }),
            },
            assign(v1, Expr::number(0)),
            Stmt::ret(Expr::reg(v1, 64)),
        ],
    );
    ir.code.blocks.push(Block {
        start: 0x40,
        stmts: vec![Stmt::ret(Expr::reg(v1, 64))],
    });
    ir.code.landing_pads = vec![(0x40, vec![(0, 0x10)])];
    let before = ir.render();

    coalesce_copies(&mut ir);

    assert_eq!(ir.render(), before);
}

#[test]
fn a_definition_a_landing_pad_reads_stays_before_the_call() {
    // v2 = v1 + 1; f(); v1 = v2; return v1; the pad returns v2.
    let (v1, v2) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(v1, Expr::reg(7, 64)),
            assign(
                v2,
                Expr::bin(BinOp::Add, Expr::reg(v1, 64), Expr::number(1)),
            ),
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    args: Some(vec![Expr::reg(v1, 64)]),
                    ..Call::to(0x1000, vlk_types::types::Convention::SysV)
                }),
            },
            assign(v1, Expr::reg(v2, 64)),
            Stmt::ret(Expr::reg(v1, 64)),
        ],
    );
    ir.code.blocks.push(Block {
        start: 0x40,
        stmts: vec![Stmt::ret(Expr::reg(v2, 64))],
    });
    ir.code.landing_pads = vec![(0x40, vec![(0, 0x10)])];

    coalesce_copies(&mut ir);

    let stmts = &ir.code.blocks[0].stmts;
    assert!(
        matches!(&stmts[1].kind, StmtKind::Assign { .. }) && stmts[2].call().is_some(),
        "{}",
        ir.render()
    );
}

#[test]
fn a_division_that_may_fault_is_not_sunk_past_a_store() {
    let (v1, v2, v3) = (VARIABLE_BASE, VARIABLE_BASE + 1, VARIABLE_BASE + 2);
    let same_value = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Assign {
            dest,
            value: Expr::Reg { index, .. },
            ..
        } => Some((dest.index, *index)),
        _ => None,
    };
    let moves = super::Moves::of(&FunctionIr::single_block(Isa::X86_64, Vec::new()));
    for (divisor, sinks) in [(Expr::reg(v3, 64), false), (Expr::number(10), true)] {
        let store = Stmt::store(Expr::reg(7, 64), Expr::number(1), 8);
        let mut stmts = vec![
            assign(v2, Expr::bin(BinOp::DivU, Expr::reg(v3, 64), divisor)),
            store.clone(),
            assign(v1, Expr::reg(v2, 64)),
        ];
        super::sink_copied_definitions(&mut stmts, &same_value, &moves, &|_| false);
        assert_eq!(stmts[0] == store, sinks, "{stmts:?}");
    }
}
