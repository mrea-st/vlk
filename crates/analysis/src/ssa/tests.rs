use super::{build, entry_demands, lower, unobserved_on_entry, verify};
use crate::testing::assign;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_eval::eval::{self, Outcome, Setup};
use vlk_ir::ir::{
    BinOp, Block, Call, Cond, Expr, FunctionIr, Operation, RegRef, Select, Stmt, StmtKind,
};
use vlk_types::types::Precision;

fn setup<'a>(seed: u64, registers: &'a [(RegisterIndex, u64)]) -> Setup<'a> {
    Setup {
        seed,
        registers,
        step_limit: 4096,
        ..Default::default()
    }
}

fn run(ir: &FunctionIr, seed: u64, registers: &[(RegisterIndex, u64)]) -> Outcome {
    eval::run(ir, &setup(seed, registers))
}

fn output_call(output_registers: &[RegisterIndex], changed: &[RegisterIndex]) -> Stmt {
    Stmt::from(Call {
        floats_named: true,
        outputs: output_registers
            .iter()
            .map(|register| vlk_ir::ir::CallOutput {
                register: *register,
                dest: RegRef::new(*register, 64),
            })
            .collect(),
        clobbers: Some(changed.iter().copied().collect()),
        ..Call::to(0x1000, vlk_types::types::Convention::Aapcs64).with_args(vec![])
    })
}

#[test]
fn all_call_outputs_keep_provenance_through_ssa_and_splitting() {
    for output_registers in [&[32, 34, 36, 38][..], &[0, 32], &[0, 1]] {
        let sum =
            output_registers
                .iter()
                .enumerate()
                .fold(Expr::number(0), |value, (at, register)| {
                    Expr::bin(
                        BinOp::Add,
                        value,
                        Expr::bin(
                            BinOp::Mul,
                            Expr::reg(*register, 64),
                            Expr::number(at as u64 + 1),
                        ),
                    )
                });
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![
                output_call(output_registers, output_registers),
                Stmt::ret(sum),
            ],
        );
        ir.declaration.convention = vlk_types::types::Convention::Aapcs64;
        let setup = setup(1, &[]);
        let before = eval::run(&ir, &setup);
        assert!(matches!(before, Outcome::Return { .. }), "{before:?}");
        let mut defined = ir.clone();
        crate::passes::call_results::undefine_unset_reads(&mut defined);
        assert_eq!(eval::run(&defined, &setup), before);
        let ssa = build(&ir).unwrap();
        verify(&ssa).unwrap();
        let ranges = super::ranges::Ranges::solve(&ssa);
        for (output, register) in ssa.ir.code.blocks[0].stmts[0]
            .call_outputs()
            .iter()
            .zip(output_registers)
        {
            assert_eq!(output.register, *register);
            assert_eq!(ranges.constant(output.dest.index), None);
            assert_eq!(
                ranges.read(output.dest.index, 64, 0, 0),
                Some(super::ranges::Fact::TOP)
            );
            assert!(
                !ssa.implicit_writes
                    .get(&(0, 0))
                    .into_iter()
                    .flatten()
                    .any(|(physical, _)| physical == register)
            );
        }
        let mut simplified = ir.clone();
        super::ranges::simplify(&mut simplified);
        assert_eq!(eval::run(&simplified, &setup), before);
        let mut renamed = ir;
        super::split_variables(&mut renamed, &(0..64).collect::<Vec<_>>());
        assert_eq!(eval::run(&renamed, &setup), before);
        let rebuilt = build(&renamed).unwrap();
        verify(&rebuilt).unwrap();
        for (output, register) in renamed.code.blocks[0].stmts[0]
            .call_outputs()
            .iter()
            .zip(output_registers)
        {
            assert_eq!(output.register, *register);
            assert!(output.dest.index >= vlk_ir::ir::VARIABLE_BASE);
            assert!(
                !rebuilt
                    .implicit_writes
                    .get(&(0, 0))
                    .into_iter()
                    .flatten()
                    .any(|(physical, _)| physical == register)
            );
        }
        assert_eq!(eval::run(&lower(rebuilt), &setup), before);
        crate::passes::dce::dce(&mut renamed);
        assert_eq!(eval::run(&renamed, &setup), before);
    }
}

#[test]
fn canonical_call_aliases_preserve_both_readers_and_unnamed_inputs() {
    let named = vlk_ir::ir::VARIABLE_BASE + 100;
    let observe = 0x4000_0080_0000;
    let initial = 0x8123_4567_ffff_0011;
    for changed in [false, true] {
        for unnamed in [false, true] {
            let mut ir = FunctionIr::single_block(
                Isa::AArch64,
                vec![
                    assign(0, Expr::number(initial)),
                    output_call(
                        if changed { &[0] } else { &[] },
                        if changed { &[0] } else { &[] },
                    ),
                    assign(named, Expr::reg(0, 64)),
                ],
            );
            ir.declaration.convention = vlk_types::types::Convention::Aapcs64;
            if unnamed {
                let mut call = output_call(&[], &[]);
                let Some(Call {
                    args,
                    floats_named,
                    target,
                    ..
                }) = call.call_mut()
                else {
                    unreachable!()
                };
                *args = None;
                *floats_named = false;
                *target = Some(0x2000);
                ir.code.blocks[0].stmts.push(call);
            }
            ir.code.blocks[0].stmts.extend([
                Stmt::store(Expr::number(observe), Expr::reg(0, 64), 8),
                Stmt::store(Expr::number(observe + 8), Expr::reg(named, 64), 8),
                Stmt::ret(Expr::bin(
                    BinOp::Add,
                    Expr::bin(BinOp::Mul, Expr::reg(0, 64), Expr::number(3)),
                    Expr::bin(BinOp::Mul, Expr::reg(named, 64), Expr::number(5)),
                )),
            ]);
            let setup = setup(0x1234_5678, &[]);
            let before = eval::run(&ir, &setup);
            assert!(matches!(before, Outcome::Return { .. }), "{before:?}");
            let ssa = build(&ir).unwrap();
            verify(&ssa).unwrap();
            let StmtKind::Assign { dest: input, .. } = &ssa.ir.code.blocks[0].stmts[0].kind else {
                unreachable!()
            };
            let source = if changed {
                ssa.ir.code.blocks[0].stmts[1].call_outputs()[0].dest.index
            } else {
                input.index
            };
            let StmtKind::Assign {
                dest: alias, value, ..
            } = &ssa.ir.code.blocks[0].stmts[2].kind
            else {
                unreachable!()
            };
            assert_eq!(*value, Expr::reg(source, 64));
            assert_ne!(alias.index, source);
            assert_eq!(eval::run(&lower(ssa), &setup), before);
            super::split_variables(&mut ir, &(0..31).collect::<Vec<_>>());
            crate::passes::call_results::take_results_directly(&mut ir);
            assert_eq!(eval::run(&ir, &setup), before);
            let rebuilt = build(&ir).unwrap();
            verify(&rebuilt).unwrap();
            let first = ir.code.blocks[0]
                .stmts
                .iter()
                .position(|stmt| {
                    matches!(
                        stmt.call(),
                        Some(Call {
                            target: Some(0x1000),
                            ..
                        })
                    )
                })
                .unwrap();
            if changed && unnamed {
                assert_eq!(
                    ir.code.blocks[0].stmts[first].call_outputs()[0].dest.index,
                    0
                );
                let physical = rebuilt.ir.code.blocks[0].stmts[first].call_outputs()[0]
                    .dest
                    .index;
                let next = ir.code.blocks[0]
                    .stmts
                    .iter()
                    .position(|stmt| {
                        matches!(
                            stmt.call(),
                            Some(Call {
                                target: Some(0x2000),
                                ..
                            })
                        )
                    })
                    .unwrap();
                assert!(rebuilt.implicit_reads[&(0, next)].contains(&(0, physical)));
            }
            assert_eq!(eval::run(&lower(rebuilt), &setup), before);
            crate::passes::dce::dce(&mut ir);
            assert_eq!(eval::run(&ir, &setup), before);
        }
    }
}

#[test]
fn preserved_call_outputs_transfer_only_demanded_bits_to_the_prevalue() {
    for width in [32, 64] {
        let mut call = output_call(&[32, 38], &[]);
        for output in call.call_outputs_mut() {
            output.dest.index = vlk_ir::ir::VARIABLE_BASE + output.register;
        }
        let needed = if width == 32 { 0xffff_ffff } else { u64::MAX };
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![
                call,
                Stmt::ret(Expr::reg(vlk_ir::ir::VARIABLE_BASE + 38, width)),
            ],
        );
        ir.declaration.convention = vlk_types::types::Convention::Aapcs64;
        let demand = entry_demands(&ir, &[u64::MAX]).unwrap();
        assert_eq!(demand[&38], needed);
        assert_eq!(demand[&32], 0);
        let ssa = build(&ir).unwrap();
        verify(&ssa).unwrap();
        assert!(ssa.implicit_reads[&(0, 0)].contains(&(38, ssa.entry[&38])));
        let Some(Call {
            args, floats_named, ..
        }) = ir.code.blocks[0].stmts[0].call_mut()
        else {
            unreachable!()
        };
        *args = None;
        *floats_named = false;
        assert_eq!(entry_demands(&ir, &[needed]).unwrap()[&38], u64::MAX);
    }
    let mut call = output_call(&[38], &[]);
    call.call_outputs_mut()[0].dest = RegRef::new(vlk_ir::ir::VARIABLE_BASE, 32);
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![call, Stmt::ret(Expr::reg(vlk_ir::ir::VARIABLE_BASE, 64))],
    );
    ir.declaration.convention = vlk_types::types::Convention::Aapcs64;
    assert_eq!(entry_demands(&ir, &[u64::MAX]).unwrap()[&38], 0xffff_ffff);
}

#[test]
fn preserved_call_output_keeps_its_producer_and_snapshots_crossed_destinations() {
    let mut call = output_call(&[0, 1], &[]);
    call.call_outputs_mut()[0].dest.index = 1;
    call.call_outputs_mut()[1].dest.index = 0;
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            assign(0, Expr::number(0x1234)),
            assign(1, Expr::number(0xabcd)),
            call,
            Stmt::ret(Expr::bin(BinOp::Sub, Expr::reg(0, 64), Expr::reg(1, 64))),
        ],
    );
    ir.declaration.convention = vlk_types::types::Convention::Aapcs64;
    let setup = Setup {
        seed: 1,
        step_limit: 100,
        ..Default::default()
    };
    let before = eval::run(&ir, &setup);
    assert!(matches!(before, eval::Outcome::Return { value, .. } if value == 0xabcd - 0x1234));
    let ssa = build(&ir).unwrap();
    verify(&ssa).unwrap();
    assert_eq!(eval::run(&lower(ssa), &setup), before);
    super::split_variables(&mut ir, &[0, 1]);
    assert_eq!(eval::run(&ir, &setup), before);
    crate::passes::dce::dce(&mut ir);
    assert_eq!(eval::run(&ir, &setup), before);
}

fn ret(value: Expr) -> Stmt {
    Stmt::ret(value)
}

fn store(addr: Expr, value: Expr, width: u8) -> Stmt {
    Stmt::store(addr, value, width)
}

fn stack_at(offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(offset as u64))
}

fn stack_load(offset: i64, width: u8) -> Expr {
    Expr::load(stack_at(offset), width)
}

/// `*(u32 *)(rsp - 8) = edi; return value;`
fn spill_then(value: Expr) -> FunctionIr {
    FunctionIr::single_block(
        Isa::X86_64,
        vec![store(stack_at(-8), Expr::reg(7, 64), 4), ret(value)],
    )
}

fn with_inserted(mut ir: FunctionIr, at: usize, stmt: Stmt) -> FunctionIr {
    ir.code.blocks[0].stmts.insert(at, stmt);
    ir
}

fn with_blocks(mut ir: FunctionIr, blocks: Vec<(u64, Vec<Stmt>)>) -> FunctionIr {
    ir.code.blocks.extend(
        blocks
            .into_iter()
            .map(|(start, stmts)| Block { start, stmts }),
    );
    ir
}

/// Bits of an entry register outside its demand change nothing a caller
/// sees of the result bits it reads, the calls or the memory.
fn assert_undemanded_bits_unobserved(
    name: &str,
    ir: &FunctionIr,
    returns: &[u64],
    demand: &rustc_hash::FxHashMap<RegisterIndex, u64>,
) {
    let read = returns.first().copied().unwrap_or(u64::MAX);
    let observed = |outcome: Outcome| match outcome {
        Outcome::Return {
            value,
            calls,
            memory,
        } => Outcome::Return {
            value: value & read,
            calls,
            memory,
        },
        other => other,
    };
    for seed in [0, 1, 0x9e37_79b9_7f4a_7c15] {
        let inputs: Vec<(RegisterIndex, u64)> = demand
            .keys()
            .map(|register| (*register, eval::hash(seed, u64::from(*register))))
            .collect();
        let changed: Vec<(RegisterIndex, u64)> = inputs
            .iter()
            .map(|(register, value)| {
                let noise = eval::hash(seed ^ 1, u64::from(*register));
                (*register, value ^ (noise & !demand[register]))
            })
            .collect();
        assert_eq!(
            observed(run(ir, seed, &inputs)),
            observed(run(ir, seed, &changed)),
            "{name}: seed {seed:#x}, demand {demand:x?}"
        );
    }
}

/// Asked of one register, where its liveness may answer, or of all, the
/// unobserved registers are those with no demanded bit.
fn assert_unobserved_matches_demands(name: &str, ir: &FunctionIr, returns: &[u64]) {
    let demand = entry_demands(ir, returns);
    let expected = |candidates: &rustc_hash::FxHashSet<RegisterIndex>| {
        demand.as_ref().map(|demand| {
            candidates
                .iter()
                .copied()
                .filter(|register| demand.get(register).is_none_or(|bits| *bits == 0))
                .collect::<rustc_hash::FxHashSet<RegisterIndex>>()
        })
    };
    let every: rustc_hash::FxHashSet<RegisterIndex> = (0..64).collect();
    let singles = every
        .iter()
        .map(|register| [*register].into_iter().collect());
    for candidates in singles.chain([every.clone()]) {
        assert_eq!(
            unobserved_on_entry(ir, returns, candidates.clone()),
            expected(&candidates),
            "{name}: {candidates:?}"
        );
    }
}

#[test]
fn entry_demands_cover_every_bit_the_function_reads() {
    let span = vlk_arch::arch::STACK_SPAN as i64;
    let results = FunctionIr::single_block(
        Isa::X86_64,
        vec![ret(Expr::apply(
            Operation::Results,
            vec![Expr::reg(0, 64), Expr::reg(1, 16)],
        ))],
    );
    let single = |stmt: Stmt| FunctionIr::single_block(Isa::X86_64, vec![stmt]);
    let masked_switch = |mask| {
        single(Stmt::from(StmtKind::Switch {
            width: 64,
            index: Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::number(mask)),
            cases: vec![(0, 0), (1, 0)],
            default: None,
            open: false,
        }))
    };
    let held_switch = |times| {
        let held = vlk_ir::ir::TEMP_BASE;
        let mut ir = masked_switch(1);
        let stmts = &mut ir.code.blocks[0].stmts;
        let StmtKind::Switch { index, .. } = &mut stmts[0].kind else {
            unreachable!("the function is its switch");
        };
        let value = std::mem::replace(index, Expr::reg(held, 64));
        for _ in 0..times {
            stmts.insert(0, crate::testing::assign(held, value.clone()));
        }
        ir
    };
    let negation = |precision| {
        single(ret(Expr::apply(
            Operation::FloatNegate(precision),
            vec![Expr::reg(0, 64)],
        )))
    };
    let byte = |addr| Expr::load(addr, 1);
    let call = Stmt::from(Call {
        floats_named: true,
        ..Call::to(1, vlk_types::types::Convention::SysV)
            .with_args(vec![])
            .with_results(vlk_base::target::Isa::X86_64)
    });
    let with_args = |arguments: Option<Vec<Expr>>| {
        let mut changed = call.clone();
        if let Some(Call { args, .. }) = changed.call_mut() {
            *args = arguments;
        }
        changed
    };
    /// A name, the function, the result bits read, and the demands
    /// expected of some entry registers, or none when no demand holds.
    type Row = (
        String,
        FunctionIr,
        Vec<u64>,
        Option<Vec<(RegisterIndex, u64)>>,
    );
    let mut rows: Vec<Row> = vec![
        (
            "each result piece at its width".into(),
            results.clone(),
            vec![0xffff_ffff, 0xff],
            Some(vec![(0, 0xffff_ffff), (1, 0xff)]),
        ),
        (
            "result pieces read whole".into(),
            results.clone(),
            Vec::new(),
            Some(vec![(0, u64::MAX), (1, 0xffff)]),
        ),
        (
            "fewer demands than result pieces".into(),
            results,
            vec![u64::MAX],
            None,
        ),
        (
            "more demands than result pieces".into(),
            single(ret(Expr::reg(0, 64))),
            vec![1, 1],
            None,
        ),
        (
            "a single-precision operand".into(),
            negation(Precision::Single),
            vec![u64::MAX],
            Some(vec![(0, 0xffff_ffff)]),
        ),
        (
            "a double-precision operand".into(),
            negation(Precision::Double),
            vec![u64::MAX],
            Some(vec![(0, u64::MAX)]),
        ),
        (
            "raw float bits stored and a sign extension".into(),
            FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    store(Expr::number(0x1000), Expr::reg(0, 64), 8),
                    ret(Expr::SignExtend {
                        value: Box::new(Expr::reg(1, 64)),
                        width: 2,
                    }),
                ],
            ),
            vec![u64::MAX],
            Some(vec![(0, u64::MAX), (1, 0xffff)]),
        ),
        (
            "a byte stored before a narrow overwrite".into(),
            FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    store(Expr::number(0x1000), Expr::reg(0, 64), 1),
                    Stmt::assign(RegRef::new(0, 32), Expr::number(0x1_0000_0005)),
                    ret(Expr::reg(0, 64)),
                ],
            ),
            vec![u64::MAX],
            Some(vec![(0, 0xff)]),
        ),
        (
            "an unsupported statement".into(),
            single(Stmt::from(StmtKind::Unsupported {
                text: "unknown".to_owned(),
                writes: Some(Vec::new()),
                reads: None,
            })),
            Vec::new(),
            None,
        ),
        (
            "a branch out of the function".into(),
            single(Stmt::branch(0x1234)),
            Vec::new(),
            None,
        ),
        (
            "an indirect branch".into(),
            single(Stmt::jump(Expr::reg(0, 64))),
            Vec::new(),
            None,
        ),
        (
            "a branch on flags".into(),
            single(Stmt::branch_on_flags(Cond::Eq, 0)),
            Vec::new(),
            None,
        ),
        (
            "a switch without targets".into(),
            single(Stmt::from(StmtKind::Switch {
                width: 64,
                index: Expr::reg(0, 64),
                cases: Vec::new(),
                default: None,
                open: false,
            })),
            Vec::new(),
            None,
        ),
        (
            "a switch on more values than it has cases for".into(),
            masked_switch(3),
            Vec::new(),
            None,
        ),
        (
            "a switch with a case for each value of its index".into(),
            masked_switch(1),
            Vec::new(),
            Some(vec![(0, 1)]),
        ),
        (
            "a switch on a variable with a case for each value it is given".into(),
            held_switch(1),
            Vec::new(),
            Some(vec![(0, 1)]),
        ),
        (
            "a switch on a variable written twice".into(),
            held_switch(2),
            Vec::new(),
            None,
        ),
        (
            "a counter compared by its low byte in a loop".into(),
            with_blocks(
                single(Stmt::branch(0x10)),
                vec![
                    (
                        0x10,
                        vec![
                            assign(0, Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::number(1))),
                            Stmt::brif(Cond::Ne, Expr::reg(0, 8), Expr::reg(1, 8), 0x10),
                        ],
                    ),
                    (0x20, vec![ret(Expr::reg(0, 64))]),
                ],
            ),
            vec![0xff],
            Some(vec![(0, 0xff), (1, 0xff)]),
        ),
        (
            "a spill read back by its first byte".into(),
            spill_then(stack_load(-8, 1)),
            vec![u64::MAX],
            Some(vec![(7, 0xff)]),
        ),
        (
            "a spill read back by its upper half".into(),
            spill_then(stack_load(-6, 2)),
            vec![u64::MAX],
            Some(vec![(7, 0xffff_0000)]),
        ),
        (
            "a spill read across both of its ends".into(),
            spill_then(Expr::bin(BinOp::Xor, stack_load(-9, 2), stack_load(-5, 2))),
            vec![u64::MAX],
            Some(vec![(7, 0xff00_00ff)]),
        ),
        (
            "a spill never read".into(),
            spill_then(Expr::number(0)),
            vec![u64::MAX],
            Some(vec![(7, 0)]),
        ),
        (
            "a store to an incoming argument".into(),
            FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    store(stack_at(8), Expr::reg(7, 64), 4),
                    ret(stack_load(8, 1)),
                ],
            ),
            vec![u64::MAX],
            Some(vec![(7, 0xffff_ffff)]),
        ),
        (
            "spills read in another frame and block".into(),
            with_blocks(
                FunctionIr::single_block(
                    Isa::X86_64,
                    vec![
                        assign(4, stack_at(-16)),
                        store(stack_at(8), Expr::reg(7, 64), 4),
                        store(stack_at(12), Expr::reg(6, 64), 4),
                        Stmt::branch(0x10),
                    ],
                ),
                vec![(
                    0x10,
                    vec![
                        assign(4, stack_at(16)),
                        ret(Expr::bin(BinOp::Or, stack_load(-7, 1), stack_load(-2, 1))),
                    ],
                )],
            ),
            vec![u64::MAX],
            Some(vec![(7, 0xff00), (6, 0xff_0000)]),
        ),
        (
            "a load through another register".into(),
            spill_then(byte(Expr::reg(8, 64))),
            vec![u64::MAX],
            Some(vec![(7, 0xffff_ffff)]),
        ),
        (
            "a load at the stack pointer plus a register".into(),
            spill_then(byte(Expr::bin(
                BinOp::Add,
                Expr::reg(4, 64),
                Expr::reg(8, 64),
            ))),
            vec![u64::MAX],
            Some(vec![(7, 0xffff_ffff)]),
        ),
        (
            "a load through the low half of the stack pointer".into(),
            spill_then(byte(Expr::bin(
                BinOp::Add,
                Expr::reg(4, 32),
                Expr::number((-8i64) as u64),
            ))),
            vec![u64::MAX],
            Some(vec![(7, 0xffff_ffff)]),
        ),
        (
            "a load at an offset that overflows".into(),
            spill_then(stack_load(i64::MAX, 1)),
            vec![u64::MAX],
            Some(vec![(7, 0xffff_ffff)]),
        ),
        (
            "a spill whose address escapes".into(),
            with_inserted(spill_then(stack_load(-8, 1)), 1, assign(8, stack_at(-8))),
            vec![u64::MAX],
            Some(vec![(7, 0xffff_ffff)]),
        ),
        (
            "a stack pointer moved by the most negative offset".into(),
            with_inserted(
                spill_then(stack_load(-8, 1)),
                0,
                assign(
                    4,
                    Expr::bin(BinOp::Sub, Expr::reg(4, 64), Expr::number(i64::MIN as u64)),
                ),
            ),
            vec![u64::MAX],
            Some(vec![(7, 0xffff_ffff)]),
        ),
        (
            "a stack pointer taken from another register".into(),
            with_inserted(
                spill_then(stack_load(-8, 1)),
                0,
                assign(4, Expr::reg(8, 64)),
            ),
            vec![u64::MAX],
            Some(vec![(7, 0xffff_ffff)]),
        ),
        (
            "a store through another register".into(),
            with_inserted(
                spill_then(stack_load(-8, 1)),
                1,
                store(Expr::reg(8, 64), Expr::reg(6, 64), 8),
            ),
            vec![u64::MAX],
            Some(vec![(7, 0xffff_ffff), (6, u64::MAX)]),
        ),
        (
            "a spill read where one path moved the frame".into(),
            {
                let mut ir = spill_then(stack_load(-8, 1));
                ir.code.blocks[0].stmts[1] =
                    Stmt::brif(Cond::Eq, Expr::reg(8, 64), Expr::number(0), 0x20);
                with_blocks(
                    ir,
                    vec![
                        (0x10, vec![assign(4, stack_at(-16)), Stmt::branch(0x20)]),
                        (0x20, vec![ret(stack_load(-8, 1))]),
                    ],
                )
            },
            vec![u64::MAX],
            Some(vec![(7, 0xffff_ffff)]),
        ),
        (
            "an unread private store of a loaded value".into(),
            FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    store(stack_at(-8), stack_load(-16, 1), 4),
                    ret(Expr::number(0)),
                ],
            ),
            vec![u64::MAX],
            Some(vec![(4, u64::MAX)]),
        ),
        (
            "a spill across a call of known arguments".into(),
            with_inserted(spill_then(stack_load(-8, 1)), 1, call.clone()),
            vec![u64::MAX],
            Some(vec![(7, 0xff)]),
        ),
        (
            "a spill across a call that may read any argument".into(),
            FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    store(stack_at(-8), Expr::reg(3, 64), 4),
                    with_args(None),
                    ret(stack_load(-8, 1)),
                ],
            ),
            vec![u64::MAX],
            Some(vec![(3, 0xffff_ffff)]),
        ),
        (
            "a word stored as a stack argument a call reads half of".into(),
            FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    store(stack_at(-8), Expr::reg(7, 64), 8),
                    with_args(Some(vec![stack_load(-8, 4)])),
                    ret(Expr::number(0)),
                ],
            ),
            vec![u64::MAX],
            Some(vec![(7, 0xffff_ffff)]),
        ),
    ];
    for (offset, width, expected) in [
        (-span, 4, 0xff),
        (-span - 4, 4, 0xffff_ffff),
        (-span - 2, 4, 0xffff_ffff),
        (-4, 8, u64::MAX),
    ] {
        rows.push((
            format!("a {width}-byte store at {offset} read by a byte"),
            FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    store(stack_at(offset), Expr::reg(7, 64), width),
                    ret(stack_load(offset, 1)),
                ],
            ),
            vec![0xff],
            Some(vec![(7, expected)]),
        ));
    }
    for count in [0, 1, 63, 64, 65, 127] {
        rows.push((
            format!("a right shift by {count} in a select arm"),
            single(ret(Expr::choice(
                Cond::Eq,
                Expr::reg(1, 8),
                Expr::number(0),
                Expr::bin(BinOp::Shr, Expr::reg(0, 64), Expr::number(count)),
                Expr::reg(2, 64),
            ))),
            vec![0xf],
            Some(vec![(0, 0xf << (count & 63)), (1, 0xff), (2, 0xf)]),
        ));
    }
    for (name, ir, returns, expected) in rows {
        let demand = entry_demands(&ir, &returns);
        assert_unobserved_matches_demands(&name, &ir, &returns);
        let Some(expected) = expected else {
            assert!(demand.is_none(), "{name}: {demand:x?}");
            continue;
        };
        let demand = demand.unwrap_or_else(|| panic!("{name}: no demands"));
        for (register, mask) in expected {
            assert_eq!(
                demand.get(&register),
                Some(&mask),
                "{name}: register {register}, {demand:x?}"
            );
        }
        assert_undemanded_bits_unobserved(&name, &ir, &returns, &demand);
    }
}

fn reads(stmt: &Stmt) -> rustc_hash::FxHashSet<RegisterIndex> {
    let (StmtKind::Assign { value, .. } | StmtKind::Store { value, .. }) = &stmt.kind else {
        panic!("an assignment or a store: {stmt:?}");
    };
    let mut read = rustc_hash::FxHashSet::default();
    vlk_ir::ir::visit::collect_reads(value, &mut read);
    read
}

#[test]
fn a_partial_write_reads_only_the_kept_bits_something_reads() {
    let keep = |kept: Expr, mask: u64| Expr::bin(BinOp::And, kept, Expr::number(mask));
    let byte_over = |kept: Expr| Expr::bin(BinOp::Or, keep(kept, !0xff), Expr::number(4));
    let stored = |value: Expr, width: u8| {
        FunctionIr::single_block(
            Isa::X86_64,
            vec![
                assign(11, value),
                store(Expr::reg(7, 64), Expr::reg(11, 64), width),
                ret(Expr::reg(0, 64)),
            ],
        )
    };
    // r11 = (r1 & 0x800) | (r2 & ~0x800), read through one bit of a shift.
    let one_bit = |read: u64| {
        FunctionIr::single_block(
            Isa::PowerPc64,
            vec![
                assign(
                    11,
                    Expr::bin(
                        BinOp::Or,
                        keep(Expr::reg(1, 64), 0x800),
                        keep(Expr::reg(2, 64), !0x800),
                    ),
                ),
                ret(Expr::choice(
                    Cond::Ne,
                    keep(
                        Expr::bin(BinOp::Shr, Expr::reg(11, 64), Expr::number(read)),
                        1,
                    ),
                    Expr::number(0),
                    Expr::number(1),
                    Expr::number(0),
                )),
            ],
        )
    };
    /// Whether the rewritten assignment still reads each register.
    type Row = (&'static str, FunctionIr, &'static [(RegisterIndex, bool)]);
    let rows: [Row; 8] = [
        (
            "a kept upper half under a 4-byte store",
            stored(keep(Expr::reg(1, 64), !0xffff_ffff), 4),
            &[(1, false)],
        ),
        (
            "a kept upper half under an 8-byte store",
            stored(keep(Expr::reg(1, 64), !0xffff_ffff), 8),
            &[(1, true)],
        ),
        (
            "kept upper bits under a byte store",
            stored(byte_over(Expr::reg(11, 64)), 1),
            &[(11, false)],
        ),
        (
            "kept address bits under a byte store",
            stored(
                byte_over(Expr::bin(BinOp::Sub, Expr::reg(4, 64), Expr::number(24))),
                1,
            ),
            &[(4, false)],
        ),
        (
            "a kept upper part under two byte writes and a store of both",
            stored(
                Expr::bin(
                    BinOp::Or,
                    keep(byte_over(Expr::reg(11, 64)), !0xff00),
                    Expr::bin(BinOp::Shl, Expr::reg(2, 8), Expr::number(8)),
                ),
                2,
            ),
            &[(11, false), (2, true)],
        ),
        (
            "kept upper bits returned whole",
            FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    assign(0, byte_over(Expr::reg(0, 64))),
                    ret(Expr::reg(0, 64)),
                ],
            ),
            &[(0, true)],
        ),
        ("bit 11 of a merge", one_bit(11), &[(1, true), (2, false)]),
        ("bit 10 of a merge", one_bit(10), &[(1, false), (2, true)]),
    ];
    for (name, before, expected) in rows {
        let mut after = before.clone();
        super::narrow_partial_writes(&mut after);
        let read = reads(&after.code.blocks[0].stmts[0]);
        for (register, kept) in expected {
            assert_eq!(read.contains(register), *kept, "{name}: {}", after.render());
        }
        for seed in [0, 1, 0x1234_5678] {
            let registers = [(7, 0x3000_0000_2000)];
            assert_eq!(
                run(&after, seed, &registers),
                run(&before, seed, &registers),
                "{name}: seed {seed:#x}"
            );
        }
    }
}

#[test]
fn a_stack_pointer_rounded_for_a_callee_stays() {
    // r12 = rsp; rsp &= -16; f(); rsp = r12; ret
    let whole = |index| Expr::reg(index, 64);
    let rounded = assign(4, Expr::bin(BinOp::And, whole(4), Expr::number(!0xf)));
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(12, whole(4)),
            rounded.clone(),
            Call::to(0x2000, vlk_types::types::Convention::SysV)
                .with_args(vec![])
                .into(),
            assign(4, whole(12)),
            ret(Expr::number(0)),
        ],
    );
    super::narrow_partial_writes(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts[1], rounded, "{}", ir.render());
}

/// `call; mov cl, 1; mov eax, ecx; ret` with the callee changing what
/// `clobbers` says.
fn byte_after_call(clobbers: Option<vlk_types::types::Registers>) -> FunctionIr {
    const RCX: RegisterIndex = 1;
    FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::from(
                (Call {
                    clobbers,
                    ..Call::to(0x2000, vlk_types::types::Convention::SysV).with_args(vec![])
                })
                .with_results(vlk_base::target::Isa::X86_64),
            ),
            assign(
                RCX,
                Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, Expr::reg(RCX, 64), Expr::number(!0xff)),
                    Expr::number(1),
                ),
            ),
            ret(Expr::reg(RCX, 64)),
        ],
    )
}

/// `rcx = undefined; mov cl, 1; mov eax, ecx; ret`, as where a jump through a table leaves
/// the address it went to in `rcx`.
fn byte_after_a_jump() -> FunctionIr {
    let mut ir = byte_after_call(None);
    let unset = Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
    ir.code.blocks[0].stmts[0] = assign(1, unset);
    ir
}

/// A function that returns `rax` and `rdx`, having written the low byte of
/// `rdx` alone; `rdx` is a parameter when `taken`.
fn byte_in_a_second_result(taken: bool, convention: vlk_types::types::Convention) -> FunctionIr {
    const RDX: RegisterIndex = 2;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(
                RDX,
                Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, Expr::reg(RDX, 64), Expr::number(!0xff)),
                    Expr::number(1),
                ),
            ),
            ret(Expr::apply(
                Operation::Results,
                vec![Expr::reg(0, 64), Expr::reg(RDX, 64)],
            )),
        ],
    );
    ir.declaration.convention = convention;
    if taken {
        ir.declaration.params.push(vlk_types::types::Param::new(
            RDX,
            "a2",
            vlk_types::types::CType::U64,
        ));
    }
    ir
}

/// A function that saves `xmm1`, which it may be given, and returns it beside `rax`.
fn saved_float_result() -> FunctionIr {
    let second = vlk_arch::arch::x86::XMM0 + 2;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            store(stack_at(0x20), Expr::reg(second, 64), 8),
            ret(Expr::apply(
                Operation::Results,
                vec![Expr::reg(0, 64), Expr::reg(second, 64)],
            )),
        ],
    );
    ir.declaration.convention = vlk_types::types::Convention::SysV;
    ir.declaration.unset = vec![second];
    ir
}

/// A double in d0 and a float in s2, the low half of d1; d0 and d1 return.
fn vfp_results() -> FunctionIr {
    use vlk_arch::arch::arm32::D0;
    let mut ir = FunctionIr::single_block(
        Isa::Arm32,
        vec![
            assign(
                D0,
                Expr::bin(BinOp::And, Expr::reg(D0 + 1, 64), Expr::number(0xffff_ffff)),
            ),
            assign(D0 + 1, Expr::reg(D0, 64)),
            ret(Expr::apply(
                Operation::Results,
                vec![Expr::reg(D0, 64), Expr::reg(D0 + 1, 64)],
            )),
        ],
    );
    ir.declaration.convention = vlk_types::types::Convention::Aapcs32;
    ir
}

#[test]
fn a_register_both_paths_leave_changed_holds_nothing() {
    const RCX: RegisterIndex = 1;
    for returned in [false, true] {
        let call = |outputs: &[RegisterIndex]| output_call(outputs, &[0, RCX]);
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![Stmt::brif(
                Cond::Eq,
                Expr::reg(7, 64),
                Expr::number(0),
                0x20,
            )],
        );
        let second = if returned { &[0, RCX][..] } else { &[0] };
        let rest = [
            (0x10, vec![call(&[0]), Stmt::branch(0x30)]),
            (0x20, vec![call(second)]),
            (
                0x30,
                vec![assign(0, Expr::reg(RCX, 64)), ret(Expr::reg(0, 64))],
            ),
        ];
        ir.code
            .blocks
            .extend(rest.map(|(start, stmts)| Block { start, stmts }));
        crate::passes::call_results::undefine_unset_reads(&mut ir);
        let read = reads(&ir.code.blocks[3].stmts[0]);
        assert_eq!(!read.is_empty(), returned, "{}", ir.render());
    }
}

#[test]
fn a_read_keeps_the_value_a_register_holds_only_where_the_abi_keeps_it() {
    use vlk_types::types::Convention::{GoAmd64, SysV};
    let rows = [
        (
            "a register the callee destroys",
            byte_after_call(None),
            1,
            1,
            false,
        ),
        (
            "a register left without a value",
            byte_after_a_jump(),
            1,
            1,
            false,
        ),
        (
            "a register the callee keeps",
            byte_after_call(Some(vlk_types::types::Registers::default())),
            1,
            1,
            true,
        ),
        (
            "a second result that is no parameter",
            byte_in_a_second_result(false, SysV),
            0,
            2,
            false,
        ),
        (
            "a second result that is a parameter",
            byte_in_a_second_result(true, SysV),
            0,
            2,
            true,
        ),
        (
            "a second result in a Go argument register",
            byte_in_a_second_result(false, GoAmd64),
            0,
            2,
            true,
        ),
        (
            "a float argument a variadic function saves",
            saved_float_result(),
            0,
            vlk_arch::arch::x86::XMM0 + 2,
            true,
        ),
        (
            "a float argument in a result register",
            vfp_results(),
            0,
            vlk_arch::arch::arm32::D0 + 1,
            true,
        ),
    ];
    for (name, mut ir, position, register, kept) in rows {
        crate::passes::call_results::undefine_unset_reads(&mut ir);
        crate::passes::simplify::simplify(&mut ir);
        assert_eq!(
            reads(&ir.code.blocks[0].stmts[position]).contains(&register),
            kept,
            "{name}: {}",
            ir.render()
        );
    }
}

#[test]
fn a_second_result_no_caller_sets_holds_one_unknown_value_from_the_entry() {
    use vlk_types::types::Convention::SysV;
    const RDX: RegisterIndex = 2;
    let small = Expr::holds(Cond::Cc, 64, Expr::reg(RDX, 64), Expr::number(0x100));
    let results = vec![Expr::reg(0, 64), Expr::reg(RDX, 64)];
    let stmts = vec![
        assign(0, small),
        ret(Expr::apply(Operation::Results, results)),
    ];
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.declaration.convention = SysV;
    ir.declaration.unset = vec![RDX];
    crate::passes::call_results::undefine_unset_reads(&mut ir);
    let undefined = Expr::apply(Operation::Undefined, Vec::new());
    let [entered, compared, returned] = &ir.code.blocks[0].stmts[..] else {
        panic!("{}", ir.render());
    };
    assert_eq!(*entered, assign(RDX, undefined.clone()));
    assert!(reads(compared).contains(&RDX), "{}", ir.render());
    let StmtKind::Ret { value, .. } = &returned.kind else {
        panic!("{}", ir.render());
    };
    assert!(
        vlk_ir::ir::visit::children(value)
            .into_iter()
            .any(|part| *part == undefined)
    );
}

#[test]
fn call_results_moved_on_go_to_their_variables_unless_that_changes_a_read() {
    use vlk_types::types::Convention;
    let v = |offset| vlk_ir::ir::VARIABLE_BASE + offset;
    let wide = |index| RegRef::new(index, 64);
    let go_call = |convention| {
        Stmt::from(
            Call::to(0x1000, convention)
                .with_args(vec![])
                .with_results(vlk_base::target::Isa::X86_64),
        )
    };
    let mut narrow = output_call(&[0], &[0]);
    narrow.call_outputs_mut()[0].dest = RegRef::new(v(0), 32);
    /// The destination each call output register has afterwards.
    type Row<'a> = (&'a str, FunctionIr, &'a [(RegisterIndex, RegRef)]);
    let rows: [Row<'_>; 4] = [
        (
            "the old value is read in between",
            FunctionIr::single_block(
                Isa::AArch64,
                vec![
                    output_call(&[0], &[0]),
                    assign(v(1), Expr::reg(v(0), 64)),
                    assign(v(0), Expr::reg(0, 64)),
                    ret(Expr::bin(
                        BinOp::Add,
                        Expr::reg(v(0), 64),
                        Expr::reg(v(1), 64),
                    )),
                ],
            ),
            &[(0, wide(0))],
        ),
        (
            "the result is defined narrower than it is read",
            FunctionIr::single_block(
                Isa::AArch64,
                vec![
                    narrow,
                    assign(v(1), Expr::reg(v(0), 64)),
                    ret(Expr::reg(v(1), 64)),
                ],
            ),
            &[(0, RegRef::new(v(0), 32))],
        ),
        (
            "one result moved twice",
            FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    go_call(Convention::GoAbi0),
                    assign(v(0), Expr::reg(0, 64)),
                    assign(v(1), Expr::reg(v(0), 64)),
                    ret(Expr::reg(v(1), 64)),
                ],
            ),
            &[(0, wide(v(1)))],
        ),
        (
            "two results moved twice",
            FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    go_call(Convention::GoAmd64),
                    assign(v(0), Expr::reg(0, 64)),
                    assign(v(2), Expr::reg(3, 64)),
                    assign(v(1), Expr::reg(v(0), 64)),
                    assign(v(3), Expr::reg(v(2), 64)),
                    ret(Expr::bin(
                        BinOp::Add,
                        Expr::reg(v(1), 64),
                        Expr::reg(v(3), 64),
                    )),
                ],
            ),
            &[(0, wide(v(1))), (3, wide(v(3)))],
        ),
    ];
    for (name, before, expected) in rows {
        let mut after = before.clone();
        crate::passes::call_results::take_results_directly(&mut after);
        let outputs = after.code.blocks[0].stmts[0].call_outputs();
        for (register, dest) in expected {
            let output = outputs
                .iter()
                .find(|output| output.register == *register)
                .unwrap_or_else(|| panic!("{name}: no output {register}"));
            assert_eq!(output.dest, *dest, "{name}: {}", after.render());
        }
        for seed in [0, 1, 0x1234_5678] {
            let outcome = run(&before, seed, &[]);
            assert!(
                matches!(outcome, Outcome::Return { .. }),
                "{name}: {outcome:?}"
            );
            assert_eq!(run(&after, seed, &[]), outcome, "{name}: seed {seed:#x}");
        }
    }
}

/// x = 0; loop: x = x + 1; if x != n goto loop; return x
fn counting_loop() -> FunctionIr {
    let x = Expr::reg(0, 64);
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![assign(0, Expr::number(0))]);
    ir.code.blocks.push(Block {
        start: 0x10,
        stmts: vec![
            assign(0, Expr::bin(BinOp::Add, x.clone(), Expr::number(1))),
            Stmt::brif(Cond::Ne, x.clone(), Expr::reg(7, 64), 0x10),
        ],
    });
    ir.code.blocks.push(Block {
        start: 0x20,
        stmts: vec![ret(x)],
    });
    ir
}

/// 0: if (rdi == 0) return rax; 1: rax = rax + 1; goto 0
fn loop_back_to_the_entry() -> FunctionIr {
    let rax = Expr::reg(0, 64);
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::brif(
            Cond::Eq,
            Expr::reg(7, 64),
            Expr::number(0),
            0x20,
        )],
    );
    ir.code.blocks.push(Block {
        start: 0x10,
        stmts: vec![
            assign(0, Expr::bin(BinOp::Add, rax.clone(), Expr::number(1))),
            Stmt::branch(0),
        ],
    });
    ir.code.blocks.push(Block {
        start: 0x20,
        stmts: vec![ret(rax)],
    });
    ir
}

#[test]
fn a_loop_back_to_the_entry_joins_the_entry_value() {
    let ssa = build(&loop_back_to_the_entry()).expect("builds");
    verify(&ssa).expect("well formed");
    let phi = ssa.phis[0].first().expect("a φ at the entry");
    assert_eq!(
        phi.args[0], ssa.entry[&0],
        "the call brings the entry value"
    );
}

/// The value the assignment at `stmt` of `block` defines.
fn defined(ssa: &super::Ssa, block: usize, stmt: usize) -> RegisterIndex {
    match &ssa.ir.code.blocks[block].stmts[stmt] {
        Stmt {
            kind: StmtKind::Assign { dest, .. },
            ..
        } => dest.index,
        other => panic!("{other:?}"),
    }
}

#[test]
fn verify_rejects_malformed_ssa() {
    /// A name, a function, how its SSA is corrupted, and part of the error.
    type Row = (
        &'static str,
        fn() -> FunctionIr,
        fn(&mut super::Ssa),
        &'static str,
    );
    let rows: [Row; 8] = [
        (
            "a value defined twice",
            counting_loop,
            |ssa| {
                let value = defined(ssa, 0, 0);
                let StmtKind::Assign { dest, .. } = &mut ssa.ir.code.blocks[1].stmts[0].kind else {
                    unreachable!()
                };
                dest.index = value;
            },
            "defined twice",
        ),
        (
            "a φ with an argument too many",
            counting_loop,
            |ssa| {
                let extra = ssa.phis[1][0].args[0];
                ssa.phis[1][0].args.push(extra);
            },
            "wrong number of arguments",
        ),
        (
            "an assignment to a register",
            counting_loop,
            |ssa| {
                let StmtKind::Assign { dest, .. } = &mut ssa.ir.code.blocks[1].stmts[0].kind else {
                    unreachable!()
                };
                dest.index = 0;
            },
            "assigns a register",
        ),
        (
            "a read of a register",
            counting_loop,
            |ssa| ssa.ir.code.blocks[2].stmts[0] = ret(Expr::reg(0, 64)),
            "reads a register",
        ),
        (
            "a read of a value nothing defines",
            counting_loop,
            |ssa| ssa.ir.code.blocks[2].stmts[0] = ret(Expr::reg(RegisterIndex::MAX, 64)),
            "never defined",
        ),
        (
            "a read before the definition it needs",
            counting_loop,
            |ssa| {
                let later = defined(ssa, 1, 0);
                ssa.ir.code.blocks[0].stmts[0] = assign(defined(ssa, 0, 0), Expr::reg(later, 64));
            },
            "does not reach",
        ),
        (
            "a φ argument its predecessor does not define",
            counting_loop,
            |ssa| {
                let body = defined(ssa, 1, 0);
                // The value the loop body defines, as if it came from the entry block.
                ssa.phis[1][0].args[0] = body;
            },
            "does not reach",
        ),
        (
            "an entry φ that does not start from an entry value",
            loop_back_to_the_entry,
            |ssa| {
                let body = defined(ssa, 1, 0);
                ssa.phis[0][0].args[0] = body;
            },
            "entry value",
        ),
    ];
    for (name, function, corrupt, expected) in rows {
        let mut ssa = build(&function()).expect("builds");
        verify(&ssa).unwrap_or_else(|error| panic!("{name}: the original fails: {error}"));
        corrupt(&mut ssa);
        let error = verify(&ssa).expect_err(name);
        assert!(error.contains(expected), "{name}: {error}");
    }
}

#[test]
fn scratch_call_reads_name_vector_data_in_a_float_argument_register() {
    // xmm0 holds a lane comparison when a call of unknown floating-point
    // arguments is made: the call passes it by as scratch, as no float
    // argument is vector data.
    let call =
        || Stmt::from(Call::to(0x2000, vlk_types::types::Convention::SysV).with_args(vec![]));
    let load = |offset: u64| Expr::load(Expr::number(0x4000 + offset), 8);
    let block = |value: Expr| {
        FunctionIr::single_block(
            Isa::X86_64,
            vec![assign(18, value), call(), Stmt::ret(Expr::number(0))],
        )
    };
    for (op, args) in [
        (Operation::Lanes(vlk_ir::ir::LaneOp::Equal, 8), 2),
        (
            Operation::Widen {
                bits: 8,
                signed: false,
                high: false,
            },
            1,
        ),
        (Operation::Narrow(16), 2),
        (Operation::Permute { bits: 8, tables: 2 }, 3),
    ] {
        let lanes = block(Expr::apply(op, (0..args).map(|at| load(8 * at)).collect()));
        assert_eq!(
            super::split::scratch_call_reads(&lanes).get(&(lanes.code.blocks[0].start, 1)),
            Some(&[18].into_iter().collect()),
            "{op:?}"
        );
    }
    // A scalar there may be a float argument.
    let widened = Operation::HalfToFloat {
        to: Precision::Single,
        quiet: true,
    };
    for scalar in [load(0), Expr::apply(widened, vec![load(0)])] {
        assert!(super::split::scratch_call_reads(&block(scalar)).is_empty());
    }
}

#[test]
fn vector_data_joined_with_a_returned_float_may_be_a_float_argument() {
    // xmm0 holds sixteen loaded bytes, or on another way the float a callee returns,
    // when a call of unknown floating-point arguments is made.
    let call = |floats_named: bool, outputs: Vec<vlk_ir::ir::CallOutput>| {
        Stmt::from(Call {
            floats_named,
            outputs,
            ..Call::to(0x2000, vlk_types::types::Convention::SysV).with_args(vec![])
        })
    };
    let load = |offset: u64| Expr::load(Expr::number(0x4000 + offset), 8);
    let joined = |other: Stmt| {
        with_blocks(
            FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    assign(18, load(0)),
                    assign(19, load(8)),
                    Stmt::brif(
                        vlk_ir::ir::Cond::Eq,
                        Expr::reg(1, 64),
                        Expr::number(0),
                        0x30,
                    ),
                ],
            ),
            vec![
                (0x20, vec![other]),
                (0x30, vec![call(false, Vec::new()), ret(Expr::number(0))]),
            ],
        )
    };
    let returned = joined(call(
        true,
        vec![vlk_ir::ir::CallOutput {
            register: 18,
            dest: RegRef::new(18, 64),
        }],
    ));
    assert!(super::split::scratch_call_reads(&returned).is_empty());
    let kept = joined(assign(1, Expr::number(0)));
    assert_eq!(
        super::split::scratch_call_reads(&kept).get(&(0x30, 0)),
        Some(&[18].into_iter().collect())
    );
}

#[test]
fn a_register_a_landing_pad_takes_from_a_throwing_call_keeps_its_name() {
    // x0 = f(); on return it is returned, and the pad f unwinds to returns x0 as the
    // unwinder leaves it, not f's result.
    let call = Stmt {
        at: Some(0x4),
        kind: StmtKind::Call(Box::new(Call {
            floats_named: true,
            outputs: vec![vlk_ir::ir::CallOutput {
                register: 0,
                dest: RegRef::new(0, 64),
            }],
            ..Call::to(0x2000, vlk_types::types::Convention::Aapcs64).with_args(vec![])
        })),
    };
    let returned = |at: u64| Stmt {
        at: Some(at),
        kind: StmtKind::Ret {
            instruction: None,
            value: Expr::reg(0, 64),
        },
    };
    let mut ir = with_blocks(
        FunctionIr::single_block(
            Isa::AArch64,
            vec![
                call,
                Stmt {
                    at: Some(0x8),
                    kind: StmtKind::Br { target: 0x20 },
                },
            ],
        ),
        vec![(0x10, vec![returned(0x10)]), (0x20, vec![returned(0x20)])],
    );
    ir.code.landing_pads = vec![(0x10, vec![(0x0, 0xc)])];
    super::split::split_variables(&mut ir, &[0]);
    assert!(
        ir.code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .all(|stmt| matches!(&stmt.kind, StmtKind::Br { .. })
                || matches!(
                    &stmt.kind,
                    StmtKind::Ret {
                        value: Expr::Reg { index: 0, .. },
                        ..
                    }
                )
                || stmt
                    .call_outputs()
                    .iter()
                    .all(|output| output.dest.index == 0)),
        "{:#?}",
        ir.code.blocks
    );
}

#[test]
fn a_call_through_rax_reads_it_as_scratch_once_a_variable_holds_the_address() {
    // rax = [0x4000]; call rax; ret: the vector count `SysV` reads in al is the
    // address, so splitting the address into a variable leaves al scratch.
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(0, Expr::load(Expr::number(0x4000), 8)),
            Stmt::from(Call::through(
                Expr::reg(0, 64),
                vlk_types::types::Convention::SysV,
            )),
            Stmt::ret(Expr::number(0)),
        ],
    );
    assert_eq!(
        super::split::scratch_call_reads(&ir).get(&(ir.code.blocks[0].start, 1)),
        Some(&[0].into_iter().collect())
    );
    super::split::split_variables(&mut ir, &[0]);
    assert!(
        matches!(ir.code.blocks[0].stmts[1].call(), Some(Call { through: Some(Expr::Reg { index, .. }), .. }) if *index != 0
        )
    );
}

#[test]
fn a_function_may_have_more_values_and_variables_than_sixteen_bits_count() {
    let count = 70_000;
    let mut stmts = Vec::new();
    for step in 0..count {
        stmts.push(assign(1, Expr::number(step)));
        stmts.push(store(Expr::number(0x1000), Expr::reg(1, 64), 8));
    }
    stmts.push(ret(Expr::reg(1, 64)));
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    let ssa = build(&ir).expect("SSA form");
    assert_eq!(
        ssa.origin.iter().filter(|origin| **origin == 1).count(),
        count as usize
    );
    super::split::split_variables(&mut ir, &[1]);
    let named: rustc_hash::FxHashSet<RegisterIndex> = ir.code.blocks[0]
        .stmts
        .iter()
        .flat_map(vlk_ir::ir::visit::statement_writes)
        .collect();
    assert_eq!(named.len(), count as usize);
}

#[test]
fn what_a_call_returns_in_rax_stays_for_the_next_call_of_unknown_arguments() {
    // rax = f(); if (rax < 0) { call [0x4000] }: the second call may be variadic and
    // take its vector count in al, which then holds what f returned.
    let call = |through: Option<Expr>, outputs: Vec<vlk_ir::ir::CallOutput>| {
        Stmt::from(Call {
            target: through.is_none().then_some(0x2000),
            through,
            outputs,
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::SysV,
            )
        })
    };
    let returned = vlk_ir::ir::CallOutput {
        register: 0,
        dest: RegRef::new(0, 64),
    };
    let mut ir = with_blocks(
        FunctionIr::single_block(
            Isa::X86_64,
            vec![
                call(None, vec![returned]),
                Stmt::brif(
                    vlk_ir::ir::Cond::Ge,
                    Expr::reg(0, 64),
                    Expr::number(0),
                    0x30,
                ),
            ],
        ),
        vec![
            (
                0x20,
                vec![
                    call(Some(Expr::load(Expr::number(0x4000), 8)), Vec::new()),
                    ret(Expr::number(0)),
                ],
            ),
            (0x30, vec![ret(Expr::number(0))]),
        ],
    );
    assert!(super::split::scratch_call_reads(&ir).is_empty());
    let observed = |ir: &FunctionIr| {
        super::result_demands(ir.clone(), [u64::MAX, 0xffff_ffff]).unwrap()[&0x2000]
    };
    // The branch compares the whole; the call reads al alone.
    assert_eq!(observed(&ir), [u64::MAX; 2]);
    let StmtKind::Brif { lhs, .. } = &mut ir.code.blocks[0].stmts[1].kind else {
        unreachable!()
    };
    *lhs = Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::number(1));
    assert_eq!(observed(&ir), [0xff; 2]);
    // Where that call leaves rax as it was, what reads it later counts too.
    let Some(second) = ir.code.blocks[1].stmts[0].call_mut() else {
        unreachable!()
    };
    second.outputs = vec![returned];
    second.clobbers = Some(std::iter::empty().collect());
    ir.code.blocks[1].stmts[1] = ret(Expr::reg(0, 64));
    assert_eq!(observed(&ir), [u64::MAX, 0xffff_ffff]);
}

/// A landing pad's reads are demands on the entry values that reach it,
/// and a pad outside the blocks reads what nothing can tell.
#[test]
fn entry_demands_count_the_reads_of_landing_pads() {
    let call = Stmt {
        at: Some(0x4),
        kind: StmtKind::Call(Box::new(Call {
            floats_named: true,
            ..Call::to(0x2000, vlk_types::types::Convention::Aapcs64).with_args(vec![])
        })),
    };
    let returned = |value: Expr, at: u64| Stmt {
        at: Some(at),
        kind: StmtKind::Ret {
            instruction: None,
            value,
        },
    };
    let mut ir = with_blocks(
        FunctionIr::single_block(
            Isa::AArch64,
            vec![
                call,
                Stmt {
                    at: Some(0x8),
                    kind: StmtKind::Br { target: 0x20 },
                },
            ],
        ),
        vec![
            (0x10, vec![returned(Expr::reg(19, 64), 0x10)]),
            (
                0x20,
                vec![returned(
                    Expr::bin(BinOp::And, Expr::reg(19, 64), Expr::number(0xff)),
                    0x20,
                )],
            ),
        ],
    );
    ir.code.landing_pads = vec![(0x10, vec![(0x0, 0xc)])];
    let demands = entry_demands(&ir, &[u64::MAX]).expect("demands");
    assert_eq!(demands.get(&19), Some(&u64::MAX));
    assert_unobserved_matches_demands("a landing pad", &ir, &[u64::MAX]);
    // Without the edge to it, the pad's block starts from the entry values too.
    ir.code.landing_pads = Vec::new();
    assert_eq!(
        entry_demands(&ir, &[u64::MAX]).expect("demands").get(&19),
        Some(&u64::MAX)
    );
    assert_unobserved_matches_demands("an unreached block", &ir, &[u64::MAX]);
    ir.code.landing_pads = vec![(0x30, vec![(0x0, 0xc)])];
    assert_eq!(entry_demands(&ir, &[u64::MAX]), None);
    assert_unobserved_matches_demands("a pad outside the blocks", &ir, &[u64::MAX]);
}

/// A machine instruction reads what was stored where it loads from.
#[test]
fn stored_bits_a_machine_instruction_loads_are_demanded() {
    let loaded = Stmt::machine(
        vlk_ir::ir::MachineInstruction::LoadLanes { lanes: 4, bits: 32 },
        vec![stack_at(-16), Expr::number(0xf)],
        vec![RegRef::new(2, 64)],
    );
    let ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            store(stack_at(-16), Expr::reg(7, 64), 8),
            store(stack_at(-8), Expr::reg(6, 64), 8),
            store(stack_at(-24), Expr::reg(3, 64), 8),
            loaded,
            ret(Expr::reg(2, 64)),
        ],
    );
    let demands = entry_demands(&ir, &[u64::MAX]).expect("demands");
    let read = |register: RegisterIndex| demands.get(&register).copied().unwrap_or(0);
    assert_eq!([read(7), read(6), read(3)], [u64::MAX, u64::MAX, 0]);
}

/// A callee of Go's assembly reads its arguments off the stack, named or not.
#[test]
fn what_an_assembly_callee_finds_on_the_stack_is_demanded() {
    for (convention, needed) in [
        (vlk_types::types::Convention::GoAbi0, u64::MAX),
        (vlk_types::types::Convention::GoAmd64, 0),
    ] {
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                store(stack_at(-8), Expr::reg(7, 64), 8),
                Call::to(0x2000, convention).with_args(Vec::new()).into(),
                ret(Expr::number(0)),
            ],
        );
        let demands = entry_demands(&ir, &[u64::MAX]).expect("demands");
        assert_eq!(
            demands.get(&7).copied().unwrap_or(0),
            needed,
            "{convention:?}"
        );
    }
}

/// The ABI extends a result to the whole register; a call whose result was cut to a word
/// says nothing of the rest.
#[test]
fn a_result_cut_to_a_word_is_not_taken_for_its_extension() {
    for (width, extended) in [(32, false), (64, true)] {
        let mut call = Call::to(0x2000, vlk_types::types::Convention::Lp64).with_args(vec![]);
        call.outputs = vec![vlk_ir::ir::CallOutput {
            register: 0,
            dest: RegRef::new(0, width),
        }];
        let mut ir =
            FunctionIr::single_block(Isa::RiscV64, vec![call.into(), ret(Expr::reg(0, 64))]);
        ir.calls.result_extensions.callees.insert(
            0x2000,
            vlk_types::types::Extension {
                bits: 32,
                width: 64,
                signed: true,
            },
        );
        let ssa = build(&ir).expect("SSA form");
        assert_eq!(super::extended_values(&ssa).len(), usize::from(extended));
    }
}

#[test]
fn an_operation_on_32_bits_reads_the_low_half_of_a_register() {
    // x0 / 3 and x0 < 3 at 32 bits, and an unsigned x0 of 32 bits as a double
    let x0 = || Expr::reg(32, 64);
    let quotient = Expr::Bin {
        op: BinOp::DivU,
        lhs: Box::new(x0()),
        rhs: Box::new(Expr::number(3)),
        width: 32,
    };
    let compared = Expr::Select(Box::new(Select {
        cond: Cond::Cc,
        lhs: (x0()),
        rhs: (Expr::number(3)),
        then: (Expr::number(1)),
        els: (Expr::number(0)),
        width: 32,
    }));
    let float = Expr::Apply {
        op: Operation::IntToFloat {
            to: Precision::Double,
            bits: 32,
            signed: false,
        },
        args: Box::new([x0()]),
    };
    for value in [quotient, compared, float] {
        assert_eq!(
            super::read_for(&value, 32, u64::MAX),
            Some(0xffff_ffff),
            "{value:?}"
        );
    }
    assert_eq!(super::read_for(&x0(), 33, u64::MAX), None);
}

#[test]
fn an_operation_on_half_the_lanes_reads_that_half_of_a_register() {
    let widen = |high| Operation::Widen {
        bits: 16,
        signed: true,
        high,
    };
    for (op, read) in [
        (Operation::InterleaveLow(32), 0xffff_ffff),
        (Operation::InterleaveHigh(8), 0xffff_ffff_0000_0000),
        (widen(false), 0xffff_ffff),
        (widen(true), 0xffff_ffff_0000_0000),
    ] {
        let args = if matches!(op, Operation::Widen { .. }) {
            vec![Expr::reg(32, 64)]
        } else {
            vec![Expr::reg(33, 64), Expr::reg(32, 64)]
        };
        let value = Expr::apply(op, args);
        assert_eq!(super::read_for(&value, 32, u64::MAX), Some(read), "{op:?}");
    }
}

#[test]
fn an_operation_none_of_whose_bits_are_read_reads_nothing() {
    let sum = Expr::apply(
        Operation::FloatAdd(Precision::Single),
        vec![Expr::reg(32, 64), Expr::reg(33, 64)],
    );
    let above = Expr::Bin {
        op: BinOp::Shl,
        lhs: Box::new(sum),
        rhs: Box::new(Expr::number(32)),
        width: 64,
    };
    assert_eq!(super::read_for(&above, 32, 0xffff_ffff), Some(0));
    assert_eq!(super::read_for(&above, 32, u64::MAX), Some(0xffff_ffff));
}
