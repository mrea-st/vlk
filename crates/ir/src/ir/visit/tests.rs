use super::*;
use crate::ir::{BinOp, Cond, Operation};
use rustc_hash::FxHashSet;
use vlk_types::types::Precision;

#[test]
fn asking_about_one_register_agrees_with_the_set_of_writes() {
    let call = |convention: vlk_types::types::Convention, clobbers| Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention,
        args: Some(Vec::new()),
        floats_named: false,
        outputs: crate::ir::fallback_call_outputs(
            convention,
            if convention == vlk_types::types::Convention::Aapcs64 {
                vlk_base::target::Isa::AArch64
            } else {
                vlk_base::target::Isa::X86_64
            },
            None,
        ),
        clobbers,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    };
    let mut few = vlk_types::types::Registers::default();
    for index in [0, 3, 19, 127] {
        few.insert(index);
    }
    let renamed = {
        let mut stmt = call(vlk_types::types::Convention::Aapcs64, None);
        if let Stmt::Call { outputs, .. } = &mut stmt {
            for output in outputs {
                output.dest.index = crate::ir::VALUE_BASE + output.register;
            }
        }
        stmt
    };
    let statements = [
        call(vlk_types::types::Convention::Aapcs64, None),
        call(vlk_types::types::Convention::SysV, None),
        call(vlk_types::types::Convention::Aapcs64, Some(few)),
        call(
            vlk_types::types::Convention::GoAmd64,
            Some(vlk_types::types::Registers::default()),
        ),
        renamed,
        Stmt::Assign {
            at: None,
            dest: crate::ir::RegRef {
                index: 7,
                width: 32,
            },
            value: Expr::Const(1),
        },
        Stmt::Machine {
            at: None,
            instruction: crate::ir::MachineInstruction::ArmBarrier { kind: 0, option: 0 },
            inputs: vec![Expr::reg(1, 64)],
            outputs: vec![
                crate::ir::RegRef {
                    index: 2,
                    width: 64,
                },
                crate::ir::RegRef {
                    index: crate::ir::TEMP_BASE,
                    width: 64,
                },
            ],
        },
        Stmt::Store {
            at: None,
            addr: Expr::reg(1, 64),
            value: Expr::reg(2, 64),
            width: 8,
        },
        Stmt::Unsupported {
            at: None,
            text: String::new(),
            writes: None,
        },
        Stmt::Unsupported {
            at: None,
            text: String::new(),
            writes: Some(vec![5, 200]),
        },
        Stmt::Trap { at: None },
    ];
    let registers = (0..600).chain([
        crate::ir::TEMP_BASE,
        crate::ir::VARIABLE_BASE,
        crate::ir::VALUE_BASE,
        crate::ir::VALUE_BASE + 1,
        u16::MAX,
    ]);
    for register in registers {
        for stmt in &statements {
            assert_eq!(
                statement_writes_register(stmt, register),
                statement_writes(stmt).contains(&register),
                "{stmt:?}: register {register}"
            );
        }
    }
    let mut all = FxHashSet::default();
    for stmt in &statements {
        let (writes, reads) = statement_registers(stmt);
        let mut each = FxHashSet::default();
        for_each_read(stmt, |register| {
            each.insert(register);
        });
        assert_eq!(each, reads, "{stmt:?}");
        for register in 0..=u16::MAX {
            assert_eq!(
                statement_reads_register(stmt, register),
                reads.contains(&register),
                "{stmt:?} {register}"
            );
        }
        let joined: FxHashSet<u16> = writes.into_iter().chain(reads).collect();
        assert_eq!(statements_registers([stmt]), joined, "{stmt:?}");
        all.extend(joined);
    }
    assert_eq!(statements_registers(&statements), all);
    assert!(statements_registers(&[]).is_empty());
}

#[test]
fn sum_terms_preserve_order_signs_and_unsplit_expressions() {
    let a = Expr::reg(1, 64);
    let b = Expr::reg(2, 64);
    let scaled = Expr::bin(BinOp::Mul, b.clone(), Expr::Const(8));
    let difference = Expr::bin(BinOp::Sub, a.clone(), b);
    let sum = Expr::bin(
        BinOp::Add,
        Expr::bin(BinOp::Sub, a.clone(), Expr::Const(5)),
        Expr::bin(BinOp::Add, scaled.clone(), difference.clone()),
    );
    for negative in [false, true] {
        let mut terms = vec![(&a, false)];
        sum_terms(&sum, negative, &mut terms);
        assert_eq!(
            terms,
            vec![
                (&a, false),
                (&a, negative),
                (&Expr::Const(5), !negative),
                (&scaled, negative),
                (&difference, negative),
            ]
        );
    }
}

#[test]
fn register_collectors_cover_every_expression_and_keep_existing_reads() {
    let expression = Expr::Select {
        cond: Cond::Eq,
        lhs: Box::new(Expr::reg(1, 64)),
        rhs: Box::new(Expr::constant(0)),
        then: Box::new(Expr::Load {
            addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(2, 64), Expr::reg(1, 64))),
            width: 8,
            signed: false,
        }),
        els: Box::new(Expr::apply(
            Operation::FloatAbs(Precision::Single),
            vec![Expr::SignExtend {
                value: Box::new(Expr::reg(3, 8)),
                width: 8,
            }],
        )),
    };
    let expected = FxHashSet::from_iter([1, 2, 3, 9]);
    let mut collected = FxHashSet::from_iter([9]);
    collect_reads(&expression, &mut collected);
    assert_eq!(collected, expected);
    let mut reads = FxHashSet::from_iter([9]);
    expr_reads(&expression, &mut reads);
    assert_eq!(reads, expected);
    let mut narrow = Expr::Bin {
        op: BinOp::And,
        lhs: Box::new(Expr::reg(1, 8)),
        rhs: Box::new(Expr::Const(0xff)),
    };
    rename_registers(
        &mut narrow,
        &rustc_hash::FxHashMap::from_iter([(1, 2), (2, 3)]),
    );
    assert_eq!(
        narrow,
        Expr::Bin {
            op: BinOp::And,
            lhs: Box::new(Expr::reg(2, 8)),
            rhs: Box::new(Expr::Const(0xff)),
        }
    );
}
