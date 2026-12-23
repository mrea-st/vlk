use super::*;
use crate::ir::{BinOp, Cond, Operation};
use rustc_hash::FxHashSet;
use vlk_types::types::Precision;

#[test]
fn asking_about_one_register_agrees_with_the_set_of_writes() {
    let call = |convention: vlk_types::types::Convention, clobbers| Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x1000),
            args: Some(Vec::new()),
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
            ..Call::new(vlk_types::types::CallKind::Invoke, convention)
        }),
    };
    let mut few = vlk_types::types::Registers::default();
    for index in [0, 3, 19, 127] {
        few.insert(index);
    }
    let renamed = {
        let mut stmt = call(vlk_types::types::Convention::Aapcs64, None);
        if let StmtKind::Call(Call { outputs, .. }) = &mut stmt.kind {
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
        Stmt::assign(
            crate::ir::RegRef {
                index: 7,
                width: 32,
            },
            Expr::number(1),
        ),
        Stmt::machine(
            crate::ir::MachineInstruction::ArmBarrier { kind: 0, option: 0 },
            vec![Expr::reg(1, 64)],
            vec![
                crate::ir::RegRef {
                    index: 2,
                    width: 64,
                },
                crate::ir::RegRef {
                    index: crate::ir::TEMP_BASE,
                    width: 64,
                },
            ],
        ),
        Stmt::store(Expr::reg(1, 64), Expr::reg(2, 64), 8),
        Stmt {
            at: None,
            kind: StmtKind::Unsupported {
                text: String::new(),
                writes: None,
            },
        },
        Stmt {
            at: None,
            kind: StmtKind::Unsupported {
                text: String::new(),
                writes: Some(vec![5, 200]),
            },
        },
        Stmt::trap(),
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
fn a_shift_scales_only_below_the_width_of_a_register() {
    let index = Expr::reg(1, 64);
    let shifted = |by| Expr::bin(BinOp::Shl, index.clone(), Expr::number(by));
    for by in [0, 3, 32, 63] {
        assert_eq!(scaled(&shifted(by)), (&index, 1 << by));
    }
    for term in [&shifted(64), &index] {
        assert_eq!(scaled(term), (term, 1));
    }
    let product = Expr::bin(BinOp::Mul, index.clone(), Expr::number(24));
    assert_eq!(scaled(&product), (&index, 24));
}

#[test]
fn sum_terms_preserve_order_signs_and_unsplit_expressions() {
    let a = Expr::reg(1, 64);
    let b = Expr::reg(2, 64);
    let scaled = Expr::bin(BinOp::Mul, b.clone(), Expr::number(8));
    let difference = Expr::bin(BinOp::Sub, a.clone(), b);
    let sum = Expr::bin(
        BinOp::Add,
        Expr::bin(BinOp::Sub, a.clone(), Expr::number(5)),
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
                (&Expr::number(5), !negative),
                (&scaled, negative),
                (&difference, negative),
            ]
        );
    }
}

#[test]
fn register_collectors_cover_every_expression_and_keep_existing_reads() {
    let expression = Expr::choice(
        Cond::Eq,
        Expr::reg(1, 64),
        Expr::number(0),
        Expr::Load {
            addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(2, 64), Expr::reg(1, 64))),
            width: 8,
            signed: false,
        },
        Expr::apply(
            Operation::FloatAbs(Precision::Single),
            vec![Expr::SignExtend {
                value: Box::new(Expr::reg(3, 8)),
                width: 8,
            }],
        ),
    );
    let expected = FxHashSet::from_iter([1, 2, 3, 9]);
    let mut collected = FxHashSet::from_iter([9]);
    collect_reads(&expression, &mut collected);
    assert_eq!(collected, expected);
    let mut reads = FxHashSet::from_iter([9]);
    collect_reads(&expression, &mut reads);
    assert_eq!(reads, expected);
    let mut narrow = Expr::unfolded(BinOp::And, Expr::reg(1, 8), Expr::number(0xff));
    rename_registers(
        &mut narrow,
        &rustc_hash::FxHashMap::from_iter([(1, 2), (2, 3)]),
    );
    assert_eq!(
        narrow,
        Expr::unfolded(BinOp::And, Expr::reg(2, 8), Expr::number(0xff))
    );
}

#[test]
fn a_replaced_register_gives_the_bits_it_was_read_at() {
    use crate::ir::BinOp;
    let address = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(16));
    let read =
        |value: &Expr, width| super::substitute_values(Expr::reg(1, width), &[(1, value.clone())]);
    assert_eq!(read(&address, 64), address);
    assert_eq!(
        read(&address, 32),
        Expr::bin(BinOp::And, address, Expr::number(0xffff_ffff))
    );
    assert_eq!(read(&Expr::number(0x1_0000_0002), 32), Expr::number(2));
    assert_eq!(read(&Expr::reg(2, 64), 32), Expr::reg(2, 32));
    // The sum of two words may carry out of one.
    let sum = Expr::bin(BinOp::Add, Expr::reg(2, 32), Expr::reg(3, 32));
    assert_eq!(read(&sum, 64), sum);
    assert_eq!(
        read(&sum, 32),
        Expr::bin(BinOp::And, sum, Expr::number(0xffff_ffff))
    );
}

#[test]
fn a_division_by_a_known_number_faults_only_where_its_quotient_may_not_fit() {
    let by = |op, divisor| Expr::inferred(op, Expr::reg(0, 64), divisor);
    for (value, expected) in [
        (by(BinOp::DivU, Expr::reg(1, 64)), true),
        (by(BinOp::DivU, Expr::number(0)), true),
        (by(BinOp::DivU, Expr::number(10)), false),
        (by(BinOp::ModU, Expr::number(u64::MAX)), false),
        (by(BinOp::DivS, Expr::number(10)), false),
        (by(BinOp::DivS, Expr::number(u64::MAX)), true),
    ] {
        assert_eq!(faults(&value), expected, "{value:?}");
    }
}

#[test]
fn the_halves_of_a_value_are_found_in_either_order() {
    use super::super::{BinOp, Expr};
    let [low, high] = [1, 2].map(|register| Expr::reg(register, 32));
    let shifted = Expr::bin(BinOp::Shl, high.clone(), Expr::number(32));
    for (first, second) in [(&low, &shifted), (&shifted, &low)] {
        let joined = Expr::unfolded(BinOp::Or, first.clone(), second.clone());
        assert_eq!(super::halves(&joined), Some((&low, &high)));
    }
    assert_eq!(super::halves(&shifted), None);
}
