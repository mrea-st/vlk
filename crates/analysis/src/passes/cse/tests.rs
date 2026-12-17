use super::cse;
use vlk_base::target::Isa;
use vlk_eval::eval::{self, Outcome, Setup};
use vlk_ir::ir::{
    BinOp, Block, Cond, Expr, FunctionIr, Operation, RegRef, Rounding, Stmt, TEMP_BASE,
    VARIABLE_BASE,
};
use vlk_types::types::{CType, Param, Precision};

const ANSWER: u64 = 0xfedc_ba98_7654_3210;

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    }
}

fn repeated(input: u16, addend: u64) -> Expr {
    let value = Expr::bin(BinOp::Add, Expr::reg(input, 64), Expr::Const(addend));
    Expr::bin(BinOp::Mul, value.clone(), value)
}

fn twice(value: Expr) -> Expr {
    Expr::bin(BinOp::Add, value.clone(), value)
}

fn choose(then: Expr, els: Expr) -> Expr {
    Expr::Select {
        cond: Cond::Eq,
        lhs: Box::new(Expr::reg(7, 64)),
        rhs: Box::new(Expr::Const(0)),
        then: Box::new(then),
        els: Box::new(els),
    }
}

fn function(value: Expr) -> FunctionIr {
    FunctionIr::single_block(Isa::X86_64, vec![Stmt::Ret { value, at: None }])
}

fn run(ir: &FunctionIr, registers: &[(u16, u64)]) -> Outcome {
    eval::run(
        ir,
        &Setup {
            seed: 0,
            convention: eval::Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers,
            memory: &[],
            step_limit: 4096,
        },
    )
}

/// Runs `original` once and twice through `cse` on every input set, which
/// must give the same outcome each time; returns the IR after one run.
fn compare(name: &str, original: &FunctionIr, inputs: &[&[(u16, u64)]]) -> FunctionIr {
    let mut once = original.clone();
    cse(&mut once);
    let mut twice = once.clone();
    cse(&mut twice);
    for registers in inputs {
        let before = run(original, registers);
        assert_eq!(
            run(&once, registers),
            before,
            "{name}: {registers:x?}\n{}",
            once.render()
        );
        assert_eq!(
            run(&twice, registers),
            before,
            "{name}: {registers:x?}\n{}",
            twice.render()
        );
    }
    once
}

fn definitions(ir: &FunctionIr) -> Vec<&Expr> {
    ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match stmt {
            Stmt::Assign { value, .. } => Some(value),
            _ => None,
        })
        .collect()
}

#[test]
fn cse_preserves_an_existing_temporary_used_in_a_later_block() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(TEMP_BASE, Expr::Const(0xfedc_ba98_7654_3210)),
            assign(2, repeated(7, 1)),
            Stmt::Br {
                target: Some(1),
                at: None,
            },
        ],
    );
    ir.blocks.push(Block {
        start: 1,
        stmts: vec![Stmt::Ret {
            value: Expr::bin(BinOp::Add, Expr::reg(TEMP_BASE, 64), Expr::reg(2, 64)),
            at: None,
        }],
    });
    let original = ir.clone();
    cse(&mut ir);
    for input in [0u64, 2, 0x8000_0000, 0xffff_ffff_ffff_ffff] {
        let before = run(&original, &[(7, input)]);
        assert!(matches!(&before, Outcome::Return { .. }), "{before:?}");
        assert_eq!(run(&ir, &[(7, input)]), before);
    }
    assert_eq!(
        ir.blocks[0]
            .stmts
            .iter()
            .filter(|stmt| { matches!(stmt, Stmt::Assign { dest, .. } if dest.index == TEMP_BASE) })
            .count(),
        1
    );
}

#[test]
fn cse_processes_each_original_statement_once() {
    let leaf = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::Const(1));
    let product = Expr::bin(BinOp::Mul, leaf.clone(), leaf.clone());
    let value = Expr::bin(
        BinOp::Add,
        product.clone(),
        Expr::bin(BinOp::Add, product, leaf),
    );
    let original = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(2, value),
            Stmt::Ret {
                value: Expr::reg(2, 64),
                at: None,
            },
        ],
    );
    let mut changed = original.clone();
    cse(&mut changed);
    for input in [0u64, 2, 0x8000_0000, u64::MAX] {
        let before = run(&original, &[(7, input)]);
        assert!(matches!(&before, Outcome::Return { .. }), "{before:?}");
        assert_eq!(run(&changed, &[(7, input)]), before);
    }
    // The leaf and the product each bound once, beside the original
    // assignment.
    assert_eq!(definitions(&changed).len(), 3, "{}", changed.render());
}

#[test]
fn cse_binds_a_repeated_subtree_once_rather_than_its_parts() {
    let address = Expr::bin(
        BinOp::Add,
        Expr::reg(7, 64),
        Expr::bin(BinOp::Mul, Expr::reg(6, 64), Expr::Const(8)),
    );
    let load = Expr::Load {
        addr: Box::new(address.clone()),
        width: 8,
        signed: false,
    };
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::Store {
                addr: address.clone(),
                value: Expr::bin(BinOp::Or, load, Expr::Const(1)),
                width: 8,
                at: None,
            },
            Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            },
        ],
    );
    cse(&mut ir);
    assert_eq!(definitions(&ir), [&address]);
}

#[test]
fn cse_repeated_on_the_same_ir_keeps_a_live_generated_temporary() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(2, repeated(7, 1)),
            Stmt::Ret {
                value: Expr::reg(2, 64),
                at: None,
            },
        ],
    );
    cse(&mut ir);
    let first_temp = match &ir.blocks[0].stmts[0] {
        Stmt::Assign { dest, .. } => dest.index,
        other => panic!("missing temporary: {other:?}"),
    };
    assert!((TEMP_BASE..VARIABLE_BASE).contains(&first_temp));
    ir.blocks[0].stmts.insert(1, assign(3, repeated(6, 2)));
    *ir.blocks[0].stmts.last_mut().unwrap() = Stmt::Ret {
        value: Expr::bin(BinOp::Add, Expr::reg(2, 64), Expr::reg(3, 64)),
        at: None,
    };
    let before = ir.clone();
    cse(&mut ir);
    cse(&mut ir);
    let mut optimized = before.clone();
    crate::passes::optimize(&mut optimized, false);
    crate::passes::optimize(&mut optimized, false);
    for (left, right) in [(2u64, 5u64), (0x1234_5678_9abc_def0, u64::MAX)] {
        let registers = [(7, left), (6, right)];
        let outcome = run(&before, &registers);
        assert!(matches!(&outcome, Outcome::Return { .. }), "{outcome:?}");
        assert_eq!(run(&ir, &registers), outcome);
        assert_eq!(run(&optimized, &registers), outcome);
    }
    assert_eq!(
        ir.blocks[0]
            .stmts
            .iter()
            .filter(|stmt| {
                matches!(stmt, Stmt::Assign { dest, .. } if dest.index == first_temp)
            })
            .count(),
        1
    );
}

#[test]
fn cse_retains_defined_expressions_when_temporary_slots_run_out() {
    let left = repeated(7, 1);
    let right = repeated(6, 2);
    for available in [None, Some(TEMP_BASE + 2)] {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                assign(2, Expr::bin(BinOp::Add, left.clone(), right.clone())),
                Stmt::Ret {
                    value: Expr::reg(2, 64),
                    at: None,
                },
            ],
        );
        ir.params = (TEMP_BASE..VARIABLE_BASE)
            .filter(|index| Some(*index) != available)
            .map(|index| Param {
                index,
                name: format!("p{index}"),
                ty: CType::U64,
            })
            .collect();
        let original = ir.clone();
        cse(&mut ir);
        for (left, right) in [(2u64, 5u64), (u64::MAX, 0x8000_0000)] {
            let registers = [(7, left), (6, right)];
            let before = run(&original, &registers);
            assert!(matches!(&before, Outcome::Return { .. }), "{before:?}");
            assert_eq!(run(&ir, &registers), before);
        }
        let generated: Vec<_> = ir.blocks[0]
            .stmts
            .iter()
            .filter_map(|stmt| match stmt {
                Stmt::Assign { dest, .. } if dest.index >= TEMP_BASE => Some(dest.index),
                _ => None,
            })
            .collect();
        assert_eq!(generated, available.into_iter().collect::<Vec<_>>());
        if available.is_none() {
            assert_eq!(ir.render(), original.render());
        }
    }
}

#[test]
fn temporary_slots_exclude_all_fixed_roles_and_actual_register_uses() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(TEMP_BASE, Expr::reg(TEMP_BASE + 1, 64)),
            Stmt::Unsupported {
                at: None,
                text: String::new(),
                writes: Some(vec![TEMP_BASE + 2]),
            },
            Stmt::Ret {
                value: Expr::reg(TEMP_BASE + 3, 64),
                at: None,
            },
        ],
    );
    ir.blocks.push(Block {
        start: 1,
        stmts: vec![assign(TEMP_BASE + 4, Expr::Const(0))],
    });
    let pool = vlk_ir::ir::visit::unused_temporaries(&ir);
    assert!(pool.windows(2).all(|pair| pair[0] < pair[1]));
    assert!(
        pool.iter()
            .all(|index| (TEMP_BASE..VARIABLE_BASE).contains(index))
    );
    for register in vlk_ir::ir::FLAG_OPERANDS
        .into_iter()
        .chain(vlk_ir::ir::FLAG_CARRIED)
        .chain([
            vlk_ir::ir::EXCHANGE,
            vlk_ir::ir::SWITCH_INDEX,
            vlk_ir::ir::EXCEPTION,
            vlk_ir::ir::SELECTOR,
        ])
        .chain(TEMP_BASE..TEMP_BASE + 5)
    {
        assert!(!pool.contains(&register), "reserved or used: {register}");
    }
    assert_eq!(pool.first(), Some(&(TEMP_BASE + 5)));
}

#[test]
fn cse_skips_fixed_slots_when_one_statement_needs_many_bindings() {
    let value = (1..=70).fold(Expr::Const(0), |sum, addend| {
        Expr::bin(BinOp::Add, sum, repeated(7, addend))
    });
    let original = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(2, value),
            Stmt::Ret {
                value: Expr::reg(2, 64),
                at: None,
            },
        ],
    );
    let mut changed = original.clone();
    cse(&mut changed);
    let generated: Vec<_> = changed.blocks[0]
        .stmts
        .iter()
        .filter_map(|stmt| match stmt {
            Stmt::Assign { dest, .. } if dest.index >= TEMP_BASE => Some(dest.index),
            _ => None,
        })
        .collect();
    assert_eq!(generated.len(), 70);
    for reserved in vlk_ir::ir::FLAG_OPERANDS
        .into_iter()
        .chain(vlk_ir::ir::FLAG_CARRIED)
        .chain([
            vlk_ir::ir::EXCHANGE,
            vlk_ir::ir::SWITCH_INDEX,
            vlk_ir::ir::EXCEPTION,
            vlk_ir::ir::SELECTOR,
        ])
    {
        assert!(!generated.contains(&reserved));
    }
    for input in [2u64, 0xffff_ffff_ffff_fffe] {
        let before = run(&original, &[(7, input)]);
        assert!(matches!(&before, Outcome::Return { .. }), "{before:?}");
        assert_eq!(run(&changed, &[(7, input)]), before);
    }
}

/// Only what every input may evaluate leaves a `Select` arm: a division,
/// a load or an opaque operation the arm guards stays in it, so an input
/// that takes the other arm never faults.
#[test]
fn cse_binds_out_of_an_arm_only_what_cannot_fault() {
    let quotient = Expr::bin(BinOp::DivU, Expr::reg(6, 64), Expr::reg(1, 64));
    let unselected: &[(u16, u64)] = &[(7, 0), (6, 42), (1, 0)];
    let selected: &[(u16, u64)] = &[(7, 1), (6, 42), (1, 7)];
    let failing: &[(u16, u64)] = &[(7, 1), (6, 42), (1, 0)];
    /// A name, the function, the expressions cse binds, and the inputs.
    type Row<'a> = (String, FunctionIr, Vec<Expr>, Vec<&'a [(u16, u64)]>);
    let mut rows: Vec<Row<'_>> = Vec::new();
    for op in [BinOp::DivS, BinOp::DivU, BinOp::ModS, BinOp::ModU] {
        let operation = Expr::bin(op, Expr::reg(6, 64), Expr::reg(1, 64));
        rows.push((
            format!("{op:?} in the arm a nonzero condition selects"),
            function(choose(Expr::Const(ANSWER), twice(operation.clone()))),
            Vec::new(),
            vec![unselected, selected, failing],
        ));
        rows.push((
            format!("{op:?} in the arm a zero condition selects"),
            function(choose(twice(operation), Expr::Const(ANSWER))),
            Vec::new(),
            vec![
                &[(7, 1), (6, 42), (1, 0)],
                &[(7, 0), (6, 42), (1, 7)],
                &[(7, 0), (6, 42), (1, 0)],
            ],
        ));
    }
    for remainder in [false, true] {
        for (high, low) in [(0, 7), (1, 0)] {
            let operation = Expr::apply(
                Operation::WideDivide {
                    signed: false,
                    remainder,
                    bits: 64,
                },
                vec![Expr::Const(high), Expr::Const(low), Expr::reg(1, 64)],
            );
            rows.push((
                format!("a wide division of {high:#x}:{low:#x}, remainder {remainder}"),
                function(choose(Expr::Const(ANSWER), twice(operation))),
                Vec::new(),
                vec![
                    &[(7, 0), (1, 0)],
                    &[(7, 1), (1, 0)],
                    &[(7, 0), (1, 1)],
                    &[(7, 1), (1, 1)],
                ],
            ));
        }
    }
    rows.push((
        "a comparison of a division nested in an arm".into(),
        function(choose(
            Expr::Const(ANSWER),
            Expr::Select {
                cond: Cond::Eq,
                lhs: Box::new(twice(quotient.clone())),
                rhs: Box::new(Expr::Const(12)),
                then: Box::new(Expr::Const(3)),
                els: Box::new(Expr::Const(5)),
            },
        )),
        Vec::new(),
        vec![unselected, selected],
    ));
    let load = Expr::Load {
        addr: Box::new(Expr::reg(6, 64)),
        width: 8,
        signed: false,
    };
    rows.push((
        "a load in an arm".into(),
        function(choose(Expr::Const(ANSWER), twice(load))),
        Vec::new(),
        vec![
            &[(7, 0), (6, 0x3000_0000_2000)],
            &[(7, 1), (6, 0x3000_0000_2000)],
        ],
    ));
    for operation in [
        Expr::apply(
            Operation::FloatDiv(Precision::Double),
            vec![Expr::reg(6, 64), Expr::reg(1, 64)],
        ),
        Expr::apply(
            Operation::FloatSqrt(Precision::Double),
            vec![Expr::reg(6, 64)],
        ),
        Expr::apply(
            Operation::FloatToInt {
                signed: true,
                bits: 64,
                from: Precision::Double,
                invalid: vlk_ir::ir::Unrepresentable::constant(vlk_ir::ir::Limit::Least),
                rounding: Rounding::TowardZero,
            },
            vec![Expr::reg(6, 64)],
        ),
        Expr::apply(Operation::Results, vec![Expr::reg(6, 64), Expr::reg(1, 64)]),
        Expr::apply(Operation::PopCount(64), vec![Expr::reg(6, 64)]),
    ] {
        rows.push((
            format!("{operation:?} in an arm"),
            function(choose(Expr::Const(ANSWER), twice(operation))),
            Vec::new(),
            vec![
                &[(7, 0), (6, 0xbff0_0000_0000_0000), (1, 0)],
                &[(7, 1), (6, 0xbff0_0000_0000_0000), (1, 0)],
            ],
        ));
    }
    for op in [BinOp::Add, BinOp::Mul, BinOp::Xor, BinOp::Shl] {
        let operation = Expr::bin(op, Expr::reg(6, 64), Expr::Const(5));
        rows.push((
            format!("{op:?}, which cannot fault, in an arm"),
            function(choose(twice(operation.clone()), Expr::Const(ANSWER))),
            vec![operation],
            vec![&[(7, 0), (6, 3)], &[(7, 1), (6, u64::MAX)]],
        ));
    }
    let selection = choose(Expr::Const(ANSWER), twice(quotient.clone()));
    rows.push((
        "a whole select with a faulting arm it does not choose".into(),
        function(twice(selection.clone())),
        vec![selection],
        vec![unselected, selected],
    ));
    let addition = Expr::bin(BinOp::Add, Expr::reg(6, 64), Expr::Const(1));
    rows.push((
        "a repeated comparison operand".into(),
        function(Expr::Select {
            cond: Cond::Eq,
            lhs: Box::new(twice(addition.clone())),
            rhs: Box::new(Expr::Const(8)),
            then: Box::new(Expr::Const(ANSWER)),
            els: Box::new(Expr::Const(5)),
        }),
        vec![addition],
        vec![&[(6, 3)], &[(6, 4)]],
    ));
    rows.push((
        "a division evaluated before the arm repeats it".into(),
        function(Expr::bin(
            BinOp::Add,
            quotient.clone(),
            choose(Expr::Const(5), quotient.clone()),
        )),
        vec![quotient],
        vec![&[(7, 0), (6, 42), (1, 7)], &[(7, 1), (6, 42), (1, 7)]],
    ));
    let narrow = Expr::bin(BinOp::DivU, Expr::reg(6, 32), Expr::reg(1, 32));
    let wide_selected = choose(Expr::Const(ANSWER), twice(narrow));
    rows.push((
        "a wide constant beside a narrow division in the other arm".into(),
        function(twice(wide_selected)),
        Vec::new(),
        vec![
            &[(7, 0), (6, 42), (1, 7)],
            &[(7, 1), (6, 42), (1, 7)],
            &[(7, 0), (6, 42), (1, 0)],
        ],
    ));
    for (name, original, bindings, inputs) in rows {
        let changed = compare(&name, &original, &inputs);
        assert_eq!(
            definitions(&changed),
            bindings.iter().collect::<Vec<_>>(),
            "{name}: {}",
            changed.render()
        );
    }
}

#[test]
fn conditional_division_survives_repeated_full_optimization() {
    let quotient = Expr::bin(BinOp::DivU, Expr::reg(6, 64), Expr::reg(1, 64));
    let original = function(choose(Expr::Const(ANSWER), twice(quotient)));
    let mut optimized = original.clone();
    crate::passes::optimize(&mut optimized, false);
    crate::passes::optimize(&mut optimized, false);
    for (condition, divisor, expected) in [(0u64, 0u64, ANSWER), (1, 7, 12)] {
        let registers = [(7, condition), (6, 42), (1, divisor)];
        assert_eq!(
            run(&original, &registers),
            Outcome::Return {
                value: expected,
                calls: vec![],
                memory: Default::default(),
            }
        );
        assert_eq!(run(&optimized, &registers), run(&original, &registers));
    }
}

/// A shared value keeps the width its uses read it at, and no more bits
/// than they need.
#[test]
fn cse_binds_values_at_the_width_their_uses_read() {
    /// A name, the returned value, the inputs, and the widths cse binds.
    type Row = (String, Expr, Vec<(u16, u64)>, Vec<u8>);
    let mut rows: Vec<Row> = Vec::new();
    for (op, left, right) in [
        (BinOp::Add, 1u64, 0x7fff_ffffu64),
        (BinOp::Or, 0x8000, 0x8000_0000),
    ] {
        let operand = Expr::bin(op, Expr::reg(6, 16), Expr::reg(1, 32));
        rows.push((
            format!("{op:?} of mixed narrow widths under a signed division"),
            twice(Expr::bin(BinOp::DivS, operand, Expr::reg(2, 32))),
            vec![(6, left), (1, right), (2, 2)],
            vec![32],
        ));
    }
    rows.push((
        "a signed division of a constant expression".into(),
        twice(Expr::bin(
            BinOp::DivS,
            Expr::bin(BinOp::Add, Expr::Const(0xffff_ffff), Expr::Const(0)),
            Expr::reg(2, 32),
        )),
        vec![(2, 2)],
        vec![32],
    ));
    for (op, input, constant) in [
        (BinOp::Add, 0xffff_ffffu64, 1u64),
        (BinOp::Sub, 0, 1),
        (BinOp::Mul, 0xffff_ffff, 0xffff_ffff),
        (BinOp::Shl, 1, 32),
        (BinOp::Or, 0, 0x100_0000_0000),
    ] {
        rows.push((
            format!("{op:?} of a narrow input that gives a wider value"),
            twice(Expr::bin(op, Expr::reg(6, 32), Expr::Const(constant))),
            vec![(6, input)],
            Vec::new(),
        ));
    }
    for (bits, mask, input) in [(8u8, 0xffu64, 0x80u64), (16, 0xffff, 0x8000)] {
        let operand = Expr::bin(BinOp::And, Expr::reg(6, 64), Expr::Const(mask));
        rows.push((
            format!("a {bits}-bit mask under a {bits}-bit signed division"),
            twice(Expr::bin(BinOp::DivS, operand, Expr::reg(2, bits))),
            vec![(6, input), (2, 2)],
            vec![bits],
        ));
    }
    for (name, value, registers, widths) in rows {
        let changed = compare(&name, &function(value), &[&registers]);
        let bound: Vec<u8> = changed
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match stmt {
                Stmt::Assign { dest, .. } => Some(dest.width),
                _ => None,
            })
            .collect();
        assert_eq!(bound, widths, "{name}: {}", changed.render());
    }
}

#[test]
fn temporary_slots_exclude_function_annotations_and_call_registers() {
    use vlk_ir::ir::CallOutput;
    use vlk_types::types::{Access, CallKind, Convention, Structure};
    let temporary_register = |offset| TEMP_BASE + offset;
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![]);
    ir.params.push(Param {
        index: temporary_register(0),
        name: "p".into(),
        ty: CType::U64,
    });
    ir.signed_params.insert(temporary_register(1));
    ir.pointer_values.push(temporary_register(2));
    ir.value_types.insert(temporary_register(3), CType::U64);
    ir.variable_registers
        .insert(temporary_register(4), temporary_register(5));
    ir.accesses.push(Access {
        register: temporary_register(6),
        fields: vec![],
    });
    ir.structures.push(Structure {
        name: "s".into(),
        fields: vec![],
        size: None,
        elements: vec![temporary_register(7)],
    });
    ir.blocks[0].stmts.push(Stmt::Call {
        kind: CallKind::Invoke,
        target: None,
        through: Some(Expr::reg(temporary_register(8), 64)),
        convention: Convention::SysV,
        args: Some(vec![Expr::reg(temporary_register(9), 64)]),
        floats_named: true,
        outputs: vec![CallOutput {
            register: temporary_register(10),
            dest: RegRef {
                index: temporary_register(11),
                width: 64,
            },
        }],
        clobbers: Some(Default::default()),
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    });
    let pool = vlk_ir::ir::visit::unused_temporaries(&ir);
    for register in TEMP_BASE..temporary_register(12) {
        assert!(!pool.contains(&register), "named index: {register}");
    }
    assert_eq!(pool.first(), Some(&temporary_register(12)));
}
