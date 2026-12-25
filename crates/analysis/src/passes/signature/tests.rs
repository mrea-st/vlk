use vlk_arch::arch::aarch64::V0;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::{CType, Param};

/// `f(d0)` under a landing pad, which returns: the function reads its
/// float parameter only as the double it passes on.
fn passed_on_under_a_landing_pad(argument: Expr) -> FunctionIr {
    let call = Stmt {
        at: Some(0x0),
        kind: StmtKind::Call(Call {
            target: Some(0x2000),
            args: Some(vec![argument]),
            floats_named: true,
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        }),
    };
    let returned = |at: u64| Stmt {
        at: Some(at),
        kind: StmtKind::Ret {
            instruction: None,
            value: Expr::number(0),
        },
    };
    let mut ir = FunctionIr::single_block(Isa::AArch64, vec![call, returned(0x4)]);
    ir.code.blocks.push(Block {
        start: 0x10,
        stmts: vec![returned(0x10)],
    });
    ir.code.landing_pads = vec![(0x10, vec![(0x0, 0x4)])];
    ir.declaration.params = vec![Param {
        index: V0,
        name: "a0".into(),
        ty: CType::Named("double".into()),
    }];
    ir
}

#[test]
fn a_float_parameter_read_as_a_float_stays_one_under_a_landing_pad() {
    let mut ir = passed_on_under_a_landing_pad(Expr::reg(V0, 64));
    let captured = super::physical_float_parameters(&mut ir, &super::Prototypes::default());
    assert_eq!(ir.declaration.params[0].ty, CType::Named("double".into()));
    assert!(captured.contains(&V0));
}

#[test]
fn a_float_parameter_no_call_names_stays_one() {
    let mut ir = passed_on_under_a_landing_pad(Expr::number(1));
    let StmtKind::Call(Call { floats_named, .. }) = &mut ir.code.blocks[0].stmts[0].kind else {
        unreachable!("the function begins with its call");
    };
    *floats_named = false;
    super::physical_float_parameters(&mut ir, &super::Prototypes::default());
    assert_eq!(ir.declaration.params[0].ty, CType::Named("double".into()));
}

#[test]
fn a_single_read_past_its_bits_under_a_landing_pad_is_a_whole_register() {
    let mut ir = passed_on_under_a_landing_pad(Expr::bin(
        vlk_ir::ir::BinOp::Shr,
        Expr::reg(V0, 64),
        Expr::number(1),
    ));
    ir.declaration.params[0].ty = CType::Named("float".into());
    super::physical_float_parameters(&mut ir, &super::Prototypes::default());
    assert_eq!(ir.declaration.params[0].ty, CType::U64);
}

#[test]
fn a_float_passed_on_whole_to_a_callee_taking_a_float_stays_one() {
    let float = || CType::Named("float".into());
    let double = || CType::Named("double".into());
    let kept = |parameters: Vec<CType>, position: usize| {
        let mut ir = passed_on_under_a_landing_pad(Expr::reg(V0, 64));
        ir.declaration.params[0].ty = float();
        let StmtKind::Call(Call { args, .. }) = &mut ir.code.blocks[0].stmts[0].kind else {
            unreachable!("the function begins with its call");
        };
        *args = Some(
            (0..parameters.len())
                .map(|at| {
                    if at == position {
                        Expr::reg(V0, 64)
                    } else {
                        Expr::number(0)
                    }
                })
                .collect(),
        );
        let mut prototypes = super::Prototypes::default();
        prototypes.parameters.insert(0x2000, parameters);
        super::physical_float_parameters(&mut ir, &prototypes);
        ir.declaration.params[0].ty == float()
    };
    assert!(kept(vec![float()], 0));
    assert!(kept(vec![float(), CType::I32], 1));
    assert!(kept(vec![CType::I32, double(), float()], 2));
    // A callee reading the whole register, and one whose declared order
    // does not tell which float the argument is.
    assert!(!kept(vec![double()], 0));
    assert!(!kept(vec![CType::I32, double(), float()], 1));
    assert!(!kept(vec![double(), float(), CType::I32], 1));
}

#[test]
fn a_float_written_into_the_register_of_a_parameter_is_passed_alone() {
    let float = || CType::Named("float".into());
    let converted = Expr::apply(
        vlk_ir::ir::Operation::IntToFloat {
            signed: true,
            bits: 32,
            to: vlk_types::types::Precision::Single,
        },
        vec![Expr::reg(1, 64)],
    );
    let upper = Expr::bin(
        vlk_ir::ir::BinOp::And,
        Expr::reg(V0, 64),
        Expr::number(0xffff_ffff_0000_0000),
    );
    let mut ir =
        passed_on_under_a_landing_pad(Expr::bin(vlk_ir::ir::BinOp::Or, upper, converted.clone()));
    ir.declaration.params[0].ty = float();
    let mut prototypes = super::Prototypes::default();
    prototypes.parameters.insert(0x2000, vec![float()]);
    super::physical_float_parameters(&mut ir, &prototypes);
    assert_eq!(ir.declaration.params[0].ty, float());
    let StmtKind::Call(Call { args, .. }) = &ir.code.blocks[0].stmts[0].kind else {
        unreachable!("the function begins with its call");
    };
    assert_eq!(*args, Some(vec![converted.low(32)]));
}

#[test]
fn a_float_parameter_beside_a_switch_without_a_default_keeps_its_type() {
    let typed = |returned: Expr| {
        let mut ir = passed_on_under_a_landing_pad(Expr::number(1));
        ir.code.landing_pads.clear();
        ir.code.blocks[0].stmts.truncate(1);
        ir.code.blocks[0].stmts.push(Stmt {
            at: Some(0x4),
            kind: StmtKind::Switch {
                width: 64,
                index: Expr::reg(1, 64),
                cases: vec![(0, 0x10), (1, 0x10)],
                default: None,
                open: false,
            },
        });
        ir.code.blocks[1].stmts = vec![Stmt::ret(returned)];
        ir.declaration.params[0].ty = CType::Named("float".into());
        super::physical_float_parameters(&mut ir, &super::Prototypes::default());
        ir.declaration.params[0].ty.clone()
    };
    let float = CType::Named("float".into());
    assert_eq!(typed(Expr::number(0)), float);
    assert_eq!(typed(Expr::reg(V0, 64).low(32)), float);
    let upper = Expr::bin(vlk_ir::ir::BinOp::Shr, Expr::reg(V0, 64), Expr::number(32));
    assert_eq!(typed(upper), CType::U64);
}
