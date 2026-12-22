use vlk_arch::arch::aarch64::V0;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Expr, FunctionIr, Stmt};
use vlk_types::types::{CType, Param};

/// `f(d0)` under a landing pad, which returns: the function reads its
/// float parameter only as the double it passes on.
fn passed_on_under_a_landing_pad(argument: Expr) -> FunctionIr {
    let call = Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x2000),
        through: None,
        convention: vlk_types::types::Convention::Aapcs64,
        args: Some(vec![argument]),
        floats_named: true,
        outputs: Vec::new(),
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: Some(0x0),
    };
    let returned = |at: u64| Stmt::Ret {
        value: Expr::Const(0),
        at: Some(at),
    };
    let mut ir = FunctionIr::single_block(Isa::AArch64, vec![call, returned(0x4)]);
    ir.blocks.push(Block {
        start: 0x10,
        stmts: vec![returned(0x10)],
    });
    ir.landing_pads = vec![(0x10, vec![(0x0, 0x4)])];
    ir.params = vec![Param {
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
    assert_eq!(ir.params[0].ty, CType::Named("double".into()));
    assert!(captured.contains(&V0));
}

#[test]
fn a_single_read_past_its_bits_under_a_landing_pad_is_a_whole_register() {
    let mut ir = passed_on_under_a_landing_pad(Expr::bin(
        vlk_ir::ir::BinOp::Shr,
        Expr::reg(V0, 64),
        Expr::Const(1),
    ));
    ir.params[0].ty = CType::Named("float".into());
    super::physical_float_parameters(&mut ir, &super::Prototypes::default());
    assert_eq!(ir.params[0].ty, CType::U64);
}

#[test]
fn a_float_passed_on_whole_to_a_callee_taking_a_float_stays_one() {
    let float = || CType::Named("float".into());
    let double = || CType::Named("double".into());
    let kept = |parameters: Vec<CType>, position: usize| {
        let mut ir = passed_on_under_a_landing_pad(Expr::reg(V0, 64));
        ir.params[0].ty = float();
        let Stmt::Call { args, .. } = &mut ir.blocks[0].stmts[0] else {
            unreachable!("the function begins with its call");
        };
        *args = Some(
            (0..parameters.len())
                .map(|at| {
                    if at == position {
                        Expr::reg(V0, 64)
                    } else {
                        Expr::Const(0)
                    }
                })
                .collect(),
        );
        let mut prototypes = super::Prototypes::default();
        prototypes.parameters.insert(0x2000, parameters);
        super::physical_float_parameters(&mut ir, &prototypes);
        ir.params[0].ty == float()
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
