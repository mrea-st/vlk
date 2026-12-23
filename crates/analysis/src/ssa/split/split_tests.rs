use super::split_variables;
use vlk_base::target::Isa;
use vlk_ir::ir::VARIABLE_BASE;
use vlk_ir::ir::{BinOp, Block, Call, Cond, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_types::types::{CType, Param};

const RSI: u16 = 6;

fn function(blocks: Vec<Vec<Stmt>>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
    ir.blocks = blocks
        .into_iter()
        .enumerate()
        .map(|(index, stmts)| Block {
            start: 0x10 * index as u64,
            stmts,
        })
        .collect();
    ir.params = vec![Param {
        index: RSI,
        name: "n".to_owned(),
        ty: CType::U64,
    }];
    ir
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::assign(RegRef { index, width: 64 }, value)
}

fn counting_loop(start: Stmt) -> FunctionIr {
    let rsi = Expr::reg(RSI, 64);
    function(vec![
        vec![assign(0, rsi.clone()), start],
        vec![
            assign(RSI, Expr::bin(BinOp::Add, rsi.clone(), Expr::Const(1))),
            Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: Cond::Ne,
                    lhs: rsi.clone(),
                    rhs: Expr::reg(0, 64),
                    target: 0x10,
                },
            },
        ],
        vec![Stmt::ret(rsi)],
    ])
}

#[test]
fn a_counter_reusing_a_dead_parameter_is_a_variable_of_its_own() {
    let mut ir = counting_loop(assign(RSI, Expr::Const(0)));
    split_variables(&mut ir, &[RSI]);
    let variable = Expr::reg(VARIABLE_BASE, 64);
    assert!(
        matches!(&ir.blocks[0].stmts[0].kind, StmtKind::Assign { value, .. } if *value == Expr::reg(RSI, 64))
    );
    assert!(
        matches!(&ir.blocks[0].stmts[1].kind, StmtKind::Assign { dest, .. } if dest.index == VARIABLE_BASE)
    );
    assert!(
        matches!(&ir.blocks[2].stmts[0].kind, StmtKind::Ret { value, .. } if *value == variable),
        "{}",
        ir.render()
    );
}

#[test]
fn a_named_local_splits_again_when_its_phi_is_gone() {
    let variable = VARIABLE_BASE;
    let mut ir = function(vec![vec![
        assign(variable, Expr::Const(7)),
        Stmt::store(Expr::reg(RSI, 64), Expr::reg(variable, 64), 8),
        assign(
            variable,
            Expr::bin(BinOp::Add, Expr::reg(RSI, 64), Expr::Const(8)),
        ),
        Stmt::ret(Expr::Load {
            addr: Box::new(Expr::reg(variable, 64)),
            width: 1,
            signed: false,
        }),
    ]]);
    ir.variable_registers.insert(variable, 0);
    split_variables(&mut ir, &[variable]);
    assert!(
        matches!(&ir.blocks[0].stmts[0].kind, StmtKind::Assign { dest, .. } if dest.index == variable)
    );
    assert!(
        matches!(&ir.blocks[0].stmts[2].kind, StmtKind::Assign { dest, .. } if dest.index == variable + 1)
    );
    assert_eq!(ir.variable_registers.get(&(variable + 1)), Some(&0));
    let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("v1 = 7;"), "{text}");
    assert!(text.contains("*v2"), "{text}");
    let before = ir.render();
    split_variables(&mut ir, &[variable, variable + 1]);
    assert_eq!(ir.render(), before);
}

#[test]
fn disconnected_reads_keep_the_first_defined_local_name() {
    let variable = VARIABLE_BASE;
    let mut ir = function(vec![
        vec![
            assign(variable, Expr::Const(7)),
            Stmt::ret(Expr::reg(variable, 64)),
        ],
        vec![Stmt::ret(Expr::reg(variable, 64))],
    ]);
    ir.variable_registers.insert(variable, 0);
    let before = ir.render();
    super::split_render_variables(&mut ir, &[variable]);
    assert_eq!(ir.render(), before);
}

#[test]
fn a_parameter_the_loop_updates_keeps_its_register() {
    // The loop starts from the parameter itself.
    let mut ir = counting_loop(assign(1, Expr::Const(0)));
    let before = ir.render();
    split_variables(&mut ir, &[RSI]);
    assert_eq!(ir.render(), before);
}

/// Copies eight or sixteen bytes from rdi to rsi through xmm0, then calls
/// through rax, which may take floating-point arguments.
fn copy_through_xmm0(both_halves: bool) -> FunctionIr {
    const XMM0: u16 = 18;
    let at =
        |base: u16, offset: u64| Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::Const(offset));
    let load = |addr: Expr| Expr::Load {
        addr: Box::new(addr),
        width: 8,
        signed: false,
    };
    let store = |value: Expr, addr: Expr| Stmt::store(addr, value, 8);
    let mut stmts = vec![assign(XMM0, load(Expr::reg(7, 64)))];
    if both_halves {
        stmts.push(assign(XMM0 + 1, load(at(7, 8))));
    }
    stmts.push(store(Expr::reg(XMM0, 64), Expr::reg(RSI, 64)));
    if both_halves {
        stmts.push(store(Expr::reg(XMM0 + 1, 64), at(RSI, 8)));
    }
    stmts.push(Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            through: Some(Expr::reg(0, 64)),
            outputs: vlk_ir::ir::fallback_call_outputs(
                vlk_types::types::Convention::SysV,
                vlk_base::target::Isa::X86_64,
                None,
            ),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::SysV,
            )
        }),
    });
    stmts.push(Stmt::ret(Expr::Const(0)));
    let mut ir = function(vec![stmts]);
    split_variables(&mut ir, &[XMM0, XMM0 + 1]);
    ir
}

#[test]
fn sixteen_bytes_copied_through_a_vector_register_are_no_float_argument() {
    let ir = copy_through_xmm0(true);
    assert!(
        matches!(&ir.blocks[0].stmts[0].kind, StmtKind::Assign { dest, .. } if dest.index >= VARIABLE_BASE),
        "{}",
        ir.render()
    );
}

#[test]
fn a_scalar_loaded_into_a_float_argument_register_stays_there() {
    let ir = copy_through_xmm0(false);
    assert!(
        matches!(&ir.blocks[0].stmts[0].kind, StmtKind::Assign { dest, .. } if dest.index == 18),
        "{}",
        ir.render()
    );
}

#[test]
fn a_variable_that_divides_leaves_its_type_to_neither_part() {
    let (both, whole) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let store = |value: Expr| Stmt::store(Expr::reg(4, 64), value, 8);
    let mut ir = function(vec![vec![
        assign(both, Expr::Const(5)),
        store(Expr::reg(both, 64)),
        assign(both, Expr::reg(RSI, 64)),
        assign(whole, Expr::reg(RSI, 64)),
        store(Expr::reg(both, 64)),
        store(Expr::reg(whole, 64)),
        Stmt::ret(Expr::Const(0)),
    ]]);
    let text = CType::pointer_to(CType::int(1, true));
    for variable in [both, whole] {
        ir.variable_registers.insert(variable, 0);
        ir.value_types.insert(variable, text.clone());
        ir.pointer_values.push(variable);
    }
    super::split_render_variables(&mut ir, &[both, whole]);
    assert_eq!(
        ir.blocks[0].stmts[2],
        assign(VARIABLE_BASE + 2, Expr::reg(RSI, 64))
    );
    assert_eq!(ir.value_types.keys().copied().collect::<Vec<_>>(), [whole]);
    assert_eq!(ir.pointer_values, [whole]);
}
