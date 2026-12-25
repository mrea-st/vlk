use vlk_ir::ir::{Block, Call, Expr, FunctionIr, Stmt, StmtKind};

fn call(at: u64) -> Stmt {
    Stmt {
        at: Some(at),
        kind: StmtKind::Call(Call {
            target: Some(0x30),
            args: Some(Vec::new()),
            floats_named: true,
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::SysV,
            )
        }),
    }
}

#[test]
fn of_two_equal_calls_only_the_protected_one_unwinds_into_the_handler() {
    let mut original =
        FunctionIr::single_block(vlk_base::target::Isa::X86_64, vec![call(0x10), call(0x20)]);
    original.code.blocks[0].start = 0x10;
    let handler = Block {
        start: 0x40,
        stmts: vec![Stmt::ret(Expr::number(0))],
    };
    original.code.blocks.push(handler.clone());
    original.code.landing_pads = vec![(0x40, vec![(0x10, 0x18)])];
    let mut lowered = original.clone();
    let block = |start, stmt| Block {
        start,
        stmts: vec![stmt],
    };
    lowered.code.blocks = vec![
        block(0x1000, call(0x10)),
        block(0x2000, call(0x20)),
        handler,
    ];

    super::exception_edges(&original, &mut lowered);

    assert_eq!(pads_reached(&lowered), [vec![2], vec![], vec![]]);
}

/// The landing pads the calls of each block unwind into.
fn pads_reached(ir: &FunctionIr) -> Vec<Vec<usize>> {
    vlk_ir::ir::cfg::Cfg::of(ir)
        .unwinds
        .iter()
        .map(|unwinds| unwinds.iter().map(|unwind| unwind.pad).collect())
        .collect()
}

#[test]
fn a_call_that_stands_for_two_unwinds_into_the_handler_of_either() {
    let block = |start, stmts| Block { start, stmts };
    let mut original = FunctionIr::single_block(vlk_base::target::Isa::X86_64, Vec::new());
    original.code.blocks = vec![
        block(0x10, vec![call(0x10), Stmt::ret(Expr::number(0))]),
        block(0x20, vec![call(0x20), Stmt::ret(Expr::number(0))]),
        block(0x40, vec![Stmt::ret(Expr::number(0))]),
    ];
    original.code.landing_pads = vec![(0x40, vec![(0x20, 0x28)])];
    let mut lowered = original.clone();
    let mut shared = call(0x20);
    shared.at = None;
    lowered.code.blocks = vec![
        block(0x1000, vec![shared, Stmt::ret(Expr::number(0))]),
        block(0x40, vec![Stmt::ret(Expr::number(0))]),
    ];

    super::exception_edges(&original, &mut lowered);

    assert_eq!(pads_reached(&lowered), [vec![1], vec![]]);
}

#[test]
fn a_landing_pad_reads_the_variable_set_last_before_its_call() {
    use vlk_ir::ir::{RegRef, VALUE_BASE, VARIABLE_BASE};

    let variable = VARIABLE_BASE;
    let set = |value| {
        Stmt::assign(
            RegRef {
                index: variable,
                width: 64,
            },
            Expr::number(value),
        )
    };
    let show = || Stmt::store(Expr::number(0x5000), Expr::reg(variable, 64), 8);
    let mut original = FunctionIr::single_block(
        vlk_base::target::Isa::X86_64,
        vec![
            set(1),
            show(),
            set(2),
            call(0x10),
            Stmt::ret(Expr::number(0)),
        ],
    );
    original.code.blocks[0].start = 0x10;
    original.code.blocks.push(Block {
        start: 0x40,
        stmts: vec![Stmt::ret(Expr::reg(variable, 64))],
    });
    original.code.variable_registers.insert(variable, 3);
    original.code.landing_pads = vec![(0x40, vec![(0x10, 0x18)])];
    let mut lowered = original.clone();
    lowered.code.blocks[0].start = 0x1000;
    let mut locations = vec![(0, 0), (0, 2), (1, 0)];

    let shown = super::split(&original, &mut lowered, &mut locations);

    let written = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Assign { dest, .. } => dest.index,
        _ => VALUE_BASE,
    };
    let (first, last) = (written(&shown[0].0), written(&shown[1].0));
    assert_ne!(first, last);
    assert_eq!(shown[2].0, Stmt::ret(Expr::reg(last, 64)));
}

#[test]
fn unrelated_values_of_a_vector_half_are_variables_of_their_own() {
    const XMM0_HIGH: u16 = 19;
    let load = |offset: u64| Expr::Load {
        addr: Box::new(Expr::bin(
            vlk_ir::ir::BinOp::Add,
            Expr::reg(7, 64),
            Expr::number(offset),
        )),
        width: 8,
        signed: false,
    };
    let copy = |offset: u64| {
        [
            crate::testing::assign(XMM0_HIGH, load(offset)),
            Stmt::store(Expr::reg(6, 64), Expr::reg(XMM0_HIGH, 64), 8),
        ]
    };
    let mut stmts: Vec<Stmt> = copy(0).into();
    stmts.extend(copy(8));
    stmts.push(Stmt::ret(Expr::number(0)));
    let original = crate::testing::function(vlk_base::target::Isa::X86_64, vec![stmts]);
    let mut lowered = original.clone();
    super::split(&original, &mut lowered, &mut [(0, 0)]);
    let written: std::collections::BTreeSet<u16> = lowered.code.blocks[0]
        .stmts
        .iter()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, .. } => Some(dest.index),
            _ => None,
        })
        .collect();
    assert_eq!(written.len(), 2, "{}", lowered.render());
}
