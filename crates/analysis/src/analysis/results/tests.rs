use super::{Fate, fate};
use vlk_ir::ir::{Block, Expr, RegRef, Stmt};

fn after_call(rest: Vec<Stmt>) -> Fate {
    let blocks = vec![Block {
        start: 0,
        stmts: rest,
    }];
    let successors = vlk_ir::ir::cfg::block_successors(&blocks);
    fate(
        &blocks,
        &successors,
        0,
        0,
        &mut rustc_hash::FxHashMap::default(),
    )
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    }
}

#[test]
fn a_go_function_returns_as_many_values_as_its_callers_read() {
    for file in ["go_probe", "go_probe_arm64", "go_probe_arm64_1_27"] {
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/fixtures")
            .join(file);
        let program = vlk_program::program::Program::new(crate::lift::load(&path).unwrap());
        let further = |name: &str| {
            let address = program
                .image
                .functions
                .values()
                .find(|function| function.name.as_deref() == Some(name))
                .expect("named function")
                .addr;
            super::further_results(&program, address)
        };
        assert_eq!(further("main.divmod"), 1, "{file}");
        assert_eq!(further("main.add"), 0, "{file}");
        assert_eq!(further("main.sumSlice"), 0, "{file}");
        // A slice: pointer, length and capacity.
        assert_eq!(further("runtime.growslice"), 2, "{file}");
        // The write barrier keeps every register but its own.
        assert_eq!(further("runtime.gcWriteBarrier2"), 0, "{file}");
    }
}

#[test]
fn a_register_compared_with_itself_is_not_read() {
    let reads = |expr: &Expr| {
        let mut found = rustc_hash::FxHashSet::default();
        super::value_reads(expr, &mut found);
        let mut found: Vec<u16> = found.into_iter().collect();
        found.sort_unstable();
        found
    };
    // carry ? 1 : 0 as `sbb` of a register and itself spreads it.
    let spread = Expr::Select {
        cond: vlk_ir::ir::Cond::Cc,
        lhs: Box::new(Expr::reg(10, 64)),
        rhs: Box::new(Expr::reg(10, 64)),
        then: Box::new(Expr::reg(3, 64)),
        els: Box::new(Expr::Const(0)),
    };
    assert_eq!(reads(&spread), [3]);
    let cleared = Expr::bin(vlk_ir::ir::BinOp::Xor, Expr::reg(9, 64), Expr::reg(9, 64));
    assert_eq!(reads(&cleared), [0u16; 0]);
    let sum = Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(9, 64), Expr::reg(8, 64));
    assert_eq!(reads(&sum), [8, 9]);
}

#[test]
fn results_count_while_every_path_to_a_return_sets_them() {
    let returns = || Stmt::Ret {
        value: Expr::reg(0, 64),
        at: None,
    };
    let branch = |target| Stmt::Brif {
        cond: vlk_ir::ir::Cond::Eq,
        lhs: Expr::reg(0, 64),
        rhs: Expr::Const(0),
        target,
        at: None,
    };
    let blocks = vec![
        Block {
            start: 0,
            stmts: vec![assign(1, Expr::Const(7)), branch(0x20)],
        },
        Block {
            start: 0x10,
            stmts: vec![assign(2, Expr::Const(8)), returns()],
        },
        Block {
            start: 0x20,
            stmts: vec![returns()],
        },
    ];
    assert_eq!(super::set_before_returning(&blocks, &[1, 2, 3], 0), 1);
    assert_eq!(super::set_before_returning(&blocks, &[2, 1, 3], 1), 2);
    assert_eq!(super::set_before_returning(&blocks, &[2, 1, 3], 0), 0);
    let blocks = vec![Block {
        start: 0,
        stmts: vec![returns(), assign(1, Expr::Const(7))],
    }];
    assert_eq!(super::set_before_returning(&blocks, &[1], 0), 0);
}

#[test]
fn explicit_return_assignment_is_not_an_incidental_result() {
    let ret = Stmt::Ret {
        value: Expr::reg(vlk_arch::arch::RETURN, 64),
        at: None,
    };
    let result = assign(vlk_arch::arch::RETURN, Expr::reg(8, 64));
    let store = Stmt::Store {
        addr: Expr::Const(0x2000),
        value: Expr::reg(vlk_arch::arch::RETURN, 64),
        width: 8,
        at: None,
    };
    let block = |stmts| [Block { start: 0, stmts }];
    assert!(super::returns_value(&block(vec![
        result.clone(),
        ret.clone()
    ])));
    assert!(!super::returns_value(&block(vec![
        result.clone(),
        store.clone(),
        ret.clone()
    ])));
    assert!(super::returns_value(&block(vec![
        assign(vlk_arch::arch::RETURN, Expr::Const(0)),
        store,
        ret.clone()
    ])));
    assert!(!super::returns_value(&block(vec![ret.clone()])));
    let call = Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention: vlk_types::types::Convention::Aapcs64,
        args: Some(Vec::new()),
        floats_named: true,
        outputs: vlk_ir::ir::fallback_call_outputs(
            vlk_types::types::Convention::Aapcs64,
            vlk_base::target::Isa::AArch64,
            None,
        ),
        clobbers: None,
        via: None,
        at: None,
    };
    assert!(!super::returns_value(&block(vec![
        result.clone(),
        call.clone(),
        ret.clone()
    ])));
    assert!(super::returns_value(&block(vec![call, result, ret])));
}

#[test]
fn a_result_is_read_only_before_the_register_is_written() {
    let ret = Stmt::Ret {
        value: Expr::reg(0, 64),
        at: None,
    };
    assert_eq!(
        after_call(vec![assign(3, Expr::reg(0, 64)), ret.clone()]),
        Fate::Read
    );
    assert_eq!(
        after_call(vec![assign(0, Expr::Const(1)), ret.clone()]),
        Fate::Unused
    );
    assert_eq!(after_call(vec![ret]), Fate::Returned);
}

#[test]
fn result_liveness_distinguishes_preserving_calls_and_named_destinations() {
    let mut call = Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention: vlk_types::types::Convention::SysV,
        args: Some(Vec::new()),
        floats_named: true,
        outputs: vlk_ir::ir::fallback_call_outputs(
            vlk_types::types::Convention::SysV,
            vlk_base::target::Isa::X86_64,
            Some(Default::default()),
        ),
        clobbers: Some(Default::default()),
        via: None,
        at: None,
    };
    assert_eq!(super::event(&call), None);
    let Stmt::Call {
        outputs, clobbers, ..
    } = &mut call
    else {
        unreachable!()
    };
    *clobbers = Some([2].into_iter().collect());
    *outputs = vec![vlk_ir::ir::CallOutput {
        register: 2,
        dest: RegRef {
            index: 0,
            width: 64,
        },
    }];
    assert_eq!(super::event(&call), Some(Fate::Unused));
    let Stmt::Call {
        outputs, clobbers, ..
    } = &mut call
    else {
        unreachable!()
    };
    *clobbers = Some(Default::default());
    *outputs = vec![vlk_ir::ir::CallOutput {
        register: 0,
        dest: RegRef {
            index: vlk_ir::ir::VARIABLE_BASE,
            width: 64,
        },
    }];
    assert_eq!(super::event(&call), Some(Fate::Read));
}

#[test]
fn a_path_that_returns_without_setting_the_return_register_returns_nothing() {
    use vlk_types::types::Convention;
    let returns = || Stmt::Ret {
        value: Expr::reg(vlk_arch::arch::RETURN, 64),
        at: None,
    };
    let sets = || assign(vlk_arch::arch::RETURN, Expr::Const(1));
    let call = Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention: Convention::SysV,
        args: Some(Vec::new()),
        floats_named: true,
        outputs: vlk_ir::ir::fallback_call_outputs(
            Convention::SysV,
            vlk_base::target::Isa::X86_64,
            None,
        ),
        clobbers: None,
        via: None,
        at: None,
    };
    let branching = |first: Vec<Stmt>, second: Vec<Stmt>| {
        let mut first = first;
        first.push(returns());
        let mut second = second;
        second.push(returns());
        vec![
            Block {
                start: 0,
                stmts: vec![Stmt::Brif {
                    cond: vlk_ir::ir::Cond::Eq,
                    lhs: Expr::reg(7, 64),
                    rhs: Expr::Const(0),
                    target: 0x20,
                    at: None,
                }],
            },
            Block {
                start: 0x10,
                stmts: first,
            },
            Block {
                start: 0x20,
                stmts: second,
            },
        ]
    };
    let block = |stmts| vec![Block { start: 0, stmts }];
    for (name, blocks, convention, unset) in [
        (
            "a bare return",
            block(vec![returns()]),
            Convention::SysV,
            true,
        ),
        (
            "an assignment before the return",
            block(vec![sets(), returns()]),
            Convention::SysV,
            false,
        ),
        (
            "a call before the return",
            block(vec![call, returns()]),
            Convention::SysV,
            false,
        ),
        (
            "one of two paths sets it",
            branching(vec![sets()], Vec::new()),
            Convention::SysV,
            true,
        ),
        (
            "both paths set it",
            branching(vec![sets()], vec![sets()]),
            Convention::SysV,
            false,
        ),
        // x0 carries the first argument, which the function may return.
        (
            "a bare return where the first argument is in the register",
            block(vec![returns()]),
            Convention::Aapcs64,
            false,
        ),
    ] {
        assert_eq!(super::returns_unset(&blocks, convention), unset, "{name}");
    }
}

#[test]
fn a_go_method_returns_the_results_its_type_lists() {
    let fixture = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/go_probe");
    let binary = vlk::service::Binary::open(&fixture).expect("fixture");
    let program = binary.program();
    let function = |name: &str| {
        program
            .image
            .functions
            .values()
            .find(|function| function.name.as_deref() == Some(name))
            .map(|function| function.addr)
            .expect(name)
    };
    // Error() returns a string, in two registers: one past the first.
    for name in ["runtime.errorString.Error", "runtime.(*errorString).Error"] {
        let addr = function(name);
        assert_eq!(
            super::method_results(&program.image, addr),
            Some(2),
            "{name}"
        );
        assert_eq!(super::further_results(program, addr), 1, "{name}");
    }
    assert_eq!(
        super::method_results(&program.image, function("main.main")),
        None
    );
}
