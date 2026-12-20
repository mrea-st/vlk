use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, CallOutput, RegRef, VARIABLE_BASE};
use vlk_types::types::{AbiIssue, CType, CallKind, DeclaredSignature, Param};

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    }
}

fn call(ir: &FunctionIr, target: u64, args: Vec<Expr>, dest: u16) -> Stmt {
    Stmt::Call {
        kind: CallKind::Invoke,
        target: Some(target),
        through: None,
        convention: ir.convention,
        args: Some(args),
        floats_named: true,
        outputs: vec![CallOutput {
            register: ir.convention.results()[0],
            dest: RegRef {
                index: dest,
                width: 64,
            },
        }],
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    }
}

fn signature(name: &str) -> DeclaredSignature {
    DeclaredSignature {
        params: vec![(name.to_owned(), CType::U64)],
        ret: CType::U64,
        variadic: false,
        abi: Err(AbiIssue::UnknownLayout),
    }
}

#[test]
fn known_calls_name_values_and_avoid_symbols() {
    let index = VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![]);
    ir.params = vec![Param {
        index: 7,
        name: "a0".into(),
        ty: CType::pointer_to(CType::int(1, false)),
    }];
    ir.blocks[0].stmts = vec![
        call(&ir, 42, vec![Expr::reg(7, 64)], index),
        assign(
            index + 1,
            Expr::bin(BinOp::Add, Expr::reg(index, 64), Expr::reg(index, 64)),
        ),
        Stmt::Ret {
            value: Expr::reg(index + 1, 64),
            at: None,
        },
    ];
    let mut symbols = Symbols::default();
    symbols.functions.insert(42, "strlen".into());
    symbols.data.insert(99, "len".into());
    let text = crate::render::render(&ir, &[], &symbols, &[]);
    assert!(text.contains("*s)"), "{text}");
    assert!(text.contains("len_2 = strlen((const char *)s);"), "{text}");
    assert!(text.contains("len_2 +"), "{text}");
    ir.params[0].name = "text".into();
    let text = crate::render::render(&ir, &[], &symbols, &[]);
    assert!(text.contains("strlen((const char *)text)"), "{text}");
}

#[test]
fn conflicting_call_arguments_use_first_name() {
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![]);
    ir.params = vec![Param {
        index: 7,
        name: "a0".into(),
        ty: CType::pointer_to(CType::int(1, false)),
    }];
    ir.blocks[0].stmts = vec![
        call(&ir, 42, vec![Expr::reg(7, 64)], VARIABLE_BASE),
        call(&ir, 43, vec![Expr::reg(7, 64)], VARIABLE_BASE + 1),
        Stmt::Ret {
            value: Expr::Const(0),
            at: None,
        },
    ];
    let mut symbols = Symbols::default();
    symbols.functions.insert(42, "strlen".into());
    symbols.functions.insert(43, "free".into());
    assert_eq!(infer(&ir, &symbols).register(7), Some("s"));
    let text = crate::render::render(&ir, &[], &symbols, &[]);
    assert!(text.contains("strlen((const char *)s)"), "{text}");
    assert!(text.contains("free(s)"), "{text}");
}

#[test]
fn declared_and_library_prototypes_supply_parameter_names() {
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![]);
    ir.blocks[0].stmts = vec![
        call(&ir, 42, vec![Expr::reg(7, 64)], VARIABLE_BASE),
        call(&ir, 43, vec![Expr::reg(8, 64)], VARIABLE_BASE + 1),
        Stmt::Ret {
            value: Expr::Const(0),
            at: None,
        },
    ];
    ir.callee_signatures.insert(42, signature("hFile"));
    let mut symbols = Symbols::default();
    symbols.functions.insert(42, "read_handle".into());
    symbols.functions.insert(43, "ReadBuffer".into());
    symbols.library_prototypes.insert(
        "ReadBuffer".into(),
        vlk_prototypes::prototypes::Prototype {
            params: vec![CType::U64],
            parameter_names: vec!["buffer".into()],
            ret: CType::U64,
            variadic: false,
            format: None,
            scans: false,
        },
    );
    let roles = infer(&ir, &symbols);
    assert_eq!(roles.register(7), Some("hFile"));
    assert_eq!(roles.register(8), Some("buffer"));
}

#[test]
fn cpp_unused_and_bundled_prototypes_supply_parameter_names() {
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![]);
    ir.params = (7..11)
        .map(|index| Param {
            index,
            name: format!("a{}", index - 7),
            ty: CType::U64,
        })
        .collect();
    ir.blocks[0].stmts = vec![
        call(&ir, 42, vec![Expr::reg(7, 64)], VARIABLE_BASE),
        call(&ir, 43, vec![Expr::reg(8, 64)], VARIABLE_BASE + 1),
        call(
            &ir,
            44,
            vec![Expr::reg(9, 64), Expr::reg(10, 64)],
            VARIABLE_BASE + 2,
        ),
        Stmt::Ret {
            value: Expr::Const(0),
            at: None,
        },
    ];
    let mut symbols = Symbols::default();
    symbols.functions.insert(42, "cpp_function".into());
    symbols.functions.insert(43, "unused_function".into());
    symbols.functions.insert(44, "setlocale".into());
    symbols.cpp_signatures.insert(42, signature("cppCount"));
    symbols.unused_parameters.insert(
        43,
        vlk_prototypes::prototypes::Prototype {
            params: vec![CType::U64],
            parameter_names: vec!["unusedPath".into()],
            ret: CType::U64,
            variadic: false,
            format: None,
            scans: false,
        },
    );

    let roles = infer(&ir, &symbols);
    assert_eq!(roles.register(7), Some("cppCount"));
    assert_eq!(roles.register(8), Some("unusedPath"));
    assert_eq!(roles.register(9), Some("category"));
    assert_eq!(roles.register(10), Some("locale"));

    let text = crate::render::render(&ir, &[], &symbols, &[]);
    for name in ["cppCount", "unusedPath", "category", "locale"] {
        assert!(text.contains(name), "{text}");
    }
}

#[test]
fn unusable_parameter_names_are_rejected() {
    for name in [
        "",
        "a0",
        "v12",
        "local_4",
        "for",
        "1value",
        "not-a-name",
        "__",
        "__a1",
        "__int",
    ] {
        assert_eq!(usable_parameter_name(name), None, "{name}");
    }
    // The prefix a header reserves its names with goes.
    for (name, plain) in [
        ("__fd", "fd"),
        ("_Value", "Value"),
        ("_fd", "_fd"),
        ("fd", "fd"),
    ] {
        assert_eq!(usable_parameter_name(name), Some(plain));
    }
}

#[test]
fn prototype_names_reach_width_masked_arguments() {
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![]);
    ir.blocks[0].stmts = vec![
        call(
            &ir,
            42,
            vec![Expr::bin(
                BinOp::And,
                Expr::reg(7, 64),
                Expr::Const(0xffff_ffff),
            )],
            VARIABLE_BASE,
        ),
        Stmt::Ret {
            value: Expr::Const(0),
            at: None,
        },
    ];
    ir.callee_signatures.insert(42, signature("dwProcessId"));
    assert_eq!(
        infer(&ir, &Symbols::default()).register(7),
        Some("dwProcessId")
    );
}

#[test]
fn first_declared_parameter_name_wins_and_names_are_unique() {
    let first = VARIABLE_BASE;
    let second = first + 1;
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![]);
    ir.blocks[0].stmts = vec![
        assign(first, Expr::Const(1)),
        assign(second, Expr::Const(2)),
        call(
            &ir,
            42,
            vec![Expr::reg(first, 64), Expr::reg(second, 64)],
            first + 2,
        ),
        call(&ir, 43, vec![Expr::reg(first, 64)], first + 3),
        Stmt::Ret {
            value: Expr::Const(0),
            at: None,
        },
    ];
    ir.callee_signatures.insert(
        42,
        DeclaredSignature {
            params: vec![("handle".into(), CType::U64), ("handle".into(), CType::U64)],
            ret: CType::U64,
            variadic: false,
            abi: Err(AbiIssue::UnknownLayout),
        },
    );
    ir.callee_signatures.insert(43, signature("path"));
    let mut symbols = Symbols::default();
    symbols.functions.insert(42, "first_call".into());
    symbols.functions.insert(43, "second_call".into());
    assert_eq!(infer(&ir, &symbols).register(first), Some("handle"));
    assert_eq!(infer(&ir, &symbols).register(second), Some("handle"));

    let text = crate::render::render(&ir, &[], &symbols, &[]);
    assert!(text.contains("handle"), "{text}");
    assert!(text.contains("handle_2"), "{text}");
}

#[test]
fn a_parameter_is_named_from_a_loop_only_where_a_statement_steps_it() {
    use vlk_ir::ir::{Block, Cond};

    let index = 7;
    let counting = |step: Expr| {
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![]);
        ir.blocks = vec![
            Block {
                start: 0,
                stmts: vec![
                    assign(index, Expr::Const(0)),
                    Stmt::Br {
                        target: Some(10),
                        at: None,
                    },
                ],
            },
            Block {
                start: 10,
                stmts: vec![Stmt::Brif {
                    cond: Cond::Cc,
                    lhs: Expr::reg(index, 64),
                    rhs: Expr::Const(10),
                    target: 30,
                    at: None,
                }],
            },
            Block {
                start: 20,
                stmts: vec![
                    assign(index, step),
                    Stmt::Br {
                        target: Some(10),
                        at: None,
                    },
                ],
            },
            Block {
                start: 30,
                stmts: vec![Stmt::Ret {
                    value: Expr::Const(0),
                    at: None,
                }],
            },
        ];
        ir.params = vec![Param {
            index,
            name: "a0".into(),
            ty: CType::int(8, true),
        }];
        ir
    };
    let mut stepped = counting(Expr::bin(BinOp::Add, Expr::reg(index, 64), Expr::Const(1)));
    name_parameters(&mut stepped, &Symbols::default());
    assert_eq!(stepped.params[0].name, "i");

    // Written twice, by nothing that reads it: the loops are not
    // found, and finding them would give no name either.
    let mut reset = counting(Expr::reg(8, 64));
    assert_eq!(
        infer(&reset, &Symbols::default()).register(index),
        infer_with_nodes(&reset, &Symbols::default(), &[]).register(index)
    );
    name_parameters(&mut reset, &Symbols::default());
    assert_eq!(reset.params[0].name, "a0");
}

/// The value a loop steps and tests is named `i` when it counts: an integer stepped by a
/// constant or an unknown integer, even with the masks of a 32-bit step, but not a pointer,
/// a shifted value or a span halved each time.
#[test]
fn counter_names_follow_the_step_and_the_type() {
    use crate::render::structure::Node;

    let variable = VARIABLE_BASE;
    let add = |index, step| Expr::bin(BinOp::Add, Expr::reg(index, 64), step);
    let extend = |value| Expr::SignExtend {
        value: Box::new(value),
        width: 4,
    };
    let masked = Expr::bin(
        BinOp::And,
        extend(Expr::bin(
            BinOp::Add,
            extend(Expr::bin(
                BinOp::And,
                Expr::reg(variable, 32),
                Expr::reg(variable + 1, 32),
            )),
            Expr::Const(1),
        )),
        Expr::Const(0xffff_ffff),
    );
    let shifted = Expr::bin(BinOp::Shr, Expr::reg(variable, 64), Expr::Const(1));
    for (name, index, step, pointer, expected) in [
        (
            "a constant step",
            7,
            add(7, Expr::Const(1)),
            false,
            Some("i"),
        ),
        ("a pointer parameter", 7, add(7, Expr::Const(1)), true, None),
        (
            "an unknown integer step",
            variable,
            add(variable, Expr::reg(8, 64)),
            false,
            Some("i"),
        ),
        ("a masked 32-bit step", variable, masked, false, Some("i")),
        (
            "a shift",
            variable,
            Expr::bin(BinOp::Shr, Expr::reg(variable, 64), Expr::Const(4)),
            false,
            None,
        ),
        (
            "a halved span",
            variable,
            Expr::bin(BinOp::Sub, Expr::reg(variable, 64), shifted),
            false,
            None,
        ),
    ] {
        let init = assign(index, Expr::Const(0));
        let step = assign(index, step);
        let looped = Node::While {
            prefix: Vec::new(),
            cond: vlk_ir::ir::Cond::Cc,
            lhs: Expr::reg(index, 64),
            rhs: Expr::Const(10),
            body: vec![Node::Stmt(step.clone())],
            at: None,
        };
        let nodes = vec![Node::Stmt(init.clone()), looped];
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![init, step]);
        if pointer {
            ir.params = vec![Param {
                index,
                name: "a0".into(),
                ty: CType::pointer_to(CType::int(1, false)),
            }];
        }
        assert_eq!(
            infer_with_nodes(&ir, &Symbols::default(), &nodes).register(index),
            expected,
            "{name}"
        );
    }
}

#[test]
fn pointer_stack_loop_values_do_not_receive_counter_names() {
    use crate::render::structure::Node;

    let index = 7;
    let addr = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::Const((-8i64) as u64));
    let load = || Expr::Load {
        addr: Box::new(addr.clone()),
        width: 8,
        signed: false,
    };
    let init = Stmt::Store {
        addr: addr.clone(),
        width: 8,
        value: Expr::reg(index, 64),
        at: None,
    };
    let step = Stmt::Store {
        addr: addr.clone(),
        width: 8,
        value: Expr::bin(BinOp::Add, load(), Expr::Const(1)),
        at: None,
    };
    let looped = Node::While {
        prefix: Vec::new(),
        cond: vlk_ir::ir::Cond::Cc,
        lhs: load(),
        rhs: Expr::Const(10),
        body: vec![Node::Stmt(step.clone())],
        at: None,
    };
    let nodes = vec![Node::Stmt(init.clone()), looped];
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![init, step]);
    ir.params = vec![Param {
        index,
        name: "a0".into(),
        ty: CType::pointer_to(CType::int(1, false)),
    }];
    assert_eq!(
        infer_with_nodes(&ir, &Symbols::default(), &nodes).slot(&addr),
        None
    );
}
