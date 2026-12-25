use super::*;
use crate::render::structure::equivalence::assert_equivalent;
use crate::render::structure::lower;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Call, Cond, Expr, FunctionIr};

fn guard(then: Vec<Node>, els: Vec<Node>) -> Node {
    Node::If {
        width: vlk_ir::ir::testing::comparison_width(&Expr::reg(0, 64), &Expr::number(0)),
        cond: Cond::Eq,
        lhs: Expr::reg(0, 64),
        rhs: Expr::number(0),
        then,
        els,
        at: None,
    }
}

fn increment() -> Node {
    Node::Stmt(Stmt::store(
        Expr::reg(1, 64),
        Expr::bin(
            BinOp::Add,
            Expr::Load {
                addr: Box::new(Expr::reg(1, 64)),
                width: 8,
                signed: false,
            },
            Expr::number(1),
        ),
        8,
    ))
}

#[test]
fn return_continuations_preserve_values_and_memory() {
    for depth in 1..=3 {
        for in_else in [false, true] {
            let mut body = vec![Node::Label(10), increment()];
            for _ in 0..depth {
                body = if in_else {
                    vec![guard(vec![increment()], body)]
                } else {
                    vec![guard(body, vec![increment()])]
                };
            }
            let mut before = vec![guard(vec![Node::Stmt(Stmt::branch(10))], Vec::new())];
            before.extend(body);
            before.push(increment());
            before.push(Node::Stmt(Stmt::ret(Expr::Load {
                addr: Box::new(Expr::reg(1, 64)),
                width: 8,
                signed: false,
            })));
            let mut after = before.clone();
            inline_tails(&mut after);
            assert!(matches!(&after[0], Node::If { then, .. }
                    if matches!(then.as_slice(), [Node::Stmt(Stmt { kind: StmtKind::Store { .. }, .. }),
                        Node::Stmt(Stmt { kind: StmtKind::Store { .. }, .. }), Node::Stmt(Stmt { kind: StmtKind::Ret { .. }, .. })])));
            assert_equivalent(
                &format!("return continuation depth {depth} else {in_else}"),
                &before,
                &after,
                &[(0, &[0, 1])],
            );
        }
    }
}

#[test]
fn return_continuations_stop_at_loops_and_switch_cases() {
    let body = vec![Node::Label(10), increment()];
    for construct in [
        Node::Forever { body: body.clone() },
        Node::DoWhile {
            width: vlk_ir::ir::testing::comparison_width(&Expr::reg(0, 64), &Expr::number(0)),
            cond: Cond::Eq,
            lhs: Expr::reg(0, 64),
            rhs: Expr::number(0),
            body: body.clone(),
            at: None,
        },
        Node::While {
            width: vlk_ir::ir::testing::comparison_width(&Expr::reg(0, 64), &Expr::number(0)),
            prefix: Vec::new(),
            cond: Cond::Eq,
            lhs: Expr::reg(0, 64),
            rhs: Expr::number(0),
            body: body.clone(),
            at: None,
        },
        Node::Switch {
            width: 64,
            index: Expr::reg(0, 64),
            arms: vec![(vec![0], body)],
            default: Some(vec![increment()]),
            at: None,
        },
    ] {
        let mut nodes = vec![
            Node::Stmt(Stmt::branch(10)),
            construct,
            Node::Stmt(Stmt::ret(Expr::number(0))),
        ];
        inline_tails(&mut nodes);
        assert!(matches!(
            nodes[0],
            Node::Stmt(Stmt {
                kind: StmtKind::Br { .. },
                ..
            })
        ));
    }
}

#[test]
fn return_continuations_keep_the_total_copy_bound() {
    let tail = vec![Node::Label(10), increment()];
    let mut nodes = vec![Node::Stmt(Stmt::branch(10)), guard(tail, Vec::new())];
    nodes.extend(std::iter::repeat_with(increment).take(node::REPEATED_LINES + 1));
    nodes.push(Node::Stmt(Stmt::ret(Expr::number(0))));
    inline_tails(&mut nodes);
    assert!(matches!(
        nodes[0],
        Node::Stmt(Stmt {
            kind: StmtKind::Br { .. },
            ..
        })
    ));
}

#[test]
fn cleanup_chains_preserve_values_and_memory() {
    for conditional in [false, true] {
        let jump = Node::Stmt(Stmt::branch(20));
        let mut before = vec![
            guard(vec![Node::Stmt(Stmt::branch(10))], Vec::new()),
            Node::Label(20),
            increment(),
            Node::Stmt(Stmt::ret(Expr::Load {
                addr: Box::new(Expr::reg(1, 64)),
                width: 8,
                signed: false,
            })),
            Node::Label(10),
            increment(),
        ];
        if conditional {
            before.push(guard(vec![jump.clone()], vec![increment()]));
        }
        before.push(jump);
        let mut after = before.clone();
        inline_tails(&mut after);
        let Node::If { then, .. } = &after[0] else {
            panic!("the entry remains conditional");
        };
        assert!(!format!("{then:?}").contains("Br {"), "{after:#?}");
        assert_equivalent(
            &format!("cleanup chain conditional {conditional}"),
            &before,
            &after,
            &[(0, &[0, 1])],
        );
    }
}

#[test]
fn cleanup_chains_keep_cycles_and_oversized_expansions() {
    let branch = |target| Node::Stmt(Stmt::branch(target));
    let mut cycle = vec![branch(10), Node::Label(10), increment(), branch(10)];
    let original = format!("{cycle:?}");
    inline_tails(&mut cycle);
    assert_eq!(format!("{cycle:?}"), original);

    let mut nodes = vec![
        branch(10),
        Node::Label(30),
        Node::Stmt(Stmt::ret(Expr::number(1))),
        Node::Label(20),
    ];
    nodes.extend(std::iter::repeat_with(increment).take(node::REPEATED_LINES + 1));
    nodes.extend([
        Node::Stmt(Stmt::ret(Expr::number(0))),
        Node::Label(10),
        increment(),
        branch(20),
    ]);
    inline_tails(&mut nodes);
    assert!(matches!(
        nodes[0],
        Node::Stmt(Stmt {
            kind: StmtKind::Br { target: 10, .. },
            ..
        })
    ));

    let mut scalar = vec![
        branch(10),
        Node::Label(30),
        Node::Stmt(Stmt::ret(Expr::number(1))),
        Node::Label(20),
        Node::Stmt(Stmt::ret(Expr::number(0))),
        Node::Label(10),
        Node::Stmt(Stmt::assign(
            vlk_ir::ir::RegRef {
                index: 0,
                width: 64,
            },
            Expr::number(0),
        )),
        branch(20),
    ];
    inline_tails(&mut scalar);
    assert!(matches!(
        &scalar[..2],
        [
            Node::Stmt(Stmt {
                kind: StmtKind::Assign { .. },
                ..
            }),
            Node::Stmt(Stmt {
                kind: StmtKind::Ret { .. },
                ..
            })
        ]
    ));
}

#[test]
fn partial_forward_exits_preserve_values_and_memory() {
    for depth in 1..=3 {
        for in_else in [false, true] {
            let mut branch = vec![increment(), Node::Stmt(Stmt::branch(40))];
            for bit in 0..depth {
                let (then, els) = if in_else {
                    (Vec::new(), branch)
                } else {
                    (branch, Vec::new())
                };
                branch = vec![Node::If {
                    width: vlk_ir::ir::testing::comparison_width(
                        &Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::number(1 << bit)),
                        &Expr::number(0),
                    ),
                    cond: Cond::Eq,
                    lhs: Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::number(1 << bit)),
                    rhs: Expr::number(0),
                    then,
                    els,
                    at: None,
                }];
            }
            let mut before = branch;
            before.extend([
                increment(),
                Node::Label(40),
                increment(),
                Node::Stmt(Stmt::ret(Expr::Load {
                    addr: Box::new(Expr::reg(1, 64)),
                    width: 8,
                    signed: false,
                })),
            ]);
            let mut after = before.clone();
            crate::render::structure::cleanup::fold_forward_exits(&mut after, &Default::default());
            assert!(!format!("{after:?}").contains("Br {"), "{after:#?}");
            assert_equivalent(
                &format!("partial forward exit depth {depth} else {in_else}"),
                &before,
                &after,
                &[(0, &(0..1 << depth).collect::<Vec<_>>())],
            );
        }
    }
}

#[test]
fn partial_forward_exits_keep_labels_and_the_copy_bound() {
    let branch = || {
        guard(
            vec![guard(vec![Node::Stmt(Stmt::branch(40))], Vec::new())],
            Vec::new(),
        )
    };
    for skipped in [
        vec![Node::Label(20), increment()],
        std::iter::repeat_with(increment)
            .take(node::REPEATED_LINES + 1)
            .collect(),
    ] {
        let mut nodes = vec![branch()];
        nodes.extend(skipped);
        nodes.push(Node::Label(40));
        let original = format!("{nodes:?}");
        crate::render::structure::cleanup::fold_forward_exits(
            &mut nodes,
            &[20].into_iter().collect(),
        );
        assert_eq!(format!("{nodes:?}"), original);
    }
    let mut fallthrough = vec![increment()];
    for _ in 0..4 {
        fallthrough = vec![guard(fallthrough.clone(), fallthrough)];
    }
    let mut nodes = vec![
        guard(vec![branch()], fallthrough),
        increment(),
        Node::Label(40),
    ];
    let steps = |nodes: &[Node]| format!("{nodes:?}").matches("Store").count();
    let before = steps(&nodes);
    crate::render::structure::cleanup::fold_forward_exits(&mut nodes, &Default::default());
    // The side that never jumps takes the line once, however many ends it has.
    assert!(node::jumps(&nodes).is_empty(), "{nodes:?}");
    assert_eq!(steps(&nodes), before + 2, "{nodes:?}");
}

#[test]
fn printed_return_continuations_execute_the_shared_stores_once() {
    use std::fs;
    use std::process::Command;
    use vlk_types::types::{CType, Param};

    let directory = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("target")
        .join(format!("return-continuations-{}", std::process::id()));
    fs::create_dir_all(&directory).unwrap();
    let mut source = String::from(
        "#include <stdint.h>\n#include <setjmp.h>\n\
             static jmp_buf resume_target;\n\
             static uint64_t trace_cell;\n\
             void record_cleanup(uint64_t *cell, uint64_t value) { *cell = *cell * 17 + value; }\n\
             void _Unwind_Resume(void *value) { (void)value; longjmp(resume_target, 1); }\n",
    );
    for (index, isa) in [Isa::I386, Isa::X86_64, Isa::AArch64, Isa::Arm32]
        .into_iter()
        .enumerate()
    {
        let mut ir = FunctionIr::single_block(isa, Vec::new());
        ir.name = Some(format!("continuation_{index}"));
        ir.declaration.params = vec![
            Param {
                index: 0,
                name: "flag".to_owned(),
                ty: CType::U64,
            },
            Param {
                index: 1,
                name: "cell".to_owned(),
                ty: CType::pointer_to(CType::U64),
            },
        ];
        let mut nodes = vec![
            guard(vec![Node::Stmt(Stmt::branch(10))], Vec::new()),
            guard(vec![Node::Label(10), increment()], vec![increment()]),
            increment(),
            Node::Stmt(Stmt::ret(Expr::Load {
                addr: Box::new(Expr::reg(1, 64)),
                width: 8,
                signed: false,
            })),
        ];
        inline_tails(&mut nodes);
        let code = crate::render::render(&lower::lower(&ir, &nodes), &[], &Default::default(), &[]);
        assert!(!code.contains("goto "), "{isa}: {code}");
        source.push_str(&code);
        ir.name = Some(format!("unwind_cleanup_{index}"));
        let convention = ir.declaration.convention;
        let call = |target, args| {
            Node::Stmt(Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(target),
                    args: Some(args),
                    floats_named: true,
                    clobbers: Some(Default::default()),
                    ..Call::new(vlk_types::types::CallKind::Invoke, convention)
                }),
            })
        };
        let mut unwind = vec![
            guard(vec![Node::Stmt(Stmt::branch(10))], Vec::new()),
            Node::Label(20),
            call(0x1000, vec![Expr::reg(1, 64), Expr::number(2)]),
            call(0x2000, vec![Expr::reg(1, 64)]),
            Node::Stmt(Stmt::trap()),
            Node::Label(10),
            call(0x1000, vec![Expr::reg(1, 64), Expr::number(1)]),
            Node::Stmt(Stmt::branch(20)),
        ];
        inline_tails(&mut unwind);
        let symbols = crate::render::Symbols {
            functions: [
                (0x1000, "record_cleanup".into()),
                (0x2000, "_Unwind_Resume".into()),
            ]
            .into_iter()
            .collect(),
            function_returns: [(0x1000, CType::Void), (0x2000, CType::Void)]
                .into_iter()
                .collect(),
            ..Default::default()
        };
        ir.callee_mut(0x1000).arguments = Some(vec![CType::pointer_to(CType::U64), CType::U64]);
        ir.callee_mut(0x2000).arguments = Some(vec![CType::pointer_to(CType::Void)]);
        let code = crate::render::render(&lower::lower(&ir, &unwind), &[], &symbols, &[]);
        assert!(!code.contains("goto "), "{isa}: {code}");
        assert!(code.contains("_Unwind_Resume("), "{isa}: {code}");
        source.push_str(&code);
        ir.name = Some(format!("cleanup_chain_{index}"));
        let mut chain = vec![
            guard(vec![Node::Stmt(Stmt::branch(10))], Vec::new()),
            Node::Label(20),
            increment(),
            Node::Stmt(Stmt::ret(Expr::Load {
                addr: Box::new(Expr::reg(1, 64)),
                width: 8,
                signed: false,
            })),
            Node::Label(10),
            increment(),
            Node::Stmt(Stmt::branch(20)),
        ];
        inline_tails(&mut chain);
        let code = crate::render::render(&lower::lower(&ir, &chain), &[], &Default::default(), &[]);
        assert!(!code.contains("goto "), "{isa}: {code}");
        source.push_str(&code);
        ir.name = Some(format!("cleanup_layout_{index}"));
        let mut layout = vec![
            guard(vec![Node::Stmt(Stmt::branch(40))], Vec::new()),
            increment(),
            Node::Stmt(Stmt::branch(60)),
            Node::Label(20),
            Node::Stmt(Stmt::branch(40)),
            Node::Label(30),
            Node::Stmt(Stmt::branch(60)),
            Node::Label(40),
        ];
        layout.extend(std::iter::repeat_with(increment).take(8));
        layout.extend([
            Node::Stmt(Stmt::branch(60)),
            Node::Label(60),
            Node::Stmt(Stmt::ret(Expr::Load {
                addr: Box::new(Expr::reg(1, 64)),
                width: 8,
                signed: false,
            })),
        ]);
        let code =
            crate::render::render(&lower::lower(&ir, &layout), &[], &Default::default(), &[]);
        source.push_str(&code);
        ir.name = Some(format!("forward_{index}"));
        let test = |mask, then| Node::If {
            width: vlk_ir::ir::testing::comparison_width(
                &Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::number(mask)),
                &Expr::number(0),
            ),
            cond: Cond::Eq,
            lhs: Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::number(mask)),
            rhs: Expr::number(0),
            then,
            els: Vec::new(),
            at: None,
        };
        let mut forward = vec![
            test(
                1,
                vec![test(2, vec![Node::Stmt(Stmt::branch(10))]), increment()],
            ),
            Node::Label(10),
            increment(),
            Node::Stmt(Stmt::ret(Expr::Load {
                addr: Box::new(Expr::reg(1, 64)),
                width: 8,
                signed: false,
            })),
        ];
        crate::render::structure::cleanup::fold_forward_exits(&mut forward, &Default::default());
        let code =
            crate::render::render(&lower::lower(&ir, &forward), &[], &Default::default(), &[]);
        assert!(!code.contains("goto "), "{isa}: {code}");
        source.push_str(&code);
        ir.name = Some(format!("partial_cleanup_{index}"));
        let mut partial = vec![
            test(
                1,
                vec![test(
                    2,
                    vec![
                        call(0x1000, vec![Expr::reg(1, 64), Expr::number(1)]),
                        Node::Stmt(Stmt::branch(40)),
                    ],
                )],
            ),
            call(0x1000, vec![Expr::reg(1, 64), Expr::number(2)]),
            Node::Label(40),
            call(0x1000, vec![Expr::reg(1, 64), Expr::number(3)]),
            Node::Stmt(Stmt::ret(Expr::Load {
                addr: Box::new(Expr::reg(1, 64)),
                width: 8,
                signed: false,
            })),
        ];
        crate::render::structure::cleanup::fold_forward_exits(&mut partial, &Default::default());
        let code = crate::render::render(&lower::lower(&ir, &partial), &[], &symbols, &[]);
        assert!(!code.contains("goto "), "{isa}: {code}");
        source.push_str(&code);
    }
    source.push_str(
        "int main(void) {\n\
             uint64_t flags[] = {0, 1, 2, 3, UINT64_MAX};\n\
             for (unsigned i = 0; i < 5; ++i) {\n\
             for (uint64_t seed = 0; seed < 257; ++seed) {\n\
             uint64_t cell = UINT64_MAX - seed;\n\
             uint64_t expected = cell + 2;\n",
    );
    for index in 0..4 {
        source.push_str(&format!(
                "trace_cell = UINT64_MAX - seed;\n\
                 expected = flags[i] == 0 ? (trace_cell * 17 + 1) * 17 + 2 : trace_cell * 17 + 2;\n\
                 if (setjmp(resume_target) == 0) {{ unwind_cleanup_{index}(flags[i], &trace_cell); return 6; }}\n\
                 if (trace_cell != expected) return 7;\n\
                 expected = UINT64_MAX - seed + 2;\n"
            ));
        source.push_str(&format!(
                "cell = UINT64_MAX - seed;\n\
                 expected = (cell * 17 + ((flags[i] & 3) == 0 ? 1 : 2)) * 17 + 3;\n\
                 if (partial_cleanup_{index}(flags[i], &cell) != expected || cell != expected) return 5;\n\
                 expected = UINT64_MAX - seed + 2;\n"
            ));
        source.push_str(&format!(
                "cell = UINT64_MAX - seed;\n\
                 if (continuation_{index}(flags[i], &cell) != expected || cell != expected) return 1;\n"
            ));
        source.push_str(&format!(
            "cell = UINT64_MAX - seed;\n\
                 expected = cell + 1 + ((flags[i] & 1) == 0 && (flags[i] & 2) != 0);\n\
                 if (forward_{index}(flags[i], &cell) != expected || cell != expected) return 2;\n\
                 expected = UINT64_MAX - seed + 2;\n"
        ));
        source.push_str(&format!(
                "cell = UINT64_MAX - seed;\n\
                 expected = cell + (flags[i] == 0 ? 8 : 1);\n\
                 if (cleanup_layout_{index}(flags[i], &cell) != expected || cell != expected) return 4;\n\
                 expected = UINT64_MAX - seed + 2;\n"
            ));
        source.push_str(&format!(
                "cell = UINT64_MAX - seed;\n\
                 expected = cell + 1 + (flags[i] == 0);\n\
                 if (cleanup_chain_{index}(flags[i], &cell) != expected || cell != expected) return 3;\n\
                 expected = UINT64_MAX - seed + 2;\n"
            ));
    }
    source.push_str("}} return 0; }\n");
    let input = directory.join("continuations.c");
    let executable = directory.join("continuations");
    fs::write(&input, source).unwrap();
    for optimization in ["-O0", "-O2"] {
        let compiled = Command::new("clang")
            .args([
                "-std=c11",
                "-Werror=implicit-function-declaration",
                optimization,
            ])
            .arg(&input)
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap();
        assert!(compiled.status.success(), "{compiled:?}");
        let result = Command::new(&executable).output().unwrap();
        assert!(result.status.success(), "{result:?}");
    }
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn conditional_jump_inlines_a_closed_return_tree() {
    let return_node = || Node::Stmt(Stmt::ret(Expr::number(1)));
    let mut nodes = vec![
        guard(vec![Node::Stmt(Stmt::branch(10))], Vec::new()),
        return_node(),
        Node::Label(10),
        Node::If {
            width: vlk_ir::ir::testing::comparison_width(&Expr::reg(1, 64), &Expr::number(0)),
            cond: Cond::Eq,
            lhs: Expr::reg(1, 64),
            rhs: Expr::number(0),
            then: vec![return_node()],
            els: vec![return_node()],
            at: None,
        },
    ];
    inline_tails(&mut nodes);
    assert!(matches!(&nodes[0], Node::If { then, .. }
            if matches!(then.as_slice(), [Node::If { .. }])));
}

#[test]
fn return_tree_with_an_internal_label_is_copied_without_it() {
    let mut nodes = vec![
        Node::Stmt(Stmt::branch(10)),
        Node::Label(10),
        Node::If {
            width: vlk_ir::ir::testing::comparison_width(&Expr::reg(0, 64), &Expr::number(0)),
            cond: Cond::Eq,
            lhs: Expr::reg(0, 64),
            rhs: Expr::number(0),
            then: vec![Node::Label(20)],
            els: Vec::new(),
            at: None,
        },
        Node::Stmt(Stmt::ret(Expr::number(1))),
    ];
    inline_tails(&mut nodes);
    assert!(matches!(nodes[0], Node::If { .. }), "{nodes:#?}");
    let mut labels = Vec::new();
    crate::render::structure::node::for_each(&nodes, &mut |node| {
        if let Node::Label(label) = node {
            labels.push(*label);
        }
    });
    assert_eq!(labels, [10, 20]);
}

#[test]
fn a_tail_that_goes_on_where_the_code_around_the_jump_does_is_copied() {
    // if (r0 == 0) { if (r2 == 0) goto 10; s; return } else { s; 10: s; } s; return
    let jump = Node::Stmt(Stmt::branch(10));
    let test = Node::If {
        width: vlk_ir::ir::testing::comparison_width(&Expr::reg(2, 64), &Expr::number(0)),
        cond: Cond::Eq,
        lhs: Expr::reg(2, 64),
        rhs: Expr::number(0),
        then: vec![jump],
        els: vec![increment(), increment()],
        at: None,
    };
    let mut before = vec![
        guard(vec![test], vec![increment(), Node::Label(10), increment()]),
        Node::Label(20),
    ];
    before.extend(std::iter::repeat_with(increment).take(node::REPEATED_LINES + 1));
    before.push(Node::Stmt(Stmt::ret(Expr::Load {
        addr: Box::new(Expr::reg(1, 64)),
        width: 8,
        signed: false,
    })));
    let mut after = before.clone();
    inline_tails(&mut after);
    assert!(node::jumps(&after).is_empty(), "{after:#?}");
    assert_equivalent("tail", &before, &after, &[(0, &[0, 1]), (2, &[0, 1])]);
}
