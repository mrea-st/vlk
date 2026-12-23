use super::*;

#[test]
fn printed_void_calls_keep_existing_values_in_both_output_paths() {
    use vlk::ir::{CallOutput, RegRef, VARIABLE_BASE};
    use vlk::types::Registers;

    let mut text = String::from(HEADER);
    text.push_str("static unsigned void_calls;\nstatic void void_callee(void) { ++void_calls; }\n");
    let symbols = vlk::render::Symbols {
        functions: [(0x1000, "void_callee".to_owned())].into_iter().collect(),
        function_returns: [(0x1000, CType::Void)].into_iter().collect(),
        ..Default::default()
    };
    for (name, dest) in [("void_direct", VARIABLE_BASE), ("void_snapshot", 2)] {
        let ir = synthetic_ir(
            name,
            vec![Param {
                index: 7,
                name: "value".to_owned(),
                ty: CType::U64,
            }],
            CType::U64,
            vec![
                Stmt {
                    at: None,
                    kind: StmtKind::Call(Call {
                        target: Some(0x1000),
                        args: Some(vec![]),
                        floats_named: true,
                        outputs: vec![
                            CallOutput {
                                register: 7,
                                dest: RegRef {
                                    index: 7,
                                    width: 64,
                                },
                            },
                            CallOutput {
                                register: 0,
                                dest: RegRef {
                                    index: dest,
                                    width: 64,
                                },
                            },
                        ],
                        clobbers: Some(Registers::from_low((1 << 7) | 1)),
                        ..Call::new(vlk::types::CallKind::Invoke, Convention::SysV)
                    }),
                },
                Stmt::ret(Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::reg(dest, 64))),
            ],
        );
        let printed = vlk::render::render(&ir, &[], &symbols, &[]);
        assert!(!printed.contains("also returned by the call"), "{printed}");
        assert_eq!(printed.contains("call_values"), dest == 2, "{printed}");
        text.push_str(&printed);
    }
    text.push_str("int main(void) { if (void_direct(UINT64_C(0x100000005)) != UINT64_C(0x100000005)) return 1; if (void_snapshot(17) != 17) return 2; return void_calls != 2; }\n");
    let source = Program {
        text,
        ranges: Vec::new(),
    };
    let scratch = scratch_dir("void-call-outputs");
    for level in LEVELS {
        let program = build(&source, &scratch, level, &["-Werror=int-conversion"]);
        assert_eq!(run(&program, ""), "");
    }
    std::fs::remove_dir_all(&scratch).ok();
}

#[test]
fn printed_call_outputs_preserve_dependencies_and_run_once() {
    use vlk::ir::{CallOutput, RegRef, VARIABLE_BASE};
    use vlk::types::Registers;

    let (first, second) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let output = |register, index, width| CallOutput {
        register,
        dest: RegRef { index, width },
    };
    let mut text = String::from(HEADER);
    text.push_str(
        r#"
static uint64_t output_calls, output_argument;
static uint64_t output_callee(uint64_t value) {
    ++output_calls;
    output_argument = value;
    return value ^ UINT64_C(0x8123456789abcdef);
}
"#,
    );
    let symbols = vlk::render::Symbols {
        functions: [(0x1000, "output_callee".to_owned())].into_iter().collect(),
        function_returns: [(0x1000, CType::U64)].into_iter().collect(),
        ..Default::default()
    };
    for (name, outputs, argument, direct) in [
        (
            "independent_outputs",
            vec![output(2, second, 32), output(0, first, 64)],
            Expr::reg(7, 64),
            true,
        ),
        (
            "swapped_outputs",
            vec![output(7, 6, 64), output(6, 7, 64)],
            Expr::reg(7, 64),
            false,
        ),
        (
            "later_source",
            vec![output(0, 7, 64), output(7, second, 64)],
            Expr::reg(6, 64),
            false,
        ),
        (
            "destination_argument",
            vec![output(0, first, 64), output(6, second, 32)],
            Expr::bin(BinOp::Add, Expr::reg(first, 64), Expr::Const(1)),
            false,
        ),
    ] {
        let (returned_first, returned_second) = match name {
            "swapped_outputs" => (7, 6),
            "later_source" => (7, second),
            _ => (first, second),
        };
        let ir = synthetic_ir(
            name,
            vec![
                Param {
                    index: 7,
                    name: "left".to_owned(),
                    ty: CType::U64,
                },
                Param {
                    index: 6,
                    name: "right".to_owned(),
                    ty: CType::U64,
                },
            ],
            CType::U64,
            vec![
                Stmt::assign(
                    RegRef {
                        index: first,
                        width: 64,
                    },
                    Expr::reg(7, 64),
                ),
                Stmt::assign(
                    RegRef {
                        index: second,
                        width: 64,
                    },
                    Expr::reg(6, 64),
                ),
                Stmt::assign(
                    RegRef {
                        index: 2,
                        width: 64,
                    },
                    Expr::reg(6, 64),
                ),
                Stmt {
                    at: None,
                    kind: StmtKind::Call(Call {
                        target: Some(0x1000),
                        args: Some(vec![argument]),
                        floats_named: true,
                        outputs,
                        clobbers: Some(Registers::from_low(if direct { 5 } else { 1 })),
                        ..Call::new(vlk::types::CallKind::Invoke, Convention::SysV)
                    }),
                },
                Stmt::ret(Expr::bin(
                    if name == "swapped_outputs" {
                        BinOp::Sub
                    } else {
                        BinOp::Xor
                    },
                    Expr::reg(returned_first, 64),
                    Expr::reg(returned_second, 64),
                )),
            ],
        );
        let printed = vlk::render::render(&ir, &[], &symbols, &[]);
        assert_eq!(!printed.contains("call_values"), direct, "{printed}");
        let body = vlk::render::Prelude::default().extract(&printed);
        assert_eq!(body.matches("output_callee(").count(), 1, "{printed}");
        if direct {
            assert!(
                common::unnumbered(&printed).contains("v = output_callee(left);"),
                "{printed}"
            );
            assert!(
                common::unnumbered(&printed)
                    .contains("v = (uint32_t)(v); /* also returned by the call */"),
                "{printed}"
            );
        }
        text.push_str(&printed);
    }
    text.push_str(
        r#"
int main(void) {
    uint64_t left, right;
    while (scanf("%" SCNx64 " %" SCNx64, &left, &right) == 2) {
        uint64_t expected[] = {
            (left ^ UINT64_C(0x8123456789abcdef)) ^ (uint32_t)right,
            right - left,
            (right ^ UINT64_C(0x8123456789abcdef)) ^ left,
            ((left + 1) ^ UINT64_C(0x8123456789abcdef)) ^ (uint32_t)right
        };
        uint64_t arguments[] = {left, left, right, left + 1};
        uint64_t (*functions[])(uint64_t, uint64_t) = {
            independent_outputs, swapped_outputs, later_source, destination_argument
        };
        for (unsigned i = 0; i < 4; ++i) {
            output_calls = 0;
            uint64_t actual = functions[i](left, right);
            if (actual != expected[i] || output_calls != 1 || output_argument != arguments[i]) return 1;
        }
    }
    puts("ok");
    return 0;
}
"#,
    );
    let source = Program {
        text,
        ranges: Vec::new(),
    };
    let scratch = scratch_dir("call-outputs");
    for level in LEVELS {
        let program = build(&source, &scratch, level, &["-Werror=int-conversion"]);
        assert_eq!(
            run(
                &program,
                "0 100000005\nffffffffffffffff 8123456789abcdef\n31 17\n"
            ),
            "ok\n"
        );
    }
    std::fs::remove_dir_all(&scratch).ok();
}

#[test]
fn printed_calls_share_snapshots_across_control_flow_and_recursion() {
    use vlk::ir::{CallOutput, RegRef};
    use vlk::types::Registers;

    let output = |register, index, width| CallOutput {
        register,
        dest: RegRef { index, width },
    };
    let call = |target, wide| Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(target),
            args: Some(vec![Expr::reg(7, 64), Expr::reg(6, 64), Expr::reg(2, 64)]),
            floats_named: true,
            outputs: if wide {
                vec![output(7, 6, 64), output(6, 7, 32), output(0, 2, 64)]
            } else {
                vec![output(7, 6, 64), output(6, 7, 64)]
            },
            clobbers: Some(Registers::from_low(1)),
            ..Call::new(vlk::types::CallKind::Invoke, Convention::SysV)
        }),
    };
    let returned = Stmt::ret(Expr::bin(BinOp::Xor, Expr::reg(7, 64), Expr::reg(6, 64)));
    let mut text = String::from(HEADER);
    text.push_str("static uint64_t recurse(uint64_t, uint64_t, uint64_t);\n");
    text.push_str("static uint64_t helper(uint64_t a, uint64_t b, uint64_t depth) { return depth ? recurse(a, b, depth - 1) : a + b; }\n");
    for name in ["sequential", "branches", "loops", "recurse"] {
        let mut ir = synthetic_ir(
            name,
            [(7, "left"), (6, "right"), (2, "depth")]
                .into_iter()
                .map(|(index, name)| Param {
                    index,
                    name: name.into(),
                    ty: CType::U64,
                })
                .collect(),
            CType::U64,
            vec![call(0x1000, false), call(0x1000, true), returned.clone()],
        );
        if name == "branches" {
            ir.blocks[0].stmts = vec![Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: Cond::Eq,
                    lhs: Expr::reg(2, 64),
                    rhs: Expr::Const(0),
                    target: 0x20,
                },
            }];
            ir.blocks.extend([
                Block {
                    start: 0x10,
                    stmts: vec![call(0x1000, false), returned.clone()],
                },
                Block {
                    start: 0x20,
                    stmts: vec![call(0x1000, true), returned.clone()],
                },
            ]);
        } else if name == "loops" {
            let counter = vlk::ir::VARIABLE_BASE;
            ir.blocks[0].stmts = vec![
                call(0x1000, false),
                Stmt::assign(
                    RegRef {
                        index: counter,
                        width: 64,
                    },
                    Expr::Const(2),
                ),
            ];
            ir.blocks.extend([
                Block {
                    start: 0x10,
                    stmts: vec![
                        call(0x1000, true),
                        Stmt::assign(
                            RegRef {
                                index: counter,
                                width: 64,
                            },
                            Expr::bin(BinOp::Sub, Expr::reg(counter, 64), Expr::Const(1)),
                        ),
                        Stmt {
                            at: None,
                            kind: StmtKind::Brif {
                                cond: Cond::Ne,
                                lhs: Expr::reg(counter, 64),
                                rhs: Expr::Const(0),
                                target: 0x10,
                            },
                        },
                    ],
                },
                Block {
                    start: 0x20,
                    stmts: vec![returned.clone()],
                },
            ]);
        }
        // Keep the scalar result live so the larger block needs all three slots.
        for block in &mut ir.blocks {
            if matches!(
                block.stmts.last(),
                Some(Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                })
            ) {
                block.stmts.pop();
                block.stmts.push(Stmt::ret(Expr::bin(
                    BinOp::Xor,
                    Expr::bin(BinOp::Xor, Expr::reg(7, 64), Expr::reg(6, 64)),
                    Expr::reg(2, 64),
                )));
            }
        }
        let symbols = vlk::render::Symbols {
            functions: [(0x1000, "helper".to_owned())].into_iter().collect(),
            function_returns: [(0x1000, CType::U64)].into_iter().collect(),
            ..Default::default()
        };
        let printed = vlk::render::render(&ir, &[], &symbols, &[]);
        assert_eq!(
            printed.matches("uint64_t call_values[").count(),
            1,
            "{printed}"
        );
        assert!(printed.contains("uint64_t call_values[3];"), "{printed}");
        text.push_str(&printed);
    }
    text.push_str(
        r#"
static uint64_t expected(uint64_t a, uint64_t b, uint64_t d) {
    uint64_t value = d ? expected(b, a, d - 1) : b + a;
    return b ^ (uint32_t)a ^ value;
}
int main(void) {
    uint64_t values[] = {0, 1, UINT64_C(0x8123456789abcdef), UINT64_MAX};
    for (unsigned i = 0; i < 4; ++i) for (unsigned j = 0; j < 4; ++j) {
        uint64_t a = values[i], b = values[j];
        for (uint64_t d = 0; d < 4; ++d) {
            uint64_t want = expected(a, b, d);
            if (sequential(a, b, d) != want || recurse(a, b, d) != want) return 1;
        }
        if (branches(a, b, 0) != (a ^ (uint32_t)b ^ (a + b))) return 2;
        if (branches(a, b, 1) != (a ^ b ^ 1)) return 3;
    }
    if (loops(0, 0, 0) != 0) return 4;
    if (loops(UINT64_MAX, 1, 0) != UINT64_C(0x1fffffffe)) return 5;
    puts("ok");
    return 0;
}
"#,
    );
    let source = Program {
        text,
        ranges: Vec::new(),
    };
    let scratch = scratch_dir("shared-call-results");
    for level in LEVELS {
        let program = build(&source, &scratch, level, &[]);
        assert_eq!(run(&program, ""), "ok\n");
    }
    std::fs::remove_dir_all(&scratch).ok();
}

#[test]
fn printed_call_address_conversions_preserve_types_and_widths() {
    use vlk::ir::{CallOutput, RegRef, VARIABLE_BASE};
    use vlk::types::Registers;

    let dest = VARIABLE_BASE;
    let pointer = CType::pointer_to(CType::U64);
    let mut text = String::from(HEADER);
    text.push_str(
        r#"
static uint64_t address_calls, address_object = UINT64_C(0x123456789abcdef);
static uint64_t address_integer(uint64_t value) { ++address_calls; return value; }
static uint64_t *address_pointer(uint64_t value) { ++address_calls; return (uint64_t *)value; }
static uint64_t *address_allocate(uint64_t value) { ++address_calls; (void)value; return &address_object; }
static uint32_t address_unsigned(uint64_t value) { ++address_calls; return (uint32_t)value; }
static int32_t address_signed(uint64_t value) { ++address_calls; return (int32_t)value; }
"#,
    );
    let symbols = vlk::render::Symbols {
        functions: [
            (0x1000, "address_integer".to_owned()),
            (0x2000, "address_pointer".to_owned()),
            (0x3000, "address_allocate".to_owned()),
            (0x4000, "address_unsigned".to_owned()),
            (0x5000, "address_signed".to_owned()),
        ]
        .into_iter()
        .collect(),
        function_returns: [
            (0x1000, CType::U64),
            (0x2000, pointer.clone()),
            (0x3000, pointer.clone()),
            (0x4000, CType::U32),
            (0x5000, CType::I32),
        ]
        .into_iter()
        .collect(),
        ..Default::default()
    };
    for (name, target, width, stored, returned) in [
        (
            "integer_to_pointer",
            0x1000,
            64,
            pointer.clone(),
            pointer.clone(),
        ),
        (
            "pointer_to_pointer",
            0x2000,
            64,
            pointer.clone(),
            pointer.clone(),
        ),
        ("pointer_to_integer", 0x2000, 64, CType::U64, CType::U64),
        ("narrow_pointer", 0x2000, 32, CType::U64, CType::U64),
        ("unsigned_integer", 0x4000, 32, CType::U32, CType::U32),
        ("signed_integer", 0x5000, 32, CType::I32, CType::I32),
        (
            "allocated_pointer",
            0x3000,
            64,
            pointer.clone(),
            pointer.clone(),
        ),
    ] {
        for mode in ["scalar", "direct", "snapshot"] {
            let second = if mode == "snapshot" { 2 } else { dest + 1 };
            let mut outputs = vec![CallOutput {
                register: 0,
                dest: RegRef { index: dest, width },
            }];
            if mode != "scalar" {
                outputs.push(CallOutput {
                    register: 2,
                    dest: RegRef {
                        index: second,
                        width: 32,
                    },
                });
            }
            let mut stmts = vec![Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    target: Some(target),
                    args: Some(vec![Expr::reg(7, 64)]),
                    floats_named: true,
                    outputs,
                    clobbers: Some(Registers::from_low(1)),
                    ..Call::new(vlk::types::CallKind::Invoke, Convention::SysV)
                }),
            }];
            if mode != "scalar" {
                stmts.push(Stmt::store(Expr::reg(6, 64), Expr::reg(second, 64), 8));
            }
            stmts.push(Stmt::ret(Expr::reg(dest, width)));
            let mut ir = synthetic_ir(
                &format!("{name}_{mode}"),
                vec![
                    Param {
                        index: 7,
                        name: "value".to_owned(),
                        ty: CType::U64,
                    },
                    Param {
                        index: 2,
                        name: "saved".to_owned(),
                        ty: CType::U64,
                    },
                    Param {
                        index: 6,
                        name: "sink".to_owned(),
                        ty: pointer.clone(),
                    },
                ],
                returned.clone(),
                stmts,
            );
            ir.value_types.insert(dest, stored.clone());
            let printed = vlk::render::render(&ir, &[], &symbols, &[]);
            // Only a pointer that becomes an integer is converted by way of one.
            let converts =
                mode == "snapshot" || matches!(name, "pointer_to_integer" | "narrow_pointer");
            assert!(!printed.contains("uintptr_t") || converts, "{printed}");
            assert_eq!(
                printed.contains("call_values"),
                mode == "snapshot",
                "{printed}"
            );
            if matches!(name, "pointer_to_pointer" | "allocated_pointer") && mode != "snapshot" {
                let callee = &symbols.functions[&target];
                let assignment = if mode == "scalar" { "return" } else { "v1 =" };
                assert!(
                    printed.contains(&format!("{assignment} {callee}(value);")),
                    "{printed}"
                );
            }
            if matches!(name, "unsigned_integer" | "signed_integer") && mode == "direct" {
                assert!(
                    printed.contains(&format!("v1 = {}(value);", symbols.functions[&target])),
                    "{printed}"
                );
            }
            text.push_str(&printed);
        }
    }
    text.push_str(
        r#"
int main(void) {
    uint64_t value;
    while (scanf("%" SCNx64, &value) == 1) {
"#,
    );
    for mode in ["scalar", "direct", "snapshot"] {
        writeln!(text, r#"{{
        uint64_t sink = 0;
        address_calls = 0;
        if ((uint64_t)integer_to_pointer_{mode}(value, value, &sink) != value) return 1;
        if ((uint64_t)pointer_to_pointer_{mode}(value, value, &sink) != value) return 2;
        if (pointer_to_integer_{mode}(value, value, &sink) != value) return 3;
        if (narrow_pointer_{mode}(value, value, &sink) != (uint32_t)value) return 4;
        if (unsigned_integer_{mode}(value, value, &sink) != (uint32_t)value) return 7;
        if ((uint32_t)signed_integer_{mode}(value, value, &sink) != (uint32_t)value) return 8;
        uint64_t *allocated = allocated_pointer_{mode}(value, value, &sink);
        if (allocated != &address_object || *allocated != address_object || address_calls != 7) return 5;
        if (sink != {}) return 6;
        }}"#, if mode == "scalar" { "0" } else { "(uint32_t)value" }).unwrap();
    }
    text.push_str("}\nputs(\"ok\");\nreturn 0;\n}\n");
    let source = Program {
        text,
        ranges: Vec::new(),
    };
    let scratch = scratch_dir("call-addresses");
    for level in LEVELS {
        let program = build(
            &source,
            &scratch,
            level,
            &[
                "-Werror=int-conversion",
                "-Werror=incompatible-pointer-types",
            ],
        );
        assert_eq!(
            run(
                &program,
                "0\n7fffffff\n80000000\nffffffff\n100000000\n8123456789abcdef\nffffffffffffffff\n"
            ),
            "ok\n"
        );
    }
    std::fs::remove_dir_all(&scratch).ok();
}

#[test]
fn printed_physical_call_arguments_preserve_zero_extended_values() {
    let mut text = String::from(HEADER);
    text.push_str(
        r#"
#include <string.h>
static uint64_t width_argument, width_calls;
static __attribute__((noinline)) uint64_t width_callee(uint64_t value) {
    width_argument = value;
    ++width_calls;
    return value ^ UINT64_C(0x8123456789abcdef);
}
"#,
    );
    let mut symbols = vlk::render::Symbols::default();
    symbols.functions.insert(0x1000, "width_callee".to_owned());
    symbols.function_returns.insert(0x1000, CType::U64);
    for (name, ty) in [
        ("width_input_i32", CType::I32),
        ("width_input_i64", CType::I64),
    ] {
        let mut ir = synthetic_ir(
            name,
            vec![Param {
                index: 7,
                name: "input".to_owned(),
                ty,
            }],
            CType::U64,
            vec![
                Stmt {
                    at: None,
                    kind: StmtKind::Call(Call {
                        target: Some(0x1000),
                        args: Some(vec![Expr::bin(
                            BinOp::And,
                            Expr::reg(7, 64),
                            Expr::Const(0xffff_ffff),
                        )]),
                        floats_named: true,
                        outputs: vlk::ir::fallback_call_outputs(
                            Convention::SysV,
                            vlk::target::Isa::X86_64,
                            None,
                        ),
                        ..Call::new(vlk::types::CallKind::Invoke, Convention::SysV)
                    }),
                },
                Stmt::assign(
                    vlk::ir::RegRef {
                        index: vlk::ir::VARIABLE_BASE,
                        width: 64,
                    },
                    Expr::reg(0, 64),
                ),
                Stmt::ret(Expr::reg(vlk::ir::VARIABLE_BASE, 64)),
            ],
        );
        vlk::passes::call_results::take_results_directly(&mut ir);
        text.push_str(&vlk::render::render(&ir, &[], &symbols, &[]));
    }
    text.push_str(
        r#"
int main(void) {
    unsigned which;
    uint64_t raw;
    while (scanf("%u %" SCNx64, &which, &raw) == 2) {
        uint32_t low = (uint32_t)raw;
        int32_t input32;
        int64_t input64;
        memcpy(&input32, &low, sizeof input32);
        memcpy(&input64, &raw, sizeof input64);
        width_argument = width_calls = 0;
        uint64_t result = which == 0 ? width_input_i32(input32) : width_input_i64(input64);
        printf("%" PRIx64 " %" PRIx64 " %" PRIx64 "\n", result, width_argument, width_calls);
    }
    return 0;
}
"#,
    );
    let inputs = [
        0,
        1,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_ffff,
        0x1122_3344_0000_0000,
        0x8123_4567_89ab_cdef,
        u64::MAX,
    ];
    let mut rows = Vec::new();
    let mut requests = String::new();
    let mut changed = [false; 2];
    for (which, differs) in changed.iter_mut().enumerate() {
        for raw in inputs {
            let entry = if which == 0 {
                (raw as u32 as i32 as i64) as u64
            } else {
                raw
            };
            let projected = u64::from(raw as u32);
            *differs |= entry != projected;
            rows.push((which, raw, projected ^ 0x8123_4567_89ab_cdef, projected));
            writeln!(requests, "{which} {raw:x}").unwrap();
        }
    }
    assert_eq!(changed, [true, true]);
    assert_eq!(rows.len(), 16);
    let source = Program {
        text,
        ranges: Vec::new(),
    };
    let scratch = scratch_dir("call-argument-width");
    for level in LEVELS {
        let program = build(&source, &scratch, level, &[]);
        let output = run(&program, &requests);
        let lines: Vec<_> = output.lines().collect();
        assert_eq!(lines.len(), rows.len(), "{level}: {output}");
        for ((which, raw, result, argument), line) in rows.iter().zip(lines) {
            let actual: Vec<_> = line
                .split_whitespace()
                .map(|word| u64::from_str_radix(word, 16).expect("a hexadecimal result"))
                .collect();
            assert_eq!(
                actual,
                vec![*result, *argument, 1],
                "{level} input{which}({raw:#x}): {line}"
            );
        }
    }
    std::fs::remove_dir_all(&scratch).ok();
}

#[test]
fn function_address_declarations_include_unspecified_parameters() {
    assert_eq!(
        declared_functions(
            "void callback();\nuint64_t other();\nvoid old_callback(void);\nuint64_t stack_provider(void);\nuint64_t callee();\n    callback();\n    return callee();\n    value = (uintptr_t)callback ^ (uintptr_t)other ^ (uintptr_t)old_callback;\n"
        ),
        vec!["callback", "other", "old_callback"]
    );
}
