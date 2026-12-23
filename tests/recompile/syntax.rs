use super::*;

#[test]
fn reference_text_cannot_end_a_comment() {
    let ir = synthetic_ir(
        "reference_comment",
        vec![],
        CType::U64,
        vec![Stmt::ret(Expr::Const(7))],
    );
    let reference = vlk::analysis::refs::Reference {
        addr: 0x2000,
        section: ".rodata".into(),
        text: Some("/* = %s */".into()),
        pointer: None,
        guid: None,
    };
    let code = vlk::render::render(&ir, &[reference], &Default::default(), &[]);
    assert!(code.contains("/* ref: 0x2000 \"/* = %s * /\" */"), "{code}");
    run_printed(&code, "", "return reference_comment() != 7;");
}

#[test]
fn mixed_global_array_views_keep_byte_offsets() {
    let ir = synthetic_ir(
        "mixed_offset",
        vec![Param {
            index: 7,
            name: "offset".into(),
            ty: CType::U64,
        }],
        CType::U64,
        vec![
            Stmt {
                at: None,
                kind: StmtKind::Store {
                    addr: Expr::Const(0x2000),
                    width: 8,
                    value: Expr::Const(0x8877665544332211),
                },
            },
            Stmt::ret(Expr::Load {
                addr: Box::new(Expr::bin(BinOp::Add, Expr::Const(0x2000), Expr::reg(7, 64))),
                width: 4,
                signed: false,
            }),
        ],
    );
    let code = vlk::render::render(&ir, &[], &Default::default(), &[(0x2000, 16)]);
    assert_eq!(code.matches("/* address: 0x2000 */").count(), 1, "{code}");
    run_printed(
        &code,
        "uint64_t g_2000[2];",
        "return mixed_offset(4) != UINT64_C(0x88776655) || mixed_offset(0) != UINT64_C(0x44332211);",
    );
}

#[test]
fn global_accesses_wider_than_debug_objects_keep_neighboring_bytes() {
    let mut ir = synthetic_ir(
        "wide_object",
        vec![],
        CType::U64,
        vec![
            Stmt {
                at: None,
                kind: StmtKind::Store {
                    addr: Expr::Const(0x2000),
                    width: 4,
                    value: Expr::Const(0x1234),
                },
            },
            Stmt::ret(Expr::Load {
                addr: Box::new(Expr::Const(0x2000)),
                width: 8,
                signed: false,
            }),
        ],
    );
    ir.debug_globals = vec![(0x2000, CType::I32, 4)];
    let symbols = vlk::render::Symbols {
        data: [(0x2000, "object".into())].into_iter().collect(),
        ..Default::default()
    };
    let code = vlk::render::render(&ir, &[], &symbols, &[(0x2000, 8)]);
    assert_eq!(code.matches("/* address: 0x2000 */").count(), 1, "{code}");
    run_printed(
        &code,
        "uint64_t object = UINT64_C(0xabcdef9876543210);",
        "return wide_object() != UINT64_C(0xabcdef9800001234);",
    );
}

#[test]
fn global_address_bindings_preserve_record_members() {
    let code = "extern uint64_t value; /* address: 0x2000 */\nstruct __attribute__((packed)) record { uint64_t value; };\nuint64_t read_record(struct record *p) { return value + p->value; }\n";
    let bound = bound_globals(code).replace("0x2000ULL", "(uintptr_t)&state");
    run_printed(
        &format!("uint64_t state = 73;\n{bound}"),
        "",
        "struct record record = {99}; return read_record(&record) != 172;",
    );
}

#[test]
fn global_address_bindings_keep_every_declared_type() {
    let code = "extern char *text; /* address: 0x2000 */\nextern int (*handlers[])(int); /* address: 0x3000 */\nextern uint16_t numbers[]; /* address: 0x4000 */\nint sum(void) { return handlers[1](text[1]) + numbers[2]; }\n";
    let bound = bound_globals(code)
        .replace("0x2000ULL", "(uintptr_t)&state")
        .replace("0x3000ULL", "(uintptr_t)table")
        .replace("0x4000ULL", "(uintptr_t)values");
    run_printed(
        &format!(
            "static const char *state = \"ab\";\nstatic int next(int value) {{ return value + 1; }}\nstatic int (*table[])(int) = {{0, next}};\nstatic uint16_t values[] = {{1, 2, 3}};\n{bound}"
        ),
        "",
        "return sum() != 'b' + 1 + 3;",
    );
}

#[test]
fn named_globals_are_shared_by_standalone_and_combined_functions() {
    let symbols = vlk::render::Symbols {
        data: [(0x2000, "counter".into())].into_iter().collect(),
        ..Default::default()
    };
    let load = Expr::Load {
        addr: Box::new(Expr::Const(0x2000)),
        width: 4,
        signed: false,
    };
    let mut combined = String::new();
    for name in ["increment", "read_counter"] {
        let mut stmts = Vec::new();
        if name == "increment" {
            stmts.push(Stmt {
                at: None,
                kind: StmtKind::Store {
                    addr: Expr::Const(0x2000),
                    width: 4,
                    value: Expr::bin(BinOp::Add, load.clone(), Expr::Const(1)),
                },
            });
        }
        stmts.push(Stmt::ret(load.clone()));
        let ir = synthetic_ir(name, vec![], CType::U64, stmts);
        let code = vlk::render::render(&ir, &[], &symbols, &[(0x2000, 4)]);
        assert_eq!(
            code.matches("extern uint32_t counter;").count(),
            1,
            "{code}"
        );
        assert!(!code.contains("*const"), "{code}");
        assert!(!code.contains("*counter"), "{code}");
        combined.push_str(&code);
    }
    let code = vlk::render::combine(&combined);
    assert_eq!(
        code.matches("extern uint32_t counter;").count(),
        1,
        "{code}"
    );
    assert!(code.contains("++counter;"), "{code}");
    run_printed(
        &code,
        "uint32_t counter = UINT32_MAX;",
        "if (increment() != 0 || read_counter() != 0) return 1; counter = 73; return read_counter() != 73;",
    );
}

#[test]
fn inferred_global_arrays_have_no_invented_bound() {
    let ir = synthetic_ir(
        "read_table",
        vec![Param {
            index: 7,
            name: "i".into(),
            ty: CType::U64,
        }],
        CType::U64,
        vec![Stmt::ret(Expr::Load {
            addr: Box::new(Expr::bin(
                BinOp::Add,
                Expr::Const(0x2000),
                Expr::bin(BinOp::Mul, Expr::reg(7, 64), Expr::Const(4)),
            )),
            width: 4,
            signed: false,
        })],
    );
    let code = vlk::render::render(&ir, &[], &Default::default(), &[(0x2000, 16)]);
    assert!(
        code.contains("extern uint32_t g_2000[]; /* address: 0x2000 */"),
        "{code}"
    );
    assert!(code.contains("g_2000[i]"), "{code}");
    run_printed(
        &code,
        "uint32_t g_2000[] = {13, 73, UINT32_MAX};",
        "return read_table(0) != 13 || read_table(1) != 73 || read_table(2) != UINT32_MAX;",
    );
}

#[test]
fn combined_globals_reconcile_access_widths_arrays_and_local_names() {
    let mut code = String::new();
    for (declaration, function) in [
        (
            "extern uint8_t counter; /* address: 0x2000 */",
            "uint64_t byte_value(void) { return counter; }",
        ),
        (
            "extern uint64_t counter_2000; /* address: 0x2000 */",
            "uint64_t word_value(uint64_t counter) { struct __attribute__((packed)) local { uint64_t counter_2000; } local = {1}; return counter_2000 + counter + local.counter_2000 - 1; }",
        ),
        (
            "extern uint64_t counter[]; /* address: 0x2000 */",
            "uint64_t array_value(void) { return counter[1]; }",
        ),
        (
            "extern uint8_t middle; /* address: 0x2001 */",
            "uint64_t offset_value(void) { return middle; }",
        ),
    ] {
        code.push_str(&format!("/* vlk prelude */\n{declaration}\n/* end vlk prelude */\n/* vlk pseudo-C: combined @ 0x0 */\n{function}\n"));
    }
    code.push_str("/* vlk prelude */\n#include <stdint.h>\n/* end vlk prelude */\nuint64_t forwarded(uint64_t counter) { return counter; }\n");
    let code = vlk::render::combine(&code);
    assert_eq!(code.matches("/* address: 0x2000 */").count(), 1, "{code}");
    assert!(code.contains("extern uint64_t counter_2000[];"), "{code}");
    assert_eq!(vlk::render::combine(&code), code);
    run_printed(
        &code,
        "uint64_t counter_2000[] = {73, 99};",
        "return byte_value() != 73 || word_value(1) != 74 || array_value() != 99 || offset_value() != 0 || forwarded(7) != 7;",
    );
}

#[test]
fn combined_global_record_arrays_share_types_in_dependency_order() {
    let mut code = String::new();
    for name in ["read_first", "read_second"] {
        code.push_str(&format!("/* vlk prelude */\nstruct outer {{ struct z_inner value; }};\n\nstruct z_inner {{ uint64_t number; }};\n\nextern struct outer objects[]; /* address: 0x2000 */\n/* end vlk prelude */\nuint64_t {name}(void) {{ return objects[0].value.number; }}\n"));
    }
    let code = vlk::render::combine(&code);
    assert_eq!(code.matches("struct z_inner {").count(), 1, "{code}");
    assert_eq!(
        code.matches("extern struct outer objects[];").count(),
        1,
        "{code}"
    );
    assert!(code.find("struct z_inner {").unwrap() < code.find("struct outer {").unwrap());
    run_printed(
        &code,
        "struct outer objects[] = {{{73}}};",
        "return read_first() != 73 || read_second() != 73;",
    );
}

#[test]
fn recompile_binds_the_target_entry_stack_pointer() {
    for isa in [Isa::AArch64, Isa::X86_64] {
        let mut ir = synthetic_ir(
            "entry_address",
            vec![],
            CType::U64,
            vec![Stmt::ret(Expr::bin(
                BinOp::Add,
                Expr::reg(vlk::arch::stack_pointer(isa), 64),
                Expr::Const(24),
            ))],
        );
        ir.isa = isa;
        ir.convention = Convention::of(isa, vlk::target::Format::Elf, false);
        let candidate = printed_candidate(ir, vec![vec![]]);
        assert!(candidate.code.contains("= vlk_entry_stack_pointer();"));
        check_candidates("entry-stack-pointer", vec![candidate], Mode::Registers, &[]);
    }
}

#[test]
fn nested_negation_preserves_tokens_and_values() {
    let value = Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::Const(4));
    let negate = |value| Expr::bin(BinOp::Sub, Expr::Const(0), value);
    let ir = synthetic_ir(
        "nested_negation",
        vec![Param {
            index: 7,
            name: "x".into(),
            ty: CType::U64,
        }],
        CType::U64,
        vec![Stmt::ret(negate(negate(value)))],
    );
    let candidate = printed_candidate(
        ir,
        [0, 1, 4, 5, u64::MAX]
            .into_iter()
            .map(|x| vec![x])
            .collect(),
    );
    assert!(!candidate.code.contains("--"), "{}", candidate.code);
    check_candidates("nested-negation", vec![candidate], Mode::Registers, &[]);
}

pub(super) fn run_printed(code: &str, support: &str, assertions: &str) {
    common::compiler::run_c(
        "printed",
        &format!(
            "{HEADER}{}\n{support}\nint main(void) {{ {assertions}\nreturn 0; }}",
            vlk::render::combine(code)
        ),
    );
}

/// Printed functions that one program runs, each with the checks that call it.
#[derive(Default)]
pub(super) struct Checked {
    code: String,
    checks: String,
    calls: String,
}

impl Checked {
    /// Adds the printed function `name` and `checks`, statements that return
    /// other than zero where it does not do what it should.
    pub(super) fn add(&mut self, name: &str, code: &str, checks: &str) {
        self.code.push_str(code);
        writeln!(
            self.checks,
            "static int check_{name}(void) {{ {checks}\nreturn 0; }}"
        )
        .expect("writing to a String");
        writeln!(
            self.calls,
            "if (check_{name}()) {{ puts(\"{name}\"); return 1; }}"
        )
        .expect("writing to a String");
    }

    pub(super) fn run(&self, support: &str) {
        run_printed(
            &self.code,
            &format!("#include <stdio.h>\n{support}\n{}", self.checks),
            &self.calls,
        );
    }
}

#[test]
fn typed_global_objects_preserve_signed_bits_and_stores() {
    for signed in [false, true] {
        let mut ir = synthetic_ir(
            "read_object",
            vec![],
            CType::U64,
            vec![Stmt::ret(Expr::Load {
                addr: Box::new(Expr::Const(0x2000)),
                width: 4,
                signed,
            })],
        );
        ir.debug_globals = vec![(0x2000, CType::I32, 4)];
        let symbols = vlk::render::Symbols {
            data: [(0x2000, "object".into())].into_iter().collect(),
            ..Default::default()
        };
        let code = vlk::render::render(&ir, &[], &symbols, &[(0x2000, 4)]);
        assert!(code.contains("extern int32_t object;"), "{code}");
        assert!(code.contains("/* address: 0x2000 */"), "{code}");
        run_printed(
            &code,
            "int32_t object = -1;",
            if signed {
                "return read_object() != UINT64_MAX;"
            } else {
                "return read_object() != UINT32_MAX;"
            },
        );
    }
    for isa in ["x86_64", "aarch64"] {
        let mut binary = Binary::open(
            &common::fixtures_dir().join(format!("metrics/l4_memory.{isa}.O0.debug.elf")),
        )
        .unwrap();
        let address = binary.find("bump").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains("extern int g_counter;"), "{code}");
        assert!(!code.contains("*const g_counter"), "{code}");
        run_printed(
            &code,
            "int g_counter = 41;",
            "bump(); return g_counter != 42;",
        );
    }
}

#[test]
fn typed_global_struct_arrays_preserve_field_offsets() {
    let mut ir = synthetic_ir(
        "read_item",
        vec![Param {
            index: 7,
            name: "i".into(),
            ty: CType::U64,
        }],
        CType::U64,
        vec![Stmt::ret(Expr::Load {
            addr: Box::new(Expr::bin(
                BinOp::Add,
                Expr::Const(0x2008),
                Expr::bin(BinOp::Mul, Expr::reg(7, 64), Expr::Const(24)),
            )),
            width: 8,
            signed: false,
        })],
    );
    ir.definitions = vec![vlk::types::Definition {
        name: "struct item".into(),
        members: vec![
            "uint64_t tag;".into(),
            "uint64_t value;".into(),
            "uint64_t count;".into(),
        ],
        fields: vec!["tag".into(), "value".into(), "count".into()],
        contains: vec![],
        size: 24,
        alignment: Some(8),
        compatible_with: vec![Convention::SysV],
    }];
    ir.members = ["tag", "value", "count"]
        .iter()
        .enumerate()
        .map(|(i, name)| vlk::types::Member {
            structure: "item".into(),
            offset: i as i64 * 8,
            name: (*name).into(),
            ty: CType::U64,
            width: 8,
        })
        .collect();
    ir.debug_globals = vec![(
        0x2000,
        CType::Array(Box::new(CType::Named("struct item".into()))),
        72,
    )];
    let symbols = vlk::render::Symbols {
        data: [(0x2000, "items".into())].into_iter().collect(),
        ..Default::default()
    };
    let code = vlk::render::render(&ir, &[], &symbols, &[(0x2000, 72)]);
    assert!(code.contains("items[i].value"), "{code}");
    assert!(!code.contains("(uint8_t *)"), "{code}");
    run_printed(
        &code,
        "struct item items[] = {{1, 73, 2}, {3, 99, 4}, {5, UINT64_MAX, 6}};",
        "return read_item(0) != 73 || read_item(1) != 99 || read_item(2) != UINT64_MAX;",
    );
    ir.params[0].ty = CType::I32;
    ir.blocks[0].stmts = vec![
        Stmt::assign(
            vlk::ir::RegRef {
                index: vlk::ir::VARIABLE_BASE,
                width: 64,
            },
            Expr::bin(
                BinOp::Mul,
                Expr::SignExtend {
                    value: Box::new(Expr::reg(7, 32)),
                    width: 4,
                },
                Expr::Const(24),
            ),
        ),
        Stmt::ret(Expr::Load {
            addr: Box::new(Expr::bin(
                BinOp::Add,
                Expr::Const(0x2008),
                Expr::reg(vlk::ir::VARIABLE_BASE, 64),
            )),
            width: 8,
            signed: false,
        }),
    ];
    let code = vlk::render::render(&ir, &[], &symbols, &[(0x2000, 72)]);
    assert!(code.contains("].value"), "{code}");
    assert!(!code.contains("(uint8_t *)"), "{code}");
    run_printed(
        &code,
        "struct item items[] = {{1, 73, 2}, {3, 99, 4}, {5, UINT64_MAX, 6}};",
        "return read_item(0) != 73 || read_item(1) != 99 || read_item(2) != UINT64_MAX;",
    );
    let StmtKind::Assign {
        value: Expr::Bin { lhs, .. },
        ..
    } = &mut ir.blocks[0].stmts[0].kind
    else {
        unreachable!()
    };
    **lhs = Expr::reg(7, 64);
    let code = vlk::render::render(&ir, &[], &symbols, &[(0x2000, 72)]);
    assert!(!code.contains("].value"), "{code}");
}

#[test]
fn float_register_integer_reads_preserve_bits() {
    let ir = synthetic_ir(
        "float_bits",
        vec![Param {
            index: 7,
            name: "x".into(),
            ty: CType::Named("double".into()),
        }],
        CType::U64,
        vec![Stmt::ret(Expr::bin(
            BinOp::Shr,
            Expr::reg(7, 64),
            Expr::Const(47),
        ))],
    );
    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
    assert!(code.contains(".bits"), "{code}");
    run_printed(
        &code,
        "",
        "union { uint64_t bits; double value; } x = { .bits = UINT64_C(0x7ff8123456789abc) }; return float_bits(x.value) != (x.bits >> 47);",
    );
}

#[test]
fn nonfinite_float_literals_preserve_bits() {
    for (name, bits) in [
        ("nan_bits", 0xfff8_1234_5678_9abc),
        ("infinity_bits", 0x7ff0_0000_0000_0000),
    ] {
        let ir = synthetic_ir(
            name,
            vec![],
            CType::Named("double".into()),
            vec![Stmt::ret(Expr::Const(bits))],
        );
        let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
        assert!(!code.contains("NaN"), "{code}");
        assert!(code.contains(".bits"), "{code}");
        run_printed(
            &code,
            "",
            &format!(
                "union {{ uint64_t bits; double value; }} x = {{ .value = {name}() }}; return x.bits != UINT64_C({bits});"
            ),
        );
    }
}

#[test]
fn stack_pointer_reads_use_explicit_target_state() {
    for (isa, convention) in [
        (Isa::X86_64, Convention::SysV),
        (Isa::AArch64, Convention::Aapcs64),
    ] {
        let mut ir = synthetic_ir("stack_bits", vec![], CType::U64, vec![]);
        ir.isa = isa;
        ir.convention = convention;
        ir.blocks[0].stmts.push(Stmt::ret(Expr::bin(
            BinOp::And,
            Expr::reg(vlk::arch::stack_pointer(isa), 64),
            Expr::Const(255),
        )));
        let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
        assert!(code.contains("= vlk_entry_stack_pointer();"), "{code}");
        run_printed(
            &code,
            "uint64_t vlk_entry_stack_pointer(void) { return 0x1234; }",
            "return stack_bits() != 0x34;",
        );
    }
}

#[test]
fn byte_offsets_convert_to_the_destination_pointer_type() {
    let pointer = CType::pointer_to(CType::U64);
    let ir = synthetic_ir(
        "byte_offset",
        vec![
            Param {
                index: 7,
                name: "p".into(),
                ty: pointer.clone(),
            },
            Param {
                index: 6,
                name: "n".into(),
                ty: CType::U64,
            },
        ],
        pointer,
        vec![Stmt::ret(Expr::bin(
            BinOp::Sub,
            Expr::reg(7, 64),
            Expr::reg(6, 64),
        ))],
    );
    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
    assert!(code.contains("return (uint64_t *)"), "{code}");
    run_printed(
        &code,
        "",
        "uint64_t a[3] = {1, 2, 3}; return byte_offset(a + 2, 8) != a + 1;",
    );
}

#[test]
fn pointer_values_used_as_stack_indices_are_integer_offsets() {
    let stack = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::Const((-16i64) as u64));
    let mut statements: Vec<_> = (0..8)
        .map(|offset| {
            Stmt::store(
                Expr::bin(BinOp::Add, stack.clone(), Expr::Const(offset)),
                Expr::Const(if offset == 3 { 73 } else { 0 }),
                1,
            )
        })
        .collect();
    statements.push(call(
        Convention::SysV,
        Some(0x1000),
        Some(vec![Expr::bin(BinOp::Add, stack, Expr::reg(7, 64))]),
        vlk::ir::fallback_call_outputs(Convention::SysV, vlk::target::Isa::X86_64, None),
        None,
    ));
    statements.push(Stmt::ret(Expr::reg(0, 64)));
    let ir = synthetic_ir(
        "stack_index",
        vec![Param {
            index: 7,
            name: "index".into(),
            ty: CType::pointer_to(CType::Int {
                bytes: 1,
                signed: false,
            }),
        }],
        CType::U64,
        statements,
    );
    let symbols = vlk::render::Symbols {
        functions: [(0x1000, "check_local".into())].into_iter().collect(),
        ..Default::default()
    };
    let code = vlk::render::render(&ir, &[], &symbols, &[]);
    assert!(code.contains("(uintptr_t)index"), "{code}");
    run_printed(
        &format!("uint64_t check_local(uint8_t *);\n{code}"),
        "uint64_t check_local(uint8_t *p) { return *p; }",
        "return stack_index((uint8_t *)(uintptr_t)3) != 73;",
    );
}

#[test]
fn stack_pointer_assignments_keep_pointer_bits() {
    let ir = synthetic_ir(
        "stack_assignment",
        vec![Param {
            index: 7,
            name: "p".into(),
            ty: CType::pointer_to(CType::Int {
                bytes: 1,
                signed: false,
            }),
        }],
        CType::U64,
        vec![
            Stmt::assign(
                vlk::ir::RegRef {
                    index: 4,
                    width: 64,
                },
                Expr::reg(7, 64),
            ),
            Stmt::ret(Expr::bin(BinOp::And, Expr::reg(4, 64), Expr::Const(255))),
        ],
    );
    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
    assert!(code.contains("rsp = (uintptr_t)p;"), "{code}");
    run_printed(
        &code,
        "uint64_t vlk_entry_stack_pointer(void) { return 0; }",
        "return stack_assignment((uint8_t *)(uintptr_t)0x1234) != 0x34;",
    );
}

#[test]
fn indirect_exit_calls_a_function_address() {
    let ir = synthetic_ir(
        "indirect_exit",
        vec![Param {
            index: 7,
            name: "target".into(),
            ty: CType::U64,
        }],
        CType::U64,
        vec![Stmt::jump(Expr::reg(7, 64))],
    );
    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
    assert!(code.contains("return vlk_jump_target(target);"), "{code}");
    run_printed(
        &code,
        "uint64_t vlk_jump_target(uint64_t target) { return target == 0x1234 ? 73 : 0; }",
        "return indirect_exit(0x1234) != 73;",
    );
}

#[test]
fn branches_outside_the_function_use_a_target_adapter() {
    let mut ir = synthetic_ir(
        "external_branch",
        vec![Param {
            index: 7,
            name: "x".into(),
            ty: CType::U64,
        }],
        CType::U64,
        vec![Stmt {
            at: None,
            kind: StmtKind::Switch {
                index: Expr::reg(7, 64),
                cases: vec![(1, 0x1234)],
                default: Some(4),
                open: false,
            },
        }],
    );
    ir.blocks.push(Block {
        start: 4,
        stmts: vec![Stmt::ret(Expr::Const(42))],
    });
    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
    assert!(!code.contains("goto L_1234"), "{code}");
    assert!(code.contains("vlk_jump_target(0x1234)"), "{code}");
    run_printed(
        &code,
        "uint64_t vlk_jump_target(uint64_t target) { return target == 0x1234 ? 73 : 0; }",
        "return external_branch(1) != 73 || external_branch(2) != 42;",
    );
}

#[test]
fn a_system_call_leaves_what_the_instruction_does() {
    let printed = |name: &str, isa, convention, value: fn(&[vlk::ir::CallOutput]) -> Expr| {
        let outputs = vlk::ir::fallback_call_outputs(convention, isa, None);
        let result = value(&outputs);
        let call = Stmt {
            at: None,
            kind: StmtKind::Call(Call {
                args: Some(vec![Expr::Const(3), Expr::Const(42)]),
                outputs,
                ..Call::new(vlk::types::CallKind::Syscall, convention)
            }),
        };
        let ir = FunctionIr {
            name: Some(name.to_owned()),
            ret_type: CType::U64,
            ..FunctionIr::single_block(isa, vec![call, Stmt::ret(result)])
        };
        vlk::render::render(&ir, &[], &Default::default(), &[])
    };
    let result = |outputs: &[vlk::ir::CallOutput]| Expr::reg(outputs[0].dest.index, 64);
    let result_or_failure = |outputs: &[vlk::ir::CallOutput]| {
        let (value, failed) = (&outputs[0], outputs.last().expect("a failure register"));
        let value = Expr::reg(value.dest.index, 64);
        Expr::Select {
            cond: Cond::Ne,
            lhs: Box::new(Expr::reg(failed.dest.index, failed.dest.width)),
            rhs: Box::new(Expr::Const(0)),
            then: Box::new(Expr::bin(BinOp::Add, value.clone(), Expr::Const(1000))),
            els: Box::new(value),
        }
    };
    let negated = printed("negated", Isa::X86_64, Convention::SyscallX86, result);
    assert!(
        negated.contains("syscall(3 /* SYS_close */, 42)"),
        "{negated}"
    );
    let unread = printed("unread", Isa::X86_64, Convention::SyscallX86, |_| {
        Expr::Const(0)
    });
    assert!(!unread.contains("vlk_syscall_result"), "{unread}");
    let mut code = format!("{negated}{unread}");
    for (name, isa, convention) in [
        ("flagged_mips", Isa::Mips64, Convention::SyscallMips64),
        (
            "flagged_powerpc",
            Isa::PowerPc64,
            Convention::SyscallPowerPc64,
        ),
    ] {
        code += &printed(name, isa, convention, result_or_failure);
    }
    common::compiler::run_c(
        "system_calls",
        &format!(
            "{HEADER}#include <errno.h>
#include <unistd.h>
static int fails;
static long system_call(long number, ...) {{
    if (fails) {{ errno = EBADF; return -1; }}
    return number;
}}
#define syscall system_call
{}
int main(void) {{
    if (negated() != 3 || flagged_mips() != 3 || flagged_powerpc() != 3) return 1;
    fails = 1;
    if (negated() != (uint64_t)-EBADF || unread() != 0) return 2;
    return flagged_mips() != 1000 + EBADF || flagged_powerpc() != 1000 + EBADF;
}}",
            vlk::render::combine(&code)
        ),
    );
}

#[test]
fn exception_values_have_explicit_bindings() {
    let ir = synthetic_ir(
        "exception_values",
        vec![],
        CType::U64,
        vec![Stmt::ret(Expr::bin(
            BinOp::Add,
            Expr::reg(vlk::ir::EXCEPTION, 64),
            Expr::reg(vlk::ir::SELECTOR, 64),
        ))],
    );
    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
    assert!(code.contains("vlk_exception_value()"), "{code}");
    assert!(code.contains("vlk_exception_selector()"), "{code}");
    run_printed(
        &code,
        "uint64_t vlk_exception_value(void) { return 71; } uint64_t vlk_exception_selector(void) { return 2; }",
        "return exception_values() != 73;",
    );
    let ir = synthetic_ir(
        "exception_pointer",
        vec![],
        CType::pointer_to(CType::Int {
            bytes: 1,
            signed: false,
        }),
        vec![Stmt::ret(Expr::reg(vlk::ir::EXCEPTION, 64))],
    );
    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
    assert!(
        code.contains("return (uint8_t *)vlk_exception_value();"),
        "{code}"
    );
    run_printed(
        &code,
        "uint64_t vlk_exception_value(void) { return 0x1234; }",
        "return (uintptr_t)exception_pointer() != 0x1234;",
    );
}

#[test]
fn taken_callees_accept_arguments_and_return_values() {
    let ir = synthetic_ir(
        "taken_callee",
        vec![],
        CType::U64,
        vec![
            Stmt::assign(
                vlk::ir::RegRef {
                    index: vlk::ir::VARIABLE_BASE,
                    width: 64,
                },
                Expr::Const(0x1234_5678_9abc_def0),
            ),
            call(
                Convention::SysV,
                Some(0x1234_5678_9abc_def0),
                Some(vec![Expr::Const(73)]),
                vlk::ir::fallback_call_outputs(Convention::SysV, vlk::target::Isa::X86_64, None),
                None,
            ),
            Stmt::ret(Expr::bin(
                BinOp::Add,
                Expr::reg(0, 64),
                Expr::reg(vlk::ir::VARIABLE_BASE, 64),
            )),
        ],
    );
    let symbols = vlk::render::Symbols {
        functions: [(0x1234_5678_9abc_def0, "callee".into())]
            .into_iter()
            .collect(),
        ..Default::default()
    };
    let code = vlk::render::render(&ir, &[], &symbols, &[]);
    assert!(code.contains("uint64_t callee();"), "{code}");
    run_printed(
        &code,
        "uint64_t callee(uint64_t x) { return x; }",
        "return taken_callee() != 73 + (uintptr_t)callee;",
    );
}

#[test]
fn unknown_call_targets_have_explicit_bindings() {
    let ir = synthetic_ir(
        "unknown_call",
        vec![],
        CType::U64,
        vec![
            call(
                Convention::SysV,
                None,
                Some(vec![]),
                vlk::ir::fallback_call_outputs(Convention::SysV, vlk::target::Isa::X86_64, None),
                None,
            ),
            Stmt::ret(Expr::reg(0, 64)),
        ],
    );
    let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
    assert!(code.contains("vlk_dynamic_call_target()"), "{code}");
    run_printed(
        &code,
        "static uint64_t answer(void) { return 73; } uint64_t vlk_dynamic_call_target(void) { return (uintptr_t)answer; }",
        "return unknown_call() != 73;",
    );
}

pub(super) fn check(code: &str, path: &Path) -> Option<String> {
    std::fs::write(path, code).expect("saved syntax source");
    let output = syntax_command().arg(path).output().expect("C compiler");
    if output.status.success() {
        return None;
    }
    let errors = String::from_utf8_lossy(&output.stderr);
    Some(
        errors
            .lines()
            .find_map(|line| {
                line.split_once("error: ")
                    .map(|(_, message)| message.to_owned())
            })
            .unwrap_or_else(|| errors.into_owned()),
    )
}

fn syntax_command() -> Command {
    let mut command = Command::new(compiler());
    if cfg!(target_os = "macos") {
        command.args(["-arch", "x86_64"]);
    }
    command.args(FLAGS).args([
        "-std=gnu11",
        "-fno-builtin",
        "-ffreestanding",
        "-fsyntax-only",
        "-ferror-limit=0",
        "-Werror=implicit-function-declaration",
    ]);
    command
}

#[test]
fn structure_pointer_returns_do_not_define_structure_tags() {
    let code = "#include <dirent.h>\nstruct dirent *read_directory(DIR *directory) {\n    return readdir(directory);\n}\n";
    assert!(defined_types(code).is_empty());
    assert!(renamed(code, 7).contains("struct dirent *vlk_f7(DIR *directory) {"));
    let scratch = scratch_dir("syntax-structure-return");
    assert_eq!(check(code, &scratch.join("function.c")), None);
}

#[test]
fn library_pointer_arguments_preserve_address_bits() {
    let ir = synthetic_ir(
        "parse_integer",
        vec![Param {
            index: 7,
            name: "address".into(),
            ty: CType::U64,
        }],
        CType::U64,
        vec![
            call(
                Convention::SysV,
                Some(0x1000),
                Some(vec![Expr::reg(7, 64)]),
                vlk::ir::fallback_call_outputs(Convention::SysV, vlk::target::Isa::X86_64, None),
                None,
            ),
            Stmt::ret(Expr::reg(0, 64)),
        ],
    );
    let symbols = vlk::render::Symbols {
        functions: [(0x1000, "atoi".into())].into_iter().collect(),
        function_returns: [(0x1000, CType::I32)].into_iter().collect(),
        ..Default::default()
    };
    let code = vlk::render::render(&ir, &[], &symbols, &[]);
    assert!(code.contains("atoi((const char *)address)"), "{code}");
    let scratch = scratch_dir("syntax-library-pointer-argument");
    assert_eq!(check(&code, &scratch.join("function.c")), None);
    run_printed(
        &format!("#include <stdlib.h>\n{code}"),
        "",
        "return parse_integer((uintptr_t)\"73\") != 73;",
    );
}

/// The functions of a program that calls into the C library compile one at
/// a time and all together: the library's types come from headers, and a
/// record or function a header the code includes declares is not declared
/// again.
#[test]
fn library_declarations_agree_with_system_headers() {
    let scratch = scratch_dir("syntax-library-declarations");
    for fixture in ["library_types_gcc", "library_types_gcc_stripped"] {
        let mut binary = Binary::open(&common::fixtures_dir().join(fixture)).unwrap();
        let mut addresses: Vec<u64> = binary.image().functions.keys().copied().collect();
        addresses.sort_unstable();
        for &address in &addresses {
            let code = binary.decompile(address, None).unwrap();
            let error = check(&code, &scratch.join("function.c"));
            assert!(
                error.is_none(),
                "{fixture} 0x{address:x}: {error:?}\n{code}"
            );
        }
        let all: String = binary
            .decompile_program(&addresses, None)
            .unwrap()
            .into_iter()
            .map(Result::unwrap)
            .collect();
        let all = vlk::render::combine(&all);
        let error = check(&all, &scratch.join("program.c"));
        assert!(error.is_none(), "{fixture}: {error:?}\n{all}");
    }
    let mut binary = Binary::open(&common::fixtures_dir().join("library_types_gcc")).unwrap();
    let mut printed = |name: &str| {
        let address = binary.find(name).unwrap().addr;
        binary.decompile(address, None).unwrap()
    };
    let code = printed("wait_readable");
    assert!(code.contains("#include <sys/types.h>"), "{code}");
    assert!(code.contains("fd_set *"), "{code}");
    // Called as the headers declare them, the variadic one with its fixed
    // arguments converted and the rest passed as they are.
    let code = printed("run_clean");
    assert!(
        code.contains("int (execle)(const char *, const char *, ...);"),
        "{code}"
    );
    assert!(code.contains("return execle(path, path, 0, a1);"), "{code}");
    let code = printed("wait_signal");
    assert!(
        code.contains("pthread_condattr_init((pthread_condattr_t *)"),
        "{code}"
    );
    assert!(!code.contains("unresolved call signature"), "{code}");
    // Declared by <errno.h> only with _GNU_SOURCE, which printed code does
    // not define.
    let code = printed("report");
    assert!(
        code.contains("extern char *program_invocation_name;"),
        "{code}"
    );
    assert!(!code.contains("#include <errno.h>"), "{code}");
}

#[test]
fn every_fixture_function_compiles_0() {
    every_fixture_function_compiles(0);
}

#[test]
fn every_fixture_function_compiles_1() {
    every_fixture_function_compiles(1);
}

#[test]
fn every_fixture_function_compiles_2() {
    every_fixture_function_compiles(2);
}

#[test]
fn every_fixture_function_compiles_3() {
    every_fixture_function_compiles(3);
}

/// One of four parts of the check that every function of every fixture
/// compiles, so that the parts run on different test jobs.
fn every_fixture_function_compiles(part: usize) {
    let mut fixtures = common::fixtures();
    fixtures.sort();
    let fixtures: Vec<_> = fixtures
        .into_iter()
        .enumerate()
        .filter(|(index, _)| index % 4 == part)
        .map(|(_, fixture)| fixture)
        .collect();
    scan(&fixtures, &format!("whole-syntax-{part}"));
}

fn check_batch(codes: &[(u64, String)], scratch: &Path) -> Vec<(u64, Option<String>)> {
    let paths: Vec<_> = codes
        .iter()
        .map(|(address, code)| {
            let path = scratch.join(format!("function-{address:x}.c"));
            std::fs::write(&path, code).expect("saved syntax source");
            path
        })
        .collect();
    let output = syntax_command().args(&paths).output().expect("C compiler");
    codes
        .iter()
        .zip(paths)
        .map(|((address, code), path)| {
            let error = if output.status.success() {
                None
            } else {
                check(code, &path)
            };
            if error.is_none() {
                std::fs::remove_file(path).expect("removed successful syntax source");
            }
            (*address, error)
        })
        .collect()
}

pub(super) fn scan(fixtures: &[PathBuf], name: &str) {
    let scratch = scratch_dir(name);
    let mut fixtures = fixtures.to_vec();
    fixtures.sort();
    let indexed: Vec<_> = fixtures.iter().enumerate().collect();
    let results = common::in_parallel(&indexed, |(index, fixture)| {
        let directory = scratch.join(format!("fixture-{index}"));
        std::fs::create_dir_all(&directory).expect("syntax fixture directory");
        let mut binary =
            Binary::open(&common::fixtures_dir().join(fixture)).expect("fixture opens");
        // An object stands for a function it calls and does not define by a
        // place past its sections, which holds no code.
        let mut functions: Vec<_> = binary
            .image()
            .functions
            .values()
            .filter(|function| binary.image().read_vaddr(function.addr, 1).is_some())
            .cloned()
            .collect();
        functions.sort_by_key(|function| function.addr);
        let mut compiled = 0;
        let mut unavailable = 0;
        let mut errors = Vec::new();
        for chunk in functions.chunks(16) {
            let mut codes = Vec::new();
            for function in chunk {
                match binary.decompile(function.addr, None) {
                    Ok(code) => codes.push((function.addr, code)),
                    Err(error) => {
                        errors.push((function.addr, format!("unavailable: {error}"), None));
                        unavailable += 1;
                    }
                }
            }
            if codes.is_empty() {
                continue;
            }
            for (address, error) in check_batch(&codes, &directory) {
                if let Some(error) = error {
                    errors.push((
                        address,
                        error,
                        Some(directory.join(format!("function-{address:x}.c"))),
                    ));
                } else {
                    compiled += 1;
                }
            }
        }
        errors.sort_by_key(|(address, _, _)| *address);
        (compiled, functions.len(), unavailable, errors)
    });
    let mut report = String::new();
    let mut failed = 0;
    let mut unavailable_total = 0;
    for (fixture, (compiled, total, unavailable, errors)) in fixtures.iter().zip(results) {
        for (address, error, path) in errors {
            writeln!(report, "{} 0x{address:x}: {error}", fixture.display())
                .expect("formatting into a String cannot fail");
            if let Some(path) = path {
                std::fs::copy(path, scratch.join(format!("failure-{failed}.c")))
                    .expect("the failing test source must be preserved for diagnosis");
                failed += 1;
            }
        }
        let summary = format!(
            "{}: {compiled}/{total} compile, {unavailable} unavailable",
            fixture.display(),
        );
        eprintln!("{summary}");
        writeln!(report, "{summary}").expect("formatting into a String cannot fail");
        std::fs::write(scratch.join("report.txt"), &report)
            .expect("the generated test files must be writable");
        unavailable_total += unavailable;
    }
    assert_eq!(unavailable_total, 0, "{report}");
    assert_eq!(failed, 0, "{report}");
}

#[test]
fn syntax_batches_preserve_individual_failures() {
    let scratch = scratch_dir("syntax-batch-failures");
    let codes = vec![
        (
            1,
            "#include <stdint.h>\nuint64_t same(void) { return 1; }".into(),
        ),
        (2, "uint64_t same(void) { return missing(2); }".into()),
        (
            3,
            "uint64_t same(void) { return ; deliberate syntax error }".into(),
        ),
        (
            4,
            "uint64_t *same(void) { return pointer_result(); }".into(),
        ),
    ];
    let results = check_batch(&codes, &scratch);
    assert!(results[1..].iter().all(|(_, error)| error.is_some()));
    for ((address, code), (actual_address, actual)) in codes.iter().zip(results) {
        assert_eq!(*address, actual_address);
        let expected = check(code, &scratch.join("individual.c"));
        assert_eq!(actual, expected);
        let saved = scratch.join(format!("function-{address:x}.c"));
        assert_eq!(saved.is_file(), actual.is_some());
        if actual.is_some() {
            assert_eq!(std::fs::read_to_string(saved).unwrap(), *code);
        }
    }
    assert!(check_batch(&codes[..1], &scratch)[0].1.is_none());
}

#[test]
fn calls_to_declared_callees_pass_and_return_declared_types() {
    let mut binary =
        Binary::open(&common::fixtures_dir().join("metrics/calls.x86_64.O0.debug.elf")).unwrap();
    let mut prelude = vlk::render::Prelude::default();
    let mut bodies = String::new();
    for name in [
        "is_even",
        "is_odd",
        "factorial",
        "sum9",
        "call_sum9",
        "twice",
        "square",
        "pick_op",
    ] {
        let address = binary.find(name).expect("a function").addr;
        let code = binary.decompile(address, None).unwrap();
        // The callee is declared as its debug information declares it, and
        // its result needs no conversion.
        assert!(!code.contains("((int32_t)("), "{code}");
        assert!(!code.contains("result ="), "{code}");
        bodies.push_str(&prelude.extract(&code));
    }
    assert!(
        prelude.render().contains("int is_odd(int);"),
        "{}",
        prelude.render()
    );
    assert!(
        prelude.render().contains("int is_even(int);"),
        "{}",
        prelude.render()
    );
    run_printed(
        &format!("{}{bodies}", prelude.render()),
        "",
        "return !(is_even(10) == 1 && is_odd(7) == 1 && is_even(7) == 0 && factorial(5) == 120 && call_sum9(6) == 42 && pick_op(0) == (void *)twice && pick_op(1) == (void *)square);",
    );
}

#[test]
fn declared_calls_convert_arguments_and_zero_extend_integer_results() {
    for (isa, convention) in [
        (Isa::X86_64, Convention::SysV),
        (Isa::AArch64, Convention::Aapcs64),
    ] {
        let result = convention.results()[0];
        let mut ir = synthetic_ir(
            "call_declared",
            vec![Param {
                index: convention.arguments()[0],
                name: "x".into(),
                ty: CType::U64,
            }],
            CType::U64,
            vec![
                call(
                    convention,
                    Some(0x1000),
                    Some(vec![Expr::reg(convention.arguments()[0], 64)]),
                    vec![vlk::ir::CallOutput {
                        register: result,
                        dest: vlk::ir::RegRef {
                            index: result,
                            width: 64,
                        },
                    }],
                    None,
                ),
                Stmt::ret(Expr::reg(result, 64)),
            ],
        );
        ir.isa = isa;
        ir.convention = convention;
        ir.callee_mut(0x1000).signature = Some(vlk::types::DeclaredSignature {
            params: vec![("x".into(), CType::I32)],
            ret: CType::I32,
            variadic: false,
            abi: Err(vlk::types::AbiIssue::UnknownLayout),
        });
        let symbols = vlk::render::Symbols {
            functions: [(0x1000, "callee".into())].into_iter().collect(),
            ..Default::default()
        };
        let code = vlk::render::render(&ir, &[], &symbols, &[]);
        assert!(code.contains("int32_t callee(int32_t);"), "{code}");
        run_printed(
            &code,
            "int32_t callee(int32_t x) { return x; }",
            "return call_declared(0x1234567880000001ULL) != 0x80000001ULL || call_declared(0xffffffffffffffffULL) != 0xffffffffULL;",
        );
        let signature = ir.callee_mut(0x1000).signature.as_mut().unwrap();
        signature.params[0].1 = CType::pointer_to(CType::I32);
        signature.ret = CType::pointer_to(CType::I32);
        let code = vlk::render::render(&ir, &[], &symbols, &[]);
        assert!(code.contains("int32_t *callee(int32_t *);"), "{code}");
        run_printed(
            &code,
            "int32_t *callee(int32_t *x) { return x; }",
            "int32_t x = 7; return call_declared((uintptr_t)&x) != (uintptr_t)&x;",
        );
    }
}

#[test]
fn printed_stack_aggregate_initializers_preserve_every_byte() {
    for isa in [Isa::X86_64, Isa::AArch64] {
        for case in [
            "complete",
            "padding",
            "overlap",
            "reordered",
            "reversed",
            "copy",
            "dependent",
            "adjusted_dependent",
            "division",
            "union_first",
            "union_middle",
            "union_last",
        ] {
            let sp = vlk::arch::stack_pointer(isa);
            let at =
                |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(offset as u64));
            let load = |offset, width| Expr::Load {
                addr: Box::new(at(offset)),
                width,
                signed: false,
            };
            let argument = Convention::of(isa, vlk::target::Format::Elf, false).arguments()[0];
            let fields = if case.starts_with("union_") {
                vec![(-16, 4), (-12, 4), (-8, 8)]
            } else {
                vec![(-16, 1), (-15, 1), (-14, 2), (-12, 4), (-8, 8)]
            };
            let mut stmts = Vec::new();
            if case == "adjusted_dependent" {
                stmts.push(Stmt::assign(
                    vlk::ir::RegRef {
                        index: sp,
                        width: 64,
                    },
                    at(-32),
                ));
            }
            if case == "copy" {
                stmts.push(Stmt::store(at(-64), Expr::reg(argument, 64), 8));
            }
            for (part, &(offset, width)) in fields.iter().enumerate() {
                if case == "padding" && part == 1 {
                    continue;
                }
                stmts.push(Stmt {
                    at: None,
                    kind: StmtKind::Store {
                        addr: at(offset),
                        width,
                        value: if case == "copy" {
                            load(-64, width)
                        } else if matches!(case, "dependent" | "adjusted_dependent") && part == 1 {
                            load(-16, 1)
                        } else if case == "division" && part == 1 {
                            Expr::bin(BinOp::DivU, Expr::reg(argument, 64), Expr::Const(2))
                        } else {
                            Expr::reg(argument, 64)
                        },
                    },
                });
            }
            if case == "overlap" {
                stmts.push(Stmt {
                    at: None,
                    kind: StmtKind::Store {
                        addr: at(-8),
                        width: 1,
                        value: Expr::Const(7),
                    },
                });
            }
            if case == "reordered" {
                stmts.remove(1);
                stmts.insert(
                    0,
                    Stmt {
                        at: None,
                        kind: StmtKind::Store {
                            addr: at(-15),
                            width: 1,
                            value: Expr::Const(9),
                        },
                    },
                );
            }
            if case == "reversed" {
                stmts.reverse();
            }
            let union_read = match case {
                "union_first" => Some((-16, 1)),
                "union_middle" => Some((-12, 2)),
                "union_last" => Some((-8, 4)),
                _ => None,
            };
            let convention = Convention::of(isa, vlk::target::Format::Elf, false);
            stmts.push(call(
                convention,
                Some(0x1000),
                Some(vec![at(-16), Expr::reg(argument, 64)]),
                vlk::ir::fallback_call_outputs(convention, isa, None),
                None,
            ));
            stmts.push(Stmt::ret(
                union_read.map_or(Expr::Const(0), |(offset, width)| load(offset, width)),
            ));
            let mut ir = synthetic_ir(
                &format!(
                    "stack_initializer_{}_{case}",
                    if isa == Isa::X86_64 { "x64" } else { "arm64" }
                ),
                vec![Param {
                    index: argument,
                    name: "x".into(),
                    ty: CType::U64,
                }],
                CType::U64,
                stmts,
            );
            ir.isa = isa;
            ir.convention = Convention::of(isa, vlk::target::Format::Elf, false);
            let mut symbols = vlk::render::Symbols::default();
            symbols.functions.insert(0x1000, "inspect_bytes".into());
            symbols.function_returns.insert(0x1000, CType::I64);
            let code = vlk::render::render(&ir, &[], &symbols, &[]);
            assert_eq!(
                code.contains("__typeof__"),
                matches!(
                    case,
                    "complete" | "overlap" | "reordered" | "reversed" | "copy"
                ) || union_read.is_some(),
                "{code}"
            );
            if case == "overlap" {
                assert!(code.contains("{ .as_i64 = x }"), "{code}");
            }
            let mut support = String::from(
                "int64_t inspect_bytes(void *p, uint64_t x) { uint8_t *b = p; uint64_t got; ",
            );
            for (part, &(offset, width)) in fields.iter().enumerate() {
                if case == "padding" && part == 1 {
                    continue;
                }
                let expected = if case == "reordered" && part == 1 {
                    "9".to_owned()
                } else if case == "division" && part == 1 {
                    "(x / 2)".to_owned()
                } else if case == "overlap" && part == 4 {
                    "((x & ~UINT64_C(255)) | 7)".to_owned()
                } else {
                    "x".to_owned()
                };
                let mask = u64::MAX >> (64 - u32::from(width) * 8);
                support.push_str(&format!("got = 0; __builtin_memcpy(&got, b + {}, {width}); if (got != (({expected}) & UINT64_C({mask}))) __builtin_trap(); ", offset + 16));
            }
            support.push_str("return 0; }");
            if case == "adjusted_dependent" {
                support.push_str(
                    "uint64_t vlk_entry_stack_pointer(void) { return UINT64_C(0x100000); }",
                );
            }
            let code = format!("int64_t inspect_bytes(void *, uint64_t);\n{code}");
            let assertions = [0, 1, 0x80ff_ffff_8765_4321u64, u64::MAX]
                .into_iter()
                .map(|x| {
                    let mask =
                        union_read.map_or(0, |(_, width)| u64::MAX >> (64 - u32::from(width) * 8));
                    format!(
                        "if ({}(UINT64_C({x})) != UINT64_C({})) __builtin_trap();",
                        ir.name.as_ref().unwrap(),
                        x & mask
                    )
                })
                .collect::<String>();
            run_printed(&code, &support, &assertions);
        }
    }
}

#[test]
fn standalone_loops_declare_imports_and_boolean_types() {
    let mut ir = synthetic_ir("import_loop", vec![], CType::Named("bool".into()), vec![]);
    for target in [0x1000, 0x2000] {
        ir.blocks[0].stmts.push(call(
            Convention::SysV,
            Some(target),
            Some(vec![]),
            vec![],
            Some(Default::default()),
        ));
    }
    ir.blocks[0].stmts.push(Stmt::branch(0));
    let symbols = vlk::render::Symbols {
        functions: [
            (0x1000, "unknown_import".into()),
            (0x2000, "__stack_chk_fail".into()),
        ]
        .into_iter()
        .collect(),
        function_returns: [(0x2000, CType::Void)].into_iter().collect(),
        ..Default::default()
    };
    let code = vlk::render::render(&ir, &[], &symbols, &[]);
    assert!(code.contains("bool import_loop"), "{code}");
    assert!(code.contains("#include <stdbool.h>"), "{code}");
    assert!(code.contains("void (__stack_chk_fail)(void);"), "{code}");
    assert!(code.contains("uint64_t unknown_import();"), "{code}");
    let scratch = scratch_dir("standalone-import-loop");
    let path = scratch.join("function.c");
    assert_eq!(check(&code, &path), None, "{code}");
    for incomplete in [
        code.replace("#include <stdbool.h>", ""),
        code.replace("void (__stack_chk_fail)(void);", ""),
        code.replace("uint64_t unknown_import();", ""),
    ] {
        assert!(check(&incomplete, &path).is_some(), "{incomplete}");
    }
}

#[test]
fn standalone_recursive_calls_convert_pointer_arguments_to_integer_parameters() {
    let pointer = vlk::ir::VARIABLE_BASE;
    let mut ir = synthetic_ir(
        "recursive_count",
        vec![Param {
            index: 7,
            name: "count".into(),
            ty: CType::U64,
        }],
        CType::U64,
        vec![Stmt {
            at: None,
            kind: StmtKind::Brif {
                cond: Cond::Eq,
                lhs: Expr::reg(7, 64),
                rhs: Expr::Const(0),
                target: 32,
            },
        }],
    );
    ir.value_types
        .insert(pointer, CType::pointer_to(CType::U64));
    ir.blocks.push(Block {
        start: 16,
        stmts: vec![
            Stmt::assign(
                vlk::ir::RegRef {
                    index: pointer,
                    width: 64,
                },
                Expr::bin(BinOp::Sub, Expr::reg(7, 64), Expr::Const(1)),
            ),
            call(
                Convention::SysV,
                Some(0),
                Some(vec![Expr::reg(pointer, 64)]),
                vlk::ir::fallback_call_outputs(Convention::SysV, vlk::target::Isa::X86_64, None),
                None,
            ),
            Stmt::ret(Expr::bin(
                BinOp::Add,
                Expr::reg(0, 64),
                Expr::bin(BinOp::Add, Expr::reg(pointer, 64), Expr::Const(1)),
            )),
        ],
    });
    ir.blocks.push(Block {
        start: 32,
        stmts: vec![Stmt::ret(Expr::Const(0))],
    });
    let symbols = vlk::render::Symbols {
        functions: [(0, "recursive_count".into())].into_iter().collect(),
        ..Default::default()
    };
    let code = vlk::render::render(&ir, &[], &symbols, &[]);
    let scratch = scratch_dir("standalone-recursive-call");
    assert_eq!(check(&code, &scratch.join("function.c")), None, "{code}");
    run_printed(
        &code,
        "",
        "return recursive_count(0) != 0 || recursive_count(1) != 1 || recursive_count(3) != 6 || recursive_count(10) != 55;",
    );
}

#[test]
fn combined_generic_callees_use_the_printed_function_definition() {
    let declaration = "/* vlk prelude */\n#include <stdint.h>\n\nuint64_t known_callee();\n/* end vlk prelude */\n";
    let caller = "int32_t known_caller(void) {\n    return known_callee();\n}\n";
    let callee = "int32_t known_callee(void) {\n    return -7;\n}\n";
    for body in [format!("{caller}{callee}"), format!("{callee}{caller}")] {
        let code = vlk::render::combine(&format!("{declaration}{body}"));
        assert!(code.contains("int32_t known_callee(void);"), "{code}");
        assert!(!code.contains("uint64_t known_callee();"), "{code}");
        let scratch = scratch_dir("combined-callee-definitions");
        assert_eq!(check(&code, &scratch.join("function.c")), None, "{code}");
        run_printed(&code, "", "return known_caller() != -7;");
    }
}

#[test]
fn standalone_recursive_narrow_returns_zero_extend_before_wide_uses() {
    let mut ir = synthetic_ir(
        "recursive_narrow",
        vec![Param {
            index: 7,
            name: "count".into(),
            ty: CType::U64,
        }],
        CType::I32,
        vec![Stmt {
            at: None,
            kind: StmtKind::Brif {
                cond: Cond::Eq,
                lhs: Expr::reg(7, 64),
                rhs: Expr::Const(0),
                target: 32,
            },
        }],
    );
    ir.blocks.push(Block {
        start: 16,
        stmts: vec![
            call(
                Convention::SysV,
                Some(0),
                Some(vec![Expr::bin(
                    BinOp::Sub,
                    Expr::reg(7, 64),
                    Expr::Const(1),
                )]),
                vlk::ir::fallback_call_outputs(Convention::SysV, vlk::target::Isa::X86_64, None),
                None,
            ),
            Stmt::ret(Expr::bin(BinOp::Shr, Expr::reg(0, 64), Expr::Const(32))),
        ],
    });
    ir.blocks.push(Block {
        start: 32,
        stmts: vec![Stmt::ret(Expr::Const(0xffffffff))],
    });
    let symbols = vlk::render::Symbols {
        functions: [(0, "recursive_narrow".into())].into_iter().collect(),
        ..Default::default()
    };
    let code = vlk::render::render(&ir, &[], &symbols, &[]);
    let scratch = scratch_dir("standalone-recursive-width");
    assert_eq!(check(&code, &scratch.join("function.c")), None, "{code}");
    run_printed(
        &code,
        "",
        "return (uint32_t)recursive_narrow(0) != UINT32_MAX || recursive_narrow(1) != 0 || recursive_narrow(3) != 0;",
    );
}

#[test]
fn caller_stack_arguments_are_not_local_object_end_addresses() {
    let mut binary = Binary::open(&common::fixtures_dir().join("cold_gcc_stripped")).unwrap();
    let code = binary.decompile(0x11a0, None).unwrap();
    // `_start` reads argc at the entry stack pointer and passes argv just
    // above it without storing there, so both stay relative to the entry
    // stack pointer rather than to the end of a local object.
    assert!(code.contains("*(uint64_t *)rsp;"), "{code}");
    assert!(code.contains("(char **)(rsp + 8)"), "{code}");
    let scratch = scratch_dir("caller-stack-address");
    assert_eq!(check(&code, &scratch.join("function.c")), None, "{code}");
}

#[test]
fn unnamed_callees_keep_recorded_floating_returns() {
    let ir = synthetic_ir(
        "floating_result",
        vec![],
        CType::Named("double".into()),
        vec![
            call(
                Convention::SysV,
                Some(0x1000),
                Some(vec![]),
                vlk::ir::fallback_call_outputs(Convention::SysV, vlk::target::Isa::X86_64, None),
                None,
            ),
            Stmt::ret(Expr::reg(vlk::arch::x86::XMM0, 64)),
        ],
    );
    let symbols = vlk::render::Symbols {
        function_returns: [(0x1000, CType::Named("double".into()))]
            .into_iter()
            .collect(),
        ..Default::default()
    };
    let code = vlk::render::render(&ir, &[], &symbols, &[]);
    assert!(code.contains("double sub_1000();"), "{code}");
    let scratch = scratch_dir("unnamed-floating-return");
    assert_eq!(check(&code, &scratch.join("function.c")), None, "{code}");
    run_printed(
        &code,
        "double sub_1000(void) { return 1.25; }",
        "return floating_result() != 1.25;",
    );
}

#[test]
fn combined_definitions_convert_pointer_integer_arguments_and_keep_promoted_parameters() {
    let declarations = "/* vlk prelude */\n#include <stdint.h>\nuint64_t bits();\nuint64_t memory();\nuint64_t narrow();\n/* end vlk prelude */\n";
    let caller = "uint64_t caller(void *p, uintptr_t x) {\n uint64_t c = 257, s = 65537;\n return bits(p) + memory(x) + narrow(c, s, 1.5f, p);\n}\n";
    let definitions = "uint64_t bits(uint64_t x) {\n return x != 0;\n}\nuint64_t memory(void *p) {\n return p != 0;\n}\nuint64_t narrow(unsigned char c, unsigned short s, float f, _Bool b) {\n return c + s + (uint64_t)f + b;\n}\n";
    for body in [
        format!("{caller}{definitions}"),
        format!("{definitions}{caller}"),
    ] {
        let code = vlk::render::combine(&format!("{declarations}{body}"));
        assert!(
            code.contains("uint64_t narrow(unsigned char c, unsigned short s, float f, _Bool b);"),
            "{code}"
        );
        assert!(
            code.contains("bits((uintptr_t)(p)) + memory((void *)(x)) + narrow(c, s, 1.5f, p)"),
            "{code}"
        );
        run_printed(
            &code,
            "",
            "int x = 0; if (caller(&x, (uintptr_t)&x) != 6) return 1;",
        );
    }
}

/// The errors that keep the functions of a fixture from compiling as one
/// file: the fixture, the message without the names in it, and the reason.
const PROGRAM_ERRORS: &[(&str, &str, &str)] = &[
    ("go_probe", "-Wint-conversion", OWN_TYPES),
    ("go_probe", "-Wincompatible-pointer-types", OWN_TYPES),
    (
        "go_probe",
        "-Wincompatible-pointer-types-discards-qualifiers",
        "a constant pointer goes to a parameter printed without const",
    ),
    (
        "go_probe",
        "too few arguments to function call",
        OWN_PARAMETERS,
    ),
    (
        "go_probe",
        "too many arguments to function call",
        OWN_PARAMETERS,
    ),
    ("go_probe", "initializing", VOID_RESULT),
    ("rust_probe", "redefinition of", ONE_NAME),
    (
        "rust_probe_arm64",
        "-Wincompatible-pointer-types",
        OWN_TYPES,
    ),
    ("rust_probe_arm64", "assigning to", OWN_TYPES),
    ("rust_probe_arm64", "redefinition of", ONE_NAME),
    ("rust_probe_arm64", "operand of type", VOID_RESULT),
    (
        "rust_probe_arm64",
        "too few arguments to function call",
        OWN_PARAMETERS,
    ),
    (
        "rust_probe_arm64",
        "too many arguments to function call",
        OWN_PARAMETERS,
    ),
];
const ONE_NAME: &str = "two structures get one name";
const VOID_RESULT: &str = "a caller uses the result of a function printed void";
const OWN_TYPES: &str = "a caller and its callee are printed with types recovered from each alone";
const OWN_PARAMETERS: &str = "a call passes other parameters than its callee is printed with";

/// The kind of a compiler's error: the option that names it, or its words
/// before the first name, type or number.
fn error_kind(message: &str) -> &str {
    if let Some((_, options)) = message.rsplit_once(" [")
        && let Some(option) = options.strip_suffix(']')
    {
        return option.rsplit(',').next().unwrap_or(option);
    }
    message
        .split(['\'', '"', ',', ';'])
        .next()
        .unwrap_or(message)
        .trim_end()
}

/// The functions of a fixture printed together as one program compile as
/// one file, but for the errors listed, and with no more of them than the
/// same functions printed one by one.
#[test]
fn fixture_programs_compile_as_one_file() {
    let scratch = scratch_dir("program-syntax");
    let errors = |path: &Path| {
        let mut command = Command::new(compiler());
        if cfg!(target_os = "macos") {
            command.args(["-arch", "x86_64"]);
        }
        let output = command
            .args([
                "-fwrapv",
                "-fno-strict-aliasing",
                "-std=gnu11",
                "-fno-builtin",
            ])
            .args(["-fsyntax-only", "-ferror-limit=0"])
            .args([
                "-Werror=implicit-function-declaration",
                "-Werror=incompatible-pointer-types",
            ])
            .arg(path)
            .output()
            .expect("compiler starts");
        String::from_utf8_lossy(&output.stderr)
            .lines()
            .filter_map(|line| line.strip_prefix(&*path.to_string_lossy()))
            .filter_map(|line| Some(line.split_once(": error: ")?.1.to_owned()))
            .collect::<Vec<String>>()
    };
    let mut failures = Vec::new();
    for fixture in [
        "calls_a64.elf",
        "cold_gcc",
        "cpp_virtual_x64.elf",
        "cpp_virtual_x64_stripped.elf",
        "go_probe",
        "rust_probe",
        "rust_probe_arm64",
        "seh.O2.dll",
    ] {
        let mut binary =
            Binary::open(&common::fixtures_dir().join(fixture)).expect("fixture opens");
        let addresses: Vec<u64> = binary
            .image()
            .functions
            .values()
            .filter(|function| !function.sources.contains(&vlk::loader::NameSource::Plt))
            .map(|function| function.addr)
            .collect();
        let mut found = Vec::new();
        for (mode, results) in [
            ("program", binary.decompile_program(&addresses, None)),
            ("functions", binary.decompile_many(&addresses, None)),
        ] {
            let mut code = String::new();
            for function in results.expect("functions decompile").into_iter().flatten() {
                code.push_str(&function);
            }
            let path = scratch.join(format!("{fixture}-{mode}.c"));
            std::fs::write(&path, vlk::render::combine(&code)).expect("saved C");
            found.push(errors(&path));
        }
        eprintln!(
            "{fixture}: {} errors as one program, {} as functions",
            found[0].len(),
            found[1].len()
        );
        if found[0].len() > found[1].len() {
            failures.push(format!(
                "{fixture}: {} errors as one program, {} as functions",
                found[0].len(),
                found[1].len()
            ));
        }
        let mut kinds: BTreeMap<&str, &String> = BTreeMap::new();
        for message in &found[0] {
            kinds.entry(error_kind(message)).or_insert(message);
        }
        let known = |kind: &str| {
            PROGRAM_ERRORS
                .iter()
                .any(|(name, listed, _)| *name == fixture && *listed == kind)
        };
        for (kind, message) in &kinds {
            if !known(kind) {
                failures.push(format!("{fixture}: `{kind}`, as in: {message}"));
            }
        }
        for (_, listed, _) in PROGRAM_ERRORS.iter().filter(|(name, ..)| *name == fixture) {
            if !kinds.contains_key(listed) {
                failures.push(format!("{fixture}: `{listed}` is listed, but no error"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Names the printed code gives only as it declares them: a view of a
/// global passed to a call keeps the form its declaration replaces, and a
/// local typed as a returned structure reads the members its definition
/// prints.
#[test]
fn passed_global_views_and_returned_structure_members_are_declared() {
    for (fixture, address) in [
        ("compilers/rust_probe.rust1.100", 0x25e30),
        ("compilers/rust_probe.rust1.100", 0x39fa0),
        ("rust_probe_arm64", 0x1_0001_e86c),
    ] {
        let mut binary = Binary::open(&common::fixtures_dir().join(fixture)).unwrap();
        let code = binary.decompile(address, None).unwrap();
        common::compiler::compiles("passed-global-views", &code);
    }
}
