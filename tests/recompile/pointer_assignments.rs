use super::*;
use vlk::ir::{RegRef, VALUE_BASE, VARIABLE_BASE};

/// `caller` printed by itself, and the program it makes with the function `callee` it calls
/// at 0x1000.
fn printed_with_callee(caller: &FunctionIr, callee: &FunctionIr) -> (String, String) {
    let program = common::Program::default();
    let name = callee.name.clone().expect("a named function");
    let symbols = vlk::render::Symbols {
        functions: [(0x1000, name)].into_iter().collect(),
        ..Default::default()
    };
    let [caller, callee] = [caller, callee].map(|ir| program.render(ir, &[], &symbols, &[]));
    let joined = program.joined(&format!("{caller}{callee}"));
    (caller, joined)
}

/// A function of one parameter that returns `value`, for the target of `caller`.
fn callee(name: &str, param: Param, value: Expr, caller: &FunctionIr) -> FunctionIr {
    let mut ir = synthetic_ir(
        name,
        vec![param],
        caller.declaration.ret_type.clone(),
        vec![Stmt::ret(value)],
    );
    ir.isa = caller.isa;
    ir.declaration.convention = caller.declaration.convention;
    ir.types.structures.clone_from(&caller.types.structures);
    ir
}

#[test]
fn word_pointer_assignments_to_byte_pointers_preserve_offsets() {
    for isa in [Isa::X86_64, Isa::AArch64] {
        let convention = Convention::of(isa, vlk::target::Format::Elf, false);
        let argument = convention.arguments()[0];
        let mut ir = synthetic_ir(
            "byte_view",
            vec![Param::new(argument, "words", CType::pointer_to(CType::U32))],
            CType::U32,
            vec![
                Stmt::assign(RegRef::new(VARIABLE_BASE, 64), Expr::reg(argument, 64)),
                Stmt::ret(Expr::load(
                    Expr::bin(BinOp::Add, Expr::reg(VARIABLE_BASE, 64), Expr::number(3)),
                    1,
                )),
            ],
        );
        ir.isa = isa;
        ir.declaration.convention = convention;
        ir.types
            .value_types
            .insert(VARIABLE_BASE, CType::pointer_to(CType::int(1, false)));
        let code = vlk::render::render(&ir, &[], &Default::default(), &[]);
        assert!(code.contains("(uint8_t *)words"), "{code}");
        syntax::run_printed(
            &code,
            "",
            "for (uint32_t i=0; i<1024; ++i) { uint32_t word = i * 0x1234567U; if (byte_view(&word) != ((uint8_t *)&word)[3]) return 1; } return 0;",
        );
    }
}

#[test]
fn word_buffer_arguments_compile_with_separately_printed_byte_parameters() {
    let scratch = scratch_dir("pointer-arguments");
    for isa in [Isa::X86_64, Isa::AArch64] {
        let convention = Convention::of(isa, vlk::target::Format::Elf, false);
        let argument = convention.arguments()[0];
        for known in 0..2 {
            let mut ir = synthetic_ir(
                "word_buffer",
                vec![Param::new(argument, "words", CType::pointer_to(CType::U32))],
                CType::U64,
                vec![
                    call(
                        convention,
                        Some(0x1000),
                        Some(vec![Expr::reg(argument, 64)]),
                        vlk::ir::fallback_call_outputs(convention, isa, None),
                        None,
                    ),
                    Stmt::ret(Expr::reg(0, 64)),
                ],
            );
            ir.isa = isa;
            ir.declaration.convention = convention;
            if known == 1 {
                ir.callee_mut(0x1000).signature = Some(DeclaredSignature {
                    params: vec![("bytes".into(), CType::pointer_to(CType::int(1, false)))],
                    ret: CType::U64,
                    variadic: false,
                    abi: Err(vlk::types::AbiIssue::UnknownLayout),
                });
            }
            let bytes = Param::new(argument, "bytes", CType::pointer_to(CType::int(1, false)));
            let third = Expr::bin(BinOp::Add, Expr::reg(argument, 64), Expr::number(3));
            let callee = callee("read_byte", bytes, Expr::load(third, 1), &ir);
            let (_, code) = printed_with_callee(&ir, &callee);
            assert!(
                code.contains("uint64_t read_byte(uint8_t *bytes);"),
                "{code}"
            );
            assert!(code.contains("read_byte((uint8_t *)words)"), "{code}");
            let source = scratch.join("argument.c");
            std::fs::write(&source, &code).expect("write pointer argument test");
            let compile = || {
                Command::new(compiler())
                    .args([
                        "-std=gnu11",
                        "-fsyntax-only",
                        "-Werror=incompatible-pointer-types",
                    ])
                    .arg(&source)
                    .output()
                    .expect("start C compiler")
            };
            let accepted = compile();
            assert!(
                accepted.status.success(),
                "{}",
                String::from_utf8_lossy(&accepted.stderr)
            );
            std::fs::write(&source, code.replace("(uint8_t *)words", "words"))
                .expect("write unconverted pointer argument");
            let rejected = compile();
            assert!(!rejected.status.success(), "{code}");
            assert!(
                String::from_utf8_lossy(&rejected.stderr).contains("incompatible pointer types"),
                "{}",
                String::from_utf8_lossy(&rejected.stderr)
            );
            syntax::run_printed(
                &code,
                "",
                "for (uint32_t i=0; i<1024; ++i) { uint32_t word = i * 0x1234567U; if (word_buffer(&word) != ((uint8_t *)&word)[3]) return 1; } return 0;",
            );
        }
    }
    std::fs::remove_dir_all(scratch).expect("remove pointer argument test");
}

#[test]
fn compatible_pointer_arguments_keep_their_types() {
    for isa in [Isa::X86_64, Isa::AArch64] {
        let convention = Convention::of(isa, vlk::target::Format::Elf, false);
        let argument = convention.arguments()[0];
        for name in [None, Some("record"), Some("S1")] {
            let target = if let Some(name) = name {
                CType::Named(format!("struct {name}"))
            } else {
                CType::int(1, false)
            };
            let pointer = CType::pointer_to(target);
            let mut ir = synthetic_ir(
                "read_buffer",
                vec![Param::new(argument, "buffer", pointer.clone())],
                CType::U64,
                vec![
                    call(
                        convention,
                        Some(0x1000),
                        Some(vec![Expr::reg(argument, 64)]),
                        vlk::ir::fallback_call_outputs(convention, isa, None),
                        None,
                    ),
                    Stmt::ret(Expr::reg(0, 64)),
                ],
            );
            ir.isa = isa;
            ir.declaration.convention = convention;
            if let Some(name) = name {
                ir.types.structures.push(vlk::types::Structure {
                    name: name.into(),
                    fields: vec![(0, CType::int(1, false))],
                    size: Some(1),
                    elements: vec![],
                    names: Default::default(),
                });
            }
            let value = Expr::load(Expr::reg(argument, 64), 1);
            let callee = callee(
                "read_value",
                Param::new(argument, "value", pointer),
                value,
                &ir,
            );
            let (caller, code) = printed_with_callee(&ir, &callee);
            assert!(caller.contains("read_value(buffer)"), "{caller}");
            assert!(code.contains("read_value(buffer)"), "{code}");
            let value = if let Some(name) = name {
                format!("struct {name} value = {{42}};")
            } else {
                "uint8_t value = 42;".to_owned()
            };
            syntax::run_printed(
                &code,
                "",
                &format!("{value} return read_buffer(&value) != 42;"),
            );
        }
    }
}

#[test]
fn integer_addresses_passed_to_recovered_structures_keep_their_values() {
    for isa in [Isa::I386, Isa::X86_64, Isa::AArch64, Isa::Arm32] {
        let convention = Convention::of(isa, vlk::target::Format::Elf, false);
        let argument = convention.arguments().first().copied().unwrap_or(7);
        let mut ir = synthetic_ir(
            "read_address",
            vec![Param::new(argument, "address", CType::U64)],
            CType::U64,
            vec![
                call(
                    convention,
                    Some(0x1000),
                    Some(vec![Expr::reg(argument, 64)]),
                    vlk::ir::fallback_call_outputs(convention, isa, None),
                    None,
                ),
                Stmt::ret(Expr::reg(0, 64)),
            ],
        );
        ir.isa = isa;
        ir.declaration.convention = convention;
        let word = common::result_register(isa);
        let record = CType::pointer_to(CType::Named("struct record".into()));
        let value = Expr::load(Expr::reg(argument, 64), 1);
        let mut callee = callee(
            "read_value",
            Param::new(argument, "value", record),
            value,
            &ir,
        );
        callee.types.structures.push(vlk::types::Structure {
            name: "record".into(),
            fields: vec![(0, CType::int(1, false))],
            size: Some(1),
            elements: vec![],
            names: Default::default(),
        });
        let (caller, code) = printed_with_callee(&ir, &callee);
        assert!(
            caller.contains(&format!("{word} read_value();")),
            "{caller}"
        );
        assert!(caller.contains("read_value(address)"), "{caller}");
        assert!(code.contains("read_value((struct record *)"), "{code}");
        syntax::run_printed(
            &code,
            "",
            "struct record value = {42}; return read_address((uintptr_t)&value) != 42;",
        );
    }
}

#[test]
fn pointer_arguments_to_recovered_integer_parameters_keep_their_values() {
    for isa in [Isa::I386, Isa::X86_64, Isa::AArch64, Isa::Arm32] {
        let convention = Convention::of(isa, vlk::target::Format::Elf, false);
        let argument = convention.arguments().first().copied().unwrap_or(7);
        let mut ir = synthetic_ir(
            "pass_pointer",
            vec![Param::new(
                argument,
                "buffer",
                CType::pointer_to(CType::int(1, false)),
            )],
            CType::U64,
            vec![
                call(
                    convention,
                    Some(0x1000),
                    Some(vec![Expr::reg(argument, 64)]),
                    vlk::ir::fallback_call_outputs(convention, isa, None),
                    None,
                ),
                Stmt::ret(Expr::reg(0, 64)),
            ],
        );
        ir.isa = isa;
        ir.declaration.convention = convention;
        let word = common::result_register(isa);
        let param = Param::new(argument, "value", CType::U64);
        let callee = callee("read_address_value", param, Expr::reg(argument, 64), &ir);
        let (caller, code) = printed_with_callee(&ir, &callee);
        assert!(caller.contains("read_address_value(buffer)"), "{caller}");
        assert!(
            caller.contains(&format!("{word} read_address_value();")),
            "{caller}"
        );
        assert!(
            code.contains("read_address_value((uintptr_t)buffer)"),
            "{code}"
        );
        let result = if matches!(isa, Isa::I386 | Isa::Arm32) {
            "uint8_t value = 42; return (uint32_t)pass_pointer(&value) != (uint32_t)(uintptr_t)&value;"
        } else {
            "uint8_t value = 42; return pass_pointer(&value) != (uintptr_t)&value;"
        };
        syntax::run_printed(&code, "", result);
    }
}

#[test]
fn printed_indexed_stack_pointer_assignments_preserve_byte_offsets() {
    let index = Convention::SysV.arguments()[0];
    let address = Expr::bin(
        BinOp::Add,
        slot(-160),
        Expr::bin(BinOp::Shl, Expr::reg(index, 64), Expr::number(2)),
    );
    let pointer = Expr::reg(VARIABLE_BASE, 64);
    let ir = synthetic_ir(
        "indexed_stack_pointer",
        vec![Param::new(index, "index", CType::U64)],
        CType::U32,
        vec![
            Stmt::store(slot(-8), Expr::number(0x12345678), 4),
            Stmt::store(address.clone(), Expr::number(7), 4),
            Stmt::assign(RegRef::new(VARIABLE_BASE, 64), address.clone()),
            Stmt::store(pointer.clone(), Expr::number(0x3456789a), 4),
            Stmt::ret(Expr::bin(
                BinOp::Xor,
                Expr::bin(BinOp::Xor, Expr::load(pointer, 4), Expr::load(address, 4)),
                Expr::load(slot(-8), 4),
            )),
        ],
    );
    let candidate = printed_candidate(ir, (0..38).map(|index| vec![index]).collect());
    assert!(
        common::unnumbered(&candidate.code).contains("uint32_t *v ="),
        "{}",
        candidate.code
    );
    assert!(
        candidate.code.contains(" = (uint32_t *)"),
        "{}",
        candidate.code
    );
    check_candidates(
        "indexed-stack-pointer",
        vec![candidate],
        Mode::Registers,
        &[],
    );
}

#[test]
fn printed_variables_at_and_above_ssa_boundary_are_declared() {
    let argument = Convention::SysV.arguments()[0];
    let mut statements = Vec::new();
    let mut value = Expr::reg(argument, 64);
    for index in [VALUE_BASE - 1, VALUE_BASE, VALUE_BASE + 1] {
        statements.push(Stmt::assign(
            RegRef::new(index, 64),
            Expr::bin(BinOp::Add, value, Expr::number(1)),
        ));
        value = Expr::reg(index, 64);
    }
    let value = [VALUE_BASE - 1, VALUE_BASE, VALUE_BASE + 1]
        .map(|index| Expr::bin(BinOp::Mul, Expr::reg(index, 64), Expr::reg(index, 64)))
        .into_iter()
        .reduce(|lhs, rhs| Expr::bin(BinOp::Add, lhs, rhs))
        .unwrap();
    statements.push(Stmt::ret(value));
    let ir = synthetic_ir(
        "many_variables",
        vec![Param::new(argument, "input", CType::U64)],
        CType::U64,
        statements,
    );
    let candidate = printed_candidate(ir, vec![vec![0], vec![1], vec![u64::MAX]]);
    check_candidates("many-variables", vec![candidate], Mode::Registers, &[]);
}

#[test]
fn pointer_self_updates_preserve_element_and_byte_offsets() {
    for (suffix, op, step, update) in [
        ("elements", BinOp::Add, 8, Some("p += 0x2;")),
        ("increment", BinOp::Add, 4, Some("++p;")),
        ("decrement", BinOp::Sub, 4, Some("--p;")),
        ("negative", BinOp::Add, u64::MAX - 3, Some("--p;")),
        ("bytes", BinOp::Add, 8, None),
    ] {
        let pointer = Expr::reg(7, 64);
        let mut params = vec![Param::new(7, "p", CType::pointer_to(CType::U32))];
        let offset = if update.is_none() {
            params.push(Param::new(6, "offset", CType::U64));
            Expr::reg(6, 64)
        } else {
            Expr::number(step)
        };
        let ir = synthetic_ir(
            &format!("pointer_update_{suffix}"),
            params,
            CType::pointer_to(CType::U32),
            vec![
                Stmt::assign(RegRef::new(7, 64), Expr::bin(op, pointer.clone(), offset)),
                Stmt::ret(pointer),
            ],
        );
        let candidate = printed_candidate(ir, vec![]);
        if let Some(update) = update {
            assert!(candidate.code.contains(update), "{}", candidate.code);
        } else {
            assert!(!candidate.code.contains("p +="), "{}", candidate.code);
        }
        let negative = op == BinOp::Sub || step > i64::MAX as u64;
        let sign = if negative { "-" } else { "+" };
        let distance = if step > i64::MAX as u64 {
            step.wrapping_neg()
        } else {
            step
        };
        let argument = if update.is_none() { ", 8" } else { "" };
        syntax::run_printed(
            &candidate.code,
            "",
            &format!(
                "uint32_t values[8] = {{0}}; uint32_t *p = values + 2; if ((uintptr_t)pointer_update_{suffix}(p{argument}) != (uintptr_t)p {sign} {distance}) __builtin_trap();"
            ),
        );
    }
}

#[test]
fn printed_global_offsets_keep_the_data_address_separate() {
    const BASE: u64 = 0x100002000;
    for width in [1, 2, 4, 8] {
        let offset = Expr::reg(VARIABLE_BASE, 64);
        let address = Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Add, Expr::address(BASE), offset),
            Expr::bin(BinOp::Mul, Expr::reg(6, 64), Expr::number(width.into())),
        );
        let address = Expr::bin(BinOp::Add, address, Expr::number(8));
        let ir = synthetic_ir(
            "global_offset",
            vec![
                Param::new(7, "row", CType::I64),
                Param::new(6, "column", CType::I64),
            ],
            CType::I64,
            vec![
                Stmt::assign(
                    RegRef::new(VARIABLE_BASE, 64),
                    Expr::bin(BinOp::Shl, Expr::reg(7, 64), Expr::number(3)),
                ),
                Stmt::store(address.clone(), Expr::number(u64::MAX), width),
                Stmt::ret(Expr::Load {
                    addr: Box::new(address),
                    width,
                    signed: true,
                }),
            ],
        );
        let printed =
            vlk::render::render_with_dependencies(&ir, &[], &Default::default(), &[(BASE, 512)]);
        let code = printed.code;
        assert!(
            printed
                .globals
                .iter()
                .any(|global| global.address == 0x1_0000_2000),
            "{code}"
        );
        if width != 1 {
            assert!(
                !code.contains(&format!("0x{:x}]", BASE / u64::from(width))),
                "{code}"
            );
        }
        let code = format!(
            "#include <string.h>\n_Alignas(16) static uint8_t data[256];\n{}",
            bound_globals(&code, &printed.globals, 0)
                .replace("0x100002000ULL", "(uintptr_t)(data + 128)")
        );
        syntax::run_printed(
            &code,
            "",
            &format!(
                "for (int row = -4; row <= 4; ++row) for (int column = -4; column <= 4; ++column) {{
                    memset(data, 0, sizeof(data));
                    if (global_offset(row, column) != -1) __builtin_trap();
                    int offset = 136 + row * 8 + column * {width};
                    for (int i = 0; i < 256; ++i)
                        if (data[i] != (i >= offset && i < offset + {width} ? 255 : 0)) __builtin_trap();
                }}"
            ),
        );
    }
}

#[test]
fn negative_literal_offsets_wrap_as_integers() {
    let offset = || Expr::reg(VARIABLE_BASE, 64);
    let sum = || Expr::reg(VARIABLE_BASE + 1, 64);
    let assign = |index, value| Stmt::assign(RegRef::new(index, 64), value);
    let mut ir = synthetic_ir("negative_offset", Vec::new(), CType::U64, Vec::new());
    *ir.code.blocks = vec![
        Block {
            start: 0,
            stmts: vec![
                assign(VARIABLE_BASE, Expr::number((-160i64) as u64)),
                assign(VARIABLE_BASE + 1, Expr::number(0)),
            ],
        },
        Block {
            start: 10,
            stmts: vec![
                assign(
                    VARIABLE_BASE + 1,
                    Expr::bin(
                        BinOp::Add,
                        sum(),
                        Expr::load(Expr::bin(BinOp::Add, Expr::number(0x20000100), offset()), 2),
                    ),
                ),
                assign(
                    VARIABLE_BASE,
                    Expr::bin(BinOp::Add, offset(), Expr::number(32)),
                ),
                Stmt::brif(Cond::Ne, offset(), Expr::number(0), 10),
            ],
        },
        Block {
            start: 20,
            stmts: vec![Stmt::ret(sum())],
        },
    ];
    let candidate = printed_candidate(ir, vec![Vec::new()]);
    assert!(
        common::unnumbered(&candidate.code).contains("uint64_t v"),
        "{}",
        candidate.code
    );
    assert!(
        !common::unnumbered(&candidate.code).contains("*v"),
        "{}",
        candidate.code
    );
    let code = format!(
        "static uint16_t data[160];\n{}",
        candidate
            .code
            .replace("0x20000100", "(uintptr_t)(data + 160)")
    );
    syntax::run_printed(
        &code,
        "",
        "for (int i = 0; i < 160; ++i) data[i] = i;\n\
         if (negative_offset() != 560) __builtin_trap();",
    );
}
