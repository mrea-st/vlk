use std::collections::BTreeSet;
use std::sync::Arc;

use crate::analysis::Analysis;
use crate::analysis::declarations::{import_argument_type, merge, parameter_writes};
use crate::analysis::sharing::{self, mentioned};
use crate::ir::{Call, Expr, FunctionIr, Passed, Stmt, StmtKind, Unread};
use crate::loader::Image;
use crate::render::{self, Symbols};
use crate::target::Isa;
use crate::types::CType;
use crate::types::{CallKind, Param};

fn analysis(isa: Isa, address: u64, name: &str, statements: Vec<Stmt>) -> Analysis {
    let mut ir = FunctionIr::single_block(isa, statements);
    ir.addr = address;
    ir.name = Some(name.into());
    Analysis {
        ir,
        references: Vec::new(),
        simplification: Default::default(),
    }
}

/// What is printed of `functions` as one program.
fn printed(functions: &[Analysis], symbols: &Symbols) -> String {
    let symbols = render::FunctionSymbols::new(symbols);
    let units: Vec<_> = functions
        .iter()
        .map(|function| {
            render::render_with_symbols(&function.ir, &[], &symbols, &[], None)
                .expect("no deadline to pass")
        })
        .collect();
    render::join(&units)
}

fn call(isa: Isa, target: u64, args: Vec<Expr>) -> Stmt {
    let convention = crate::types::Convention::of(isa, crate::target::Format::Elf, false);
    Stmt {
        at: None,
        kind: StmtKind::Call(Box::new(Call {
            target: Some(target),
            args: Some(args),
            outputs: crate::ir::fallback_call_outputs(convention, isa, None),
            ..Call::new(CallKind::Invoke, convention)
        })),
    }
}

/// A library function at 0x5000 with no known prototype, called through the PLT.
fn add_import(image: &mut Image, name: &str) {
    image.functions.insert(
        0x5000,
        crate::loader::Function {
            addr: 0x5000,
            size: Some(1),
            size_estimated: false,
            name: Some(name.into()),
            aliases: Vec::new(),
            library: None,
            sources: vec![crate::loader::NameSource::Plt],
        },
    );
}

/// What the calls of the function at `address` pass it.
fn unread(functions: &[Analysis], address: u64) -> Option<&Unread> {
    functions
        .iter()
        .find(|analysis| analysis.ir.addr == address)?
        .ir
        .callee(address)?
        .unread
        .as_ref()
}

/// Lets `share` give each of `functions` what the others tell it.
fn each(functions: &mut [Analysis], share: impl Fn(&mut [Arc<Analysis>], u64)) {
    let mut shared: Vec<_> = functions.iter().cloned().map(Arc::new).collect();
    for analysis in functions.iter() {
        share(&mut shared, analysis.ir.addr);
    }
    for (analysis, shared) in functions.iter_mut().zip(shared) {
        *analysis = Arc::unwrap_or_clone(shared);
    }
}

fn dependencies(program: &crate::program::Program, root: &Analysis) -> BTreeSet<u64> {
    sharing::dependencies(program, root, &mentioned(program.image(), &root.ir))
}

fn recover(program: &crate::program::Program, functions: &mut [Analysis]) {
    each(functions, |functions, root| {
        let caller = functions.iter().find(|analysis| analysis.ir.addr == root);
        let mentioned = mentioned(program.image(), &caller.expect("the root").ir);
        crate::analysis::declarations::recover(program, functions, root, &mentioned);
    });
}

fn share_parameters(functions: &mut [Analysis]) {
    each(functions, |functions, root| {
        crate::analysis::sharing::share_parameters(functions, root, &|_| false, &|_| false);
    });
}

fn import_arguments(caller: &Analysis, address: u64) -> Option<&Vec<CType>> {
    caller.ir.callee(address)?.import_arguments.as_ref()
}

fn import_symbols(name: &str) -> Symbols {
    Symbols {
        functions: [(0x5000, name.into())].into_iter().collect(),
        ..Default::default()
    }
}

/// The type of what a call leaves in the result register.
fn result_register(isa: Isa) -> &'static str {
    match crate::arch::register_bits(isa, crate::arch::RETURN) {
        32 => "uint32_t",
        _ => "uint64_t",
    }
}

fn compile_and_run(source: &str, name: &str) {
    let typed = source.replace("#if defined(__x86_64__) && !defined(_WIN32)", "#if 0");
    compile_source_and_run(source, name);
    if typed != source {
        compile_source_and_run(&typed, name);
    }
}

fn compile_source_and_run(source: &str, name: &str) {
    use std::io::Write;
    use std::process::{Command, Stdio};

    let executable = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join(format!("vlk-{name}-{}", std::process::id()));
    let mut compiler = Command::new("cc")
        .args([
            "-std=c11",
            "-Werror",
            "-Wno-deprecated-non-prototype",
            "-x",
            "c",
            "-",
            "-o",
        ])
        .arg(&executable)
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("C compiler");
    compiler
        .stdin
        .take()
        .expect("compiler input")
        .write_all(source.as_bytes())
        .expect("C source");
    let output = compiler.wait_with_output().expect("C compiler result");
    assert!(
        output.status.success(),
        "{}\n{source}",
        String::from_utf8_lossy(&output.stderr)
    );
    let status = Command::new(&executable).status().expect("compiled C");
    std::fs::remove_file(executable).expect("remove compiled C");
    assert!(status.success(), "{source}");
}

#[test]
fn unused_parameters_merge_every_caller_and_compile() {
    for isa in [Isa::I386, Isa::X86_64, Isa::AArch64, Isa::Arm32] {
        let program = crate::program::Program::new(Image::from_code(isa, 0, Vec::new()));
        let mut functions = vec![analysis(
            isa,
            0x1000,
            "ignored",
            vec![Stmt::ret(Expr::number(37))],
        )];
        for count in 0..=8 {
            functions.push(analysis(
                isa,
                0x3000 + count,
                &format!("ignored_{count}"),
                vec![Stmt::ret(Expr::number(37))],
            ));
            functions.push(analysis(
                isa,
                0x4000 + count,
                &format!("invoke_{count}"),
                vec![
                    call(isa, 0x3000 + count, (0..count).map(Expr::number).collect()),
                    Stmt::ret(Expr::reg(crate::arch::RETURN, 64)),
                ],
            ));
            functions.push(analysis(
                isa,
                0x2000 + count,
                &format!("caller_{count}"),
                vec![
                    call(isa, 0x1000, (0..count).map(Expr::number).collect()),
                    Stmt::ret(Expr::reg(crate::arch::RETURN, 64)),
                ],
            ));
        }
        recover(&program, &mut functions);
        for count in 1..=8 {
            assert_eq!(
                unread(&functions, 0x3000 + count).unwrap().params.len(),
                count as usize
            );
        }
        assert_eq!(
            unread(&functions, 0x1000).unwrap().params,
            vec![CType::U64; 8]
        );
        let mut reversed = functions.clone();
        reversed.reverse();
        recover(&program, &mut reversed);
        for function in &reversed {
            assert_eq!(
                unread(&reversed, function.ir.addr),
                unread(&functions, function.ir.addr)
            );
        }
        let mut symbols = Symbols::default();
        for function in &functions {
            symbols.functions.insert(
                function.ir.addr,
                function.ir.name.clone().expect("fixture name"),
            );
            symbols
                .function_returns
                .insert(function.ir.addr, function.ir.declaration.ret_type.clone());
        }
        let mut source =
            String::from("#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n");
        source.push_str(&printed(&functions, &symbols));
        assert!(source.contains("ignored(uint64_t unused_arg_0"), "{source}");
        assert!(!source.contains("(*)"), "{source}");
        source.push_str("int main(void) {\n");
        for count in 0..=8 {
            source.push_str(&format!("if (caller_{count}() != 37) return 1;\n"));
            source.push_str(&format!("if (invoke_{count}() != 37) return 1;\n"));
        }
        source.push_str("return 0; }\n");
        compile_and_run(&source, "unused-parameters");
    }
}

#[test]
fn unused_scalar_types_merge_without_changing_body_types() {
    let pointer = CType::pointer_to(CType::Named("const char".into()));
    assert_eq!(merge(&pointer, &CType::U64), CType::Named("_Bool".into()));
    for ty in [CType::U64, pointer, CType::Named("double".into())] {
        assert_eq!(
            merge(&CType::Named("_Bool".into()), &ty),
            CType::Named("_Bool".into())
        );
    }
    let isa = Isa::X86_64;
    let mut typed = analysis(isa, 0x1000, "typed", vec![Stmt::ret(Expr::reg(7, 64))]);
    typed.ir.declaration.params.push(Param {
        index: 7,
        name: "value".into(),
        ty: CType::U64,
    });
    let mut functions = vec![
        typed,
        analysis(
            isa,
            0x2000,
            "caller",
            vec![call(isa, 0x1000, vec![Expr::number(1), Expr::number(2)])],
        ),
    ];
    recover(
        &crate::program::Program::new(Image::from_code(isa, 0, Vec::new())),
        &mut functions,
    );
    assert_eq!(unread(&functions, 0x1000), None);
    assert_eq!(functions[0].ir.declaration.params[0].ty, CType::U64);
}

#[test]
fn conflicting_unused_pointer_and_integer_arguments_compile_without_casts() {
    for isa in [Isa::I386, Isa::X86_64, Isa::AArch64, Isa::Arm32] {
        let program = crate::program::Program::new(Image::from_code(isa, 0, Vec::new()));
        let mut functions = vec![analysis(
            isa,
            0x1000,
            "ignored",
            vec![Stmt::ret(Expr::number(37))],
        )];
        for (position, ty) in [
            CType::U64,
            CType::pointer_to(CType::Named("const char".into())),
        ]
        .into_iter()
        .enumerate()
        {
            let mut caller = analysis(
                isa,
                0x2000 + position as u64,
                &format!("caller_{position}"),
                vec![
                    call(isa, 0x1000, vec![Expr::reg(7, 64)]),
                    Stmt::ret(Expr::number(37)),
                ],
            );
            caller.ir.declaration.params.push(Param {
                index: 7,
                name: "value".into(),
                ty,
            });
            functions.push(caller);
        }
        recover(&program, &mut functions);
        let symbols = Symbols {
            functions: functions
                .iter()
                .map(|analysis| {
                    (
                        analysis.ir.addr,
                        analysis.ir.name.clone().expect("fixture name"),
                    )
                })
                .collect(),
            ..Default::default()
        };
        let source = printed(&functions, &symbols);
        assert!(source.contains("ignored(_Bool unused_arg_0)"), "{source}");
        assert!(!source.contains("(uintptr_t)"), "{source}");
        compile_and_run(
            &format!(
                "{source}\nint main(void) {{ return caller_0(UINT64_MAX) != 37 || caller_1(\"text\") != 37; }}"
            ),
            "unused-scalar-types",
        );
    }
}

#[test]
fn library_prelude_uses_the_prototype_despite_inferred_return_width() {
    for isa in [Isa::I386, Isa::X86_64, Isa::AArch64, Isa::Arm32] {
        let function = analysis(
            isa,
            0x2000,
            "call_abs",
            vec![
                call(isa, 0x1000, vec![Expr::number((-19i64) as u64)]),
                Stmt::ret(Expr::reg(0, 64)),
            ],
        );
        let symbols = Symbols {
            functions: [(0x1000, "abs".into())].into_iter().collect(),
            function_returns: [(0x1000, CType::U64)].into_iter().collect(),
            ..Default::default()
        };
        let source = render::render(&function.ir, &[], &symbols, &[]);
        assert!(source.contains("#include <stdlib.h>"), "{source}");
        compile_and_run(
            &format!(
                "#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n{source}\nint main(void) {{ return call_abs() != 19; }}"
            ),
            "library-declaration",
        );
    }
}

#[test]
fn unused_function_addresses_compile_without_integer_casts() {
    for isa in [Isa::I386, Isa::X86_64, Isa::AArch64, Isa::Arm32] {
        let mut program = crate::program::Program::new(Image::from_code(isa, 0, Vec::new()));
        program.image_mut().functions.insert(
            0x5000,
            crate::loader::Function {
                addr: 0x5000,
                size: Some(1),
                size_estimated: false,
                name: Some("callback".into()),
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            },
        );
        let mut functions = vec![
            analysis(isa, 0x1000, "ignored", vec![Stmt::ret(Expr::number(37))]),
            analysis(
                isa,
                0x2000,
                "invoke_callback",
                vec![
                    call(isa, 0x1000, vec![Expr::address(0x5000)]),
                    Stmt::ret(Expr::number(37)),
                ],
            ),
            analysis(isa, 0x5000, "callback", vec![Stmt::ret(Expr::number(9))]),
        ];
        recover(&program, &mut functions);
        let symbols = Symbols {
            functions: functions
                .iter()
                .map(|analysis| {
                    (
                        analysis.ir.addr,
                        analysis.ir.name.clone().expect("fixture name"),
                    )
                })
                .collect(),
            function_returns: functions
                .iter()
                .map(|analysis| (analysis.ir.addr, analysis.ir.declaration.ret_type.clone()))
                .collect(),
            ..Default::default()
        };
        let source = printed(&functions, &symbols);
        assert!(
            source.contains("ignored(const void *unused_arg_0)"),
            "{source}"
        );
        assert!(!source.contains("(uintptr_t)"), "{source}");
        compile_and_run(
            &format!("{source}\nint main(void) {{ return invoke_callback() != 37; }}"),
            "unused-function-address",
        );
    }
}

#[test]
fn address_operands_request_the_function_and_its_callers() {
    let isa = Isa::X86_64;
    let mut program = crate::program::Program::new(Image::from_code(isa, 0x1000, vec![0xc3]));
    program.image_mut().functions.insert(
        0x1000,
        crate::loader::Function {
            addr: 0x1000,
            size: Some(1),
            size_estimated: false,
            name: Some("target".into()),
            aliases: Vec::new(),
            library: None,
            sources: Vec::new(),
        },
    );
    let root = analysis(
        isa,
        0x2000,
        "address",
        vec![Stmt::ret(Expr::number(0x1000))],
    );
    assert!(root.references.is_empty());
    assert!(dependencies(&program, &root).contains(&0x1000));
}

/// A function at 0x1000 that only returns, followed by `count` functions
/// that call it and return.
fn called_by(count: u64) -> (Image, Vec<u64>) {
    let isa = Isa::X86_64;
    let mut code = vec![0xc3];
    let mut callers = Vec::new();
    for index in 0..count {
        let start = 0x1001 + 6 * index;
        callers.push(start);
        let displacement = 0x1000_i64 - (start as i64 + 5);
        code.push(0xe8);
        code.extend((displacement as i32).to_le_bytes());
        code.push(0xc3);
    }
    let mut image = Image::from_code(isa, 0x1000, code);
    for (addr, size, name) in std::iter::once((0x1000, 1, "target".to_owned())).chain(
        callers
            .iter()
            .map(|&addr| (addr, 6, format!("caller_{addr:x}"))),
    ) {
        image.functions.insert(
            addr,
            crate::loader::Function {
                addr,
                size: Some(size),
                size_estimated: false,
                name: Some(name),
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            },
        );
    }
    (image, callers)
}

#[test]
fn callers_are_requested_only_when_they_are_few() {
    let root = |program: &crate::program::Program| {
        let root = analysis(
            Isa::X86_64,
            0x9000,
            "root",
            vec![call(Isa::X86_64, 0x1000, Vec::new())],
        );
        dependencies(program, &root)
    };
    let (image, callers) = called_by(16);
    let requested = root(&crate::program::Program::new(image));
    assert!(requested.contains(&0x1000));
    assert!(callers.iter().all(|caller| requested.contains(caller)));

    // One more caller, and analysing them all for one request is not worth
    // it: the function itself is still requested.
    let (image, callers) = called_by(17);
    let requested = root(&crate::program::Program::new(image));
    assert!(requested.contains(&0x1000));
    assert!(callers.iter().all(|caller| !requested.contains(caller)));
}

#[test]
fn parameterized_function_addresses_do_not_request_body_analysis() {
    for isa in [Isa::I386, Isa::X86_64, Isa::AArch64, Isa::Arm32] {
        let mut program = crate::program::Program::new(Image::from_code(isa, 0x1000, Vec::new()));
        program.image_mut().functions.insert(
            0x1000,
            crate::loader::Function {
                addr: 0x1000,
                size: Some(1),
                size_estimated: false,
                name: Some("callback".into()),
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            },
        );
        let convention = crate::lift::convention_of(&program, 0x1000);
        program.facts().summaries.insert(
            0x1000,
            crate::program::Summary {
                arguments: Some(crate::program::Arguments::leading(convention, 1, 0).into()),
                ..Default::default()
            },
        );
        let mut root = analysis(
            isa,
            0x2000,
            "address",
            vec![Stmt::ret(Expr::number(0x1000))],
        );
        assert!(!dependencies(&program, &root).contains(&0x1000));
        root.ir.code.blocks[0]
            .stmts
            .insert(0, call(isa, 0x1000, vec![Expr::number(7)]));
        assert!(dependencies(&program, &root).contains(&0x1000));
    }
}

#[test]
fn unknown_import_prototypes_preserve_promoted_values() {
    for isa in [Isa::I386, Isa::X86_64, Isa::AArch64, Isa::Arm32] {
        let mut program = crate::program::Program::new(Image::from_code(isa, 0, Vec::new()));
        add_import(program.image_mut(), "external_value");
        let mut functions = vec![analysis(
            isa,
            0x2000,
            "invoke_external",
            vec![
                call(
                    isa,
                    0x5000,
                    vec![Expr::number(7), Expr::number(0x100000000)],
                ),
                Stmt::ret(Expr::reg(crate::arch::RETURN, 64)),
            ],
        )];
        recover(&program, &mut functions);
        assert_eq!(
            import_arguments(&functions[0], 0x5000),
            Some(&vec![CType::I32, CType::I64])
        );
        let symbols = import_symbols("external_value");
        let source = render::render(&functions[0].ir, &[], &symbols, &[]);
        assert!(
            source.contains("#if defined(__x86_64__) && !defined(_WIN32)"),
            "{source}"
        );
        assert!(
            source.contains("external_value(int32_t, int64_t)"),
            "{source}"
        );
        let word = result_register(isa);
        compile_and_run(
            &format!(
                "#include <stdint.h>\n{word} external_value(int32_t a, int64_t b) {{ return a + (b == INT64_C(4294967296)); }}\n{source}\nint main(void) {{ return invoke_external() != 8; }}"
            ),
            "import-values",
        );
        functions.push(analysis(
            isa,
            0x3000,
            "other",
            vec![call(isa, 0x5000, vec![Expr::number(7)])],
        ));
        for function in &mut functions {
            function.ir.calls.callees.clear();
        }
        recover(&program, &mut functions);
        assert_eq!(import_arguments(&functions[0], 0x5000), None);
        functions.reverse();
        for function in &mut functions {
            function.ir.calls.callees.clear();
        }
        recover(&program, &mut functions);
        assert_eq!(import_arguments(&functions[0], 0x5000), None);
    }
}

#[test]
fn unknown_imports_reject_arguments_whose_conversion_is_uncertain() {
    let image = Image::from_code(Isa::X86_64, 0, Vec::new());
    let mut function = analysis(Isa::X86_64, 0x2000, "caller", Vec::new());
    for ty in [CType::Named("float".into()), CType::Named("double".into())] {
        function.ir.declaration.params = vec![Param {
            index: 7,
            name: "value".into(),
            ty,
        }];
        assert_eq!(
            import_argument_type(
                &image,
                &function,
                &Expr::reg(7, 64),
                &parameter_writes(&function.ir),
                None
            ),
            None
        );
    }
    function.ir.declaration.params[0].ty = CType::Named("_Bool".into());
    assert_eq!(
        import_argument_type(
            &image,
            &function,
            &Expr::reg(7, 64),
            &parameter_writes(&function.ir),
            None
        ),
        Some(CType::I32)
    );
    function.ir.declaration.params[0].ty = CType::U64;
    function.ir.code.blocks[0].stmts.push(Stmt::assign(
        crate::ir::RegRef {
            index: 7,
            width: 64,
        },
        Expr::number(1),
    ));
    assert_eq!(
        import_argument_type(
            &image,
            &function,
            &Expr::reg(7, 64),
            &parameter_writes(&function.ir),
            None
        ),
        None
    );
}

#[test]
fn a_negative_number_that_fills_the_register_is_as_wide_to_an_unknown_import() {
    for (isa, expected) in [
        (Isa::X86_64, CType::I64),
        (Isa::AArch64, CType::I64),
        // There an `int` is extended with its sign.
        (Isa::RiscV64, CType::I32),
        (Isa::PowerPc64, CType::I32),
    ] {
        let image = Image::from_code(isa, 0, Vec::new());
        let function = analysis(isa, 0x2000, "caller", Vec::new());
        assert_eq!(
            import_argument_type(
                &image,
                &function,
                &Expr::number(-1i64 as u64),
                &parameter_writes(&function.ir),
                None
            ),
            Some(expected),
            "{isa:?}"
        );
    }
}

#[test]
fn unknown_imports_require_every_discovered_caller() {
    let mut code = vec![0; 0x101];
    code[..5].copy_from_slice(&[0xe8, 0xfb, 0, 0, 0]);
    code[0x10..0x15].copy_from_slice(&[0xe8, 0xeb, 0, 0, 0]);
    code[0x100] = 0xc3;
    let mut program = crate::program::Program::new(Image::from_code(Isa::I386, 0x1000, code));
    for (addr, source) in [
        (0x1000, None),
        (0x1010, None),
        (0x1100, Some(crate::loader::NameSource::Plt)),
    ] {
        program.image_mut().functions.insert(
            addr,
            crate::loader::Function {
                addr,
                size: Some(6),
                size_estimated: false,
                name: Some(format!("f_{addr:x}")),
                aliases: Vec::new(),
                library: None,
                sources: source.into_iter().collect(),
            },
        );
    }
    let root = analysis(
        Isa::I386,
        0x1000,
        "first",
        vec![call(Isa::I386, 0x1100, vec![Expr::number(7)])],
    );
    assert!(dependencies(&program, &root).contains(&0x1010));
    let mut functions = vec![root];
    recover(&program, &mut functions);
    assert_eq!(import_arguments(&functions[0], 0x1100), None);
    functions.push(analysis(
        Isa::I386,
        0x1010,
        "second",
        vec![call(Isa::I386, 0x1100, vec![Expr::number(8)])],
    ));
    recover(&program, &mut functions);
    assert_eq!(
        import_arguments(&functions[0], 0x1100),
        Some(&vec![CType::I32])
    );
}

#[test]
fn sysv_unknown_imports_keep_the_unprototyped_call() {
    let mut program = crate::program::Program::new(Image::from_code(Isa::X86_64, 0, Vec::new()));
    add_import(program.image_mut(), "external_value");
    let mut functions = vec![analysis(
        Isa::X86_64,
        0x2000,
        "caller",
        vec![call(Isa::X86_64, 0x5000, vec![Expr::number(7)])],
    )];
    recover(&program, &mut functions);
    let symbols = import_symbols("external_value");
    let source = render::render(&functions[0].ir, &[], &symbols, &[]);
    assert!(source.contains("#if defined(__x86_64__) && !defined(_WIN32)\nuint64_t external_value();\n#else\nuint64_t external_value(int32_t);\n#endif"), "{source}");
}

#[cfg(all(target_arch = "x86_64", not(target_os = "windows")))]
#[test]
fn sysv_unknown_imports_supply_the_variadic_vector_count() {
    let mut program = crate::program::Program::new(Image::from_code(Isa::X86_64, 0, Vec::new()));
    add_import(program.image_mut(), "external_count");
    let mut functions = vec![analysis(
        Isa::X86_64,
        0x2000,
        "call_count",
        vec![
            call(Isa::X86_64, 0x5000, vec![Expr::number(7)]),
            Stmt::ret(Expr::reg(crate::arch::RETURN, 64)),
        ],
    )];
    recover(&program, &mut functions);
    let symbols = import_symbols("external_count");
    let source = render::render(&functions[0].ir, &[], &symbols, &[]);
    let symbol = if cfg!(target_os = "macos") {
        "_external_count"
    } else {
        "external_count"
    };
    compile_source_and_run(
        &format!(
            "__asm__(\".globl {symbol}\\n{symbol}:\\n movzbl %al, %eax\\n ret\\n\");\n{source}\nint main(void) {{ __asm__ volatile(\"movb $7, %%al\" ::: \"rax\"); return call_count() != 0; }}"
        ),
        "import-vector-count",
    );
}

#[test]
fn win64_unknown_imports_keep_the_promoted_argument() {
    let mut program = crate::program::Program::new(Image::from_code(Isa::X86_64, 0, Vec::new()));
    program.image_mut().format = crate::target::Format::Pe;
    add_import(program.image_mut(), "external_value");
    let mut call = call(Isa::X86_64, 0x5000, vec![Expr::number(7)]);
    if let Some(Call {
        convention,
        outputs,
        ..
    }) = call.call_mut()
    {
        *convention = crate::types::Convention::Win64;
        *outputs = crate::ir::fallback_call_outputs(*convention, Isa::X86_64, None);
    }
    let mut caller = analysis(
        Isa::X86_64,
        0x2000,
        "call_value",
        vec![call, Stmt::ret(Expr::reg(crate::arch::RETURN, 64))],
    );
    caller.ir.declaration.convention = crate::types::Convention::Win64;
    let mut functions = vec![caller];
    recover(&program, &mut functions);
    let symbols = Symbols {
        target_format: Some(crate::target::Format::Pe),
        ..import_symbols("external_value")
    };
    let source = render::render(&functions[0].ir, &[], &symbols, &[]);
    assert!(source.contains("external_value(int32_t)"), "{source}");
    compile_and_run(
        &format!(
            "#include <stdint.h>\nuint64_t external_value(int32_t value) {{ return value + 1; }}\n{source}\nint main(void) {{ return call_value() != 8; }}"
        ),
        "import-win64",
    );
}

#[test]
fn import_reads_a_parameter_before_the_call_clobbers_it() {
    let mut program = crate::program::Program::new(Image::from_code(Isa::AArch64, 0, Vec::new()));
    add_import(program.image_mut(), "external_value");
    let mut caller = analysis(
        Isa::AArch64,
        0x2000,
        "caller",
        vec![call(Isa::AArch64, 0x5000, vec![Expr::reg(0, 64)])],
    );
    caller.ir.declaration.params.push(Param {
        index: 0,
        name: "value".into(),
        ty: CType::U64,
    });
    let mut functions = vec![caller];
    recover(&program, &mut functions);
    assert_eq!(
        import_arguments(&functions[0], 0x5000),
        Some(&vec![CType::U64])
    );
}

#[test]
fn unknown_import_string_literals_keep_their_pointer_value() {
    for isa in [Isa::I386, Isa::X86_64, Isa::AArch64, Isa::Arm32] {
        let mut program = crate::program::Program::new(Image::from_code(isa, 0, Vec::new()));
        add_import(program.image_mut(), "external_text");
        let mut caller = analysis(
            isa,
            0x2000,
            "call_text",
            vec![
                call(isa, 0x5000, vec![Expr::address(0x9000)]),
                Stmt::ret(Expr::reg(crate::arch::RETURN, 64)),
            ],
        );
        caller.references.push(crate::analysis::refs::Reference {
            addr: 0x9000,
            section: ".rodata".into(),
            text: Some("hello".into()),
            pointer: None,
            guid: None,
        });
        let mut functions = vec![caller];
        recover(&program, &mut functions);
        let symbols = import_symbols("external_text");
        let source = render::render(&functions[0].ir, &functions[0].references, &symbols, &[]);
        assert!(source.contains("external_text(char *)"), "{source}");
        assert!(source.contains("external_text(\"hello\")"), "{source}");
        let word = result_register(isa);
        compile_and_run(
            &format!(
                "#include <stdint.h>\n{word} external_text(char *value) {{ return value[0]; }}\n{source}\nint main(void) {{ return call_text() != 'h'; }}"
            ),
            "import-text",
        );
    }
}

#[test]
fn unknown_import_with_only_zero_argument_calls_has_a_void_parameter_list() {
    for isa in [Isa::I386, Isa::X86_64, Isa::AArch64, Isa::Arm32] {
        let mut program = crate::program::Program::new(Image::from_code(isa, 0, Vec::new()));
        add_import(program.image_mut(), "external_zero");
        let mut functions = vec![analysis(
            isa,
            0x2000,
            "call_zero",
            vec![
                call(isa, 0x5000, Vec::new()),
                Stmt::ret(Expr::reg(crate::arch::RETURN, 64)),
            ],
        )];
        recover(&program, &mut functions);
        let symbols = import_symbols("external_zero");
        let source = render::render(&functions[0].ir, &[], &symbols, &[]);
        assert!(source.contains("external_zero(void)"), "{source}");
        let word = result_register(isa);
        compile_and_run(
            &format!(
                "#include <stdint.h>\n{word} external_zero(void) {{ return 37; }}\n{source}\nint main(void) {{ return call_zero() != 37; }}"
            ),
            "import-zero",
        );
    }
}

#[test]
fn unknown_import_bool_arguments_keep_their_promoted_values() {
    for isa in [Isa::I386, Isa::X86_64, Isa::AArch64, Isa::Arm32] {
        let index = match isa {
            Isa::I386 | Isa::X86_64 => 3,
            Isa::AArch64 => 19,
            Isa::Arm32 => 4,
            _ => unreachable!("fixture architecture"),
        };
        let mut program = crate::program::Program::new(Image::from_code(isa, 0, Vec::new()));
        add_import(program.image_mut(), "external_bool");
        let mut caller = analysis(
            isa,
            0x2000,
            "call_bool",
            vec![
                call(isa, 0x5000, vec![Expr::reg(index, 64)]),
                Stmt::ret(Expr::reg(crate::arch::RETURN, 64)),
            ],
        );
        caller.ir.declaration.params.push(Param {
            index,
            name: "value".into(),
            ty: CType::Named("_Bool".into()),
        });
        let mut functions = vec![caller];
        recover(&program, &mut functions);
        let symbols = import_symbols("external_bool");
        let source = render::render(&functions[0].ir, &[], &symbols, &[]);
        assert!(source.contains("external_bool(int32_t)"), "{source}");
        let word = result_register(isa);
        compile_and_run(
            &format!(
                "#include <stdint.h>\n{word} external_bool(int32_t value) {{ return value ? 9 : 4; }}\n{source}\nint main(void) {{ return call_bool(0) != 4 || call_bool(1) != 9; }}"
            ),
            "import-bool",
        );
    }
}

#[test]
fn agreed_empty_arguments_keep_an_unspecified_declaration() {
    for isa in [Isa::I386, Isa::X86_64, Isa::AArch64, Isa::Arm32] {
        let program = crate::program::Program::new(Image::from_code(isa, 0, Vec::new()));
        let mut functions = vec![
            analysis(isa, 0x1000, "empty", vec![Stmt::ret(Expr::number(7))]),
            analysis(
                isa,
                0x2000,
                "caller",
                vec![call(isa, 0x1000, Vec::new()), Stmt::ret(Expr::number(0))],
            ),
        ];
        recover(&program, &mut functions);
        let mut symbols = Symbols::default();
        symbols.functions.insert(0x1000, "empty".into());
        let code = render::render(&functions[1].ir, &[], &symbols, &[]);
        assert!(code.contains("uint64_t empty();"), "{isa}: {code}");
        compile_and_run(
            &format!(
                "#include <stdint.h>\n{code}\nuint64_t empty(void) {{ return 7; }}\nint main(void) {{ return caller(); }}"
            ),
            &format!("empty-parameters-{isa}"),
        );
    }
}

#[test]
fn an_empty_parameter_list_does_not_hide_an_observed_machine_result() {
    for isa in [Isa::I386, Isa::X86_64, Isa::AArch64, Isa::Arm32] {
        for ret in [CType::Void, CType::I32] {
            let program = crate::program::Program::new(Image::from_code(isa, 0, Vec::new()));
            let mut functions = vec![
                analysis(isa, 0x1000, "empty", vec![Stmt::ret(Expr::number(0))]),
                analysis(
                    isa,
                    0x2000,
                    "caller",
                    vec![call(isa, 0x1000, Vec::new()), Stmt::ret(Expr::reg(0, 64))],
                ),
            ];
            let return_type = if ret == CType::Void {
                result_register(isa)
            } else {
                "int32_t"
            };
            functions[0].ir.declaration.ret_type = ret;
            recover(&program, &mut functions);
            let mut symbols = Symbols::default();
            symbols.functions.insert(0x1000, "empty".into());
            let code = render::render(&functions[1].ir, &[], &symbols, &[]);
            assert!(
                code.contains(&format!("{return_type} empty();")),
                "{isa}: {code}"
            );
            compile_and_run(
                &format!(
                    "#include <stdint.h>\n{code}\n{return_type} empty(void) {{ return 0x80000000; }}\nint main(void) {{ return caller() != UINT64_C(0x80000000); }}"
                ),
                &format!("empty-result-{isa}"),
            );
        }
    }
}

#[test]
fn recovered_parameters_changed_by_promotions_keep_prototypes() {
    for ty in [
        CType::int(1, false),
        CType::int(2, true),
        CType::Named("_Bool".into()),
        CType::Named("float".into()),
    ] {
        let mut callee = analysis(
            Isa::X86_64,
            0x1000,
            "narrow",
            vec![Stmt::ret(Expr::number(37))],
        );
        callee.ir.declaration.params.push(Param {
            index: 7,
            name: "value".into(),
            ty: ty.clone(),
        });
        let caller = analysis(
            Isa::X86_64,
            0x2000,
            "caller",
            vec![
                call(Isa::X86_64, 0x1000, vec![Expr::number(1)]),
                Stmt::ret(Expr::number(37)),
            ],
        );
        let mut functions = vec![callee, caller];
        share_parameters(&mut functions);
        assert_eq!(
            functions[1]
                .ir
                .callee(0x1000)
                .and_then(|callee| callee.arguments.as_ref()),
            Some(&vec![ty.clone()])
        );
        let symbols = Symbols {
            functions: [(0x1000, "narrow".into())].into_iter().collect(),
            ..Default::default()
        };
        let code = render::render(&functions[1].ir, &[], &symbols, &[]);
        assert!(code.contains(&format!("narrow({ty});")), "{code}");
        assert!(!code.contains("narrow();"), "{code}");
    }
}

#[test]
fn calls_take_the_type_their_definition_returns_in_the_same_register() {
    let string = CType::pointer_to(CType::Named("char".into()));
    for (returned, taken) in [
        (CType::int(1, true), true),
        (string, true),
        (CType::Named("float".into()), false),
    ] {
        let mut callee = analysis(
            Isa::X86_64,
            0x1000,
            "narrow",
            vec![Stmt::ret(Expr::number(1))],
        );
        callee.ir.declaration.params.push(Param {
            index: 7,
            name: "value".into(),
            ty: CType::int(2, false),
        });
        callee.ir.declaration.ret_type = returned.clone();
        let caller = analysis(
            Isa::X86_64,
            0x2000,
            "caller",
            vec![
                call(Isa::X86_64, 0x1000, vec![Expr::number(1)]),
                Stmt::ret(Expr::number(0)),
            ],
        );
        let mut functions = vec![callee, caller];
        share_parameters(&mut functions);
        assert_eq!(
            functions[1]
                .ir
                .callee(0x1000)
                .and_then(|callee| callee.returns.as_ref()),
            taken.then_some(&returned)
        );
    }
}

#[test]
fn calls_take_the_integer_type_returned_by_a_definition_whose_parameters_need_nothing() {
    let mut callee = analysis(
        Isa::X86_64,
        0x1000,
        "narrow",
        vec![Stmt::ret(Expr::number(1))],
    );
    callee.ir.declaration.ret_type = CType::int(1, false);
    let caller = analysis(
        Isa::X86_64,
        0x2000,
        "caller",
        vec![
            call(Isa::X86_64, 0x1000, vec![]),
            Stmt::ret(Expr::number(0)),
        ],
    );
    let mut functions = vec![callee, caller];
    share_parameters(&mut functions);
    assert_eq!(
        functions[1]
            .ir
            .callee(0x1000)
            .and_then(|callee| callee.returns.as_ref()),
        Some(&CType::int(1, false))
    );
    assert_eq!(functions[1].ir.callee(0x1000).unwrap().arguments, None);
}

#[test]
fn pointer_parameters_the_debug_information_types_are_shared() {
    use crate::types::DeclaredSignature;
    let bytes = CType::pointer_to(CType::Named("unsigned char".into()));
    let callee = |declared: bool| {
        let mut callee = analysis(
            Isa::X86_64,
            0x1000,
            "check",
            vec![Stmt::ret(Expr::Load {
                addr: Box::new(Expr::reg(7, 64)),
                width: 1,
                signed: false,
            })],
        );
        callee.ir.declaration.params.push(Param {
            index: 7,
            name: "s".into(),
            ty: bytes.clone(),
        });
        callee.ir.declaration.signature = declared.then(|| DeclaredSignature {
            params: vec![("s".into(), bytes.clone())],
            ret: CType::Named("int".into()),
            variadic: false,
            abi: Err(crate::types::AbiIssue::UnsupportedType),
        });
        callee
    };
    let caller = || {
        analysis(
            Isa::X86_64,
            0x2000,
            "caller",
            vec![
                call(Isa::X86_64, 0x1000, vec![Expr::reg(7, 64)]),
                Stmt::ret(Expr::number(0)),
            ],
        )
    };
    let mut functions = vec![callee(true), caller()];
    share_parameters(&mut functions);
    assert_eq!(
        functions[1]
            .ir
            .callee(0x1000)
            .and_then(|callee| callee.arguments.as_ref()),
        Some(&vec![bytes.clone()])
    );
    // A recovered pointer type is the definition's own guess; calls keep
    // passing what they hold.
    let mut functions = vec![callee(false), caller()];
    share_parameters(&mut functions);
    assert_eq!(
        functions[1]
            .ir
            .callee(0x1000)
            .and_then(|callee| callee.arguments.as_ref()),
        None
    );
}

#[test]
fn a_call_gathers_the_words_of_a_structure_its_callee_takes() {
    let word = CType::int(8, true);
    for (second, expected) in [
        (word.clone(), "last(5, (struct last_a1){ 7, 8 })"),
        (
            CType::pointer_to(CType::Void),
            "last(5, ((union { uint64_t words[2]; struct last_a1 value; }){ .words = { 7, 8 } }).value)",
        ),
    ] {
        let mut callee = analysis(
            Isa::X86_64,
            0x1000,
            "last",
            vec![Stmt::ret(Expr::number(37))],
        );
        callee.ir.declaration.params.push(Param {
            index: 7,
            name: "a0".into(),
            ty: word.clone(),
        });
        let ty = CType::Named("struct last_a1".into());
        callee
            .ir
            .declaration
            .stack_params
            .push(crate::types::StackParam {
                offset: 8,
                size: 16,
                name: "a1".into(),
                ty: ty.clone(),
                position: 1,
            });
        callee.ir.types.structures.push(crate::types::Structure {
            name: "last_a1".into(),
            fields: vec![(0, word.clone()), (8, second)],
            size: None,
            elements: Vec::new(),
            names: Default::default(),
        });
        let caller = analysis(
            Isa::X86_64,
            0x2000,
            "caller",
            vec![
                call(
                    Isa::X86_64,
                    0x1000,
                    vec![Expr::number(5), Expr::number(7), Expr::number(8)],
                ),
                Stmt::ret(Expr::number(37)),
            ],
        );
        let mut functions = vec![callee, caller];
        share_parameters(&mut functions);
        let caller = &functions[1];
        assert_eq!(
            caller
                .ir
                .callee(0x1000)
                .and_then(|callee| callee.order.as_ref()),
            Some(&vec![Passed::Argument(0), Passed::Structure(ty, 1..3)])
        );
        assert_eq!(caller.ir.types.structures, functions[0].ir.types.structures);
        let symbols = Symbols {
            functions: [(0x1000, "last".into())].into_iter().collect(),
            ..Default::default()
        };
        let code = render::render(&caller.ir, &[], &symbols, &[]);
        assert!(code.contains(expected), "{code}");
        assert!(code.contains("last(int64_t, struct last_a1);"), "{code}");
    }
}
