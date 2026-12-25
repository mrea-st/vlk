use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{CallOutput, RegRef, Stmt, VARIABLE_BASE};
use vlk_types::types::{CallKind, Convention};

fn allocation(target: u64, descriptor: u64) -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(target),
            args: Some(vec![Expr::number(descriptor)]),
            floats_named: true,
            outputs: vec![CallOutput {
                register: 0,
                dest: RegRef {
                    index: VARIABLE_BASE,
                    width: 64,
                },
            }],
            clobbers: Some([0].into_iter().collect()),
            ..Call::new(CallKind::Invoke, Convention::GoAmd64)
        }),
    }
}

#[test]
fn runtime_pointer_summaries_preserve_all_return_bits() {
    for fixture in ["go_probe", "go_probe_arm64"] {
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/fixtures")
            .join(fixture);
        let program = vlk_program::program::Program::new(crate::lift::load(&path).unwrap());
        for function in program.image().functions.values() {
            let Some(prototype) = crate::analysis::runtime::declaration(&program, function.addr)
            else {
                continue;
            };
            let summary = crate::analysis::summary::summary(&program, function.addr);
            let arguments = summary.arguments.expect("known arguments");
            let convention = crate::lift::convention_of(&program, function.addr);
            let integers = arguments.count_in(convention.arguments());
            // The assembly convention passes every argument on the stack.
            let fixed = if convention.go_registers() {
                prototype.fixed()
            } else {
                0
            };
            assert_eq!(integers, fixed, "{fixture}: {:?}", function.name);
            assert_eq!(
                crate::analysis::summary::parameter_kinds(&program, function.addr).pointers,
                0,
                "{fixture}: {:?}",
                function.name
            );
            if prototype.ret.is_pointer() {
                assert!(!summary.narrow_return, "{fixture}: {:?}", function.name);
            }
        }
    }
}

#[test]
fn a_method_on_a_pointer_takes_one() {
    for (fixture, name) in [
        ("go_probe", "runtime.(*consistentHeapStats).acquire"),
        ("go_probe_arm64", "runtime.(*mheap).freeManual"),
    ] {
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/fixtures")
            .join(fixture);
        let program = vlk_program::program::Program::new(crate::lift::load(&path).unwrap());
        let function = program
            .image()
            .functions
            .values()
            .find(|function| function.name.as_deref() == Some(name))
            .unwrap();
        let kinds = crate::analysis::summary::parameter_kinds(&program, function.addr);
        assert_eq!(kinds.pointers & 1, 1, "{name}");
        let ir = crate::analysis::analyze(&program, function, None)
            .unwrap()
            .ir;
        assert!(
            ir.declaration.params[0].ty.is_pointer(),
            "{name}: {}",
            ir.declaration.params[0].ty
        );
    }
}

/// The code has a return after the store to address zero that ends it.
#[test]
fn a_runtime_function_that_never_returns_has_no_return() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/go_probe_arm64");
    let program = vlk_program::program::Program::new(crate::lift::load(&path).unwrap());
    let function = program
        .image()
        .functions
        .values()
        .find(|function| function.name.as_deref() == Some("runtime.fatalthrow"))
        .unwrap();
    let analysis = crate::analysis::analyze(&program, function, None).unwrap();
    assert_eq!(analysis.ir.declaration.ret_type, CType::Void);
    let mut stmts = analysis
        .ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts);
    assert!(stmts.all(|stmt| !matches!(stmt.kind, StmtKind::Ret { .. })));
}

#[test]
fn an_allocated_slice_keeps_its_type_whatever_the_code_does_with_it() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/go_stripped");
    let image = crate::lift::load(&path).unwrap();
    let types = vlk_loader::loader::go::types::read(&image);
    let descriptor = types
        .names
        .keys()
        .find(|descriptor| {
            types
                .layout(&image, **descriptor)
                .is_some_and(|layout| layout.definition.name == "struct go_slice")
        })
        .expect("a slice descriptor");
    let target = image
        .functions
        .values()
        .find(|function| function.name.as_deref() == Some("runtime.newobject"))
        .unwrap()
        .addr;
    // Nothing but a byte of it is written.
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            allocation(target, *descriptor),
            Stmt::store(Expr::reg(VARIABLE_BASE, 64), Expr::number(1), 1),
        ],
    );
    ir.addr = image
        .functions
        .keys()
        .copied()
        .find(|addr| image.go_code(*addr))
        .unwrap();
    ir.declaration.convention = Convention::GoAmd64;
    apply(&mut ir, &image);
    assert_eq!(
        ir.types.value_types[&VARIABLE_BASE],
        CType::pointer_to(CType::Named("struct go_slice".into()))
    );
}

#[test]
fn allocated_runtime_record_fields_compile_and_preserve_bits() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/go_stripped");
    let image = crate::lift::load(&path).unwrap();
    let types = vlk_loader::loader::go::types::read(&image);
    let (descriptor, layout, member) = types
        .layouts
        .iter()
        .find_map(|(addr, layout)| {
            layout
                .members
                .iter()
                .find(|member| {
                    member.width == 8 && member.ty.integer().is_some() && !member.name.contains('.')
                })
                .map(|member| (*addr, layout, member))
        })
        .expect("a scalar field in a runtime record");
    let target = image
        .functions
        .values()
        .find(|function| function.name.as_deref() == Some("runtime.newobject"))
        .unwrap()
        .addr;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            allocation(target, descriptor),
            Stmt::ret(Expr::Load {
                addr: Box::new(Expr::bin(
                    vlk_ir::ir::BinOp::Add,
                    Expr::reg(VARIABLE_BASE, 64),
                    Expr::number(member.offset as u64),
                )),
                width: 8,
                signed: false,
            }),
        ],
    );
    ir.name = Some("read_record".into());
    ir.addr = image
        .functions
        .keys()
        .copied()
        .find(|addr| image.go_code(*addr))
        .unwrap();
    ir.declaration.ret_type = CType::U64;
    ir.declaration.convention = Convention::GoAmd64;
    apply(&mut ir, &image);
    assert_eq!(
        ir.types.value_types[&VARIABLE_BASE],
        CType::pointer_to(CType::Named(layout.definition.name.clone()))
    );
    let symbols = vlk_render::render::Symbols {
        functions: [(target, "runtime_newobject".into())].into_iter().collect(),
        function_returns: [(target, CType::pointer_to(CType::Void))]
            .into_iter()
            .collect(),
        ..Default::default()
    };
    let code = vlk_render::render::render(&ir, &[], &symbols, &[]);
    assert!(code.contains(&format!("->{}", member.name)), "{code}");
    let source = format!(
        "#include <stdint.h>\n#include <stddef.h>\n#include <string.h>\n_Alignas(8) static uint8_t storage[{}];\nstatic void *runtime_newobject(uint64_t t) {{ (void)t; return storage; }}\n{code}\nint main(void) {{ for (uint64_t i = 0; i < 100; ++i) {{ uint64_t value = i * UINT64_C(0xfedcba987654321); memcpy(storage + {}, &value, 8); if (read_record() != value) return 1; }} return 0; }}\n",
        layout.definition.size, member.offset
    );
    crate::testing::compile_and_run("go-types", &source);
}

#[test]
fn an_allocation_brings_the_structures_its_type_holds() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/go_stripped");
    let image = crate::lift::load(&path).unwrap();
    let types = vlk_loader::loader::go::types::read(&image);
    let (descriptor, layout) = types
        .layouts
        .iter()
        .find(|(_, layout)| layout.held.len() > 1)
        .expect("a runtime record that holds others");
    let functions = image.functions.values();
    let target = functions
        .filter(|function| function.name.as_deref() == Some("runtime.newobject"))
        .map(|function| function.addr)
        .next()
        .unwrap();
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![allocation(target, *descriptor)]);
    let mut code = image.functions.keys().copied();
    ir.addr = code.find(|addr| image.go_code(*addr)).unwrap();
    ir.declaration.convention = Convention::GoAmd64;
    apply(&mut ir, &image);
    // Every structure a definition holds is defined too.
    for definition in &ir.types.definitions {
        for held in &definition.contains {
            let defined = ir.types.definitions.iter().any(|other| other.name == *held);
            assert!(defined, "{held} in {}", definition.name);
        }
    }
    let names = ir
        .types
        .definitions
        .iter()
        .map(|definition| &definition.name);
    let names: Vec<_> = names.collect();
    assert!(layout.held.iter().all(|held| names.contains(&&held.name)));
}
