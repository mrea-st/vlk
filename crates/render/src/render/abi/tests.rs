use super::*;
use crate::render::Symbols;
use vlk_base::target::Isa;
use vlk_ir::ir::{Expr, Operation, Stmt, StmtKind};
use vlk_types::types::{
    AbiLocation, Convention, DeclaredSignature, Definition, Passing, RegisterClass, SignatureAbi,
    ValueAbi,
};

fn prepare(ir: &mut FunctionIr) -> Option<Plan> {
    prepare_beside(ir, &[])
}

/// The plan of a function whose frame has `locals`.
fn prepare_beside(ir: &mut FunctionIr, locals: &[&str]) -> Option<Plan> {
    let mut plan = abi_plan::prepare(ir)?;
    let mut taken = Names::default();
    taken.extend(locals.iter().map(|local| (*local).to_owned()));
    taken.add_types(plan.params.iter().map(|(_, ty)| ty));
    name_parameters(&mut plan, ir, &mut taken);
    let symbols = Symbols::default();
    let mut names = crate::render::naming::roles::reserved(ir, &symbols);
    names.extend(plan.params.iter().map(|(name, _)| name.clone()));
    Some(Plan::named(plan, ir, &mut names))
}

fn value(size: u64, register: u16, aggregate: bool) -> ValueAbi {
    ValueAbi {
        aggregate,
        size,
        alignment: 1,
        defined_bits: vec![(0, size * 8)],
        passing: Passing::Direct(vec![AbiPiece {
            low: 0,
            copy: None,
            location: AbiLocation::Register(register),
            object_offset: 0,
            bytes: size,
            class: Some(vlk_types::types::RegisterClass::Integer),
        }]),
    }
}

fn function(size: u64, returned: Expr) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(returned)]);
    ir.declaration.params = vec![Param {
        index: 7,
        name: "a0".to_owned(),
        ty: CType::U64,
    }];
    ir.types.definitions = vec![Definition {
        name: "struct bytes".to_owned(),
        members: vec![format!("unsigned char bytes[{size}];")],
        fields: vec!["bytes".to_owned()],
        contains: vec![],
        size,
        alignment: Some(1),
        compatible_with: vec![Convention::SysV],
    }];
    ir.declaration.signature = Some(DeclaredSignature {
        params: vec![("object".to_owned(), CType::Named("struct bytes".to_owned()))],
        ret: CType::U64,
        variadic: false,
        abi: Ok(SignatureAbi {
            convention: Convention::SysV,
            arguments: vec![value(size, 7, true)],
            result: Some(value(8, 0, false)),
        }),
    });
    ir
}

#[test]
fn an_entry_capture_copies_only_the_bytes_of_its_object() {
    let mut ir = function(
        1,
        Expr::bin(vlk_ir::ir::BinOp::And, Expr::reg(7, 64), Expr::number(0xff)),
    );
    let plan = prepare(&mut ir).unwrap();
    assert_eq!(ir.declaration.params[0].ty, CType::U64);
    assert_eq!(plan.declarations()[0], "uint64_t object_bits = 0;");
    assert!(plan.declarations()[1].contains("__builtin_memcpy(&object_bits, &object, 1)"));
    assert_eq!(
        plan.declarations()[1].matches("__builtin_memcpy").count(),
        1
    );
    // The bits above the object are undefined, so a body may read them.
    let mut ir = function(1, Expr::reg(7, 64));
    let read = prepare(&mut ir).unwrap();
    assert_eq!(read.declarations(), plan.declarations());
}

#[test]
fn a_word_read_with_the_padding_of_its_object_is_copied_whole() {
    let mut ir = function(8, Expr::reg(7, 64));
    ir.declaration
        .signature
        .as_mut()
        .unwrap()
        .abi
        .as_mut()
        .unwrap()
        .arguments[0]
        .defined_bits = vec![(0, 8), (32, 32)];
    let plan = prepare(&mut ir).unwrap();
    assert!(plan.declarations()[1].contains("__builtin_memcpy(&object_bits, &object, 8)"));
}

#[test]
fn incompatible_definition_keeps_the_physical_signature() {
    let mut ir = function(8, Expr::reg(7, 64));
    ir.types.definitions[0].compatible_with.clear();
    assert!(prepare(&mut ir).is_none());
    assert_eq!(ir.declaration.params[0].ty, CType::U64);
}

#[test]
fn a_partial_float_register_read_reinterprets_only_the_read_bits() {
    use vlk_ir::ir::{RegRef, VARIABLE_BASE};
    use vlk_types::types::Precision;
    let pattern = 0x3ff0_0000_3ff0_0001;
    for (floating_consumer, masked) in [(false, false), (true, false), (true, true)] {
        let first = VARIABLE_BASE;
        let second = first + 1;
        let read = if masked {
            Expr::bin(
                vlk_ir::ir::BinOp::And,
                Expr::reg(first, 64),
                Expr::number(0xffff_ffff),
            )
        } else {
            Expr::reg(first, 32)
        };
        let mut ir = function(8, read.clone());
        ir.code.blocks[0].stmts.insert(
            0,
            Stmt::assign(
                RegRef {
                    index: first,
                    width: 64,
                },
                Expr::Apply {
                    op: Operation::FloatAdd(Precision::Double),
                    args: vec![Expr::number(pattern), Expr::number(0)],
                },
            ),
        );
        if floating_consumer {
            ir.code.blocks[0].stmts.insert(
                1,
                Stmt::assign(
                    RegRef {
                        index: second,
                        width: 64,
                    },
                    Expr::Apply {
                        op: Operation::FloatAdd(Precision::Double),
                        args: vec![read, Expr::number(0)],
                    },
                ),
            );
            *ir.code.blocks[0].stmts.last_mut().unwrap() = Stmt::ret(Expr::reg(second, 64));
        }
        let output = super::super::render(&ir, &[], &Symbols::default(), &[]);
        assert!(output.contains("double v1 ="), "{output}");
        if masked {
            assert!(output.contains("0xffffffff"), "{output}");
        } else {
            assert!(output.contains("(uint32_t)"), "{output}");
        }
        assert!(output.contains(".bits"), "{output}");
        if floating_consumer {
            assert!(output.contains(".value"), "{output}");
        }
    }
}

#[test]
fn logical_parameter_names_avoid_keywords_locals_and_each_other() {
    for (case, declared, locals, expected) in [
        (
            "a keyword",
            &[("constexpr", true)][..],
            &[][..],
            &["constexpr_2"][..],
        ),
        (
            "a real local",
            &[("local_0", true)],
            &["local_0"],
            &["local_0_2"],
        ),
        ("a type name", &[("uint64_t", true)], &[], &["uint64_t_2"]),
        ("a struct tag", &[("bytes", true)], &[], &["bytes"]),
        (
            "names that sanitize alike",
            &[("value.x", true), ("value-x", true)],
            &[],
            &["value_x", "value_x_2"],
        ),
        (
            "a later source name",
            &[("local_0", true), ("local_0_2", false)],
            &["local_0"],
            &["local_0_3", "local_0_2"],
        ),
    ] {
        let mut ir = function(8, Expr::reg(7, 64));
        if declared.len() == 2 {
            ir.declaration.params.push(Param {
                index: 6,
                name: "a1".to_owned(),
                ty: CType::U64,
            });
            ir.code.blocks[0].stmts[0] = Stmt::ret(Expr::bin(
                vlk_ir::ir::BinOp::Add,
                Expr::reg(7, 64),
                Expr::reg(6, 64),
            ));
        }
        let signature = ir.declaration.signature.as_mut().unwrap();
        let abi = signature.abi.as_mut().unwrap();
        signature.params.clear();
        abi.arguments.clear();
        for (position, &(name, aggregate)) in declared.iter().enumerate() {
            let ty = if aggregate {
                CType::Named("struct bytes".to_owned())
            } else {
                CType::U64
            };
            signature.params.push((name.to_owned(), ty));
            abi.arguments.push(value(8, 7 - position as u16, aggregate));
        }
        let plan = prepare_beside(&mut ir, locals).unwrap();
        let params: Vec<_> = plan.params.iter().map(|(name, _)| name.as_str()).collect();
        let captures: Vec<_> = plan
            .captures
            .iter()
            .map(|capture| capture.object.as_str())
            .collect();
        assert_eq!(params, expected, "{case}");
        assert_eq!(captures, expected, "{case}");
    }
}

fn wide_result() -> ValueAbi {
    ValueAbi {
        aggregate: false,
        size: 16,
        alignment: 16,
        defined_bits: vec![(0, 128)],
        passing: Passing::Direct(vec![
            AbiPiece {
                low: 0,
                copy: None,
                location: AbiLocation::Register(0),
                object_offset: 0,
                bytes: 8,
                class: Some(RegisterClass::Integer),
            },
            AbiPiece {
                low: 0,
                copy: None,
                location: AbiLocation::Register(2),
                object_offset: 8,
                bytes: 8,
                class: Some(RegisterClass::Integer),
            },
        ]),
    }
}

#[test]
fn two_word_results_keep_both_words_in_a_valid_c_type() {
    for (ty, spelling, aggregate) in [
        (
            CType::Named("struct bytes".to_owned()),
            "struct bytes",
            true,
        ),
        (
            CType::Named("__int128 unsigned".to_owned()),
            "unsigned __int128",
            false,
        ),
        (
            CType::Int {
                bytes: 16,
                signed: true,
            },
            "__int128",
            false,
        ),
    ] {
        let mut ir = function(
            8,
            Expr::Apply {
                op: Operation::Results,
                args: vec![Expr::number(1), Expr::number(2)],
            },
        );
        let signature = ir.declaration.signature.as_mut().unwrap();
        signature.ret = ty;
        let abi = signature.abi.as_mut().unwrap();
        let mut result = wide_result();
        if aggregate {
            // The result is the 16-byte struct itself, so it takes no argument.
            ir.types.definitions[0].size = 16;
            ir.types.definitions[0].members = vec!["unsigned char bytes[16];".to_owned()];
            ir.declaration.params.clear();
            signature.params.clear();
            abi.arguments.clear();
            result.aggregate = true;
            result.alignment = 1;
        }
        abi.result = Some(result);
        let output = super::super::render(&ir, &[], &Symbols::default(), &[]);
        for expected in [
            format!("{spelling} sub_0("),
            format!("{spelling} result = {{0}};"),
            "result_bits = 1".to_owned(),
            "result_bits_2 = 2".to_owned(),
            "__builtin_memcpy((unsigned char *)&result + 0x0, &result_bits, 8);".to_owned(),
            "__builtin_memcpy((unsigned char *)&result + 0x8, &result_bits_2, 8);".to_owned(),
            "return result;".to_owned(),
        ] {
            assert!(
                output.contains(&expected),
                "{spelling}: {expected:?} in {output}"
            );
        }
        assert!(!output.contains("also returns"), "{spelling}: {output}");
    }
}

/// `struct half { short lo; short hi; }` passed in r0 on 32-bit ARM, whose
/// body returns the upper half of r0.
fn halves(big_endian: bool, op: vlk_ir::ir::BinOp) -> FunctionIr {
    let mut ir = FunctionIr::single_block(
        Isa::Arm32,
        vec![Stmt::ret(Expr::bin(op, Expr::reg(0, 32), Expr::number(16)))],
    );
    ir.big_endian = big_endian;
    ir.declaration.params = vec![Param {
        index: 0,
        name: "h_bits".to_owned(),
        ty: CType::U32,
    }];
    ir.types.definitions = vec![Definition {
        name: "struct half".to_owned(),
        members: vec!["int16_t lo;".to_owned(), "int16_t hi;".to_owned()],
        fields: vec!["lo".to_owned(), "hi".to_owned()],
        contains: vec![],
        size: 4,
        alignment: Some(2),
        compatible_with: vec![Convention::Aapcs32],
    }];
    ir.types.members = ["lo", "hi"]
        .into_iter()
        .enumerate()
        .map(|(index, name)| vlk_types::types::Member {
            structure: "half".to_owned(),
            offset: index as i64 * 2,
            name: name.to_owned(),
            ty: CType::int(2, true),
            width: 2,
        })
        .collect();
    let mut argument = value(4, 0, true);
    argument.alignment = 2;
    let mut result = value(4, 0, false);
    result.alignment = 4;
    ir.declaration.signature = Some(DeclaredSignature {
        params: vec![("h".to_owned(), CType::Named("struct half".to_owned()))],
        ret: CType::int(4, true),
        variadic: false,
        abi: Ok(SignatureAbi {
            convention: Convention::Aapcs32,
            arguments: vec![argument],
            result: Some(result),
        }),
    });
    ir
}

/// Members set one by one need no block of their own; a word they are taken from is named in one.
#[test]
fn only_a_returned_structure_that_names_a_word_opens_a_block() {
    use vlk_ir::ir::BinOp::{Add, And, Or, Shl};
    let argument = || Expr::reg(0, 32);
    let low = Expr::bin(And, argument(), Expr::number(0xffff));
    let high = Expr::bin(Shl, argument(), Expr::number(16));
    for (value, block) in [
        (Expr::bin(Or, low, high), false),
        (Expr::bin(Add, argument(), Expr::number(1)), true),
    ] {
        let mut ir = halves(false, Add);
        ir.code.blocks[0].stmts = vec![Stmt::ret(value)];
        let signature = ir.declaration.signature.as_mut().unwrap();
        signature.ret = CType::Named("struct half".to_owned());
        let mut result = self::value(4, 0, true);
        result.alignment = 2;
        signature.abi.as_mut().unwrap().result = Some(result);
        let output = super::super::render(&ir, &[], &Symbols::default(), &[]);
        assert!(output.contains("return result;"), "{output}");
        assert_eq!(output.contains("\n    {\n"), block, "{output}");
    }
}

#[test]
fn a_word_holds_the_first_member_low_on_little_endian_and_high_on_big_endian() {
    use vlk_ir::ir::BinOp::{Add, Shr};
    for (big_endian, upper, word) in [
        (
            false,
            "hi",
            "h_bits = (uint16_t)h.lo | (uint32_t)(uint16_t)h.hi << 16;",
        ),
        (
            true,
            "lo",
            "h_bits = (uint32_t)(uint16_t)h.lo << 16 | (uint16_t)h.hi;",
        ),
    ] {
        // The upper half alone is one member.
        let mut ir = halves(big_endian, Shr);
        let plan = prepare(&mut ir).unwrap();
        let read = plan
            .captures
            .iter()
            .find(|capture| {
                ir.code.blocks[0].stmts.iter().any(|stmt| {
                    matches!(stmt.kind, StmtKind::Ret { .. })
                        && vlk_ir::ir::visit::statement_reads_register(stmt, capture.register)
                })
            })
            .map(|capture| capture.name.as_str());
        assert_eq!(read, Some(format!("h.{upper}").as_str()));
        assert_eq!(plan.declarations(), Vec::<String>::new());
        let mut ir = halves(big_endian, Add);
        let plan = prepare(&mut ir).unwrap();
        let declarations = plan.declarations();
        assert!(
            declarations.iter().any(|line| line.contains(word)),
            "{declarations:?}"
        );
    }
    // A word named as a parameter would hide it, so the parameter is renamed.
    let mut ir = halves(false, Add);
    ir.declaration.params[0].name = "h".to_owned();
    let plan = prepare(&mut ir).unwrap();
    assert_eq!(plan.captures[0].name, "h");
    assert_eq!(plan.params[0].0, "h_2");
}
