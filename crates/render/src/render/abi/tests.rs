use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{Expr, Operation};
use vlk_types::types::{AbiProfile, DeclaredSignature, Definition, RegisterClass, SignatureAbi};

fn value(size: u64, register: u16, aggregate: bool) -> ValueAbi {
    ValueAbi {
        aggregate,
        size,
        alignment: 1,
        defined_bits: vec![(0, size * 8)],
        passing: Passing::Direct(vec![AbiPiece {
            location: AbiLocation::Register(register),
            object_offset: 0,
            bytes: size,
            class: Some(vlk_types::types::RegisterClass::Integer),
        }]),
    }
}

fn function(size: u64, returned: Expr) -> FunctionIr {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::Ret {
            value: returned,
            at: None,
        }],
    );
    ir.params = vec![Param {
        index: 7,
        name: "a0".to_owned(),
        ty: CType::U64,
    }];
    ir.definitions = vec![Definition {
        name: "struct bytes".to_owned(),
        members: vec![format!("unsigned char bytes[{size}];")],
        fields: vec!["bytes".to_owned()],
        contains: vec![],
        size,
        alignment: Some(1),
        compatible_profiles: vec![AbiProfile::SysV],
    }];
    ir.declared_signature = Some(DeclaredSignature {
        params: vec![("object".to_owned(), CType::Named("struct bytes".to_owned()))],
        ret: CType::U64,
        variadic: false,
        abi: Ok(SignatureAbi {
            profile: AbiProfile::SysV,
            arguments: vec![value(size, 7, true)],
            result: Some(value(8, 0, false)),
        }),
    });
    ir
}

#[test]
fn partial_entry_capture_requires_only_defined_bits() {
    let mut ir = function(
        1,
        Expr::bin(vlk_ir::ir::BinOp::And, Expr::reg(7, 64), Expr::Const(0xff)),
    );
    let plan = prepare(&mut ir, &Symbols::default()).unwrap();
    assert_eq!(ir.params[0].ty, CType::U64);
    assert_eq!(plan.declarations()[0], "uint64_t object_bits = 0;");
    assert!(plan.declarations()[1].contains("__builtin_memcpy(&object_bits, &object, 1)"));
    assert_eq!(
        plan.declarations()[1].matches("__builtin_memcpy").count(),
        1
    );
    let mut ir = function(1, Expr::reg(7, 64));
    assert!(prepare(&mut ir, &Symbols::default()).is_none());
    assert_eq!(ir.params[0].name, "a0");
}

#[test]
fn partial_object_padding_is_not_a_register_guarantee() {
    let mut ir = function(8, Expr::reg(7, 64));
    ir.declared_signature
        .as_mut()
        .unwrap()
        .abi
        .as_mut()
        .unwrap()
        .arguments[0]
        .defined_bits = vec![(0, 8), (32, 32)];
    assert!(prepare(&mut ir, &Symbols::default()).is_none());
}

#[test]
fn incompatible_definition_keeps_the_physical_signature() {
    let mut ir = function(8, Expr::reg(7, 64));
    ir.definitions[0].compatible_profiles.clear();
    assert!(prepare(&mut ir, &Symbols::default()).is_none());
    assert_eq!(ir.params[0].ty, CType::U64);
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
                Expr::Const(0xffff_ffff),
            )
        } else {
            Expr::reg(first, 32)
        };
        let mut ir = function(8, read.clone());
        ir.blocks[0].stmts.insert(
            0,
            Stmt::Assign {
                dest: RegRef {
                    index: first,
                    width: 64,
                },
                value: Expr::Apply {
                    op: Operation::FloatAdd(Precision::Double),
                    args: vec![Expr::Const(pattern), Expr::Const(0)],
                },
                at: None,
            },
        );
        if floating_consumer {
            ir.blocks[0].stmts.insert(
                1,
                Stmt::Assign {
                    dest: RegRef {
                        index: second,
                        width: 64,
                    },
                    value: Expr::Apply {
                        op: Operation::FloatAdd(Precision::Double),
                        args: vec![read, Expr::Const(0)],
                    },
                    at: None,
                },
            );
            *ir.blocks[0].stmts.last_mut().unwrap() = Stmt::Ret {
                value: Expr::reg(second, 64),
                at: None,
            };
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
            ir.params.push(Param {
                index: 6,
                name: "a1".to_owned(),
                ty: CType::U64,
            });
            ir.blocks[0].stmts[0] = Stmt::Ret {
                value: Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(7, 64), Expr::reg(6, 64)),
                at: None,
            };
        }
        let signature = ir.declared_signature.as_mut().unwrap();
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
        let mut plan = prepare(&mut ir, &Symbols::default()).unwrap();
        plan.resolve_names(
            locals.iter().map(|local| (*local).to_owned()).collect(),
            Vec::new(),
        );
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
                location: AbiLocation::Register(0),
                object_offset: 0,
                bytes: 8,
                class: Some(RegisterClass::Integer),
            },
            AbiPiece {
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
                args: vec![Expr::Const(1), Expr::Const(2)],
            },
        );
        let signature = ir.declared_signature.as_mut().unwrap();
        signature.ret = ty;
        let abi = signature.abi.as_mut().unwrap();
        let mut result = wide_result();
        if aggregate {
            // The result is the 16-byte struct itself, so it takes no argument.
            ir.definitions[0].size = 16;
            ir.definitions[0].members = vec!["unsigned char bytes[16];".to_owned()];
            ir.params.clear();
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

#[test]
fn wide_scalar_types_require_a_known_spelling_and_matching_layout() {
    let value = wide_result();
    for name in [
        "uint128_t",
        "u128",
        "i128",
        "unknown",
        "long double",
        "__float128",
    ] {
        assert!(logical_type(&CType::Named(name.to_owned()), &value, true).is_none());
        let mut ir = function(
            8,
            Expr::Apply {
                op: Operation::Results,
                args: vec![Expr::Const(1), Expr::Const(2)],
            },
        );
        let signature = ir.declared_signature.as_mut().unwrap();
        signature.ret = CType::Named(name.to_owned());
        signature.abi.as_mut().unwrap().result = Some(value.clone());
        assert!(prepare(&mut ir, &Symbols::default()).is_none());
        assert_eq!(ir.params[0].name, "a0");
        assert_eq!(ir.ret_type, CType::U64);
    }
    for name in ["__int128", "signed __int128", "__int128 signed"] {
        assert_eq!(
            logical_type(&CType::Named(name.to_owned()), &value, true),
            Some(CType::Named("__int128".to_owned()))
        );
    }
    let ty = CType::Named("unsigned __int128".to_owned());
    let mut malformed = value.clone();
    malformed.size = 8;
    assert!(logical_type(&ty, &malformed, true).is_none());
    malformed = value.clone();
    malformed.alignment = 8;
    assert!(logical_type(&ty, &malformed, true).is_none());
    malformed = value.clone();
    malformed.defined_bits = vec![(0, 64)];
    assert!(logical_type(&ty, &malformed, true).is_none());
    malformed = value.clone();
    if let Passing::Direct(pieces) = &mut malformed.passing {
        pieces[1].class = Some(RegisterClass::Simd);
    }
    assert!(logical_type(&ty, &malformed, true).is_none());
    let mut stack = value;
    stack.passing = Passing::Direct(vec![AbiPiece {
        location: AbiLocation::Stack(8),
        object_offset: 0,
        bytes: 16,
        class: None,
    }]);
    assert_eq!(logical_type(&ty, &stack, false), Some(ty.clone()));
    assert!(logical_type(&ty, &stack, true).is_none());
}

/// `struct half { short lo; short hi; }` passed in r0 on 32-bit ARM, whose
/// body returns the upper half of r0.
fn halves(big_endian: bool) -> FunctionIr {
    let mut ir = FunctionIr::single_block(
        Isa::Arm32,
        vec![Stmt::Ret {
            value: Expr::bin(vlk_ir::ir::BinOp::Shr, Expr::reg(0, 32), Expr::Const(16)),
            at: None,
        }],
    );
    ir.big_endian = big_endian;
    ir.params = vec![Param {
        index: 0,
        name: "h_bits".to_owned(),
        ty: CType::U32,
    }];
    ir.definitions = vec![Definition {
        name: "struct half".to_owned(),
        members: vec!["int16_t lo;".to_owned(), "int16_t hi;".to_owned()],
        fields: vec!["lo".to_owned(), "hi".to_owned()],
        contains: vec![],
        size: 4,
        alignment: Some(2),
        compatible_profiles: vec![AbiProfile::Aapcs32],
    }];
    ir.members = ["lo", "hi"]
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
    ir.declared_signature = Some(DeclaredSignature {
        params: vec![("h".to_owned(), CType::Named("struct half".to_owned()))],
        ret: CType::int(4, true),
        variadic: false,
        abi: Ok(SignatureAbi {
            profile: AbiProfile::Aapcs32,
            arguments: vec![argument],
            result: Some(result),
        }),
    });
    ir
}

#[test]
fn a_word_holds_the_first_member_low_on_little_endian_and_high_on_big_endian() {
    for (big_endian, word) in [
        (
            false,
            "h_bits = (uint16_t)h.lo | (uint32_t)(uint16_t)h.hi << 16;",
        ),
        (
            true,
            "h_bits = (uint32_t)(uint16_t)h.lo << 16 | (uint16_t)h.hi;",
        ),
    ] {
        let mut ir = halves(big_endian);
        let plan = prepare(&mut ir, &Symbols::default()).unwrap();
        let declarations = plan.declarations();
        assert!(
            declarations.iter().any(|line| line.contains(word)),
            "{declarations:?}"
        );
    }
    // A word named as a parameter would hide it.
    let mut ir = halves(false);
    ir.params[0].name = "h".to_owned();
    assert!(prepare(&mut ir, &Symbols::default()).is_none());
}
