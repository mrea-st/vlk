use super::*;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, Operation, Stmt};
use vlk_types::types::{DeclaredSignature, Definition, SignatureAbi};

fn value(size: u64, register: RegisterIndex, aggregate: bool) -> ValueAbi {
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
    ir.declaration.params = vec![Param::new(7, "a0", CType::U64)];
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
                args: Box::new([Expr::number(1), Expr::number(2)]),
            },
        );
        let signature = ir.declaration.signature.as_mut().unwrap();
        signature.ret = CType::Named(name.to_owned());
        signature.abi.as_mut().unwrap().result = Some(value.clone());
        assert!(prepare(&mut ir).is_none());
        assert_eq!(ir.declaration.params[0].name, "a0");
        assert_eq!(ir.declaration.ret_type, CType::U64);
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
        low: 0,
        copy: None,
        location: AbiLocation::Stack(8),
        object_offset: 0,
        bytes: 16,
        class: None,
    }]);
    assert_eq!(logical_type(&ty, &stack, false), Some(ty.clone()));
    assert!(logical_type(&ty, &stack, true).is_none());
}

#[test]
fn a_wide_scalar_may_be_split_between_a_register_and_the_stack() {
    let mut value = wide_result();
    for returned in [false, true] {
        let ty = CType::Named("const _Float128".to_owned());
        assert_eq!(logical_type(&ty, &value, returned), Some(CType::quad()));
    }
    let Passing::Direct(pieces) = &mut value.passing else {
        unreachable!("a value in registers");
    };
    pieces[1].location = AbiLocation::Stack(0);
    pieces[1].class = None;
    for ty in [CType::quad(), CType::Named("__int128".to_owned())] {
        assert_eq!(logical_type(&ty, &value, false), Some(ty.clone()));
        assert!(logical_type(&ty, &value, true).is_none());
    }
}

#[test]
fn a_parameter_the_body_never_writes_is_read_itself() {
    use vlk_ir::ir::RegRef;
    let short = CType::int(2, true);
    let volatile = CType::Named("volatile short".to_owned());
    let low = |register| Expr::bin(BinOp::And, Expr::reg(register, 64), Expr::number(0xffff));
    let write = Stmt::assign(RegRef::new(6, 64), Expr::number(1));
    for (ty, written, direct) in [
        (&short, false, true),
        (&short, true, false),
        (&volatile, false, false),
    ] {
        let mut ir = function(8, Expr::bin(BinOp::Add, Expr::reg(7, 64), low(6)));
        ir.declaration.params.push(Param::new(6, "a1", CType::U64));
        if written {
            ir.code.blocks[0].stmts.insert(0, write.clone());
        }
        let signature = ir.declaration.signature.as_mut().unwrap();
        signature.params.push(("by".to_owned(), ty.clone()));
        let abi = signature.abi.as_mut().unwrap();
        abi.arguments.push(value(2, 6, false));
        let plan = prepare(&mut ir).unwrap();
        let capture = plan
            .captures
            .iter()
            .find(|capture| capture.register == 6)
            .unwrap();
        assert_eq!(capture.direct, direct, "{ty} {written}");
        assert_eq!(capture.ty, if direct { short.clone() } else { CType::U64 });
    }
}

#[test]
fn variables_that_may_leave_an_object_are_told() {
    let word = |index| Expr::reg(index, 64);
    let set = |index, value| Stmt::assign(vlk_ir::ir::RegRef { index, width: 64 }, value);
    let plus = |index, offset: i64| Expr::bin(BinOp::Add, word(index), Expr::number(offset as u64));
    let indexed = |index| {
        let scaled = Expr::bin(BinOp::Shl, word(6), Expr::number(3));
        Expr::bin(BinOp::Add, scaled, word(index))
    };
    let address = Address {
        register: 7,
        parameter: None,
        size: 32,
    };
    for (name, stmts, expected) in [
        (
            "a walk from the start",
            vec![
                set(20, word(7)),
                Stmt::store(word(20), Expr::number(1), 8),
                set(20, plus(20, 8)),
            ],
            vec![],
        ),
        (
            "an index of an access",
            vec![Stmt::store(indexed(7), Expr::number(1), 8)],
            vec![],
        ),
        ("the end", vec![set(20, plus(7, 32))], vec![]),
        (
            "a walk from before the start",
            vec![
                set(20, plus(7, -8)),
                Stmt::store(plus(20, 8), Expr::number(1), 8),
                set(20, plus(20, 8)),
            ],
            vec![7, 20],
        ),
        (
            "an index and a constant before the start",
            vec![
                set(20, Expr::bin(BinOp::Sub, indexed(7), Expr::number(8))),
                set(21, word(20)),
                set(22, word(6)),
            ],
            vec![7, 20, 21],
        ),
        ("past the end", vec![set(20, plus(7, 40))], vec![7, 20]),
    ] {
        let mut stmts = stmts;
        stmts.push(Stmt::ret(Expr::number(0)));
        let ir = FunctionIr::single_block(Isa::X86_64, stmts);
        let mut outside: Vec<_> = address.variables_outside(&ir).into_iter().collect();
        outside.sort_unstable();
        assert_eq!(outside, expected, "{name}");
    }
}
