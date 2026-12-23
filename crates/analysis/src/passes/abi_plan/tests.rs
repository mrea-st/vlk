use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{Expr, Operation, Stmt};
use vlk_types::types::{DeclaredSignature, Definition, SignatureAbi};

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
        compatible_with: vec![Convention::SysV],
    }];
    ir.declared_signature = Some(DeclaredSignature {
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
                args: vec![Expr::number(1), Expr::number(2)],
            },
        );
        let signature = ir.declared_signature.as_mut().unwrap();
        signature.ret = CType::Named(name.to_owned());
        signature.abi.as_mut().unwrap().result = Some(value.clone());
        assert!(prepare(&mut ir).is_none());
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
