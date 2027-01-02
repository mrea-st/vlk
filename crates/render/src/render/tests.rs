use super::{
    FunctionSymbols, Given, SegmentBase, SegmentBaseRead, Symbols, Write, callee_names, render,
    render_owned, render_with_dependencies, render_with_symbols,
};
use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{
    BinOp, Block, Call, Cond, Expr, FunctionIr, Operation, RegRef, ResultRegister, Stmt, StmtKind,
    VARIABLE_BASE,
};
use vlk_types::types::{CType, Param, Precision};

fn rendered(ir: &FunctionIr) -> String {
    render(ir, &[], &Symbols::default(), &[])
}

fn assign(index: RegisterIndex, value: Expr) -> Stmt {
    Stmt::assign(RegRef::new(index, 64), value)
}

fn load(addr: Expr, width: u8) -> Expr {
    Expr::load(addr, width)
}

fn object_access_ir(stmts: Vec<Stmt>) -> FunctionIr {
    use vlk_types::types::{
        AbiLocation, AbiPiece, Convention, DeclaredSignature, Definition, Passing, RegisterClass,
        SignatureAbi, ValueAbi,
    };
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    ir.declaration.params = vec![Param::new(0, "a0", CType::U64)];
    ir.types.definitions = vec![Definition {
        name: "struct bytes".to_owned(),
        members: vec!["unsigned char bytes[24];".to_owned()],
        fields: vec!["bytes".to_owned()],
        contains: vec![],
        size: 24,
        alignment: Some(1),
        compatible_with: vec![Convention::Aapcs64],
    }];
    ir.declaration.signature = Some(DeclaredSignature {
        params: vec![("value".to_owned(), CType::Named("struct bytes".to_owned()))],
        ret: CType::U64,
        variadic: false,
        abi: Ok(SignatureAbi {
            convention: Convention::Aapcs64,
            arguments: vec![ValueAbi {
                aggregate: true,
                size: 24,
                alignment: 1,
                defined_bits: vec![(0, 192)],
                passing: Passing::Indirect {
                    pointer: AbiLocation::Register(0),
                    returned_pointer: None,
                },
            }],
            result: Some(ValueAbi {
                aggregate: false,
                size: 8,
                alignment: 8,
                defined_bits: vec![(0, 64)],
                passing: Passing::Direct(vec![AbiPiece {
                    low: 0,
                    copy: None,
                    location: AbiLocation::Register(0),
                    object_offset: 0,
                    bytes: 8,
                    class: Some(RegisterClass::Integer),
                }]),
            }),
        }),
    });
    ir
}

#[test]
fn object_loads_copy_the_exact_width_and_preserve_signedness() {
    for width in [1, 2, 4, 8] {
        for signed in [false, true] {
            let mut ir = object_access_ir(vec![Stmt::ret(Expr::Load {
                addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::number(1))),
                width,
                signed,
            })]);
            let code = rendered(&ir);
            let ty = super::type_of(width, false);
            assert!(
                code.contains(&format!(
                    "__builtin_memcpy(({ty}[1]){{0}}, value_address + 0x1, {width})"
                )),
                "{code}"
            );
            if signed {
                assert!(code.contains(super::type_of(width, true)), "{code}");
            }
            ir.declaration.signature = None;
            ir.declaration.params[0].ty = CType::pointer_to(CType::int(1, false));
            assert!(!rendered(&ir).contains("__builtin_memcpy"));
        }
    }
}

#[test]
fn overlapping_object_store_copies_its_source_before_writing() {
    let address = Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::number(1));
    let ir = object_access_ir(vec![
        Stmt::store(address.clone(), load(Expr::reg(0, 64), 8), 8),
        Stmt::ret(load(address, 8)),
    ]);
    let code = rendered(&ir);
    let store = code
        .lines()
        .find(|line| line.contains("__builtin_memcpy(value_address + 0x1,"))
        .expect("an object store");
    assert_eq!(store.matches("__builtin_memcpy").count(), 2, "{code}");
    assert_eq!(store.matches("value_address, 8").count(), 1, "{code}");
    assert!(store.contains("&(uint64_t){"), "{code}");
}

#[test]
fn object_pointer_load_converts_copied_integer_bits() {
    let mut ir = object_access_ir(vec![Stmt::ret(load(Expr::reg(0, 64), 8))]);
    ir.declaration.signature.as_mut().unwrap().ret = CType::pointer_to(CType::int(1, false));
    let code = rendered(&ir);
    assert!(
        code.contains("__builtin_memcpy((uint64_t[1]){0}, value_address, 8)"),
        "{code}"
    );
    assert!(!code.contains("*(uint8_t **)__builtin_memcpy"), "{code}");
}

#[test]
fn floating_object_loads_reinterpret_copied_bits() {
    for precision in [Precision::Single, Precision::Double] {
        let width = precision.bits() / 8;
        let ir = object_access_ir(vec![Stmt::ret(Expr::apply(
            Operation::FloatEqual(precision),
            vec![
                load(
                    Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::number(1)),
                    width,
                ),
                Expr::number(0),
            ],
        ))]);
        let code = rendered(&ir);
        let ty = super::type_of(width, false);
        assert!(
            code.contains(&format!(
                "__builtin_memcpy(({ty}[1]){{0}}, value_address + 0x1, {width})"
            )),
            "{code}"
        );
        assert!(
            !code.contains("*(float *)") && !code.contains("*(double *)"),
            "{code}"
        );
    }
}

#[test]
fn object_compare_exchange_patterns_keep_copy_accesses() {
    let address = Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::number(1));
    let old = VARIABLE_BASE;
    let ir = object_access_ir(vec![
        assign(old, load(address.clone(), 8)),
        Stmt::store(
            address,
            Expr::choice(
                vlk_ir::ir::Cond::Eq,
                Expr::reg(old, 64),
                Expr::number(5),
                Expr::number(7),
                Expr::reg(old, 64),
            ),
            8,
        ),
        Stmt::ret(Expr::reg(old, 64)),
    ]);
    let code = rendered(&ir);
    assert_eq!(code.matches("__builtin_memcpy").count(), 2, "{code}");
    assert!(!code.contains("__sync_val_compare_and_swap"), "{code}");
}

fn scalar_stack_ir(stmts: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.declaration.params = [7, 6, 2, 1, 8, 9]
        .into_iter()
        .enumerate()
        .map(|(position, index)| Param::new(index, format!("a{position}"), CType::U64))
        .collect();
    ir.declaration.stack_params = (0..3)
        .map(|index| vlk_types::types::StackParam {
            offset: 8 * (index + 1),
            size: 8,
            name: format!("a{}", index + 6),
            ty: CType::U64,
            position: index as usize + 6,
        })
        .collect();
    ir
}

#[test]
fn crossing_stack_bytes_share_backing_and_reserve_identifiers() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let at = |offset| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset));
    let mut ir = scalar_stack_ir(vec![
        Stmt::store(at(15), load(at(12), 8), 8),
        Stmt::ret(Expr::bin(BinOp::Xor, load(at(8), 8), load(at(16), 8))),
    ]);
    ir.declaration.stack_params[0].name = "incoming_bytes".to_owned();
    ir.declaration.stack_params[1].name = "uint64_t".to_owned();
    ir.declaration.stack_params[2].name = "__builtin_memcpy".to_owned();
    let code = rendered(&ir);
    assert!(
        code.contains("unsigned char incoming_bytes_2[0x18];"),
        "{code}"
    );
    assert!(code.contains("&(uint64_t){(uint64_t)uint64_t_2}"), "{code}");
    assert!(
        code.contains("&(uint64_t){(uint64_t)__builtin_memcpy_2}"),
        "{code}"
    );
    assert!(!code.contains("rsp"), "{code}");
    assert!(code.contains("incoming_bytes_2 + 0x4, 8)"), "{code}");
    assert!(
        code.contains("__builtin_memcpy(incoming_bytes_2 + 0x7,"),
        "{code}"
    );
    let body = code
        .split("&(uint64_t){(uint64_t)__builtin_memcpy_2}, 8);")
        .nth(1)
        .unwrap();
    assert!(!body.contains("&uint64_t_2"), "{code}");
    assert!(!body.contains("&incoming_bytes +"), "{code}");
}

#[test]
fn scalar_stack_parameter_parts_use_numeric_reads_or_bounded_byte_copies() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let at = |offset| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset));
    let ir = scalar_stack_ir(vec![Stmt::ret(Expr::bin(
        BinOp::Add,
        load(at(31), 1),
        Expr::bin(BinOp::Add, load(at(24), 4), load(at(24), 8)),
    ))]);
    let code = rendered(&ir);
    assert!(code.contains("(uint8_t)(a8 >> 56)"), "{code}");
    assert!(code.contains("(uint32_t)a8"), "{code}");
    assert!(!code.contains("__builtin_memcpy"), "{code}");
    for ty in [
        CType::pointer_to(CType::int(1, false)),
        CType::Named("double".to_owned()),
    ] {
        let mut object = ir.clone();
        object.declaration.stack_params[2].ty = ty;
        let copied = rendered(&object);
        assert!(copied.contains("(uint8_t *)&a8 + 0x7, 1)"), "{copied}");
        assert!(copied.contains("(uint8_t *)&a8 + 0x0, 4)"), "{copied}");
        assert_eq!(copied.matches("__builtin_memcpy").count(), 2, "{copied}");
    }
    assert!(!code.contains("rsp"), "{code}");
    let full = rendered(&scalar_stack_ir(vec![Stmt::ret(load(at(24), 8))]));
    assert!(full.contains("return a8;"), "{full}");
    assert!(!full.contains("__builtin_memcpy"), "{full}");
}

#[test]
fn a_stack_structure_is_read_by_the_fields_its_reads_match() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let at = |offset| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset));
    let mut ir = scalar_stack_ir(vec![Stmt::ret(Expr::bin(
        BinOp::Add,
        load(at(16), 8),
        Expr::bin(BinOp::Add, load(at(8), 8), load(at(20), 4)),
    ))]);
    ir.declaration.stack_params.truncate(1);
    ir.declaration.stack_params[0].size = 16;
    ir.declaration.stack_params[0].ty = CType::Named("struct pair".to_owned());
    ir.types.structures.push(vlk_types::types::Structure {
        name: "pair".to_owned(),
        fields: vec![(0, CType::I64), (8, CType::I64)],
        size: None,
        elements: Vec::new(),
        names: Default::default(),
    });
    let code = rendered(&ir);
    assert!(code.contains("a6.f_8"), "{code}");
    assert!(code.contains("a6.f_0"), "{code}");
    // A read inside a field keeps the byte view.
    assert!(
        code.contains("*(uint32_t *)((uint8_t *)&a6 + 0xc)"),
        "{code}"
    );
}

#[test]
fn a_stack_parameter_pointing_to_a_structure_is_read_by_its_name() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let at = |offset| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset));
    let mut ir = scalar_stack_ir(vec![Stmt::ret(load(load(at(24), 8), 8))]);
    ir.declaration.stack_params[2].ty = CType::pointer_to(CType::Named("struct pair".to_owned()));
    let code = rendered(&ir);
    assert!(code.contains("return *(uint64_t *)a8;"), "{code}");
    assert!(!code.contains("&a8"), "{code}");
}

#[test]
fn a_char_read_through_a_stack_parameter_has_the_sign_of_the_platform() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let slot = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(8));
    let mut ir = scalar_stack_ir(vec![Stmt::ret(Expr::Load {
        addr: Box::new(load(slot, 8)),
        width: 1,
        signed: true,
    })]);
    ir.declaration.stack_params[0].ty = CType::pointer_to(CType::Named("char".to_owned()));
    let code = rendered(&ir);
    assert!(code.contains("(int8_t)"), "{code}");
}

#[test]
fn a_string_passed_on_the_stack_is_indexed_through_its_pointer() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let word = |offset| {
        let slot = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset));
        load(slot, 8)
    };
    let last = Expr::bin(BinOp::Add, word(8), word(16));
    let mut ir = scalar_stack_ir(vec![Stmt::ret(load(last, 1))]);
    ir.name = Some("runtime.printstring".to_owned());
    ir.declaration.convention = vlk_types::types::Convention::GoAbi0;
    ir.declaration.params.clear();
    ir.declaration.stack_params.truncate(2);
    let code = rendered(&ir);
    assert!(code.contains("string.ptr[string.len]"), "{code}");
}

#[test]
fn a_shift_of_part_of_a_local_updates_that_part() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let slot = Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(16));
    let shifted = Expr::bin(BinOp::Shl, load(slot.clone(), 4), Expr::number(3));
    let ir = scalar_stack_ir(vec![
        Stmt::store(slot.clone(), Expr::reg(7, 64), 8),
        Stmt::store(slot.clone(), shifted, 4),
        Stmt::ret(load(slot, 8)),
    ]);
    let code = rendered(&ir);
    assert!(code.contains(" <<= 3;"), "{code}");
}

#[test]
fn scalar_stack_parameter_parts_reject_unknown_or_incompatible_storage() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    for (offset, width, ty) in [
        (31, 2, CType::U64),
        (24, 8, CType::U32),
        (28, 1, CType::U32),
        (31, 1, CType::Named("opaque_scalar".to_owned())),
    ] {
        let mut ir = scalar_stack_ir(vec![Stmt::ret(load(
            Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset)),
            width,
        ))]);
        ir.declaration.stack_params[2].ty = ty;
        let code = rendered(&ir);
        assert!(!code.contains("__builtin_memcpy"), "{code}");
        assert!(code.contains("rsp"), "{code}");
    }
    let mut ir = scalar_stack_ir(vec![Stmt::ret(load(
        Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(25)),
        1,
    ))]);
    for ty in [CType::int(2, false), CType::U32] {
        ir.declaration.stack_params[2].ty = ty;
        let code = rendered(&ir);
        assert!(code.contains("return (uint8_t)(a8 >> 8);"), "{code}");
        assert!(!code.contains("rsp"), "{code}");
    }
}

#[test]
fn scalar_stack_parameter_parts_reject_ambiguous_frame_addresses() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let address = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(31));
    let ir = scalar_stack_ir(vec![
        assign(VARIABLE_BASE, load(address.clone(), 1)),
        assign(
            sp,
            Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(8)),
        ),
        Stmt::ret(load(address, 1)),
    ]);
    let frames = super::displacements(&ir);
    let locals = super::stack_locals(&ir, &frames, &Default::default(), &Default::default());
    assert!(locals.places.values().all(|place| place.parts.is_empty()));
}

/// The condition printed for `return lhs <cond> rhs ? 1 : 0` in a
/// function whose parameters are `params` (register, type) and which
/// first assigns `copies` (variable, value).
fn compared(
    isa: Isa,
    params: &[(RegisterIndex, CType)],
    copies: &[(RegisterIndex, Expr)],
    cond: vlk_ir::ir::Cond,
    lhs: Expr,
    rhs: Expr,
) -> String {
    let mut stmts: Vec<Stmt> = copies
        .iter()
        .map(|(index, value)| assign(*index, value.clone()))
        .collect();
    stmts.push(Stmt::ret(Expr::choice(
        cond,
        lhs,
        rhs,
        Expr::number(1),
        Expr::number(0),
    )));
    let mut ir = FunctionIr::single_block(isa, stmts);
    ir.declaration.params = params
        .iter()
        .enumerate()
        .map(|(position, (index, ty))| Param::new(*index, format!("a{position}"), ty.clone()))
        .collect();
    let text = rendered(&ir);
    let line = text
        .lines()
        .find_map(|line| {
            let value = line.trim().strip_prefix("return ")?;
            value.strip_suffix(';')
        })
        .unwrap_or_else(|| panic!("{text}"));
    line.to_owned()
}

fn mask(value: Expr, mask: u64) -> Expr {
    Expr::bin(BinOp::And, value, Expr::number(mask))
}

/// A comparison reads each operand with the sign and width its test uses.
#[test]
fn comparisons_read_operands_with_the_sign_and_width_of_the_test() {
    use vlk_ir::ir::Cond;
    let byte = VARIABLE_BASE;
    let pointer = |index| [(index, CType::pointer_to(CType::Void))];
    let byte_load = [(byte, load(Expr::reg(7, 64), 1))];
    let word_load = [(byte, load(Expr::reg(7, 64), 8)), (0, Expr::reg(byte, 64))];
    let int32 = |index| {
        [(
            index,
            CType::Int {
                bytes: 4,
                signed: true,
            },
        )]
    };
    let low_byte = || mask(Expr::reg(byte, 64), 0xff);
    type Row<'a> = (
        &'a str,
        Isa,
        &'a [(RegisterIndex, CType)],
        &'a [(RegisterIndex, Expr)],
        Cond,
        Expr,
        Expr,
        &'a str,
    );
    let rows: [Row; 12] = [
        (
            "a masked byte compared signed",
            Isa::X86_64,
            &pointer(7),
            &byte_load,
            Cond::Lt,
            low_byte(),
            Expr::number(0),
            "v1 < 0",
        ),
        (
            "a variable holding only a byte needs no mask",
            Isa::X86_64,
            &pointer(7),
            &byte_load,
            Cond::Cc,
            low_byte(),
            Expr::number(0xf0),
            "v1 < 240",
        ),
        (
            "a wider variable keeps the mask",
            Isa::X86_64,
            &pointer(7),
            &word_load,
            Cond::Cc,
            low_byte(),
            Expr::number(0xf0),
            "(v1 & 0xff) < 240",
        ),
        (
            "a signed parameter compared signed",
            Isa::X86_64,
            &[(7, CType::I64)],
            &[],
            Cond::Gt,
            Expr::reg(7, 64),
            Expr::number(1),
            "a0 > 1",
        ),
        (
            "a signed parameter compared unsigned above",
            Isa::X86_64,
            &[(7, CType::I64)],
            &[],
            Cond::Hi,
            Expr::reg(7, 64),
            Expr::number(1),
            "(uint64_t)a0 > 1",
        ),
        (
            "a signed parameter compared unsigned below",
            Isa::X86_64,
            &[(7, CType::I64)],
            &[],
            Cond::Cc,
            Expr::reg(7, 64),
            Expr::number(1),
            "(uint64_t)a0 < 1",
        ),
        (
            "unsigned memory compared signed",
            Isa::AArch64,
            &pointer(0),
            &[],
            Cond::Gt,
            load(Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::number(8)), 2),
            Expr::number(5),
            "*(int16_t *)(a0 + 0x8) > 5",
        ),
        (
            "both 32-bit operands of a signed test",
            Isa::AArch64,
            &[(0, CType::U64), (1, CType::U64)],
            &[],
            Cond::Le,
            mask(Expr::reg(0, 64), 0xffff_ffff),
            mask(
                Expr::bin(BinOp::Sub, Expr::reg(1, 64), Expr::number(2)),
                0xffff_ffff,
            ),
            "(int32_t)a0 <= (int32_t)(a1 - 2)",
        ),
        (
            "a 32-bit register of a signed int",
            Isa::X86_64,
            &int32(7),
            &[],
            Cond::Lt,
            Expr::reg(7, 32),
            Expr::number(5),
            "a0 < 5",
        ),
        (
            "the masked low half of a signed int",
            Isa::AArch64,
            &int32(0),
            &[],
            Cond::Lt,
            mask(Expr::reg(0, 64), 0xffff_ffff),
            Expr::number(1),
            "a0 < 1",
        ),
        (
            "a byte sum compared signed wraps at a byte",
            Isa::X86_64,
            &pointer(7),
            &[],
            Cond::Ge,
            mask(
                Expr::bin(
                    BinOp::Add,
                    load(Expr::reg(7, 64), 1),
                    load(Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(1)), 1),
                ),
                0xff,
            ),
            Expr::number(0),
            "(int8_t)(*(uint8_t *)a0 + *(uint8_t *)(a0 + 0x1)) >= 0",
        ),
        (
            "a sign-extended byte compared unsigned",
            Isa::AArch64,
            &[(0, CType::U64)],
            &[],
            Cond::Cc,
            Expr::SignExtend {
                value: Box::new(Expr::reg(0, 64)),
                width: 1,
            },
            Expr::number(0x80),
            "(uint64_t)(int8_t)a0 < 128",
        ),
    ];
    for (name, isa, params, copies, cond, lhs, rhs, expected) in rows {
        assert_eq!(
            compared(isa, params, copies, cond, lhs, rhs),
            expected,
            "{name}"
        );
    }
}

#[test]
fn a_variable_read_narrower_than_declared_is_compared_by_that_part() {
    use vlk_ir::ir::Cond;
    let value = VARIABLE_BASE;
    for (cond, expected) in [
        (Cond::Eq, "(uint32_t)v1 == 5"),
        (Cond::Lt, "(int32_t)v1 < 5"),
    ] {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                assign(value, load(Expr::reg(7, 64), 8)),
                Stmt::store(Expr::reg(6, 64), Expr::reg(value, 64), 8),
                Stmt::ret(Expr::choice(
                    cond,
                    Expr::reg(value, 32),
                    Expr::number(5),
                    Expr::number(1),
                    Expr::number(0),
                )),
            ],
        );
        // The full-width store makes the variable's high bits observable.
        ir.declaration.params = vec![
            Param::new(7, "a0", CType::pointer_to(CType::U64)),
            Param::new(6, "out", CType::pointer_to(CType::U64)),
        ];
        let text = rendered(&ir);
        assert!(text.contains(&format!("return {expected};")), "{text}");
    }
}

#[test]
fn variables_are_declared_with_the_types_their_uses_give() {
    let (sum, pointer, count) = (VARIABLE_BASE, VARIABLE_BASE + 1, VARIABLE_BASE + 2);
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(pointer, Expr::reg(7, 64)),
            assign(
                sum,
                Expr::Apply {
                    op: Operation::FloatAdd(Precision::Double),
                    args: Box::new([Expr::number(0), load(Expr::reg(pointer, 64), 8)]),
                },
            ),
            assign(
                count,
                Expr::bin(BinOp::Shr, Expr::reg(6, 64), Expr::number(1)),
            ),
            Stmt::store(Expr::number(0x5000), Expr::reg(count, 64), 8),
            assign(
                pointer,
                Expr::bin(BinOp::Add, Expr::reg(pointer, 64), Expr::reg(count, 64)),
            ),
            Stmt::ret(Expr::reg(sum, 64)),
        ],
    );
    ir.declaration.ret_type = CType::Named("double".to_owned());
    let text = rendered(&ir);
    assert!(text.contains("    double v1 ="), "{text}");
    assert!(text.contains("    double *v2 ="), "{text}");
    assert!(text.contains("    int64_t v3 ="), "{text}");
    assert!(
        text.contains("v2 = (double *)((uint8_t *)v2 + v3);"),
        "{text}"
    );
}

#[test]
fn unsigned_wrapping_locals_use_unsigned_declarations() {
    let value = VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::store(Expr::reg(5, 64), Expr::reg(6, 64), 8),
            assign(value, Expr::load(Expr::reg(5, 64), 8)),
            assign(
                value,
                Expr::bin(BinOp::Add, Expr::reg(value, 64), Expr::number(1)),
            ),
            Stmt::store(Expr::reg(7, 64), Expr::reg(value, 64), 4),
            Stmt::ret(Expr::reg(value, 64)),
        ],
    );
    ir.declaration.params = vec![
        Param::new(7, "out", CType::pointer_to(CType::U32)),
        Param::new(5, "source", CType::pointer_to(CType::U64)),
        Param::new(6, "input", CType::U64),
    ];
    ir.declaration.ret_type = CType::U64;

    let text = rendered(&ir);
    assert!(
        text.contains("uint64_t result") || text.contains("uint64_t v1"),
        "{text}"
    );
    assert!(!text.contains("(uint64_t)result"), "{text}");
    assert!(!text.contains("(uint64_t)v1"), "{text}");
    assert!(!text.contains("(int64_t)((uint64_t)"), "{text}");
}

#[test]
fn signed_wrapping_locals_keep_signed_declarations() {
    let value = VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(value, Expr::reg(6, 64)),
            assign(
                value,
                Expr::bin(BinOp::Add, Expr::reg(value, 64), Expr::number(1)),
            ),
            Stmt::ret(Expr::reg(value, 64)),
        ],
    );
    ir.declaration.params = vec![Param::new(6, "input", CType::I64)];
    ir.declaration.ret_type = CType::I64;

    let text = rendered(&ir);
    assert!(text.contains("int64_t input"), "{text}");
    assert!(text.contains("(uint64_t)"), "{text}");
}

#[test]
fn a_counter_kept_to_32_bits_is_a_32_bit_variable() {
    // v1 = 0; v1 = (v1 + 1) & 0xffffffff; *a0 = (int32_t)v1; return v1;
    let counter = VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(counter, Expr::number(0)),
            assign(
                counter,
                Expr::bin(
                    BinOp::And,
                    Expr::bin(BinOp::Add, Expr::reg(counter, 64), Expr::number(1)),
                    Expr::number(0xffff_ffff),
                ),
            ),
            Stmt::store(
                Expr::reg(7, 64),
                Expr::SignExtend {
                    value: Box::new(Expr::reg(counter, 64)),
                    width: 4,
                },
                8,
            ),
            Stmt::ret(Expr::reg(counter, 64)),
        ],
    );
    ir.declaration.ret_type = CType::I32;
    ir.declaration.params = vec![Param::new(7, "a0", CType::pointer_to(CType::I64))];
    let text = rendered(&ir);
    assert!(text.contains("    int32_t result = 0;\n"), "{text}");
    assert!(text.contains("result += 1U;"), "{text}");
    assert!(text.contains("*a0 = result;"), "{text}");
    ir.code.variable_registers.insert(counter, 0);
    ir.code.debug_registers.push((0, "total".to_owned()));
    let text = rendered(&ir);
    assert!(text.contains("    int32_t total = 0;\n"), "{text}");
    assert!(text.contains("total += 1U;"), "{text}");
    assert!(text.contains("*a0 = total;"), "{text}");
}

#[test]
fn a_32_bit_value_read_whole_is_a_32_bit_variable_without_a_sign() {
    // v1 = *(uint32_t *)a0; return v1 == a1;
    let value = VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(value, load(Expr::reg(7, 64), 4)),
            Stmt::ret(Expr::choice(
                vlk_ir::ir::Cond::Eq,
                Expr::reg(value, 64),
                Expr::reg(6, 64),
                Expr::number(1),
                Expr::number(0),
            )),
        ],
    );
    ir.declaration.params = vec![
        Param::new(7, "a0", CType::pointer_to(CType::U32)),
        Param::new(6, "a1", CType::U64),
    ];
    let text = rendered(&ir);
    assert!(text.contains("    uint32_t v1 ="), "{text}");
    assert!(text.contains("v1 == a1"), "{text}");
}

#[test]
fn a_narrow_local_takes_its_sign_from_how_it_is_loaded() {
    // *(int32_t *)(rsp - 0x10) = a0 + 1; return it, loaded with zeros or
    // with its sign. A copy of a0 itself would read as a0.
    let slot = || {
        Expr::bin(
            BinOp::Add,
            Expr::reg(4, 64),
            Expr::number(0xffff_ffff_ffff_fff0),
        )
    };
    let declared = |signed: bool| {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                Stmt::store(
                    slot(),
                    Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(1)),
                    4,
                ),
                Stmt::ret(Expr::Load {
                    addr: Box::new(slot()),
                    width: 4,
                    signed,
                }),
            ],
        );
        ir.declaration.params = vec![Param::new(7, "a0", CType::I32)];
        ir.declaration.ret_type = CType::I64;
        let text = rendered(&ir);
        text.lines()
            .find(|line| line.contains(" local_0;"))
            .unwrap_or_else(|| panic!("{text}"))
            .trim()
            .to_owned()
    };
    assert_eq!(declared(false), "uint32_t local_0; /* [sp-10] */");
    assert_eq!(declared(true), "int32_t local_0; /* [sp-10] */");
}

/// A stack slot local is declared with the type its uses give: an index read beside a
/// pointer stays an integer, a value only offset and dereferenced is a pointer, and a
/// value of the other kind stored into it is converted.
#[test]
fn stack_slot_locals_take_the_type_their_uses_give() {
    let slot = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number((-16i64) as u64));
    let store = |value| Stmt::store(slot.clone(), value, 8);
    let local = || load(slot.clone(), 8);
    let byte_pointer = CType::pointer_to(CType::int(1, false));
    let data = |ty: &CType| Param::new(7, "data", ty.clone());
    let index = Param::new(6, "index", CType::U64);
    let data_plus_one = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(1));
    let index_plus_one = Expr::bin(BinOp::Add, Expr::reg(6, 64), Expr::number(1));
    type Row = (
        String,
        Vec<Stmt>,
        Expr,
        Vec<Param>,
        CType,
        &'static [&'static str],
        &'static [&'static str],
    );
    let mut rows: Vec<Row> = Vec::new();
    for (position, address) in [
        Expr::bin(BinOp::Add, Expr::reg(7, 64), local()),
        Expr::bin(BinOp::Add, local(), Expr::reg(7, 64)),
        Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::number(!7)),
            local(),
        ),
        Expr::bin(BinOp::Add, load(Expr::reg(7, 64), 8), local()),
    ]
    .into_iter()
    .enumerate()
    {
        rows.push((
            format!("an index added to a pointer {position}"),
            vec![store(index_plus_one.clone())],
            load(address, 1),
            vec![data(&byte_pointer), index.clone()],
            CType::U64,
            &["    int64_t local_0;"],
            &["*local_0;"],
        ));
    }
    for (position, address) in [
        local(),
        Expr::bin(BinOp::Add, local(), Expr::number(4)),
        Expr::bin(BinOp::Sub, local(), Expr::number(4)),
        Expr::bin(
            BinOp::Add,
            local(),
            Expr::bin(BinOp::Shl, Expr::reg(6, 64), Expr::number(2)),
        ),
    ]
    .into_iter()
    .enumerate()
    {
        rows.push((
            format!("a pointer only offset {position}"),
            vec![store(data_plus_one.clone())],
            load(address, 1),
            vec![data(&byte_pointer), index.clone()],
            CType::U64,
            &["    uint8_t *local_0;"],
            &[],
        ));
    }
    rows.extend([
        (
            "an integer stored and shifted".to_owned(),
            vec![store(data_plus_one)],
            Expr::bin(BinOp::Shr, local(), Expr::number(1)),
            vec![data(&byte_pointer)],
            CType::U64,
            &[
                "    uint64_t local_0;",
                "local_0 = (uintptr_t)(data + 0x1);",
            ][..],
            &[][..],
        ),
        (
            "a constant address dereferenced".to_owned(),
            vec![store(Expr::number(0x1000))],
            load(local(), 1),
            Vec::new(),
            CType::U32,
            &["    uint8_t *local_0;", "local_0 = (uint8_t *)0x1000;"],
            &[],
        ),
        (
            "a pointer stepped by a byte".to_owned(),
            vec![
                store(Expr::reg(7, 64)),
                store(Expr::bin(BinOp::Add, local(), Expr::number(1))),
            ],
            load(local(), 4),
            vec![data(&CType::pointer_to(CType::U32))],
            CType::U64,
            &[
                "    uint32_t *local_0;",
                "local_0 = (uint32_t *)((uint8_t *)local_0 + 0x1);",
            ],
            &["local_0 += 0x1"],
        ),
        (
            "an integer stepped by a pointer".to_owned(),
            vec![
                store(Expr::number(0)),
                store(Expr::bin(BinOp::Add, local(), Expr::reg(7, 64))),
            ],
            Expr::bin(BinOp::Shr, local(), Expr::number(1)),
            vec![data(&byte_pointer)],
            CType::U64,
            &["local_0 = (uintptr_t)(data + local_0);"],
            &["local_0 += data"],
        ),
    ]);
    for (name, mut stmts, value, params, ret_type, expected, forbidden) in rows {
        stmts.push(Stmt::ret(value));
        let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
        ir.declaration.params = params;
        ir.declaration.ret_type = ret_type;
        let text = rendered(&ir);
        for line in expected {
            assert!(text.contains(line), "{name}: {text}");
        }
        for line in forbidden {
            assert!(!text.contains(line), "{name}: {text}");
        }
    }
}

/// An address integer spilled below the stack pointer and read back with an offset is the
/// parameter it was spilled from, which keeps its type.
#[test]
fn a_spilled_address_integer_used_for_an_offset_is_read_as_the_parameter() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let slot = Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(8));
    let address = Expr::bin(BinOp::Add, load(slot.clone(), 8), Expr::number(8));
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::store(slot, Expr::reg(7, 64), 8),
            Stmt::ret(load(address, 8)),
        ],
    );
    ir.declaration.params = vec![Param::new(7, "address", CType::U64)];
    ir.declaration.ret_type = CType::U64;
    let text = rendered(&ir);
    assert!(!text.contains("local_0"), "{text}");
    assert!(
        text.contains("return *(uint64_t *)(address + 0x8);"),
        "{text}"
    );
}

fn through_pointer(target: &str, stmts: Vec<Stmt>) -> String {
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.declaration.params = [(7, "to"), (6, "from")]
        .into_iter()
        .map(|(index, name)| {
            Param::new(
                index,
                name.to_owned(),
                vlk_prototypes::prototypes::parse_type(target),
            )
        })
        .collect();
    ir.declaration.ret_type = CType::U64;
    rendered(&ir)
}

#[test]
fn every_access_through_a_volatile_pointer_is_volatile() {
    let byte = through_pointer("volatile int *", vec![Stmt::ret(load(Expr::reg(6, 64), 1))]);
    assert!(byte.contains("*(volatile uint8_t *)from"), "{byte}");
    let at = |index, offset| Expr::bin(BinOp::Add, Expr::reg(index, 64), Expr::number(offset));
    let copied = |target| {
        let [first, second] = [0, 1].map(|part| VARIABLE_BASE + part);
        let stmts = vec![
            assign(first, load(at(6, 0), 8)),
            assign(second, load(at(6, 8), 8)),
            Stmt::store(at(7, 0), Expr::reg(first, 64), 8),
            Stmt::store(at(7, 8), Expr::reg(second, 64), 8),
            Stmt::ret(Expr::number(0)),
        ];
        through_pointer(target, stmts)
    };
    let plain = copied("long *");
    assert!(plain.contains("__builtin_memmove"), "{plain}");
    let volatile = copied("volatile long *");
    assert!(!volatile.contains("__builtin_mem"), "{volatile}");
}

#[test]
fn a_pointer_to_constant_bytes_is_read_as_one_to_bytes() {
    let read = |target| {
        let address = Expr::bin(BinOp::Add, Expr::reg(6, 64), Expr::number(8));
        through_pointer(target, vec![Stmt::ret(load(address, 8))])
    };
    assert_eq!(read("const void *").replace("const ", ""), read("void *"));
}

#[test]
fn an_integer_compare_exchange_takes_a_pointer_as_its_address() {
    let old = VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(old, load(Expr::reg(7, 64), 8)),
            Stmt::store(
                Expr::reg(7, 64),
                Expr::choice(
                    vlk_ir::ir::Cond::Eq,
                    Expr::reg(old, 64),
                    Expr::reg(6, 64),
                    Expr::number(1),
                    Expr::reg(old, 64),
                ),
                8,
            ),
            Stmt::ret(Expr::reg(old, 64)),
        ],
    );
    ir.declaration.params = vec![
        Param::new(7, "cell", CType::pointer_to(CType::U64)),
        Param::new(6, "expected", CType::pointer_to(CType::Void)),
    ];
    let text = rendered(&ir);
    assert!(
        text.contains("__sync_val_compare_and_swap((uint64_t *)cell, (uintptr_t)expected, 1)"),
        "{text}"
    );
    ir.declaration.params[0].ty = CType::pointer_to(CType::Named("struct record".to_owned()));
    ir.types.members.push(vlk_types::types::Member {
        structure: "record".to_owned(),
        offset: 0,
        name: "pointer".to_owned(),
        ty: CType::pointer_to(CType::Void),
        width: 8,
    });
    let text = rendered(&ir);
    assert!(
        text.contains("__sync_val_compare_and_swap((uint64_t *)cell, (uintptr_t)expected, 1)"),
        "{text}"
    );
}

#[test]
fn compare_exchange_does_not_truncate_a_wider_comparison() {
    let old = VARIABLE_BASE;
    for signed in [false, true] {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                assign(
                    old,
                    Expr::Load {
                        addr: Box::new(Expr::reg(7, 64)),
                        width: 1,
                        signed,
                    },
                ),
                Stmt::store(
                    Expr::reg(7, 64),
                    Expr::choice(
                        vlk_ir::ir::Cond::Eq,
                        Expr::reg(old, 64),
                        Expr::number(0x101),
                        Expr::number(2),
                        Expr::reg(old, 64),
                    ),
                    1,
                ),
                Stmt::ret(Expr::reg(old, 64)),
            ],
        );
        ir.declaration.params = vec![Param::new(
            7,
            "cell",
            CType::pointer_to(CType::int(1, signed)),
        )];
        let text = rendered(&ir);
        assert!(!text.contains("__sync_val_compare_and_swap"), "{text}");
    }
}

#[test]
fn a_conditional_store_that_no_exchange_makes_stays_a_store() {
    let old = VARIABLE_BASE;
    let exchanged = |compared, expected, replacement| {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                assign(old, load(Expr::reg(7, 64), 4)),
                Stmt::store(
                    Expr::reg(7, 64),
                    Expr::select(
                        vlk_ir::ir::Cond::Eq,
                        compared,
                        Expr::reg(old, 64),
                        expected,
                        replacement,
                        Expr::reg(old, 64),
                    ),
                    4,
                ),
                Stmt::ret(Expr::reg(old, 64)),
            ],
        );
        ir.declaration.params = vec![Param::new(7, "cell", CType::pointer_to(CType::U32))];
        rendered(&ir).contains("__sync_val_compare_and_swap")
    };
    let next = Expr::bin(BinOp::Add, Expr::reg(old, 64), Expr::number(1));
    assert!(exchanged(32, Expr::number(5), Expr::number(6)));
    assert!(!exchanged(32, Expr::number(5), next.clone()));
    assert!(!exchanged(32, next, Expr::number(6)));
    assert!(!exchanged(8, Expr::number(5), Expr::number(6)));
}

#[test]
fn a_32_bit_pointer_to_pointers_moves_by_bytes() {
    let sum = Expr::bin(BinOp::Add, Expr::reg(0, 32), Expr::number(8));
    let mut ir = FunctionIr::single_block(Isa::Arm32, vec![Stmt::ret(sum)]);
    let text = CType::pointer_to(CType::int(1, true));
    ir.declaration.params = vec![Param::new(0, "p", CType::pointer_to(text))];
    let code = rendered(&ir);
    assert!(code.contains("(uint8_t *)p + 0x8"), "{code}");
}

#[test]
fn structures_nested_however_deep_are_defined_from_the_inside_out() {
    const INNERMOST: usize = 12;
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(load(Expr::reg(7, 64), 8))]);
    let tag = |level: usize| format!("struct s{level}");
    ir.declaration.params = vec![Param::new(7, "p", CType::pointer_to(CType::Named(tag(0))))];
    ir.types.members = vec![vlk_types::types::Member {
        structure: "s0".to_owned(),
        offset: 0,
        name: "first".to_owned(),
        ty: CType::U64,
        width: 8,
    }];
    ir.types.definitions = (0..=INNERMOST)
        .map(|level| {
            let inner = (level < INNERMOST).then(|| tag(level + 1));
            vlk_types::types::Definition {
                name: tag(level),
                members: std::iter::once("uint64_t first;".to_owned())
                    .chain(inner.iter().map(|inner| format!("{inner} inner;")))
                    .collect(),
                fields: std::iter::once("first".to_owned())
                    .chain(inner.iter().map(|_| "inner".to_owned()))
                    .collect(),
                contains: inner.into_iter().collect(),
                size: 8 * (INNERMOST - level + 1) as u64,
                alignment: Some(8),
                compatible_with: vec![vlk_types::types::Convention::SysV],
            }
        })
        .collect();
    let text = rendered(&ir);
    let defined: Vec<usize> = (0..=INNERMOST)
        .map(|level| {
            text.find(&format!("struct s{level} {{"))
                .unwrap_or_else(|| panic!("s{level}: {text}"))
        })
        .collect();
    assert!(defined.is_sorted_by(|outer, inner| outer > inner), "{text}");
}

#[test]
fn an_address_loaded_after_a_call_is_not_read_beside_it() {
    let convention = vlk_types::types::Convention::SysV;
    let call = Stmt::from(Call {
        outputs: vlk_ir::ir::fallback_call_outputs(convention, Isa::X86_64, None),
        ..Call::to(0x1000, convention).with_args(Vec::new())
    });
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            call,
            Stmt::store(load(Expr::reg(7, 64), 8), Expr::reg(0, 64), 8),
            Stmt::ret(Expr::number(0)),
        ],
    );
    ir.declaration.params = vec![Param::new(7, "place", CType::pointer_to(CType::U64))];
    let text = rendered(&ir);
    let call = text
        .lines()
        .find(|line| line.contains("= sub_1000()"))
        .unwrap_or_else(|| panic!("{text}"));
    assert!(!call.contains('*'), "{text}");
}

#[test]
fn a_trap_after_a_call_is_left_out_and_one_alone_is_kept() {
    let call = Stmt::from(Call {
        target: Some(0x1000),
        args: Some(Vec::new()),
        outputs: vlk_ir::ir::fallback_call_outputs(
            vlk_types::types::Convention::SysV,
            vlk_base::target::Isa::X86_64,
            None,
        ),
        ..Call::new(
            vlk_types::types::CallKind::Invoke,
            vlk_types::types::Convention::SysV,
        )
    });
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![call, Stmt::trap()]);
    ir.declaration.ret_type = CType::Void;
    let text = rendered(&ir);
    assert!(text.contains("sub_1000();"), "{text}");
    assert!(!text.contains("__builtin_trap"), "{text}");
    let ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::trap()]);
    assert!(rendered(&ir).contains("__builtin_trap();"));
}

#[test]
fn a_trap_instruction_after_a_call_that_may_return_is_kept() {
    let call = |at| Stmt {
        at,
        kind: StmtKind::Call(Box::new(Call {
            target: Some(0x1000),
            args: Some(Vec::new()),
            outputs: vlk_ir::ir::fallback_call_outputs(
                vlk_types::types::Convention::SysV,
                vlk_base::target::Isa::X86_64,
                None,
            ),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::SysV,
            )
        })),
    };
    for (trap, kept) in [(0x10, false), (0x15, true)] {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![call(Some(0x10)), Stmt::trap().with_origin(Some(trap))],
        );
        ir.declaration.ret_type = CType::Void;
        let text = rendered(&ir);
        assert_eq!(text.contains("__builtin_trap();"), kept, "{text}");
    }
}

#[test]
fn an_unknown_condition_is_asked_of_a_declared_function() {
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::branch_on_flags(Cond::Le, 0x20)]);
    ir.declaration.ret_type = CType::Void;
    for start in [0x10, 0x20] {
        ir.code.blocks.push(vlk_ir::ir::Block {
            start,
            stmts: vec![Stmt::ret(Expr::number(0))],
        });
    }
    let text = rendered(&ir);
    assert!(text.contains("vlk_unknown_condition(\"le\")"), "{text}");
    assert!(
        text.contains("int vlk_unknown_condition(const char *condition);"),
        "{text}"
    );
    assert!(!text.contains("true"), "{text}");
}

#[test]
fn a_spilled_32_bit_parameter_reads_as_itself() {
    // *(int32_t *)(rsp - 0x10) = a0; return the slot, and a 64-bit load
    // of it, which reads bytes the spill did not write.
    let slot = || {
        Expr::bin(
            BinOp::Add,
            Expr::reg(4, 64),
            Expr::number(0xffff_ffff_ffff_fff0),
        )
    };
    let rendered_with = |width: u8| {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                Stmt::store(slot(), Expr::reg(7, 32), 4),
                Stmt::ret(Expr::load(slot(), width)),
            ],
        );
        ir.declaration.params = vec![Param::new(7, "a0", CType::I32)];
        ir.declaration.ret_type = CType::U32;
        rendered(&ir)
    };
    let text = rendered_with(4);
    assert!(!text.contains("local_0"), "{text}");
    assert!(text.contains("return a0;"), "{text}");
    let text = rendered_with(8);
    assert!(text.contains("local_0 = a0;"), "{text}");
    let text = rendered_with(1);
    assert!(!text.contains("local_0"), "{text}");
    assert!(text.contains("a0"), "{text}");
}

#[test]
fn a_pointer_to_scalars_is_indexed_by_elements() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::ret(load(
            Expr::bin(
                BinOp::Add,
                Expr::bin(
                    BinOp::Add,
                    Expr::reg(7, 64),
                    Expr::bin(BinOp::Mul, Expr::reg(6, 64), Expr::number(8)),
                ),
                Expr::number(0x10),
            ),
            8,
        ))],
    );
    ir.declaration.params = vec![
        Param::new(7, "a0", CType::pointer_to(CType::I64)),
        Param::new(6, "a1", CType::I64),
    ];
    let text = rendered(&ir);
    assert!(
        text.contains("return a0[(int64_t)((uint64_t)a1 + 2)];"),
        "{text}"
    );
}

#[test]
fn a_further_result_in_a_parameter_register_is_no_parameter() {
    // v1 = f(a0, a1); v2 = rbx; return results(v1, v2);
    let (first, second) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let convention = vlk_types::types::Convention::GoAmd64;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::from(Call {
                outputs: vlk_ir::ir::fallback_call_outputs(convention, Isa::X86_64, None),
                ..Call::to(0x1000, convention).with_args(vec![Expr::reg(0, 64), Expr::reg(3, 64)])
            }),
            assign(first, Expr::reg(0, 64)),
            assign(second, Expr::reg(3, 64)),
            Stmt::ret(Expr::Apply {
                op: Operation::Results,
                args: Box::new([Expr::reg(first, 64), Expr::reg(second, 64)]),
            }),
        ],
    );
    ir.declaration.convention = convention;
    ir.declaration.params = ["a0", "a1"]
        .iter()
        .zip([0, 3])
        .map(|(name, index)| Param::new(index, *name, CType::I64))
        .collect();
    vlk_analysis::ssa::split_variables(&mut ir, convention.results());
    vlk_analysis::passes::call_results::take_results_directly(&mut ir);
    let text = rendered(&ir);
    assert!(
        text.contains("= v15; /* also returned by the call */"),
        "{text}"
    );
    assert!(text.contains("v2 = v15;"), "{text}");
    assert!(
        text.contains("struct vlk_results2 sub_0(int64_t a0, int64_t a1) {")
            && text.contains("struct vlk_results2 { int64_t r0; int64_t r1; };")
            && text.contains("return (struct vlk_results2){ v1, v2 };"),
        "{text}"
    );
}

/// `sub_1000()` called under Go's register convention, then `rest`.
fn after_go_call(rest: Vec<Stmt>) -> FunctionIr {
    let convention = vlk_types::types::Convention::GoAmd64;
    let mut stmts = vec![Stmt::from(Call {
        outputs: vlk_ir::ir::fallback_call_outputs(convention, Isa::X86_64, None),
        ..Call::to(0x1000, convention).with_args(Vec::new())
    })];
    stmts.extend(rest);
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.declaration.convention = convention;
    vlk_analysis::ssa::split_variables(&mut ir, convention.results());
    vlk_analysis::passes::call_results::take_results_directly(&mut ir);
    ir
}

fn results(values: &[Expr]) -> Stmt {
    Stmt::ret(Expr::Apply {
        op: Operation::Results,
        args: values.into(),
    })
}

#[test]
fn a_change_of_the_running_goroutine_reaches_callees_and_callers() {
    use vlk_types::types::Convention;
    let goroutine = Convention::GoArm64.goroutine().unwrap();
    let g = || Expr::reg(goroutine, 64);
    let call = |changes: bool| {
        let output = vlk_ir::ir::CallOutput {
            register: goroutine,
            dest: vlk_ir::ir::RegRef::new(goroutine, 64),
        };
        let mut clobbers = vlk_types::types::Registers::default();
        if changes {
            clobbers.insert(goroutine);
        }
        Stmt::from(Call {
            args: Some(Vec::new()),
            outputs: changes.then_some(output).into_iter().collect(),
            clobbers: Some(clobbers),
            ..Call::to(0x1000, Convention::GoArm64)
        })
    };
    let printed = |stmts: Vec<Stmt>| {
        let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
        ir.declaration.convention = Convention::GoArm64;
        ir.declaration.params = vec![Param::new(0, "a0", CType::I64)];
        vlk_analysis::ssa::split_variables(&mut ir, &[]);
        vlk_analysis::passes::dce::dce(&mut ir);
        rendered(&ir)
    };
    let store = |value| Stmt::store(Expr::number(0x2000), value, 8);
    let returned = || Stmt::ret(Expr::number(0));

    let set = printed(vec![
        assign(goroutine, Expr::reg(0, 64)),
        call(false),
        returned(),
    ]);
    assert!(set.contains("void vlk_set_goroutine(uint64_t);"), "{set}");
    let write = set.find("    vlk_set_goroutine(a0);").expect(&set);
    assert!(write < set.find("    sub_1000();").expect(&set), "{set}");
    let left = printed(vec![assign(goroutine, Expr::reg(0, 64)), returned()]);
    assert!(left.contains("    vlk_set_goroutine(a0);"), "{left}");

    let again = printed(vec![call(true), store(g()), returned()]);
    assert!(
        again.contains("sub_1000();\n    g = vlk_goroutine();"),
        "{again}"
    );
    // The caller finds it there without help.
    let returned_to = printed(vec![store(g()), call(true), returned()]);
    assert!(!returned_to.contains("goroutine()"), "{returned_to}");
    // What a callee puts there is no concern of a function that does not read it.
    let unread = printed(vec![call(true), returned()]);
    assert!(!unread.contains("goroutine"), "{unread}");
    let kept = printed(vec![call(false), store(g()), returned()]);
    assert!(!kept.contains("goroutine()"), "{kept}");
}

#[test]
fn a_jump_out_of_a_function_of_several_results_returns_them_all() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::brif(
            Cond::Eq,
            Expr::reg(0, 64),
            Expr::number(0),
            0x20,
        )],
    );
    ir.declaration.convention = vlk_types::types::Convention::GoAmd64;
    ir.declaration.params = vec![Param::new(0, "a0", CType::I64)];
    ir.code.blocks.extend([
        vlk_ir::ir::Block {
            start: 0x10,
            stmts: vec![results(&[Expr::reg(0, 64), Expr::number(1)])],
        },
        vlk_ir::ir::Block {
            start: 0x20,
            stmts: vec![Stmt::jump(Expr::number(0x1234))],
        },
    ]);
    let text = rendered(&ir);
    assert!(
        text.contains("return ((struct vlk_results2 (*)(uint64_t))vlk_jump_target)(0x1234);"),
        "{text}"
    );
}

#[test]
fn several_results_of_a_call_are_members_of_what_it_returns() {
    // rax and rbx are the first two result registers, rcx the third.
    let store = |register| {
        Stmt::store(
            Expr::number(0x2000 + u64::from(register) * 8),
            Expr::reg(register, 64),
            8,
        )
    };
    let returned = Stmt::ret(Expr::number(0));
    let mut ir = after_go_call(vec![store(0), store(1), returned.clone()]);
    ir.callee_mut(0x1000).results = Some(ResultRegister::integers(&[0, 3, 1]));
    let text = rendered(&ir);
    assert!(
        text.contains("struct vlk_results3 { int64_t r0; int64_t r1; int64_t r2; };")
            && text.contains("struct vlk_results3 sub_1000();")
            && text.contains("struct vlk_results3 results;")
            && text.contains("results = sub_1000();")
            && text.contains("= results.r0;")
            && text.contains("= results.r2;"),
        "{text}"
    );
    assert!(!text.contains("also returned by the call"), "{text}");
    let mut ir = after_go_call(vec![store(3), returned.clone()]);
    ir.callee_mut(0x1000).results = Some(ResultRegister::integers(&[0, 3, 1]));
    let text = rendered(&ir);
    assert!(text.contains("sub_1000().r1;"), "{text}");
    assert!(!text.contains("results ="), "{text}");
    let mut ir = after_go_call(vec![store(0), store(1), returned]);
    ir.callee_mut(0x1000).results = Some(ResultRegister::integers(&[0, 3]));
    let text = rendered(&ir);
    assert!(
        text.contains("sub_1000().r0;") && text.contains("also returned by the call"),
        "{text}"
    );
}

#[test]
fn several_results_with_a_float_are_members_of_their_types() {
    let double = |register| ResultRegister {
        register,
        ty: CType::Named("double".to_owned()),
    };
    let listed = vec![double(18), double(20)];
    let store = |register| Stmt::store(Expr::number(0x2000), Expr::reg(register, 64), 8);
    let mut ir = after_go_call(vec![store(20), Stmt::ret(Expr::number(0))]);
    ir.callee_mut(0x1000).results = Some(listed.clone());
    let text = rendered(&ir);
    assert!(
        text.contains("struct vlk_results_double_double { double r0; double r1; };")
            && text.contains("struct vlk_results_double_double sub_1000();")
            && text.contains("sub_1000().r1"),
        "{text}"
    );
    let mut ir = after_go_call(vec![results(&[Expr::reg(18, 64), Expr::reg(20, 64)])]);
    ir.callee_mut(0x1000).results = Some(listed.clone());
    ir.callee_mut(ir.addr).results = Some(listed);
    let text = rendered(&ir);
    assert!(text.contains("    return sub_1000();"), "{text}");
}

#[test]
fn a_call_through_a_pointer_returns_as_many_values_as_are_read_after_it() {
    let store = |register| {
        Stmt::store(
            Expr::number(0x2000 + u64::from(register) * 8),
            Expr::reg(register, 64),
            8,
        )
    };
    let returned = Stmt::ret(Expr::number(0));
    let through_pointer = |ir: &mut FunctionIr| {
        for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            if let Some(Call {
                target, through, ..
            }) = stmt.call_mut()
            {
                *target = None;
                *through = Some(Expr::load(Expr::number(0x3000), 8));
            }
        }
    };
    let mut ir = after_go_call(vec![store(0), store(3), returned.clone()]);
    through_pointer(&mut ir);
    let text = rendered(&ir);
    assert!(
        text.contains("struct vlk_results2 { int64_t r0; int64_t r1; };")
            && text.contains("struct vlk_results2 results;")
            && text.contains("results = ((struct vlk_results2 (*)())")
            && text.contains("= results.r0;")
            && text.contains("= results.r1;"),
        "{text}"
    );
    assert!(!text.contains("also returned by the call"), "{text}");
    let mut ir = after_go_call(vec![store(0), returned.clone()]);
    through_pointer(&mut ir);
    let text = rendered(&ir);
    assert!(!text.contains("vlk_results"), "{text}");
    // A register read past one nothing reads is no result: rcx is the
    // third, and the second is not read.
    let mut ir = after_go_call(vec![store(0), store(1), returned]);
    through_pointer(&mut ir);
    let text = rendered(&ir);
    assert!(
        !text.contains("vlk_results") && text.contains("also returned by the call"),
        "{text}"
    );
}

#[test]
fn a_go_callee_takes_its_float_arguments_as_numbers() {
    let convention = vlk_types::types::Convention::GoAmd64;
    let negated = Expr::apply(
        Operation::FloatNegate(vlk_types::types::Precision::Double),
        vec![Expr::reg(1, 64)],
    );
    let call = |value: Expr| {
        Stmt::from(Call {
            floats_named: true,
            outputs: vlk_ir::ir::fallback_call_outputs(convention, Isa::X86_64, None),
            ..Call::to(0x1000, convention).with_args(vec![Expr::reg(0, 64), value])
        })
    };
    let returned = Stmt::ret(Expr::number(0));
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![call(negated), returned.clone()]);
    ir.declaration.convention = convention;
    let text = rendered(&ir);
    assert!(text.contains(".bits);"), "{text}");
    ir.callee_mut(0x1000).floats = vec![1];
    let text = rendered(&ir);
    assert!(
        text.contains(", -((union { uint64_t bits; double value; }){ .bits = v2 }).value);")
            && !text.contains(".bits);"),
        "{text}"
    );
    // A double read as its bits elsewhere is held as them.
    let bits = Stmt::store(
        Expr::number(0x2000),
        Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::number(0x7ff)),
        8,
    );
    let mut ir =
        FunctionIr::single_block(Isa::X86_64, vec![bits, call(Expr::reg(1, 64)), returned]);
    ir.declaration.convention = convention;
    ir.callee_mut(0x1000).floats = vec![1];
    let text = rendered(&ir);
    assert!(text.contains("}).value);"), "{text}");
    // A closure is passed after them.
    let closure = Call {
        floats_named: true,
        outputs: vlk_ir::ir::fallback_call_outputs(convention, Isa::X86_64, None),
        ..Call::to(0x1000, convention).with_args(vec![
            Expr::reg(0, 64),
            Expr::number(0x3ff8_0000_0000_0000),
            Expr::reg(2, 64),
        ])
    };
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![closure.into(), Stmt::ret(Expr::number(0))],
    );
    ir.declaration.convention = convention;
    ir.callee_mut(0x1000).floats = vec![1];
    let text = rendered(&ir);
    assert!(
        text.contains(", 1.5e0, ") && !text.contains("union"),
        "{text}"
    );
}

#[test]
fn results_passed_on_whole_return_the_call() {
    let passed = |ir: &mut FunctionIr| {
        ir.callee_mut(0x1000).results = Some(ResultRegister::integers(&[0, 3]));
    };
    let mut ir = after_go_call(vec![results(&[Expr::reg(0, 64), Expr::reg(3, 64)])]);
    passed(&mut ir);
    let text = rendered(&ir);
    assert!(text.contains("    return sub_1000();"), "{text}");
    let mut ir = after_go_call(vec![results(&[Expr::reg(3, 64), Expr::reg(0, 64)])]);
    passed(&mut ir);
    let text = rendered(&ir);
    assert!(
        text.contains("results = sub_1000();") && text.contains("return (struct vlk_results2){"),
        "{text}"
    );
}

#[test]
fn returns_of_different_counts_keep_the_further_values_in_a_comment() {
    let convention = vlk_types::types::Convention::GoAmd64;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::brif(
            vlk_ir::ir::Cond::Eq,
            Expr::reg(0, 64),
            Expr::number(0),
            0x10,
        )],
    );
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 0x8,
        stmts: vec![results(&[Expr::number(1), Expr::number(2)])],
    });
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 0x10,
        stmts: vec![results(&[
            Expr::number(1),
            Expr::number(2),
            Expr::number(3),
        ])],
    });
    ir.declaration.convention = convention;
    let text = rendered(&ir);
    assert!(text.contains("/* also returns 2, 3 */"), "{text}");
    assert!(!text.contains("vlk_results"), "{text}");
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![results(&[Expr::number(1), Expr::number(2)])],
    );
    ir.declaration.convention = vlk_types::types::Convention::Win64;
    let text = rendered(&ir);
    assert!(text.contains("return 1; /* also returns 2 */"), "{text}");
    let mut one = FunctionIr::single_block(Isa::X86_64, vec![results(&[Expr::number(1)])]);
    one.declaration.convention = vlk_types::types::Convention::Win64;
    let text = rendered(&one);
    assert!(text.contains("    return 1;\n"), "{text}");
    // The words of one value.
    ir.declaration.convention = vlk_types::types::Convention::Ilp32;
    let text = rendered(&ir);
    assert!(text.contains("return 1; /* also returns 2 */"), "{text}");
    ir.declaration.convention = convention;
    let text = rendered(&ir);
    assert!(
        text.contains("return (struct vlk_results2){ 1, 2 };"),
        "{text}"
    );
}

#[test]
fn a_pointer_taken_as_an_integer_is_cast() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(
                VARIABLE_BASE,
                Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::number(7)),
            ),
            Stmt::ret(Expr::choice(
                vlk_ir::ir::Cond::Ne,
                Expr::reg(VARIABLE_BASE, 64),
                Expr::number(0),
                Expr::reg(7, 64),
                Expr::number(0),
            )),
        ],
    );
    ir.declaration.params = vec![Param::new(7, "a0", CType::pointer_to(CType::U32))];
    ir.declaration.ret_type = CType::U64;
    let text = rendered(&ir);
    assert!(
        text.contains("return (uintptr_t)(((uintptr_t)a0 & 0x7) != 0 ? a0 : 0);"),
        "{text}"
    );
}

#[test]
fn an_array_of_structures_is_indexed_by_elements() {
    // struct { int64_t f_0; int32_t f_8; } of 16 bytes.
    let element = VARIABLE_BASE;
    let field = VARIABLE_BASE + 1;
    let scaled = |offset: u64| {
        Expr::bin(
            BinOp::Add,
            Expr::bin(
                BinOp::Add,
                Expr::reg(7, 64),
                Expr::bin(BinOp::Shl, Expr::reg(6, 64), Expr::number(4)),
            ),
            Expr::number(offset),
        )
    };
    let store = |addr: Expr, width: u8| Stmt::store(addr, Expr::number(0), width);
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            store(scaled(8), 4),
            store(
                Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(0x28)),
                4,
            ),
            store(Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(8)), 4),
            assign(element, scaled(0)),
            store(Expr::reg(element, 64), 8),
            assign(
                element,
                Expr::bin(BinOp::Add, Expr::reg(element, 64), Expr::number(0x20)),
            ),
            assign(field, scaled(8)),
            // Four bytes into a field is no field.
            Stmt::ret(load(scaled(0xc), 4)),
        ],
    );
    let name = "sub_0_a0".to_owned();
    ir.declaration.params = vec![
        Param::new(
            7,
            "a0",
            CType::pointer_to(CType::Named(format!("struct {name}"))),
        ),
        Param::new(6, "a1", CType::I64),
    ];
    ir.types.structures = vec![vlk_types::types::Structure {
        name,
        fields: vec![(0, CType::I64), (8, CType::I32)],
        size: Some(0x10),
        elements: vec![element],
        names: Default::default(),
    }];
    let text = rendered(&ir);
    for line in [
        "uint8_t gap_0xc[0x4]; };\n",
        "    a0[a1].f_8 = 0;\n",
        "    a0[2].f_8 = 0;\n",
        "    a0->f_8 = 0;\n",
        "    struct sub_0_a0 *v1 = a0 + a1;\n",
        "    v1->f_0 = 0;\n",
        "    v1 += 0x2;\n",
        "    uint32_t v2 = (uintptr_t)&a0[a1].f_8;\n",
        "    return *(uint32_t *)((uint8_t *)a0 + ((uint64_t)a1 << 4) + 0xc);\n",
    ] {
        assert!(text.contains(line), "{line:?} in {text}");
    }
}

/// The function returning `value` from parameters `params` (register,
/// type), printed whole.
fn returning(params: &[(RegisterIndex, CType)], ret_type: CType, value: Expr) -> String {
    let mut ir = FunctionIr::single_block(Isa::AArch64, vec![Stmt::ret(value)]);
    ir.declaration.ret_type = ret_type;
    ir.declaration.params = params
        .iter()
        .enumerate()
        .map(|(position, (index, ty))| Param::new(*index, format!("a{position}"), ty.clone()))
        .collect();
    rendered(&ir)
}

fn returned(params: &[(RegisterIndex, CType)], ret_type: CType, value: Expr) -> String {
    let text = returning(params, ret_type, value);
    text.lines()
        .find_map(|line| line.trim().strip_prefix("return ")?.strip_suffix(';'))
        .unwrap_or_else(|| panic!("{text}"))
        .to_owned()
}

/// Returned values are computed at the width and sign C gives them: a logical shift of a
/// signed value drops its sign, a product read above its width is widened first, a mask
/// stays where a sum can carry out of it.
#[test]
fn returned_values_take_the_width_and_sign_their_bits_need() {
    let low = |index| mask(Expr::reg(index, 64), 0xffff_ffff);
    let product = || Expr::bin(BinOp::Mul, Expr::reg(0, 32), Expr::reg(1, 32));
    let shift = || Expr::bin(BinOp::Shr, Expr::reg(0, 32), Expr::number(31));
    let low_sum = || mask(Expr::bin(BinOp::Add, low(1), low(0)), 0xffff_ffff);
    let two = |ty: CType| [(0, ty.clone()), (1, ty)];
    type Row<'a> = (&'a str, &'a [(RegisterIndex, CType)], CType, Expr, &'a str);
    let rows: [Row; 9] = [
        (
            "a logical shift of a signed value",
            &[(0, CType::I32)],
            CType::I32,
            shift(),
            "(uint32_t)a0 >> 31",
        ),
        (
            "a logical shift of an unsigned value",
            &[(0, CType::U32)],
            CType::I32,
            shift(),
            "a0 >> 31",
        ),
        (
            "a product read above its width",
            &two(CType::U32),
            CType::U32,
            mask(
                Expr::bin(BinOp::Shr, product(), Expr::number(1)),
                0xffff_ffff,
            ),
            "(uint64_t)a0 * a1 >> 1",
        ),
        (
            "a product read at its width",
            &two(CType::U32),
            CType::U32,
            mask(product(), 0xffff_ffff),
            "a0 * a1",
        ),
        (
            "a zero-extended register in wider arithmetic",
            &two(CType::I32),
            CType::I64,
            Expr::bin(
                BinOp::Sub,
                Expr::SignExtend {
                    value: Box::new(Expr::reg(0, 64)),
                    width: 4,
                },
                Expr::reg(1, 32),
            ),
            "(int64_t)a0 - (uint32_t)a1",
        ),
        (
            "a builtin argument",
            &[(0, CType::I32)],
            CType::I32,
            Expr::Apply {
                op: Operation::PopCount(64),
                args: Box::new([Expr::reg(0, 32)]),
            },
            "__builtin_popcountll((uint32_t)a0)",
        ),
        (
            "a sum that can carry out of its mask",
            &two(CType::I64),
            CType::I64,
            low_sum(),
            "(int64_t)((uint64_t)a1 + a0) & 0xffffffff",
        ),
        (
            "a sum whose carry the return type drops",
            &two(CType::I64),
            CType::I32,
            low_sum(),
            "(uint64_t)a1 + a0",
        ),
        (
            "a shifted constant",
            &[(0, CType::U64)],
            CType::U64,
            Expr::bin(
                BinOp::Shl,
                Expr::number(1),
                Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::number(0x3f)),
            ),
            "0x1ULL << (a0 & 0x3f)",
        ),
    ];
    for (name, params, ret, value, expected) in rows {
        assert_eq!(returned(params, ret, value), expected, "{name}");
    }
}

#[test]
fn a_register_that_is_no_parameter_is_declared_as_what_it_holds_on_entry() {
    let text = returning(&[], CType::I64, Expr::reg(29, 64));
    assert!(
        text.contains("    uint64_t v1; /* x29 on entry */\n"),
        "{text}"
    );
}

#[test]
fn segment_reads_have_ordered_providers_and_entry_snapshots() {
    let fs = vlk_arch::arch::x86::FS_BASE;
    let gs = vlk_arch::arch::x86::GS_BASE;
    for registers in [vec![fs], vec![gs], vec![gs, fs, fs]] {
        let value = registers
            .iter()
            .map(|index| load(Expr::reg(*index, 64), 8))
            .reduce(|lhs, rhs| Expr::bin(BinOp::Add, lhs, rhs))
            .unwrap();
        let ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(value)]);
        let symbols = Symbols::default();
        let rendered = render_with_dependencies(&ir, &[], &symbols, &[]);
        assert_eq!(render(&ir, &[], &symbols, &[]), rendered.code);
        let expected: Vec<_> = [(fs, SegmentBase::Fs, "fs"), (gs, SegmentBase::Gs, "gs")]
            .into_iter()
            .filter(|(index, _, _)| registers.contains(index))
            .map(|(_, segment, base)| SegmentBaseRead {
                segment,
                provider: format!("vlk_x86_{base}_base"),
            })
            .collect();
        assert_eq!(rendered.segment_bases, expected);
        for binding in &rendered.segment_bases {
            let base = match binding.segment {
                SegmentBase::Fs => "fs_base",
                SegmentBase::Gs => "gs_base",
            };
            assert!(
                rendered
                    .code
                    .contains(&format!("uint64_t {}(void);\n", binding.provider)),
                "{}",
                rendered.code
            );
            let snapshot = format!("    uint64_t {base} = {}();\n", binding.provider);
            assert_eq!(
                rendered.code.matches(&snapshot).count(),
                1,
                "{}",
                rendered.code
            );
            assert!(
                rendered.code.contains(&format!("*(uint64_t *){base}")),
                "{}",
                rendered.code
            );
        }
    }
}

#[test]
fn i386_segment_reads_have_a_provider() {
    let ir = FunctionIr::single_block(
        Isa::I386,
        vec![Stmt::ret(load(
            Expr::reg(vlk_arch::arch::x86::GS_BASE, 32),
            4,
        ))],
    );
    let rendered = render_with_dependencies(&ir, &[], &Symbols::default(), &[]);
    assert_eq!(rendered.segment_bases.len(), 1, "{}", rendered.code);
    assert!(
        rendered.code.contains("vlk_x86_gs_base()"),
        "{}",
        rendered.code
    );
}

#[test]
fn segment_dependencies_only_supply_unbound_x86_inputs() {
    let fs = vlk_arch::arch::x86::FS_BASE;
    let gs = vlk_arch::arch::x86::GS_BASE;
    for (isa, index) in [(Isa::X86_64, 0), (Isa::AArch64, fs), (Isa::AArch64, gs)] {
        let ir = FunctionIr::single_block(isa, vec![Stmt::ret(Expr::reg(index, 64))]);
        let rendered = render_with_dependencies(&ir, &[], &Symbols::default(), &[]);
        assert!(rendered.segment_bases.is_empty());
        assert!(!rendered.code.contains("vlk_x86_"), "{}", rendered.code);
    }
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::ret(Expr::bin(
            BinOp::Add,
            Expr::reg(fs, 64),
            Expr::reg(gs, 64),
        ))],
    );
    ir.declaration.params = vec![Param::new(fs, "entry_fs", CType::U64)];
    let rendered = render_with_dependencies(&ir, &[], &Symbols::default(), &[]);
    assert_eq!(
        rendered.segment_bases,
        vec![SegmentBaseRead {
            segment: SegmentBase::Gs,
            provider: "vlk_x86_gs_base".to_owned(),
        }]
    );
    assert!(
        rendered.code.contains("uint64_t sub_0(uint64_t entry_fs)"),
        "{}",
        rendered.code
    );
    assert!(
        rendered.code.contains("return entry_fs + gs_base;"),
        "{}",
        rendered.code
    );
    assert!(
        !rendered.code.contains("vlk_x86_fs_base"),
        "{}",
        rendered.code
    );
}

#[test]
fn narrow_segment_reads_truncate_the_full_width_snapshot() {
    for (width, ty) in [(8, "uint8_t"), (16, "uint16_t"), (32, "uint32_t")] {
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![Stmt::ret(Expr::reg(vlk_arch::arch::x86::FS_BASE, width))],
        );
        let rendered = render_with_dependencies(&ir, &[], &Symbols::default(), &[]);
        assert_eq!(rendered.segment_bases.len(), 1);
        assert!(
            rendered
                .code
                .contains("uint64_t fs_base = vlk_x86_fs_base();"),
            "{}",
            rendered.code
        );
        assert!(
            rendered.code.contains(&format!("return ({ty})fs_base;")),
            "{}",
            rendered.code
        );
    }
}

#[test]
fn segment_dependencies_removed_from_the_body_need_no_provider() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::unsupported("fs_base"),
            Stmt::ret(Expr::reg(vlk_arch::arch::x86::FS_BASE, 64)),
        ],
    );
    ir.declaration.ret_type = CType::Void;
    let rendered = render_with_dependencies(&ir, &[], &Symbols::default(), &[]);
    assert!(
        rendered.code.contains("/* unsupported: fs_base */"),
        "{}",
        rendered.code
    );
    assert!(rendered.segment_bases.is_empty());
    assert!(
        !rendered.code.contains("vlk_x86_fs_base"),
        "{}",
        rendered.code
    );
    assert!(
        !rendered.code.contains("uint64_t fs_base"),
        "{}",
        rendered.code
    );
}

#[test]
fn retained_segment_identifiers_exclude_comments_and_literals() {
    let text =
        "/* fs_base π */ \"fs_base \\\"\" 'fs_base' // fs_base\nother_fs_base + fs_base_other";
    assert!(!super::code_mentions(text, "fs_base"));
    assert!(!super::code_mentions(
        "\"fs_base\\\" still inside\"",
        "fs_base"
    ));
    assert!(super::code_mentions(
        &format!("{text}\n(uint32_t)fs_base"),
        "fs_base"
    ));
    assert!(!super::code_mentions("/* fs_base", "fs_base"));
    assert!(!super::code_mentions("\"fs_base", "fs_base"));
    assert!(!super::code_mentions(
        "p-> /* field */ fs_base = q.\nfs_base;",
        "fs_base"
    ));
    assert!(super::code_mentions("p->fs_base = fs_base;", "fs_base"));
}

#[test]
fn a_member_name_does_not_retain_an_unused_segment_snapshot() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::store(Expr::reg(0, 64), Expr::number(0), 8),
            Stmt::ret(Expr::reg(vlk_arch::arch::x86::FS_BASE, 64)),
        ],
    );
    ir.declaration.ret_type = CType::Void;
    ir.declaration.params = vec![Param::new(
        0,
        "p",
        CType::pointer_to(CType::Named("struct holder".to_owned())),
    )];
    ir.types.members.push(vlk_types::types::Member {
        structure: "holder".to_owned(),
        offset: 0,
        name: "fs_base".to_owned(),
        ty: CType::U64,
        width: 8,
    });
    let rendered = render_with_dependencies(&ir, &[], &Symbols::default(), &[]);
    assert!(
        rendered.code.contains("p->fs_base = 0;"),
        "{}",
        rendered.code
    );
    assert!(rendered.segment_bases.is_empty());
    assert!(
        !rendered.code.contains("vlk_x86_fs_base"),
        "{}",
        rendered.code
    );
}

#[test]
fn segment_bindings_keep_real_calls_parameters_and_data_distinct() {
    let call = |target, through| {
        Stmt::from(Call {
            target: Some(target),
            through,
            args: Some(Vec::new()),
            outputs: vlk_ir::ir::fallback_call_outputs(
                vlk_types::types::Convention::SysV,
                vlk_base::target::Isa::X86_64,
                None,
            ),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::SysV,
            )
        })
    };
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            call(0x40, None),
            call(0x80, Some(load(Expr::number(0x80), 8))),
            Stmt::ret(Expr::bin(
                BinOp::Add,
                Expr::bin(
                    BinOp::Add,
                    Expr::reg(vlk_arch::arch::x86::FS_BASE, 64),
                    Expr::reg(0, 64),
                ),
                Expr::bin(
                    BinOp::Add,
                    Expr::reg(vlk_arch::arch::x86::GS_BASE, 64),
                    load(Expr::number(0x1000), 8),
                ),
            )),
        ],
    );
    ir.declaration.params = vec![
        Param::new(0, "fs_base", CType::U64),
        Param::new(1, "vlk_x86_fs_base_2", CType::U64),
    ];
    let symbols = Symbols {
        functions: FxHashMap::from_iter([(0x40, "vlk_x86_fs_base".to_owned())]),
        import_slots: FxHashMap::from_iter([(0x80, "vlk_x86_gs_base".to_owned())]),
        data: FxHashMap::from_iter([(0x1000, "fs_base_2".to_owned())]),
        ..Symbols::default()
    };
    let rendered = render_with_dependencies(&ir, &[], &symbols, &[(0x1000, 8)]);
    assert_eq!(
        rendered.segment_bases,
        vec![
            SegmentBaseRead {
                segment: SegmentBase::Fs,
                provider: "vlk_x86_fs_base_3".to_owned()
            },
            SegmentBaseRead {
                segment: SegmentBase::Gs,
                provider: "vlk_x86_gs_base_2".to_owned()
            },
        ]
    );
    for text in [
        "    vlk_x86_fs_base();\n",
        "fs_base = vlk_x86_gs_base();",
        "    uint64_t fs_base_3 = vlk_x86_fs_base_3();\n",
        "    uint64_t gs_base = vlk_x86_gs_base_2();\n",
        "extern uint64_t fs_base_2; /* address: 0x1000 */\n",
        "fs_base_3 + fs_base",
        "gs_base + fs_base_2",
    ] {
        assert!(
            rendered.code.contains(text),
            "missing {text:?}: {}",
            rendered.code
        );
    }
    let body = crate::render::unit::body(&rendered.code);
    assert_eq!(
        body.matches("vlk_x86_fs_base();").count(),
        1,
        "{}",
        rendered.code
    );
    assert_eq!(
        rendered.code.matches("= vlk_x86_gs_base();").count(),
        1,
        "{}",
        rendered.code
    );
    assert!(!rendered.code.contains("call_values"), "{}", rendered.code);
    assert!(
        !rendered.code.contains("fs_base = vlk_x86_fs_base();"),
        "{}",
        rendered.code
    );
}

#[test]
fn a_function_whose_address_is_taken_is_declared_and_read_as_a_number() {
    let mut ir = FunctionIr::single_block(Isa::AArch64, vec![Stmt::ret(Expr::address(0x40))]);
    ir.declaration.ret_type = CType::I64;
    let symbols = Symbols {
        functions: FxHashMap::from_iter([(0x40, "square".to_owned())]),
        ..Symbols::default()
    };
    let text = render(&ir, &[], &symbols, &[]);
    assert!(text.contains("void square();\n"), "{text}");
    assert!(text.contains("    return (uintptr_t)square;\n"), "{text}");

    let main_symbols = Symbols {
        functions: FxHashMap::from_iter([(0x40, "main".to_owned())]),
        ..Symbols::default()
    };
    let main_text = render(&ir, &[], &main_symbols, &[]);
    assert!(
        main_text.contains("int main(int, char **, char **);\n"),
        "{main_text}"
    );
    assert!(!main_text.contains("void main();\n"), "{main_text}");

    ir.callee_mut(0x40).unread = Some(vlk_ir::ir::Unread {
        params: vec![CType::U64],
        ret: CType::I64,
    });
    let text = render(&ir, &[], &symbols, &[]);
    assert!(text.contains("int64_t square();"), "{text}");
}

#[test]
fn symbol_kinds_keep_names_at_the_same_address() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/alt.o");
    let mut program = vlk_program::program::Program::new(vlk_analysis::lift::load(&path).unwrap());
    program.image_mut().functions.clear();
    for (address, name) in [
        (0x40, "owner::method"),
        (0x80, "owner__method"),
        (0xc0, "owner__method_40"),
        (0x100, "owner__method_40_2"),
        (0x140, "sub_1000"),
        (0x180, "sub_180"),
    ] {
        program.image_mut().functions.insert(
            address,
            vlk_loader::loader::Function {
                addr: address,
                size: None,
                size_estimated: false,
                name: Some(name.to_owned()),
                aliases: if address == 0x40 {
                    vec!["vlk_x86_fs_base()".to_owned()]
                } else {
                    Vec::new()
                },
                library: None,
                sources: Vec::new(),
            },
        );
    }
    program.image_mut().imports.clear();
    program
        .image_mut()
        .imports
        .insert(0x40, "imported_object".to_owned());
    program.image_mut().data_symbols.clear();
    program
        .image_mut()
        .data_symbols
        .insert(0x40, "object".to_owned());
    let symbols = callee_names(&program);
    assert_eq!(symbols.functions[&0x40], "owner__method_40_3");
    assert_eq!(symbols.functions[&0x80], "owner__method_80");
    assert_eq!(symbols.functions[&0xc0], "owner__method_40");
    assert_eq!(symbols.functions[&0x100], "owner__method_40_2");
    assert_eq!(symbols.functions[&0x140], "sub_1000_140");
    assert_eq!(symbols.functions[&0x180], "sub_180");
    assert_eq!(symbols.import_slots[&0x40], "imported_object");
    assert_eq!(symbols.data[&0x40], "object");
    for name in [
        "owner__method",
        "owner__method_40_3",
        "vlk_x86_fs_base__",
        "vlk_x86_fs_base",
        "imported_object",
        "object",
    ] {
        assert!(symbols.reserved_names.contains(name), "missing {name}");
    }
    let ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::ret(Expr::reg(vlk_arch::arch::x86::FS_BASE, 64))],
    );
    let rendered = render_with_dependencies(&ir, &[], &symbols, &[]);
    assert_eq!(
        rendered.segment_bases,
        vec![SegmentBaseRead {
            segment: SegmentBase::Fs,
            provider: "vlk_x86_fs_base_2".to_owned(),
        }]
    );
}

#[test]
fn calls_distinguish_functions_from_import_slots() {
    let call = |through| {
        Stmt::from(Call {
            target: Some(0x40),
            through,
            args: Some(Vec::new()),
            outputs: vlk_ir::ir::fallback_call_outputs(
                vlk_types::types::Convention::SysV,
                vlk_base::target::Isa::X86_64,
                None,
            ),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::SysV,
            )
        })
    };
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            call(None),
            call(Some(load(Expr::number(0x40), 8))),
            Stmt::ret(Expr::number(0)),
        ],
    );
    ir.declaration.ret_type = CType::Void;
    let symbols = Symbols {
        functions: FxHashMap::from_iter([(0x40, "direct_function".to_owned())]),
        import_slots: FxHashMap::from_iter([(0x40, "imported_function".to_owned())]),
        data: FxHashMap::from_iter([(0x40, "data_object".to_owned())]),
        ..Symbols::default()
    };
    let text = render(&ir, &[], &symbols, &[]);
    assert!(text.contains("    direct_function();\n"), "{text}");
    assert!(text.contains("    imported_function();\n"), "{text}");
    assert!(!text.contains("data_object"), "{text}");
}

#[test]
fn a_data_address_has_no_function_prototype() {
    let ir = FunctionIr::single_block(Isa::AArch64, vec![Stmt::ret(Expr::number(0x40))]);
    let symbols = Symbols {
        import_slots: FxHashMap::from_iter([(0x40, "imported_object".to_owned())]),
        data: FxHashMap::from_iter([(0x40, "data_object".to_owned())]),
        ..Symbols::default()
    };
    let text = render(&ir, &[], &symbols, &[(0x40, 8)]);
    assert!(!text.contains("void imported_object(void);"), "{text}");
    assert!(!text.contains("void data_object(void);"), "{text}");
}

#[test]
fn a_data_address_is_named_and_a_number_that_may_be_one_stays_hexadecimal() {
    use vlk_ir::ir::Origin;
    let printed = |origin, scale| {
        let place = Expr::literal(4_295_030_300, origin);
        let index = Expr::bin(BinOp::Mul, Expr::reg(0, 64), Expr::number(scale));
        let ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![
                Stmt::from(Call {
                    target: Some(0x40),
                    args: Some(vec![Expr::bin(BinOp::Add, index, place), Expr::number(300)]),
                    clobbers: Some(Default::default()),
                    ..Call::new(
                        vlk_types::types::CallKind::Invoke,
                        vlk_types::types::Convention::Aapcs64,
                    )
                }),
                Stmt::ret(Expr::number(0)),
            ],
        );
        render(&ir, &[], &Symbols::default(), &[(0x1_0000_f000, 0x1000)])
    };
    for scale in [0, 4] {
        let text = printed(Origin::Unknown, scale);
        assert!(text.contains("0x10000f61c"), "{text}");
        assert!(!text.contains("g_10000f61c"), "{text}");
        assert!(text.contains(", 300)"), "{text}");
        let text = printed(Origin::Address, scale);
        assert!(text.contains("extern uint8_t g_10000f61c;"), "{text}");
        assert_eq!(text.matches("0x10000f61c").count(), 1, "{text}");
    }
}

#[test]
fn the_address_of_a_function_without_a_name_is_printed_as_its_name() {
    use vlk_ir::ir::Origin;
    let returned = |value| {
        let mut ir = FunctionIr::single_block(Isa::Arm32, vec![Stmt::ret(value)]);
        ir.declaration.ret_type = CType::U32;
        let symbols = Symbols {
            unnamed_functions: rustc_hash::FxHashSet::from_iter([0x4000, 0x5000]),
            thumb_functions: rustc_hash::FxHashSet::from_iter([0x4000]),
            ..Symbols::default()
        };
        render(&ir, &[], &symbols, &[])
    };
    for (value, text) in [
        (Expr::address(0x4001), "(uintptr_t)sub_4000"),
        (
            Expr::literal(0x4001, Origin::Unknown),
            "(uintptr_t)sub_4000",
        ),
        (Expr::literal(0x4000, Origin::Unknown), "0x4000"),
        (Expr::address(0x5000), "(uintptr_t)sub_5000"),
        (Expr::number(0x5000), "0x5000"),
    ] {
        let printed = returned(value);
        assert!(printed.contains(&format!("return {text};")), "{printed}");
    }
}

#[test]
fn global_views_do_not_shadow_unnamed_functions() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::from(Call {
                target: Some(0x40),
                args: Some(Vec::new()),
                outputs: vlk_ir::ir::fallback_call_outputs(
                    vlk_types::types::Convention::SysV,
                    vlk_base::target::Isa::X86_64,
                    None,
                ),
                ..Call::new(
                    vlk_types::types::CallKind::Invoke,
                    vlk_types::types::Convention::SysV,
                )
            }),
            Stmt::ret(Expr::bin(
                BinOp::Add,
                load(Expr::number(0x1000), 4),
                load(Expr::number(0x1004), 4),
            )),
        ],
    );
    ir.addr = 0x80;
    ir.declaration.ret_type = CType::U64;
    let symbols = Symbols {
        data: FxHashMap::from_iter([(0x1000, "sub_40".to_owned()), (0x1004, "sub_80".to_owned())]),
        ..Symbols::default()
    };
    let text = render(&ir, &[], &symbols, &[(0x1000, 8)]);
    assert!(text.contains("uint64_t sub_80(void) {\n"), "{text}");
    assert!(text.contains("    sub_40();\n"), "{text}");
    assert!(text.contains("extern uint32_t sub_40_1000;"), "{text}");
    assert!(text.contains("extern uint32_t sub_80_1004;"), "{text}");
}

#[test]
fn physical_call_arguments_keep_zero_extension_without_callee_width_evidence() {
    let masked = |mask| Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::number(mask));
    let cases = [
        (CType::I32, masked(0xffff_ffff), "sub_1000(a0);"),
        (
            CType::I64,
            masked(0xffff_ffff),
            "sub_1000(a0 & 0xffffffff);",
        ),
        (CType::I32, Expr::reg(7, 32), "sub_1000(a0);"),
        (CType::I64, Expr::reg(7, 32), "sub_1000((uint32_t)a0);"),
        (CType::U32, masked(0xffff_ffff), "sub_1000(a0);"),
        (CType::U32, masked(0xff), "sub_1000(a0 & 0xff);"),
        (CType::I32, Expr::reg(7, 64), "sub_1000(a0);"),
    ];
    for (ty, argument, expected) in cases {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                Stmt::from(Call {
                    target: Some(0x1000),
                    args: Some(vec![argument]),
                    floats_named: true,
                    outputs: vlk_ir::ir::fallback_call_outputs(
                        vlk_types::types::Convention::SysV,
                        vlk_base::target::Isa::X86_64,
                        None,
                    ),
                    ..Call::new(
                        vlk_types::types::CallKind::Invoke,
                        vlk_types::types::Convention::SysV,
                    )
                }),
                Stmt::ret(Expr::number(0)),
            ],
        );
        ir.declaration.params = vec![Param::new(7, "a0", ty)];
        ir.declaration.ret_type = CType::U64;
        let text = rendered(&ir);
        assert!(text.contains(expected), "{expected}: {text}");
    }
}

#[test]
fn physical_vector_widths_share_one_integer_storage_name() {
    for isa in [Isa::AArch64, Isa::X86_64] {
        let low = match isa {
            Isa::AArch64 => vlk_arch::arch::aarch64::V0,
            _ => vlk_arch::arch::x86::XMM0,
        };
        for (width, constant) in [
            (16, "0x3210"),
            (32, "0x76543210"),
            (64, "0xfedcba9876543210"),
        ] {
            let ir = FunctionIr::single_block(
                isa,
                vec![
                    assign(low, Expr::number(0xfedc_ba98_7654_3210)),
                    Stmt::ret(Expr::reg(low, width)),
                ],
            );
            let code = rendered(&ir);
            assert!(code.contains(&format!("{constant};")), "{code}");
            if isa == Isa::AArch64 {
                assert!(!code.contains("s0"), "{code}");
            }
        }
    }
}

#[test]
fn physical_vector_storage_preserves_upper_zero_and_name_collisions() {
    let low = vlk_arch::arch::aarch64::V0;
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            assign(low + 1, Expr::number(u64::MAX)),
            assign(low, Expr::number(0xbc00)),
            assign(low + 1, Expr::number(0)),
            Stmt::ret(Expr::bin(
                BinOp::Xor,
                Expr::reg(low, 64),
                Expr::reg(low + 1, 64),
            )),
        ],
    );
    ir.declaration.params.push(Param::new(0, "d0", CType::U64));
    let code = rendered(&ir);
    assert!(
        code.contains("vector = { .low.u16 = 0xbc00, .high.u8 = 0 };"),
        "{code}"
    );
    assert!(
        code.contains("return vector.low.u16 ^ vector.high.u8;"),
        "{code}"
    );
    assert!(!code.contains("s0"), "{code}");
}

#[test]
fn physical_vector_float_operations_use_representation_conversions() {
    let low = vlk_arch::arch::aarch64::V0;
    let operation = Expr::Apply {
        op: Operation::FloatAdd(Precision::Single),
        args: Box::new([Expr::reg(low, 64), Expr::reg(low + 2, 64)]),
    };
    let ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            assign(low, Expr::number(0x3fc0_0000)),
            assign(low + 2, Expr::number(0x4010_0000)),
            assign(
                low + 4,
                Expr::bin(BinOp::And, operation, Expr::number(0xffff_ffff)),
            ),
            Stmt::ret(Expr::reg(low + 4, 64)),
        ],
    );
    let code = rendered(&ir);
    assert!(code.contains("float v1 = 1.5e0f;"), "{code}");
    assert!(code.contains("float v2 = 2.25e0f;"), "{code}");
    assert!(
        code.contains("union { float value; uint32_t bits; }){ .value = v1 + v2 }).bits"),
        "{code}"
    );
    assert!(!code.contains("float d0"), "{code}");
}

#[test]
fn physical_float_formals_require_their_actual_entry_bits() {
    let low = vlk_arch::arch::aarch64::V0;
    for (width, ty) in [(32, "float"), (64, "uint64_t")] {
        let mut ir = FunctionIr::single_block(Isa::AArch64, vec![Stmt::ret(Expr::reg(low, width))]);
        ir.declaration
            .params
            .push(Param::new(low, "input", CType::Named("float".to_owned())));
        let code = rendered(&ir);
        assert!(code.contains(&format!("({ty} input)")), "{code}");
    }
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![Stmt::unsupported("opaque"), Stmt::ret(Expr::reg(low, 32))],
    );
    ir.declaration
        .params
        .push(Param::new(low, "input", CType::Named("float".to_owned())));
    let code = rendered(&ir);
    assert!(code.contains("(uint64_t input)"), "{code}");
}

#[test]
fn physical_vector_constants_remain_numeric_when_symbols_share_the_bits() {
    let low = vlk_arch::arch::aarch64::V0;
    let ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            assign(low, Expr::number(0x1000)),
            Stmt::ret(Expr::reg(low, 64)),
        ],
    );
    for function in [false, true] {
        let mut symbols = Symbols::default();
        if function {
            symbols.functions.insert(0x1000, "raw_symbol".to_owned());
        } else {
            symbols.data.insert(0x1000, "raw_symbol".to_owned());
        }
        let code = render(&ir, &[], &symbols, &[]);
        assert!(code.contains("return 0x1000;"), "{code}");
        assert!(!code.contains("raw_symbol"), "{code}");
    }
}

#[test]
fn overwritten_float_formals_use_raw_storage_without_an_entry_capture() {
    let low = vlk_arch::arch::aarch64::V0;
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            assign(low, Expr::number(0x1234_5678_3fc0_0000)),
            Stmt::ret(Expr::reg(low, 64)),
        ],
    );
    ir.declaration
        .params
        .push(Param::new(low, "input", CType::Named("float".to_owned())));
    let code = rendered(&ir);
    assert!(code.contains("(float input)"), "{code}");
    assert!(!code.contains(".value = input"), "{code}");
    assert!(code.contains("return 0x123456783fc00000;"), "{code}");
    // A landing pad at a block reads no more of the formal than the body
    // does; one at no known block may read all of it.
    ir.code.landing_pads.push((0, vec![(0, 4)]));
    let code = rendered(&ir);
    assert!(code.contains("(float input)"), "{code}");
    ir.code.landing_pads = vec![(0x100, vec![(0, 4)])];
    let code = rendered(&ir);
    assert!(code.contains("(uint64_t input)"), "{code}");
}

#[test]
fn floating_entry_is_captured_once_before_a_full_width_overwrite() {
    let low = vlk_arch::arch::aarch64::V0;
    let saved = vlk_ir::ir::VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt::assign(vlk_ir::ir::RegRef::new(saved, 64), Expr::reg(low, 32)),
            assign(low, Expr::number(0x1234_5678_3fc0_0000)),
            Stmt::ret(Expr::bin(
                BinOp::Xor,
                Expr::reg(low, 64),
                Expr::reg(saved, 32),
            )),
        ],
    );
    ir.declaration.params.push(Param::new(
        low,
        "input",
        CType::Named("const float".to_owned()),
    ));
    let code = rendered(&ir);
    assert!(code.contains("(const float input)"), "{code}");
    assert!(code.contains("float v1 = input;"), "{code}");
    assert_eq!(code.matches("input").count(), 2, "{code}");
    assert!(code.contains("int64_t v2 = 0x123456783fc00000;"), "{code}");
}

#[test]
fn readonly_floating_formals_use_their_original_operand_names() {
    for isa in [Isa::AArch64, Isa::X86_64] {
        let low = if isa == Isa::AArch64 {
            vlk_arch::arch::aarch64::V0
        } else {
            vlk_arch::arch::x86::XMM0
        };
        for (precision, ty) in [(Precision::Single, "float"), (Precision::Double, "double")] {
            let mut ir = FunctionIr::single_block(
                isa,
                vec![Stmt::ret(Expr::apply(
                    Operation::FloatAdd(precision),
                    vec![Expr::reg(low, 64), Expr::reg(low + 2, 64)],
                ))],
            );
            ir.declaration.params = [(low, "a"), (low + 2, "b")]
                .into_iter()
                .map(|(index, name)| {
                    Param::new(index, name.to_owned(), CType::Named(ty.to_owned()))
                })
                .collect();
            ir.declaration.ret_type = CType::Named(ty.to_owned());
            let code = rendered(&ir);
            assert!(code.contains("return a + b;"), "{code}");
            assert!(!code.contains("uint64_t"), "{code}");
            assert!(!code.contains("union"), "{code}");
        }
    }
}

#[test]
fn readonly_floating_views_keep_a_capture_for_raw_integer_reads() {
    let low = vlk_arch::arch::aarch64::V0;
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![Stmt::ret(Expr::bin(
            BinOp::Xor,
            Expr::apply(
                Operation::FloatAdd(Precision::Single),
                vec![Expr::reg(low, 64), Expr::reg(low + 2, 64)],
            ),
            Expr::reg(low, 32),
        ))],
    );
    ir.declaration.params = [(low, "a"), (low + 2, "b")]
        .into_iter()
        .map(|(index, name)| Param::new(index, name.to_owned(), CType::Named("float".to_owned())))
        .collect();
    ir.declaration.ret_type = CType::U64;
    let code = rendered(&ir);
    assert!(code.contains(".value = a + b"), "{code}");
    assert!(code.contains("uint64_t v1 ="), "{code}");
    assert_eq!(code.matches("{ .value = a }").count(), 1, "{code}");
    assert!(!code.contains("uint64_t d1"), "{code}");
}

#[test]
fn a_register_keeps_its_own_bits_of_a_constant() {
    let low = vlk_arch::arch::aarch64::V0;
    for (width, expected) in [(16, "0x3210;"), (32, "0x76543210;")] {
        let set = |width, value| Stmt::assign(RegRef::new(low, width), Expr::number(value));
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![
                set(64, u64::MAX),
                set(width, 0xfedc_ba98_7654_3210),
                Stmt::ret(Expr::reg(low, 64)),
            ],
        );
        ir.declaration.ret_type = CType::U64;
        let code = rendered(&ir);
        assert!(code.contains(expected), "{code}");
    }
}

/// `v = a0; if (a1) v = (uint32_t)(a0 * 3); return v;`
#[test]
fn a_wide_variable_takes_the_part_of_a_value_its_register_keeps() {
    let product = Expr::bin(BinOp::Mul, Expr::reg(0, 64), Expr::number(3));
    let mut ir = FunctionIr::single_block(
        Isa::RiscV64,
        vec![
            assign(VARIABLE_BASE, Expr::reg(0, 64)),
            Stmt::brif(Cond::Eq, Expr::reg(1, 64), Expr::number(0), 0x20),
        ],
    );
    ir.code.blocks.extend([
        vlk_ir::ir::Block {
            start: 0x10,
            stmts: vec![Stmt::assign(RegRef::new(VARIABLE_BASE, 32), product)],
        },
        vlk_ir::ir::Block {
            start: 0x20,
            stmts: vec![Stmt::ret(Expr::reg(VARIABLE_BASE, 64))],
        },
    ]);
    ir.declaration.ret_type = CType::U64;
    ir.declaration.params = [0, 1]
        .map(|index| Param::new(index, format!("a{index}"), CType::U64))
        .to_vec();
    let code = rendered(&ir);
    assert!(code.contains("= (a0 * 3) & 0xffffffff;"), "{code}");
}

#[test]
fn readonly_floating_views_reject_formals_written_or_read_after_a_clobber() {
    let low = vlk_arch::arch::aarch64::V0;
    // Whether a call may change `a` rather than the body, and whether the body
    // reads it again.
    for (clobber, again) in [(false, false), (false, true), (true, true), (true, false)] {
        let mut stmts = vec![Stmt::assign(
            RegRef::new(VARIABLE_BASE, 64),
            Expr::apply(
                Operation::FloatAdd(Precision::Double),
                vec![Expr::reg(low, 64), Expr::reg(low + 2, 64)],
            ),
        )];
        if clobber {
            stmts.push(Stmt::from(Call {
                target: Some(0x1000),
                args: Some(Vec::new()),
                floats_named: true,
                clobbers: Some([low].into_iter().collect()),
                ..Call::new(
                    vlk_types::types::CallKind::Invoke,
                    vlk_types::types::Convention::Aapcs64,
                )
            }));
        } else {
            stmts.push(assign(low, Expr::number(0x401e_0000_0000_0000)));
        }
        stmts.push(Stmt::ret(if again {
            Expr::apply(
                Operation::FloatAdd(Precision::Double),
                vec![Expr::reg(VARIABLE_BASE, 64), Expr::reg(low, 64)],
            )
        } else {
            Expr::reg(VARIABLE_BASE, 64)
        }));
        let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
        ir.declaration.params = [(low, "a"), (low + 2, "b")]
            .into_iter()
            .map(|(index, name)| {
                Param::new(index, name.to_owned(), CType::Named("double".to_owned()))
            })
            .collect();
        ir.declaration.ret_type = CType::Named("double".to_owned());
        let code = rendered(&ir);
        if !clobber {
            // What the body writes to the register of `a` is another variable.
            let sum = if again {
                "v1 = a + b;"
            } else {
                "return a + b;"
            };
            assert!(code.contains(sum), "{code}");
            assert!(!code.contains(" a = "), "{code}");
            continue;
        }
        if clobber && !again {
            // The callee cannot change the parameter itself.
            assert!(code.contains("v1 = a + b"), "{code}");
            assert!(!code.contains(".bits"), "{code}");
            continue;
        }
        assert!(code.contains("{ .value = a }).bits;"), "{code}");
        assert!(!code.contains(".value = a + b"), "{code}");
        assert!(!code.contains("v1 = a + b"), "{code}");
    }
}

#[test]
fn readonly_floating_views_reject_mismatched_or_volatile_formals() {
    let low = vlk_arch::arch::aarch64::V0;
    for ty in ["double", "volatile float", "_Atomic float"] {
        // One read of an atomic object is the read its value takes.
        let atomic = ty.starts_with("_Atomic");
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![Stmt::ret(Expr::apply(
                Operation::FloatAdd(Precision::Single),
                vec![Expr::reg(low, 32), Expr::number(0x4000_0000)],
            ))],
        );
        ir.declaration
            .params
            .push(Param::new(low, "a", CType::Named(ty.to_owned())));
        ir.declaration.ret_type = CType::Named("float".to_owned());
        let code = rendered(&ir);
        assert_eq!(code.contains("return a + 2.0f;"), atomic, "{code}");
        assert_eq!(code.contains("uint64_t v1 ="), !atomic, "{code}");
        assert_eq!(
            code.contains("uint32_t bits; float value"),
            !atomic,
            "{code}"
        );
    }
}

#[test]
fn go_return_address_and_argument_frame_have_explicit_meanings() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(load(Expr::reg(sp, 64), 8))]);
    ir.declaration.convention = vlk_types::types::Convention::GoAmd64;
    let code = rendered(&ir);
    assert!(
        code.contains("return *vlk_return_address_slot();"),
        "{code}"
    );
    assert!(!code.contains("rsp"), "{code}");
    ir.code.blocks[0].stmts = vec![Stmt::ret(Expr::bin(
        BinOp::Add,
        Expr::reg(sp, 64),
        Expr::number(8),
    ))];
    let code = rendered(&ir);
    assert!(code.contains("vlk_return_address_slot() + 1"), "{code}");
    assert!(!code.contains("rsp"), "{code}");
    ir.code.blocks[0].stmts.insert(
        0,
        Stmt::assign(vlk_ir::ir::RegRef::new(sp, 64), Expr::reg(0, 64)),
    );
    let code = rendered(&ir);
    assert!(code.contains("rsp"), "{code}");
    assert!(!code.contains("vlk_return_address_slot"), "{code}");
}

#[test]
fn an_index_from_a_local_address_counts_from_the_object_that_is_read() {
    let sp = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::number(offset as u64));
    let base = vlk_ir::ir::VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt::assign(vlk_ir::ir::RegRef::new(base, 64), sp(-0x68)),
            Stmt::store(
                Expr::bin(
                    BinOp::Add,
                    Expr::bin(
                        BinOp::Add,
                        Expr::reg(base, 64),
                        Expr::bin(BinOp::Shl, Expr::reg(0, 64), Expr::number(2)),
                    ),
                    Expr::number(4),
                ),
                Expr::number(1),
                4,
            ),
            Stmt::ret(load(sp(-0x68), 4)),
        ],
    );
    ir.declaration.ret_type = CType::U32;
    ir.declaration.params = vec![vlk_types::types::Param::new(0, "index", CType::I64)];
    let text = render(&ir, &[], &Symbols::default(), &[]);
    for line in [
        "uint32_t *v1 = (uint32_t *)((uint8_t *)&local_0);",
        "v1[(int64_t)((uint64_t)index + 1)] = 1;",
        "return local_0.f_0;",
    ] {
        assert!(text.contains(line), "{text}");
    }
}

#[test]
fn a_structure_field_that_only_holds_pointers_is_a_pointer() {
    let held = VARIABLE_BASE;
    let field = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(8));
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::store(Expr::reg(7, 64), Expr::number(0), 8),
            Stmt::store(field.clone(), Expr::reg(6, 64), 8),
            assign(held, load(field, 8)),
            Stmt::store(Expr::reg(held, 64), Expr::number(0), 1),
            Stmt::ret(Expr::number(0)),
        ],
    );
    let name = "sub_0_a0".to_owned();
    ir.declaration.params = vec![
        Param::new(
            7,
            "a0",
            CType::pointer_to(CType::Named(format!("struct {name}"))),
        ),
        Param::new(6, "a1", CType::pointer_to(CType::int(1, false))),
    ];
    ir.types.structures = vec![vlk_types::types::Structure {
        name,
        fields: vec![(0, CType::I64), (8, CType::I64)],
        size: None,
        elements: Vec::new(),
        names: Default::default(),
    }];
    let text = rendered(&ir);
    for line in [
        "int64_t f_0; uint8_t *f_8;",
        "    a0->f_8 = a1;\n",
        "    uint8_t *v1 = a0->f_8;\n",
    ] {
        assert!(text.contains(line), "{line:?} in {text}");
    }
}

#[test]
fn annotated_local_name_stays_on_its_first_value_after_splitting() {
    for isa in [Isa::I386, Isa::X86_64] {
        let width = vlk_arch::arch::pointer_bits(isa);
        let variable = VARIABLE_BASE;
        let mut ir = FunctionIr::single_block(
            isa,
            vec![
                Stmt::assign(RegRef::new(variable, width), Expr::number(7)),
                Stmt::store(Expr::reg(1, width), Expr::reg(variable, width), 4),
                Stmt::assign(RegRef::new(variable, width), Expr::number(9)),
                Stmt::ret(Expr::reg(variable, width)),
            ],
        );
        ir.code.variable_registers.insert(variable, 0);
        let mut symbols = Symbols::default();
        symbols
            .variable_names
            .insert((ir.addr, variable), "saved_value".into());
        let text = render(&ir, &[], &symbols, &[]);
        assert!(text.contains("saved_value = 7;"), "{text}");
        assert!(!text.contains("saved_value = 9;"), "{text}");
        assert!(!text.contains("return saved_value;"), "{text}");
    }
}

#[test]
fn a_long_name_changes_nothing_but_its_own_places() {
    let call = |at, target, dest, args| Stmt {
        at: Some(at),
        kind: StmtKind::Call(Box::new(Call {
            outputs: vec![vlk_ir::ir::CallOutput {
                register: 0,
                dest: RegRef::new(dest, 64),
            }],
            ..Call::to(target, vlk_types::types::Convention::SysV).with_args(args)
        })),
    };
    let (first, second) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let store = |at| Stmt::store(Expr::address(at), Expr::reg(second, 64), 8);
    let stmts = vec![
        call(0, 0x2000, first, Vec::new()),
        call(4, 0x3000, second, vec![Expr::reg(first, 64)]),
        store(0x5000),
        store(0x5008),
        Stmt::ret(Expr::number(0)),
    ];
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.code.variable_registers.extend([(first, 0), (second, 0)]);
    let usual = rendered(&ir);
    assert!(
        usual.contains(" v2 = sub_3000((int64_t)sub_2000());"),
        "{usual}"
    );
    let name = "named".repeat(20);
    let mut symbols = Symbols::default();
    symbols
        .variable_names
        .insert((ir.addr, second), name.clone());
    let text = render(&ir, &[], &symbols, &[]);
    assert_eq!(text.replace(&name, "v2"), usual);
}

#[test]
fn a_write_names_the_variable_that_is_printed_for_it() {
    let variable = VARIABLE_BASE;
    let assign = |at, value| {
        let assigned = Stmt::assign(RegRef::new(variable, 64), Expr::number(value));
        Stmt {
            at: Some(at),
            ..assigned
        }
    };
    let store = |address| Stmt::store(Expr::address(address), Expr::reg(variable, 64), 8);
    let given = |at, is_first, name: &str| Given {
        number: 5,
        write: Write {
            variable,
            at: Some(at),
            is_first,
        },
        name: Some(name.to_owned()),
        ty: None,
    };
    let unit = |blocks: Vec<Block>, written: Vec<Given>| {
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        ir.code.blocks[0].stmts = blocks[0].stmts.clone();
        ir.code.blocks.extend(blocks.into_iter().skip(1));
        ir.code.variable_registers.insert(variable, 0);
        let symbols = Symbols {
            written,
            ..Symbols::default()
        };
        let symbols = FunctionSymbols::new(&symbols);
        render_owned(ir, &[], &symbols, &[], None).unwrap()
    };
    let apart = || {
        let mut stmts = vec![assign(1, 7), store(0x2000), assign(2, 9), store(0x2008)];
        stmts.push(Stmt::ret(Expr::number(0)));
        vec![Block {
            start: 0x1000,
            stmts,
        }]
    };
    let named = unit(
        apart(),
        vec![given(1, true, "one"), given(2, false, "other")],
    );
    let code = named.code();
    assert!(
        code.contains("one = 7;") && code.contains("other = 9;"),
        "{code}"
    );
    assert_eq!((named.conflict, named.unprinted), (None, Vec::new()));

    let missing = given(3, false, "third");
    assert_eq!(unit(apart(), vec![missing]).unprinted, [5]);

    // Both write the variable of a loop.
    let next = Expr::bin(BinOp::Add, Expr::reg(variable, 64), Expr::number(3));
    let next = Stmt::assign(RegRef::new(variable, 64), next);
    let (counter, end) = (Expr::reg(variable, 64), Expr::reg(7, 64));
    let again = Stmt::branch_if(Cond::Ne, 64, counter, end, 0x1004);
    let blocks = [
        (0x1000, vec![assign(1, 7)]),
        (
            0x1004,
            vec![
                store(0x2000),
                Stmt {
                    at: Some(2),
                    ..next
                },
                again,
            ],
        ),
        (0x1010, vec![Stmt::ret(Expr::reg(variable, 64))]),
    ];
    let looped = |written| {
        let blocks = blocks.iter().map(|(start, stmts)| Block {
            start: *start,
            stmts: stmts.clone(),
        });
        unit(blocks.collect(), written)
    };
    let code = looped(vec![given(2, false, "count")]).code();
    assert!(
        code.contains("count = 7;") && code.contains("return count;"),
        "{code}"
    );
    let named = looped(vec![given(1, true, "one"), given(2, false, "other")]);
    assert_eq!(named.conflict, Some(("one".to_owned(), "other".to_owned())));
}

#[test]
fn a_type_for_a_variable_that_is_not_printed_changes_nothing() {
    let variable = VARIABLE_BASE;
    let result = vlk_ir::ir::CallOutput {
        register: 0,
        dest: RegRef::new(variable, 64),
    };
    let call = Stmt {
        at: Some(4),
        kind: StmtKind::Call(Box::new(Call {
            outputs: vec![result],
            ..Call::to(0x2000, vlk_types::types::Convention::SysV).with_args(Vec::new())
        })),
    };
    let stmts = vec![call, Stmt::ret(Expr::reg(variable, 64))];
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.code.variable_registers.insert(variable, 0);
    let plain = render(&ir, &[], &Symbols::default(), &[]);
    assert!(plain.contains("return sub_2000();"), "{plain}");
    let write = Write {
        variable,
        at: Some(4),
        is_first: true,
    };
    let symbols = Symbols {
        written: vec![Given {
            number: 5,
            write,
            name: None,
            ty: Some(CType::pointer_to(CType::Named("char".to_owned()))),
        }],
        ..Symbols::default()
    };
    let unit = render_owned(ir, &[], &FunctionSymbols::new(&symbols), &[], None).unwrap();
    assert_eq!((unit.code(), &*unit.unprinted), (plain, &[5][..]));
}

#[test]
fn constant_table_names_only_rename_global_memory_accesses() {
    let symbols = Symbols {
        constant_names: FxHashMap::from_iter([(0x1000, "aes_sbox".to_owned())]),
        ..Symbols::default()
    };
    let number = FunctionIr::single_block(Isa::AArch64, vec![Stmt::ret(Expr::number(0x1000))]);
    assert_eq!(
        render(&number, &[], &symbols, &[(0x1000, 256)]),
        render(&number, &[], &Symbols::default(), &[(0x1000, 256)])
    );
    let access =
        FunctionIr::single_block(Isa::AArch64, vec![Stmt::ret(load(Expr::number(0x1000), 1))]);
    let original = render(&access, &[], &Symbols::default(), &[(0x1000, 256)]);
    let named = render(&access, &[], &symbols, &[(0x1000, 256)]);
    assert!(named.contains("aes_sbox"), "{named}");
    assert_eq!(named.replace("aes_sbox", "g_1000"), original);
}

#[test]
fn a_table_is_indexed_through_the_masks_of_a_32_bit_address() {
    let word = |value| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
    let index = word(Expr::bin(BinOp::Shl, Expr::reg(0, 32), Expr::number(2)));
    let address = word(Expr::bin(BinOp::Add, index, Expr::address(0x1000)));
    let mut ir = FunctionIr::single_block(Isa::Arm32, vec![Stmt::ret(load(address, 4))]);
    ir.declaration.params = vec![vlk_types::types::Param::new(0, "a0", CType::U32)];
    let code = render(&ir, &[], &Symbols::default(), &[(0x1000, 256)]);
    assert!(code.contains("g_1000[(int32_t)a0]"), "{code}");
    let words = CType::Array(Box::new(CType::Named("const unsigned int".to_owned())));
    ir.types.debug_globals = vec![(0x1000, words, 256)];
    let symbols = Symbols {
        data: FxHashMap::from_iter([(0x1000, "words".to_owned())]),
        ..Symbols::default()
    };
    let code = render(&ir, &[], &symbols, &[(0x1000, 256)]);
    assert!(code.contains("words[(int32_t)a0]"), "{code}");
}

#[test]
fn imported_pointer_addends_do_not_become_calls_to_the_unadjusted_symbol() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::from(Call {
                through: Some(load(Expr::number(0x1000), 8)),
                args: Some(Vec::new()),
                ..Call::new(
                    vlk_types::types::CallKind::Invoke,
                    vlk_types::types::Convention::SysV,
                )
            }),
            Stmt::ret(Expr::number(0)),
        ],
    );
    ir.declaration.ret_type = CType::Void;
    let symbols = Symbols {
        import_slots: FxHashMap::from_iter([(0x1000, "imported_function".to_owned())]),
        import_addends: FxHashMap::from_iter([(0x1000, 4)]),
        ..Symbols::default()
    };
    let code = render(&ir, &[], &symbols, &[(0x1000, 8)]);
    assert!(!code.contains("    imported_function();"), "{code}");
    assert!(code.contains("(*)())"), "{code}");
    assert!(code.contains("byte addend 4"), "{code}");
}

#[test]
fn walked_frame_object_offsets_cover_every_address_into_the_object() {
    for isa in [Isa::I386, Isa::X86_64, Isa::AArch64, Isa::Arm32] {
        let sp = vlk_arch::arch::stack_pointer(isa);
        let address =
            |slot: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(slot as u64));
        let pointer = VARIABLE_BASE;
        let mut ir = FunctionIr::single_block(
            isa,
            vec![
                Stmt::store(address(-80), Expr::number(7), 8),
                assign(pointer, address(-32)),
                assign(
                    pointer + 1,
                    Expr::bin(BinOp::Sub, Expr::reg(pointer, 64), Expr::number(48)),
                ),
                assign(pointer + 2, address(16)),
                Stmt::ret(load(address(-80), 8)),
            ],
        );
        ir.frame.bottom = -64;
        let frames = super::displacements(&ir);
        let locals = super::stack_locals(&ir, &frames, &Default::default(), &Default::default());
        assert_eq!(locals.declarations.len(), 1);
        let local = &locals.declarations[0];
        assert_eq!((local.slot, local.size), (-80, 96));
    }
}

#[test]
fn a_cast_to_long_before_one_to_double_names_no_long_double() {
    let check =
        |code| super::function::long_double_check(vlk_base::target::Isa::X86_64, None, code);
    assert!(check("long double x = y;").is_some());
    assert_eq!(check("return (long)(double)x;"), None);
    assert_eq!(check("/* long */ double x;"), None);
}

#[test]
fn a_long_double_of_the_target_is_asked_of_the_compiler() {
    use vlk_base::target::{Isa, LongDouble};
    for (isa, format, digits) in [
        (Isa::RiscV64, LongDouble::Quad, "__LDBL_MANT_DIG__ != 113"),
        (Isa::PowerPc64, LongDouble::Pair, "__LDBL_MANT_DIG__ != 106"),
    ] {
        let check = |code| {
            super::function::long_double_check(isa, Some(format), code)
                .is_some_and(|check| check.contains(digits))
        };
        assert!(check("sinl(x);"));
        assert!(check("long double x = y;"));
        assert!(!check("return sin(x);"));
        assert!(!check("_Float128 x = y;"));
    }
}

#[test]
fn indexed_mentions_preserve_word_boundaries_and_code_context() {
    for text in [
        "",
        "abc abc_ abc1 1abc",
        "πabc雪 _abc abc_",
        "/* abc */ \"abc\" 'abc' // abc\n",
        "p-> /* comment */ abc + q. abc; abc()",
        "/* unterminated abc",
        "\"unterminated abc",
        "aaaaa a-a-a πππ 雪abc雪\n\0abc",
    ] {
        let words = super::variables::Mentions::new(text);
        let code: rustc_hash::FxHashSet<&str> = super::function::code_names(text).collect();
        for name in [
            "", "abc", "abc_", "abc1", "1abc", "_abc", "π", "abc雪", "p->", "abc()", "aaa", "a-a",
            "ππ", "\0abc", "雪",
        ] {
            let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
            let expected = text.match_indices(name).any(|(at, _)| {
                !text[..at].chars().next_back().is_some_and(word)
                    && !text[at + name.len()..].chars().next().is_some_and(word)
            });
            let search = super::variables::WordSearch::new(name);
            assert_eq!(search.contains(text), expected, "{text:?} {name:?}");
            assert_eq!(
                words.contains(name),
                super::variables::mentions(text, name),
                "{text:?} {name:?}"
            );
            assert_eq!(
                code.contains(name),
                super::code_mentions(text, name),
                "{text:?} {name:?}"
            );
        }
    }
    assert_eq!(vlk_types::types::sanitize("name::π雪.1"), "name_____1");
}

#[test]
fn runtime_type_names_cannot_start_a_c_identifier_with_a_digit() {
    let mut program = vlk_program::program::Program::new(
        vlk_analysis::lift::load(
            &std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
                .join("tests/fixtures/cpp/rtti.stripped.elf"),
        )
        .unwrap(),
    );
    let root = program
        .image()
        .classes()
        .iter()
        .find(|class| class.name == "Root")
        .unwrap();
    let name = vlk_loader::loader::classes::word(program.image(), root.type_info + 8, 8).unwrap();
    let table = root.vtables[0].address;
    let offset = program.image().virtual_offset(name).unwrap() as usize;
    program.image_mut().bytes[offset..offset + 3].copy_from_slice(b"11\0");
    program.image_mut().classes = Default::default();
    let symbols = super::callee_names(&program);
    assert!(
        symbols
            .data
            .get(&table)
            .is_none_or(|name| name == "data_1_vtable_0")
    );
}

/// The analysed body of the function named `name`, or a C++ function of that name with
/// any parameters, in `tests/fixtures/{fixture}`.
/// `ir` with the table its indirect call reads the target from loaded on its own, as
/// where something kept the analysis from joining the two.
pub(super) fn with_table_loaded_apart(mut ir: FunctionIr) -> FunctionIr {
    fn take(value: &mut Expr, register: Expr) -> Option<Expr> {
        match value {
            Expr::Load { .. } => Some(std::mem::replace(value, register)),
            Expr::Bin { lhs, .. } => take(lhs, register),
            _ => None,
        }
    }
    let table = RegRef::new(VARIABLE_BASE + 100, 64);
    let stmts = &mut ir.code.blocks[0].stmts;
    let (position, load) = stmts
        .iter_mut()
        .enumerate()
        .find_map(|(position, stmt)| match stmt.call_mut() {
            Some(Call {
                through: Some(Expr::Load { addr, .. }),
                ..
            }) => Some((position, take(addr, Expr::reg(table.index, 64))?)),
            _ => None,
        })
        .expect("a call through a table");
    stmts.insert(position, Stmt::assign(table, load));
    ir
}

pub(super) fn fixture_function(
    fixture: &str,
    name: &str,
) -> (vlk_program::program::Program, FunctionIr) {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/fixtures"))
        .join(fixture);
    let program = vlk_program::program::Program::new(vlk_analysis::lift::load(&path).unwrap());
    let function = program
        .image()
        .functions
        .values()
        .find(|function| {
            function.name.iter().chain(&function.aliases).any(|each| {
                each == name
                    || each
                        .strip_prefix(name)
                        .is_some_and(|rest| rest.starts_with('('))
            })
        })
        .unwrap_or_else(|| panic!("{fixture} has no {name}"))
        .clone();
    let ir = vlk_analysis::analysis::analyze(&program, &function, None)
        .unwrap()
        .ir;
    (program, ir)
}

mod analysed {
    use super::*;
    use vlk_analysis::analysis::analyze;
    use vlk_eval::eval::hash;
    use vlk_loader::loader::{Function, Image};

    /// Random bytes may decode to anything; analysis and rendering must still finish.
    #[test]
    fn random_code_never_panics() {
        for isa in [
            Isa::AArch64,
            Isa::X86_64,
            Isa::Arm32,
            Isa::RiscV64,
            Isa::Mips32,
        ] {
            for seed in 0..300u64 {
                let len = 4 + (hash(seed, 0) % 508) as usize;
                let code: Vec<u8> = (0..len as u64)
                    .map(|offset| hash(seed, offset + 1) as u8)
                    .collect();
                let function = Function {
                    addr: 0,
                    size: Some(len as u64),
                    size_estimated: false,
                    name: None,
                    aliases: Vec::new(),
                    library: None,
                    sources: Vec::new(),
                };
                let program = vlk_program::program::Program::new(Image::from_code(isa, 0, code));
                if let Ok(analysis) = analyze(&program, &function, None) {
                    let _ = super::render(
                        &analysis.ir,
                        &analysis.references,
                        &super::Symbols::default(),
                        &[],
                    );
                }
            }
        }
    }
}

#[test]
fn atomics_take_a_pointer_to_their_type_as_it_is_spelled() {
    use vlk_ir::ir::{AtomicOp, MachineInstruction, Ordering};
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::machine(
                MachineInstruction::Atomic {
                    op: AtomicOp::Add,
                    width: 4,
                    ordering: Ordering::SeqCst,
                },
                vec![Expr::reg(7, 64), Expr::number(1)],
                vec![RegRef::new(0, 32)],
            ),
            Stmt::ret(Expr::reg(0, 32)),
        ],
    );
    ir.declaration.ret_type = CType::int(4, false);
    ir.declaration.params = vec![Param::new(
        7,
        "count",
        CType::pointer_to(CType::Named("uint32_t".into())),
    )];
    let code = rendered(&ir);
    assert!(
        code.contains("__atomic_fetch_add(count, 0x1, __ATOMIC_SEQ_CST)"),
        "{code}"
    );
}

/// The datum an atomic operation works on is declared with the width of the operation.
#[test]
fn atomics_name_data_as_loads_do() {
    use vlk_ir::ir::{AtomicOp, MachineInstruction, Ordering};
    let load = |op| {
        Stmt::machine(
            MachineInstruction::Atomic {
                op,
                width: 4,
                ordering: Ordering::SeqCst,
            },
            vec![Expr::address(0x1000), Expr::number(1)],
            vec![RegRef::new(0, 32)],
        )
    };
    for (op, call) in [
        (AtomicOp::Add, "__atomic_fetch_add(&g_1000, 0x1,"),
        (AtomicOp::MaxUnsigned, "__atomic_fetch_max(&g_1000, 0x1,"),
        (AtomicOp::Max, "__atomic_fetch_max((int32_t *)&g_1000, 0x1,"),
    ] {
        let ir = FunctionIr::single_block(Isa::X86_64, vec![load(op), Stmt::ret(Expr::reg(0, 32))]);
        let code = render(&ir, &[], &Symbols::default(), &[(0x1000, 8)]);
        assert!(code.contains(call), "{call}: {code}");
        if op != AtomicOp::Max {
            assert!(code.contains("extern uint32_t g_1000;"), "{code}");
        }
    }
}

#[test]
fn the_exception_a_landing_pad_receives_is_a_pointer() {
    let stmts = vec![
        Stmt::assign(
            RegRef::new(VARIABLE_BASE, 64),
            Expr::load(Expr::reg(vlk_ir::ir::EXCEPTION, 64), 8),
        ),
        Stmt::ret(Expr::reg(VARIABLE_BASE, 64)),
    ];
    let code = rendered(&FunctionIr::single_block(Isa::X86_64, stmts));
    assert!(code.contains("void *vlk_exception_value(void);"), "{code}");
    assert!(
        code.contains("*(uint64_t *)vlk_exception_value()"),
        "{code}"
    );
}

/// An address that is converted says nothing of the type of what is there.
#[test]
fn the_address_of_data_is_converted_from_the_type_it_is_declared_with() {
    let ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::store(Expr::address(0x1000), Expr::address(0x1000), 8),
            Stmt::ret(Expr::number(0)),
        ],
    );
    let code = render(&ir, &[], &Symbols::default(), &[(0x1000, 8)]);
    assert!(code.contains("extern uint64_t g_1000;"), "{code}");
    assert!(code.contains("g_1000 = (uintptr_t)&g_1000;"), "{code}");
}

/// An atomic operation names the local at its address, whose store of a constant stays for
/// it, and so does an address with a tag in its low bits.
#[test]
fn atomics_name_the_local_they_access() {
    use vlk_ir::ir::{AtomicOp, MachineInstruction, Ordering};
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(offset as u64));
    let atomic = |op, width, inputs, output| {
        Stmt::machine(
            MachineInstruction::Atomic {
                op,
                width,
                ordering: Ordering::SeqCst,
            },
            inputs,
            vec![RegRef::new(VARIABLE_BASE + output, width * 8)],
        )
    };
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::store(slot(-8), Expr::number(5), 1),
            atomic(AtomicOp::Load, 1, vec![slot(-8)], 0),
            Stmt::store(slot(-24), Expr::reg(6, 64), 8),
            atomic(
                AtomicOp::Exchange,
                8,
                vec![
                    Expr::reg(7, 64),
                    Expr::bin(BinOp::Or, slot(-24), Expr::reg(2, 64)),
                ],
                1,
            ),
            Stmt::ret(Expr::reg(VARIABLE_BASE, 8)),
        ],
    );
    ir.declaration.params = [(7, "queue"), (6, "value"), (2, "tag")]
        .into_iter()
        .map(|(index, name)| Param::new(index, name, CType::U64))
        .collect();
    let code = rendered(&ir);
    assert!(!code.contains("rsp"), "{code}");
    assert!(code.contains(" = 5;"), "{code}");
    assert!(code.contains("__atomic_load_n(&local_"), "{code}");
}

#[test]
fn masked_accesses_call_functions_the_output_defines() {
    use vlk_ir::ir::MachineInstruction::{LoadLanes, StoreLanes};
    let output = |index| RegRef::new(index, 64);
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::machine(
                LoadLanes { lanes: 4, bits: 32 },
                vec![Expr::reg(7, 64), Expr::reg(6, 64)],
                vec![output(0), output(1)],
            ),
            Stmt::machine(
                StoreLanes { lanes: 4, bits: 32 },
                vec![
                    Expr::reg(7, 64),
                    Expr::reg(6, 64),
                    Expr::reg(1, 64),
                    Expr::reg(0, 64),
                ],
                Vec::new(),
            ),
            Stmt::ret(Expr::reg(0, 64)),
        ],
    );
    ir.declaration.params = [(7, "to"), (6, "mask")]
        .map(|(index, name)| Param::new(index, name, CType::int(8, false)))
        .to_vec();
    let code = rendered(&ir);
    for name in ["vlk_load_lanes_4x32", "vlk_store_lanes_4x32"] {
        assert_eq!(
            code.matches(&format!("static inline void {name}(")).count(),
            1,
            "{code}"
        );
        assert_eq!(code.matches(&format!("{name}(")).count(), 2, "{code}");
    }
}

#[test]
fn stores_through_a_wrapping_signed_sum_keep_no_cast_to_its_sign() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::store(
                Expr::bin(
                    BinOp::Add,
                    Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::reg(6, 64)),
                    Expr::number(8),
                ),
                Expr::number(6),
                8,
            ),
            Stmt::ret(Expr::number(0)),
        ],
    );
    ir.declaration.ret_type = CType::Void;
    ir.declaration.params = [(7, "base"), (6, "offset")]
        .into_iter()
        .map(|(index, name)| Param::new(index, name, CType::int(8, true)))
        .collect();
    let code = rendered(&ir);
    assert!(
        code.contains("*(uint64_t *)((uint64_t)base + offset + 0x8) = 6;"),
        "{code}"
    );
}

#[test]
fn an_index_far_into_a_frame_object_stays_in_the_object() {
    let sp = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::number(offset as u64));
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt::store(sp(-0x20), Expr::number(0), 8),
            Stmt::store(sp(-0x18), Expr::number(0), 8),
            Stmt::store(sp(-0x10), Expr::number(0), 8),
            assign(VARIABLE_BASE, sp(-0x20)),
            Stmt::store(
                Expr::bin(BinOp::Add, Expr::reg(VARIABLE_BASE, 64), Expr::reg(1, 64)),
                Expr::number(1),
                1,
            ),
            Stmt::ret(load(
                Expr::bin(BinOp::Add, sp(-0x20 + 20), Expr::reg(0, 64)),
                1,
            )),
        ],
    );
    ir.declaration.params = (0..2)
        .map(|index| Param::new(index, format!("a{index}"), CType::U64))
        .collect();
    let text = rendered(&ir);
    assert!(text.contains("local_0 + 0x14"), "{text}");
    assert!(!text.contains("local_1"), "{text}");
}

#[test]
fn a_frame_address_kept_in_memory_reaches_up_to_the_next_object() {
    let text = render_kept_frame_address(false);
    assert!(text.contains(" = 0;\n"), "{text}");
}

#[test]
fn a_frame_address_kept_in_memory_and_reloaded_into_a_register_reaches_up_to_the_next_object() {
    let text = render_kept_frame_address(true);
    assert!(text.contains(" = 0;\n"), "{text}");
}

/// A buffer whose address is spilled to a frame slot, filled by a sized copy,
/// ended by a NUL store past the copy, and passed from the slot to a call that
/// reads up to the NUL.
fn render_kept_frame_address(through_register: bool) -> String {
    let sp = || Expr::reg(31, 64);
    let at = |offset: i64| Expr::unfolded(BinOp::Add, sp(), Expr::number(offset as u64));
    let call = |target, args| {
        Stmt::from(Call {
            target: Some(target),
            args: Some(args),
            outputs: vlk_ir::ir::fallback_call_outputs(
                vlk_types::types::Convention::Aapcs64,
                Isa::AArch64,
                None,
            ),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        })
    };
    let store = |value, offset, width| Stmt::store(at(offset), value, width);
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(at(-0x1d), -0x38, 8),
            call(0x100, vec![at(-0x1d), Expr::reg(0, 64), Expr::number(4)]),
            Stmt::assign(vlk_ir::ir::RegRef::new(9, 64), load(at(-0x38), 8)),
            store(Expr::number(0), -0x19, 1),
            call(
                0x200,
                vec![
                    if through_register {
                        Expr::reg(9, 64)
                    } else {
                        load(at(-0x38), 8)
                    },
                    Expr::number(0x2000),
                ],
            ),
            Stmt::ret(Expr::reg(0, 32)),
        ],
    );
    ir.declaration.params = vec![Param::new(0, "s", CType::U64)];
    let symbols = Symbols {
        functions: FxHashMap::from_iter([
            (0x100, "memcpy".to_owned()),
            (0x200, "strcmp".to_owned()),
        ]),
        ..Symbols::default()
    };
    render(&ir, &[], &symbols, &[])
}

/// A System V function of one named int that sets up its list at
/// `[sp-0x20]` and returns the next argument, read as `arg` says, as the
/// type that read gives.
fn variadic_ir(arg: vlk_ir::ir::va_list::Arg) -> FunctionIr {
    use vlk_ir::ir::MachineInstruction;
    use vlk_ir::ir::va_list::{Layout, Start};
    let list = Expr::bin(
        BinOp::Add,
        Expr::reg(4, 64),
        Expr::number((-0x20i64) as u64),
    );
    let result = RegRef::new(VARIABLE_BASE + 9, arg.width * 8);
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::machine(
                MachineInstruction::VaStart(Start {
                    layout: Layout::SysV,
                    named: 1,
                    named_floats: 0,
                    first: 6,
                    floats: 0,
                    guarded: false,
                    again: false,
                }),
                vec![
                    list.clone(),
                    Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(8)),
                    Expr::bin(
                        BinOp::Add,
                        Expr::reg(4, 64),
                        Expr::number((-0xd0i64) as u64),
                    ),
                ],
                Vec::new(),
            ),
            Stmt::machine(MachineInstruction::VaArg(arg), vec![list], vec![result]),
            Stmt::ret(Expr::reg(result.index, result.width)),
        ],
    );
    ir.declaration.variadic = true;
    if !arg.float {
        ir.declaration.ret_type = CType::int(4, arg.signed);
    }
    ir.declaration.params = vec![Param::new(7, "count", CType::I32)];
    ir
}

#[test]
fn va_start_and_va_arg_print_as_the_macros_on_the_named_list() {
    use vlk_ir::ir::va_list::{Arg, Layout};
    let text = rendered(&variadic_ir(Arg {
        layout: Layout::SysV,
        float: false,
        width: 4,
        signed: true,
    }));
    assert!(
        text.contains("va_list varargs;\n    va_start(varargs, count);\n"),
        "{text}"
    );
    assert!(text.contains("va_arg(varargs, int)"), "{text}");
    let text = rendered(&variadic_ir(Arg {
        layout: Layout::SysV,
        float: true,
        width: 8,
        signed: false,
    }));
    assert!(text.contains("va_arg(varargs, double)"), "{text}");
    let text = rendered(&variadic_ir(Arg {
        layout: Layout::SysV,
        float: false,
        width: 4,
        signed: false,
    }));
    assert!(text.contains("va_arg(varargs, unsigned int)"), "{text}");
}

#[test]
fn each_list_prints_under_a_name_of_its_own() {
    use vlk_ir::ir::MachineInstruction;
    use vlk_ir::ir::va_list::{Arg, Layout};
    let mut ir = variadic_ir(Arg {
        layout: Layout::SysV,
        float: false,
        width: 4,
        signed: true,
    });
    let at = |by: i64| Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(by as u64));
    let list = |instruction, inputs| Stmt::machine(instruction, inputs, Vec::new());
    let stmts = &mut ir.code.blocks[0].stmts;
    let StmtKind::Machine { inputs, .. } = &mut stmts[1].kind else {
        panic!("an argument is read");
    };
    inputs[0] = at(-0x40);
    let copy = list(
        MachineInstruction::VaCopy(Layout::SysV),
        vec![at(-0x40), at(-0x20)],
    );
    stmts.insert(1, copy);
    let text = rendered(&ir);
    for part in [
        "va_list varargs;\n    va_list varargs_2;\n    va_start(varargs, count);\n",
        "va_copy(varargs_2, varargs);",
        "va_arg(varargs_2, int)",
        "va_end(varargs_2); va_end(varargs);",
    ] {
        assert!(text.contains(part), "{text}");
    }
    let end = list(MachineInstruction::VaEnd(Layout::SysV), vec![at(-0x40)]);
    ir.code.blocks[0].stmts.insert(3, end);
    let text = rendered(&ir);
    assert_eq!(text.matches("va_end(varargs_2);").count(), 1, "{text}");
}

#[test]
fn va_start_names_the_last_parameter_where_that_is_on_the_stack() {
    use vlk_ir::ir::va_list::{Arg, Layout};
    let mut ir = variadic_ir(Arg {
        layout: Layout::SysV,
        float: false,
        width: 4,
        signed: true,
    });
    ir.declaration.stack_params = vec![vlk_types::types::StackParam {
        offset: 8,
        size: 8,
        name: "format".to_owned(),
        ty: CType::U64,
        position: 1,
    }];
    let text = rendered(&ir);
    assert!(text.contains("va_start(varargs, format);"), "{text}");
}

/// The text of the second read is that of the first, which it does not use.
#[test]
fn two_arguments_of_one_type_read_in_a_row_are_both_printed() {
    use vlk_ir::ir::va_list::{Arg, Layout};
    let mut ir = variadic_ir(Arg {
        layout: Layout::SysV,
        float: false,
        width: 4,
        signed: true,
    });
    let first = ir.code.blocks[0].stmts[1].clone();
    let StmtKind::Machine { outputs, .. } = &mut ir.code.blocks[0].stmts[1].kind else {
        unreachable!("the statement is a read");
    };
    let read = outputs[0];
    let other = RegRef {
        index: read.index + 1,
        ..read
    };
    outputs[0] = other;
    ir.code.blocks[0].stmts.insert(2, first);
    let Some(Stmt {
        kind: StmtKind::Ret { value, .. },
        ..
    }) = ir.code.blocks[0].stmts.last_mut()
    else {
        unreachable!("the last statement returns");
    };
    *value = Expr::bin(
        BinOp::Sub,
        Expr::reg(other.index, other.width),
        Expr::reg(read.index, read.width),
    );
    let text = rendered(&ir);
    assert_eq!(text.matches("va_arg(varargs, int)").count(), 2, "{text}");
}

/// A float that arrives as bits in an integer parameter is read through
/// its bits wherever an operation takes it as a float, in either arm of a
/// select too, never converted as a number.
#[test]
fn an_integer_parameter_read_as_a_float_is_reinterpreted() {
    let double = |op: fn(Precision) -> Operation, args| Expr::Apply {
        op: op(Precision::Double),
        args,
    };
    let scaled = double(
        Operation::FloatMul,
        Box::new([Expr::reg(0, 64), Expr::number(3.0f64.to_bits())]),
    );
    let chosen = Expr::choice(
        vlk_ir::ir::Cond::Eq,
        Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::number(0xff)),
        Expr::number(1),
        Expr::reg(0, 64),
        scaled,
    );
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![Stmt::ret(double(
            Operation::FloatMul,
            Box::new([chosen, Expr::reg(0, 64)]),
        ))],
    );
    ir.declaration.params = vec![
        Param::new(0, "a0", CType::I64),
        Param::new(1, "a1", CType::I32),
    ];
    ir.declaration.ret_type = CType::Named("double".to_owned());
    let text = rendered(&ir);
    let bits = "((union { uint64_t bits; double value; }){ .bits = a0 }).value";
    assert!(
        text.contains(&format!(
            "return ((a1 & 0xff) == 1 ? {bits} : {bits} * 3.0) * {bits};"
        )),
        "{text}"
    );
}

/// A vector operation gives C the bits of its result as an integer, which a
/// variable of a float type takes as bits, never converted as a number.
#[test]
fn a_vector_result_assigned_to_a_float_variable_is_reinterpreted() {
    let variable = vlk_ir::ir::TEMP_BASE;
    let lanes = Expr::apply(
        Operation::Lanes(vlk_ir::ir::LaneOp::Sub, 32),
        vec![Expr::number(0x1f00_0000_1f00), Expr::reg(0, 64)],
    );
    let assign = |value: Expr| Stmt::assign(RegRef::new(variable, 64), value);
    let double = |value: Expr| Expr::Apply {
        op: Operation::FloatAdd(Precision::Double),
        args: Box::new([value, Expr::number(1.0f64.to_bits())]),
    };
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            assign(lanes),
            Stmt::store(Expr::reg(1, 64), double(Expr::reg(variable, 64)), 8),
            Stmt::ret(double(Expr::reg(variable, 64))),
        ],
    );
    ir.declaration.params = [0, 1]
        .map(|index| Param::new(index, format!("a{index}"), CType::I64))
        .into();
    ir.declaration.ret_type = CType::Named("double".to_owned());
    ir.types
        .value_types
        .insert(variable, CType::Named("double".to_owned()));
    let text = rendered(&ir);
    let line = text
        .lines()
        .find(|line| line.contains("vlk_sub_lanes32(0x1f0000001f00"))
        .unwrap_or_else(|| panic!("{text}"));
    assert!(line.contains(".bits = vlk_sub_lanes32("), "{text}");
}

#[test]
fn a_call_given_the_address_of_its_result_says_so() {
    let call = Stmt {
        at: Some(0),
        kind: StmtKind::Call(Box::new(Call {
            target: Some(0x2000),
            args: Some(vec![Expr::number(1), Expr::number(0x5000)]),
            floats_named: true,
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        })),
    };
    let ret = Stmt {
        at: Some(4),
        kind: StmtKind::Ret {
            instruction: None,
            value: Expr::number(0),
        },
    };
    let mut ir = FunctionIr::single_block(Isa::AArch64, vec![call, ret]);
    let comment = "/* last argument: result address */";
    assert!(!rendered(&ir).contains(comment));
    ir.callee_mut(0x2000).result_address = true;
    let code = rendered(&ir);
    let line = code.lines().find(|line| line.contains(comment)).unwrap();
    assert!(line.contains("0x5000)"), "{code}");
    // One returned by value is no argument.
    ir.callee_mut(0x2000).composite = Some(vlk_types::types::DeclaredSignature {
        ret: CType::Named("struct pair".to_owned()),
        params: Vec::new(),
        variadic: false,
        abi: Err(vlk_types::types::AbiIssue::UnknownLayout),
    });
    assert!(!rendered(&ir).contains(comment));
}

#[test]
fn a_variadic_call_given_the_address_of_its_result_names_it_before_further_arguments() {
    let call = Stmt {
        at: Some(0),
        kind: StmtKind::Call(Box::new(Call {
            target: Some(0x2000),
            args: Some([1, 7, 8, 0x5000].map(Expr::number).to_vec()),
            floats_named: true,
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        })),
    };
    let ret = Stmt {
        at: Some(4),
        kind: StmtKind::Ret {
            instruction: None,
            value: Expr::number(0),
        },
    };
    let mut ir = FunctionIr::single_block(Isa::AArch64, vec![call, ret]);
    let callee = ir.callee_mut(0x2000);
    callee.named_parameters = Some(vec![CType::U32]);
    callee.result_address = true;
    let code = rendered(&ir);
    assert!(code.contains("(uint32_t, void *, ...);"), "{code}");
    assert!(code.contains("(1, (void *)0x5000, 7, 8)"), "{code}");
}

#[test]
fn a_call_leaves_the_address_of_its_result_only_where_the_abi_says_so() {
    use vlk_types::types::{
        AbiLocation, Convention, DeclaredSignature, Passing, SignatureAbi, ValueAbi,
    };
    for (isa, convention, pointer, returned_pointer) in [
        (Isa::X86_64, Convention::SysV, 7, Some(0)),
        (Isa::AArch64, Convention::Aapcs64, 8, None),
    ] {
        let output = Expr::reg(20, 64);
        let call = Stmt {
            at: Some(0),
            kind: StmtKind::Call(Box::new(Call {
                floats_named: true,
                outputs: vec![vlk_ir::ir::CallOutput {
                    register: 0,
                    dest: RegRef::new(20, 64),
                }],
                ..Call::to(0x2000, convention).with_args(vec![Expr::number(0x5000)])
            })),
        };
        let ret = Stmt {
            at: Some(4),
            kind: StmtKind::Ret {
                instruction: None,
                value: output,
            },
        };
        let mut ir = FunctionIr::single_block(isa, vec![call, ret]);
        ir.callee_mut(0x2000).composite = Some(DeclaredSignature {
            ret: CType::Named("struct bytes".to_owned()),
            params: Vec::new(),
            variadic: false,
            abi: Ok(SignatureAbi {
                convention,
                arguments: Vec::new(),
                result: Some(ValueAbi {
                    aggregate: true,
                    size: 24,
                    alignment: 8,
                    defined_bits: vec![(0, 192)],
                    passing: Passing::Indirect {
                        pointer: AbiLocation::Register(pointer),
                        returned_pointer,
                    },
                }),
            }),
        });
        let code = rendered(&ir);
        assert_eq!(
            code.contains(")call_values;"),
            returned_pointer.is_some(),
            "{code}"
        );
        assert!(code.contains("(struct bytes *)(0x5000)"), "{code}");
    }
}

#[test]
fn a_comment_of_a_call_that_is_not_printed_follows_the_function() {
    let call = Stmt {
        at: Some(0x10),
        kind: StmtKind::Call(Box::new(Call {
            target: Some(0x2000),
            args: Some(vec![Expr::number(1)]),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::SysV,
            )
        })),
    };
    let ir = FunctionIr::single_block(Isa::X86_64, vec![call, Stmt::ret(Expr::number(0))]);
    let symbols = Symbols::default();
    let mut symbols = FunctionSymbols::new(&symbols);
    symbols.call_comments.insert(0x10, vec!["note".to_owned()]);
    symbols.call_comments.insert(0x20, vec!["note".to_owned()]);
    let code = render_with_symbols(&ir, &[], &symbols, &[], None)
        .unwrap()
        .code();
    let lines: Vec<&str> = code
        .lines()
        .filter(|line| line.contains("/* note */"))
        .collect();
    let [printed, following] = lines.as_slice() else {
        panic!("{code}");
    };
    assert!(printed.contains("sub_2000("), "{code}");
    assert_eq!(*following, "/* note */");
    assert!(code.ends_with("}\n/* note */\n"), "{code}");
}

#[test]
fn a_datum_named_like_the_stack_pointer_is_not_hidden_by_it() {
    let mut symbols = Symbols::default();
    symbols.data.insert(0x1000, "rsp".to_owned());
    let datum = Expr::load(Expr::number(0x1000), 8);
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::ret(Expr::bin(BinOp::Xor, datum, Expr::reg(4, 64)))],
    );
    ir.declaration.ret_type = CType::U64;
    let code = render(&ir, &[], &symbols, &[(0x1000, 8)]);
    assert!(
        code.contains("uint64_t rsp = vlk_entry_stack_pointer();"),
        "{code}"
    );
    assert!(code.contains("return rsp_1000 ^ rsp;"), "{code}");
}

#[test]
fn the_stack_pointer_gives_way_to_a_parameter_with_its_name() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::ret(Expr::bin(
            BinOp::Xor,
            Expr::reg(7, 64),
            Expr::reg(4, 64),
        ))],
    );
    ir.declaration.ret_type = CType::U64;
    ir.declaration.params = vec![Param::new(7, "rsp", CType::U64)];
    let code = rendered(&ir);
    assert!(
        code.contains("uint64_t rsp_2 = vlk_entry_stack_pointer();"),
        "{code}"
    );
    assert!(code.contains("return rsp ^ rsp_2;"), "{code}");
}

/// `*rdi = &a - a + 0x400; return rsi - &a` with `a` at `rsp - 32`.
#[test]
fn the_address_of_a_local_in_arithmetic_names_the_local() {
    let sum = |left, by: i64| Expr::bin(BinOp::Add, left, Expr::number(by as u64));
    let local = || sum(Expr::reg(4, 64), -32);
    let less = Expr::bin(BinOp::Sub, local(), Expr::load(local(), 8));
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::store(local(), Expr::reg(6, 64), 8),
            Stmt::store(Expr::reg(7, 64), sum(less, 0x400), 8),
            Stmt::ret(Expr::bin(BinOp::Sub, Expr::reg(6, 64), local())),
        ],
    );
    ir.declaration.ret_type = CType::U64;
    let code = rendered(&ir);
    assert!(!code.contains("vlk_entry_stack_pointer"), "{code}");
    assert!(code.contains(" - local_0"), "{code}");
}

#[test]
fn a_value_of_thousands_of_dependent_operations_is_printed() {
    const STEPS: usize = 25_000;
    // mov rax, rdi; then imul rax, rdi and xor rax, rdi in turn; ret
    let mut code = vec![0x48, 0x89, 0xf8];
    for _ in 0..STEPS {
        code.extend([0x48, 0x0f, 0xaf, 0xc7, 0x48, 0x31, 0xf8]);
    }
    code.push(0xc3);
    let function = vlk_loader::loader::Function {
        addr: 0x1000,
        size: Some(code.len() as u64),
        size_estimated: false,
        name: Some("chain".to_owned()),
        aliases: Vec::new(),
        library: None,
        sources: Vec::new(),
    };
    let mut image = vlk_loader::loader::Image::from_code(Isa::X86_64, 0x1000, code);
    image.functions.insert(0x1000, function.clone());
    let program = vlk_program::program::Program::new(image);
    let analysis = vlk_analysis::analysis::analyze(&program, &function, None).unwrap();
    let text = rendered(&analysis.ir);
    assert_eq!(text.matches('^').count(), STEPS);
}

#[test]
fn what_other_objects_define_is_no_part_of_the_datum_before_it() {
    let mut image = vlk_loader::loader::Image::from_code(Isa::X86_64, 0x1000, vec![0xc3]);
    let mut outside = image.sections[0].clone();
    outside.name = ".extern".to_owned();
    (outside.vaddr, outside.size, outside.executable) = (0x2000, 0x200, false);
    image.sections = vec![outside].into();
    image.undefined = 0x2000..0x2200;
    image.data_sizes = [(0x2000, 0xf0), (0x2100, 0xf0)].into();
    assert_eq!(
        crate::render::data_ranges(&image),
        [(0x2000, 0xf0), (0x2100, 0xf0)]
    );
}

fn debug_local(name: &str, slot: i64) -> vlk_types::types::DebugLocal {
    vlk_types::types::DebugLocal {
        name: name.to_owned(),
        ty: CType::U64,
        slot,
        size: 8,
    }
}

/// Stores to a slot of the frame and hands its address to a function.
fn escaping_slot(slot: i64) -> [Stmt; 2] {
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let address = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(slot as u64));
    [
        Stmt::store(address.clone(), Expr::number(1), 8),
        Stmt::from(Call {
            target: Some(0x9000),
            args: Some(vec![address]),
            ..Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::Aapcs64,
            )
        }),
    ]
}

#[test]
fn a_result_object_is_reached_by_the_name_it_is_declared_with() {
    use vlk_types::types::{AbiLocation, Passing, ValueAbi};
    let [store, call] = escaping_slot(-16);
    // The object is given its name only where the function fills it.
    let word = |offset| {
        let address = Expr::bin(BinOp::Add, Expr::reg(8, 64), Expr::number(offset));
        Stmt::store(address, Expr::number(7), 8)
    };
    let mut ir = object_access_ir(vec![
        word(0),
        word(8),
        word(16),
        store,
        call,
        Stmt::ret(Expr::number(0)),
    ]);
    ir.declaration.params.clear();
    ir.frame.debug_locals = vec![debug_local("result", -16)];
    let signature = ir.declaration.signature.as_mut().unwrap();
    signature.params.clear();
    signature.ret = CType::Named("struct bytes".to_owned());
    let abi = signature.abi.as_mut().unwrap();
    abi.arguments.clear();
    abi.result = Some(ValueAbi {
        aggregate: true,
        size: 24,
        alignment: 1,
        defined_bits: vec![(0, 192)],
        passing: Passing::Indirect {
            pointer: AbiLocation::Register(8),
            returned_pointer: None,
        },
    });
    let code = rendered(&ir);
    let (_, declared) = code
        .split_once("    struct bytes ")
        .unwrap_or_else(|| panic!("no result object: {code}"));
    let (name, _) = declared.split_once(" = {0};").expect("an empty object");
    assert_ne!(name, "result", "{code}");
    assert!(code.contains("uint64_t result"), "{code}");
    assert!(code.contains(&format!("&{name}")), "{code}");
}

#[test]
fn a_variable_does_not_take_the_name_of_a_debug_local() {
    let [store, call] = escaping_slot(-16);
    let mut ir = object_access_ir(vec![
        assign(VARIABLE_BASE, load(Expr::number(0x5000), 8)),
        store,
        call,
        Stmt::ret(Expr::reg(VARIABLE_BASE, 64)),
    ]);
    ir.declaration.signature = None;
    ir.declaration.params.clear();
    ir.frame.debug_locals = vec![debug_local("v1", -16)];
    let code = rendered(&ir);
    let declared = code
        .lines()
        .filter(|line| line.starts_with("    uint64_t v1") || line.starts_with("    int64_t v1"))
        .filter(|line| !line.contains("v1_"))
        .count();
    assert_eq!(declared, 1, "{code}");
    assert!(!code.contains("return v1;"), "{code}");
}

#[test]
fn a_value_of_a_case_not_known_is_not_said_never_to_come() {
    for open in [false, true] {
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        ir.code.blocks[0].stmts = vec![Stmt::from(StmtKind::Switch {
            width: 64,
            index: Expr::reg(7, 64),
            cases: (0..5).map(|case| (case, 0x10 + case as u64)).collect(),
            default: None,
            open,
        })];
        ir.code.blocks.extend((0..5).map(|case| vlk_ir::ir::Block {
            start: 0x10 + case,
            stmts: vec![
                Stmt::store(Expr::reg(6, 64), Expr::number(100 + case * case), 8),
                Stmt::ret(Expr::number(case * 7)),
            ],
        }));
        let text = rendered(&ir);
        assert_eq!(text.contains("__builtin_trap();"), open, "{text}");
        assert_eq!(text.contains("__builtin_unreachable();"), !open, "{text}");
    }
}

/// `ldrsh x8, [x0]; udiv x0, x8, x1`, where the halfwords at x0 are declared unsigned.
#[test]
fn a_signed_load_divided_without_a_sign_keeps_the_sign_it_was_read_with() {
    let load = |signed| Expr::Load {
        addr: Box::new(Expr::reg(0, 64)),
        width: 2,
        signed,
    };
    for (signed, dividend) in [(true, "(int16_t)*a0"), (false, "*a0")] {
        for (op, name) in [(BinOp::DivU, "/"), (BinOp::ModU, "%")] {
            let value = Expr::bin(op, load(signed), Expr::reg(1, 64));
            let mut ir = FunctionIr::single_block(Isa::AArch64, vec![Stmt::ret(value)]);
            ir.declaration.ret_type = CType::U64;
            ir.declaration.params = vec![
                Param::new(
                    0,
                    "a0",
                    CType::pointer_to(CType::Named("uint16_t".to_owned())),
                ),
                Param::new(1, "a1", CType::U64),
            ];
            let text = render(&ir, &[], &Symbols::default(), &[]);
            assert!(
                text.contains(&format!("return {dividend} {name} a1;")),
                "{text}"
            );
        }
    }
}

/// A number stays one though a function, a datum or a string is at that address.
#[test]
fn only_a_constant_that_may_be_an_address_is_named() {
    use vlk_ir::ir::Origin;
    let references = [vlk_analysis::analysis::refs::Reference {
        addr: 0x3000,
        section: ".rodata".to_owned(),
        text: Some("text".to_owned()),
        pointer: None,
        guid: None,
    }];
    let symbols = Symbols {
        functions: FxHashMap::from_iter([(0x10, "function".to_owned())]),
        data: FxHashMap::from_iter([(0x2000, "datum".to_owned())]),
        ..Symbols::default()
    };
    for (value, name) in [(0x10, "function"), (0x2000, "datum"), (0x3000, "text")] {
        for origin in [Origin::Number, Origin::Address, Origin::Unknown] {
            let returned = Stmt::ret(Expr::literal(value, origin));
            let mut ir = FunctionIr::single_block(Isa::X86_64, vec![returned]);
            ir.addr = 0x100;
            let code = render(&ir, &references, &symbols, &[(0x2000, 8), (0x3000, 5)]);
            // A comment above the function lists the references it is given.
            let returned = code.lines().find(|line| line.contains("return ")).unwrap();
            assert_eq!(
                returned.contains(name),
                origin != Origin::Number,
                "{value:#x} {origin:?}: {code}"
            );
        }
    }
    // Only what is known to be an address is the function at zero and no null pointer.
    let symbols = Symbols {
        functions: FxHashMap::from_iter([(0, "first".to_owned())]),
        ..Symbols::default()
    };
    for origin in [Origin::Number, Origin::Address, Origin::Unknown] {
        let returned = Stmt::ret(Expr::literal(0, origin));
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![returned]);
        ir.addr = 0x100;
        let code = render(&ir, &[], &symbols, &[]);
        assert_eq!(
            code.contains("first"),
            origin == Origin::Address,
            "{origin:?}: {code}"
        );
    }
}
