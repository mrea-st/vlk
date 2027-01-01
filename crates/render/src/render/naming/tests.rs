use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{FunctionIr, Origin, Stmt};
use vlk_types::types::{CType, Convention, Definition, Member, Param, Structure};

fn address(offset: u64) -> Expr {
    if offset == 0 {
        Expr::reg(7, 64)
    } else {
        Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(offset))
    }
}

fn load(offset: u64, width: u8) -> Expr {
    Expr::load(address(offset), width)
}

fn function(stmts: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.declaration.params = vec![Param::new(
        7,
        "p",
        CType::pointer_to(CType::Named("struct record".to_owned())),
    )];
    ir
}

fn rendered(ir: &FunctionIr) -> String {
    crate::render::render(ir, &[], &crate::render::Symbols::default(), &[])
}

fn store(offset: u64, width: u8, value: u64) -> Stmt {
    Stmt::store(address(offset), Expr::number(value), width)
}

fn ret(value: Expr) -> Stmt {
    Stmt::ret(value)
}

#[test]
fn only_named_fields_are_spelled_as_members() {
    let mut raw = function(vec![store(0, 1, 5), ret(load(0, 1))]);
    raw.types.definitions = vec![Definition {
        name: "struct record".to_owned(),
        members: vec!["uint8_t gap_0x0[0x4];".to_owned()],
        fields: Vec::new(),
        contains: Vec::new(),
        size: 4,
        alignment: None,
        compatible_with: Vec::new(),
    }];
    let mut debug = function(vec![store(4, 1, 5), ret(load(0, 4))]);
    debug.types.definitions = vec![Definition {
        name: "struct record".to_owned(),
        members: vec![
            "uint32_t value;".to_owned(),
            "uint8_t gap_0x4[0x4];".to_owned(),
        ],
        fields: vec!["value".to_owned()],
        contains: Vec::new(),
        size: 8,
        alignment: None,
        compatible_with: Vec::new(),
    }];
    debug.types.members = vec![Member {
        structure: "record".to_owned(),
        offset: 0,
        name: "value".to_owned(),
        ty: CType::U32,
        width: 4,
    }];
    let mut recovered = function(vec![store(8, 8, 5), store(4, 1, 6), ret(load(0, 4))]);
    recovered.types.structures = vec![Structure {
        name: "record".to_owned(),
        fields: vec![(0, CType::U32), (8, CType::U64)],
        size: None,
        elements: Vec::new(),
        names: Default::default(),
    }];
    for (case, ir, present, absent) in [
        (
            "debug storage without fields",
            raw,
            &["*(uint8_t *)p = 5;", "return *(uint8_t *)p;"][..],
            "f_",
        ),
        (
            "a debug field beside storage",
            debug,
            &[
                "struct record { uint32_t value;",
                "return p->value;",
                "*((uint8_t *)p + 0x4) = 5;",
            ],
            "f_",
        ),
        (
            "recovered fields beside storage",
            recovered,
            &[
                "p->f_8 = 5;",
                "return p->f_0;",
                "*((uint8_t *)p + 0x4) = 6;",
            ],
            "f_4",
        ),
    ] {
        let text = rendered(&ir);
        for expected in present {
            assert!(text.contains(expected), "{case}: {expected:?} in {text}");
        }
        assert!(!text.contains(absent), "{case}: {absent:?} in {text}");
    }
}

fn declared_member(stmts: Vec<Stmt>, ty: CType, width: u64, declaration: &str) -> FunctionIr {
    let mut ir = function(stmts);
    ir.types.members = vec![Member {
        structure: "record".to_owned(),
        offset: 0,
        name: "value".to_owned(),
        ty,
        width,
    }];
    ir.types.definitions = vec![Definition {
        name: "struct record".to_owned(),
        members: vec![declaration.to_owned()],
        fields: vec!["value".to_owned()],
        contains: Vec::new(),
        size: 0,
        alignment: None,
        compatible_with: Vec::new(),
    }];
    ir
}

#[test]
fn a_structure_as_wide_as_its_one_member_is_read_by_the_member() {
    let element = Expr::load(
        Expr::bin(
            BinOp::Add,
            Expr::reg(7, 64),
            Expr::bin(BinOp::Mul, Expr::reg(6, 64), Expr::number(4)),
        ),
        4,
    );
    for (value, expected) in [(load(0, 4), "p->value"), (element, "p[i].value")] {
        let mut ir = declared_member(vec![ret(value)], CType::U32, 4, "uint32_t value;");
        ir.declaration
            .params
            .push(Param::new(6, "i", CType::int(8, false)));
        let definition = &mut ir.types.definitions[0];
        definition.size = 4;
        definition.alignment = Some(4);
        definition.compatible_with = vec![Convention::SysV];
        let text = rendered(&ir);
        assert!(text.contains(expected), "{expected:?} in {text}");
    }
}

#[test]
fn accesses_that_do_not_match_a_scalar_member_keep_their_raw_width() {
    for (case, ty, width, declaration, stmts, present, absent) in [
        (
            "a read spanning two fields",
            CType::U32,
            4,
            "uint32_t value; uint32_t next;",
            vec![ret(load(0, 8))],
            &["return *(uint64_t *)p;"][..],
            "p->value",
        ),
        (
            "a partial store",
            CType::U64,
            8,
            "uint64_t value;",
            vec![store(0, 1, 5), ret(load(0, 8))],
            &["*(uint8_t *)p = 5;", "return p->value;"],
            "p->value =",
        ),
        (
            "a boolean",
            CType::Named("_Bool".to_owned()),
            1,
            "_Bool value;",
            vec![store(0, 1, 2), ret(load(0, 1))],
            &[" = 2;"],
            "p->value",
        ),
        (
            "an array",
            CType::Array(Box::new(CType::int(1, false))),
            4,
            "uint8_t value[4];",
            vec![store(0, 4, 2), ret(load(0, 4))],
            &[" = 2;"],
            "p->value",
        ),
        (
            "an aggregate",
            CType::Named("struct inner".to_owned()),
            4,
            "struct inner value;",
            vec![store(0, 4, 2), ret(load(0, 4))],
            &[" = 2;"],
            "p->value",
        ),
    ] {
        let text = rendered(&declared_member(stmts, ty, width, declaration));
        for expected in present {
            assert!(text.contains(expected), "{case}: {expected:?} in {text}");
        }
        assert!(!text.contains(absent), "{case}: {absent:?} in {text}");
    }
}

#[test]
fn member_load_extensions_use_the_declared_sign() {
    for (ty, signed, declaration, expected) in [
        (
            CType::I32,
            false,
            "int32_t value;",
            "return (uint32_t)p->value;",
        ),
        (
            CType::U32,
            true,
            "uint32_t value;",
            "return (int32_t)p->value;",
        ),
        (
            CType::Named("char".to_owned()),
            false,
            "char value;",
            "return (uint8_t)p->value;",
        ),
    ] {
        let width = if declaration.starts_with("char") {
            1
        } else {
            4
        };
        let ir = declared_member(
            vec![Stmt::ret(Expr::Load {
                addr: Box::new(address(0)),
                width,
                signed,
            })],
            ty,
            u64::from(width),
            declaration,
        );
        let text = rendered(&ir);
        assert!(text.contains(expected), "{expected:?} in {text}");
    }
}

#[test]
fn pointer_members_keep_integer_uses_and_offsets_in_bytes() {
    let offset = || Expr::bin(BinOp::Add, load(0, 8), Expr::number(1));
    for (pointee, value, expected) in [
        ("uint32_t", load(0, 8), "return (uintptr_t)p->value;"),
        (
            "uint32_t",
            offset(),
            "return (uintptr_t)((uint8_t *)p->value + 0x1);",
        ),
        (
            "struct unknown",
            offset(),
            "return (uintptr_t)((uint8_t *)p->value + 0x1);",
        ),
    ] {
        let ty = if pointee == "uint32_t" {
            CType::U32
        } else {
            CType::Named(pointee.to_owned())
        };
        let ir = declared_member(
            vec![ret(value)],
            CType::pointer_to(ty),
            8,
            &format!("{pointee} *value;"),
        );
        let text = rendered(&ir);
        assert!(text.contains(expected), "{pointee}: {expected:?} in {text}");
    }
}

#[test]
fn pointer_elements_preserve_dereference_grouping() {
    let mut ir = function(vec![Stmt::ret(Expr::load(load(0, 8), 4))]);
    ir.declaration.params[0].ty = CType::pointer_to(CType::pointer_to(CType::U32));
    let text = rendered(&ir);
    assert!(text.contains("return *(*p);"), "{text}");
}

#[test]
fn float_fields_are_named_only_when_read_as_their_declared_precision() {
    let mut ir = declared_member(
        vec![Stmt::ret(load(0, 4))],
        CType::Named("float".to_owned()),
        4,
        "float value;",
    );
    let integer = rendered(&ir);
    assert!(integer.contains("return *(uint32_t *)p;"), "{integer}");
    ir.declaration.ret_type = CType::Named("float".to_owned());
    let floating = rendered(&ir);
    assert!(floating.contains("return p->value;"), "{floating}");
}

#[test]
fn a_float_is_stored_as_one_where_nothing_is_declared() {
    let precision = Precision::Single;
    let sum = Expr::Apply {
        op: vlk_ir::ir::Operation::FloatAdd(precision),
        args: Box::new([load(4, 4), load(8, 4)]),
    };
    let mut ir = function(vec![Stmt::store(address(12), sum, 4), ret(Expr::number(0))]);
    ir.declaration.params[0].ty = CType::pointer_to(CType::int(1, false));
    let text = rendered(&ir);
    assert!(text.contains("*(float *)(p + 0xc) ="), "{text}");
    assert!(!text.contains("union"), "{text}");
}

#[test]
fn integer_views_of_float_locals_keep_the_bits() {
    let slot = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number((-8i64) as u64));
    let float_sum = |precision, one| Expr::Apply {
        op: vlk_ir::ir::Operation::FloatAdd(precision),
        args: Box::new([Expr::number(one), Expr::number(0)]),
    };
    let slot_load = || Expr::load(slot.clone(), 4);
    let store = |width, value| Stmt::store(slot.clone(), value, width);
    for (case, overwrite, expected) in [
        ("an integer read", None, "return *(uint32_t *)&local_0;"),
        (
            "a double stored over it",
            Some((4, float_sum(Precision::Double, 0x3ff0_0000_8000_0000))),
            "*(uint32_t *)&local_0 = ((union { double value; uint64_t bits; })",
        ),
        (
            "a partial store",
            Some((1, Expr::number(5))),
            "*(uint8_t *)&local_0 = 5;",
        ),
    ] {
        let mut stmts = vec![store(
            4,
            float_sum(Precision::Single, u64::from(1.0f32.to_bits())),
        )];
        let mut ir = if let Some((width, value)) = overwrite {
            stmts.push(store(width, value));
            stmts.push(ret(Expr::Apply {
                op: vlk_ir::ir::Operation::FloatAdd(Precision::Single),
                args: Box::new([slot_load(), Expr::number(0)]),
            }));
            let mut ir = function(stmts);
            ir.declaration.ret_type = CType::Named("float".to_owned());
            ir
        } else {
            stmts.push(ret(slot_load()));
            function(stmts)
        };
        ir.declaration.params.clear();
        let text = rendered(&ir);
        assert!(text.contains("float local_0;"), "{case}: {text}");
        assert!(text.contains(expected), "{case}: {expected:?} in {text}");
    }
}

#[test]
fn aggregate_stack_parameters_keep_access_widths_and_unknown_offsets() {
    let stack = |offset| Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(offset));
    let mut ir = declared_member(
        vec![
            Stmt::store(stack(13), Expr::number(5), 1),
            Stmt::ret(Expr::load(stack(8), 8)),
        ],
        CType::U32,
        4,
        "uint32_t value; uint32_t next;",
    );
    ir.declaration.params.clear();
    ir.declaration.stack_params = vec![vlk_types::types::StackParam {
        offset: 8,
        size: 8,
        name: "arg".to_owned(),
        ty: CType::Named("struct record".to_owned()),
        position: 0,
    }];
    let text = rendered(&ir);
    assert!(text.contains("*((uint8_t *)&arg + 0x5) = 5;"), "{text}");
    assert!(
        text.contains("return *(uint64_t *)((uint8_t *)&arg + 0x0);"),
        "{text}"
    );
    assert!(!text.contains("arg.value"), "{text}");
    assert!(!text.contains("f_"), "{text}");
}

#[test]
fn a_float_read_of_aggregate_stack_storage_reinterprets_the_loaded_bits() {
    let mut ir = declared_member(
        vec![Stmt::ret(Expr::Apply {
            op: vlk_ir::ir::Operation::FloatAdd(Precision::Single),
            args: Box::new([
                Expr::load(Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(8)), 4),
                Expr::number(0),
            ]),
        })],
        CType::U32,
        4,
        "uint32_t value;",
    );
    ir.declaration.params.clear();
    ir.declaration.ret_type = CType::Named("float".to_owned());
    ir.declaration.stack_params = vec![vlk_types::types::StackParam {
        offset: 8,
        size: 4,
        name: "arg".to_owned(),
        ty: CType::Named("struct record".to_owned()),
        position: 0,
    }];
    let text = rendered(&ir);
    assert!(
        text.contains("*(float *)&*(uint32_t *)((uint8_t *)&arg + 0x0)"),
        "{text}"
    );
    assert!(!text.contains("arg.value"), "{text}");
}

#[test]
fn truncated_pointer_addresses_do_not_become_whole_pointer_members() {
    for addr in [
        Expr::reg(7, 32),
        Expr::bin(BinOp::Add, Expr::reg(7, 32), Expr::number(4)),
        Expr::bin(BinOp::Add, Expr::number(4), Expr::reg(7, 32)),
        Expr::bin(BinOp::Sub, Expr::reg(7, 32), Expr::number(4)),
    ] {
        let mut ir = declared_member(
            vec![Stmt::ret(Expr::load(addr, 4))],
            CType::U32,
            4,
            "uint32_t value; uint32_t next;",
        );
        ir.types.members.extend([
            Member {
                structure: "record".to_owned(),
                offset: 4,
                name: "next".to_owned(),
                ty: CType::U32,
                width: 4,
            },
            Member {
                structure: "record".to_owned(),
                offset: -4,
                name: "before".to_owned(),
                ty: CType::U32,
                width: 4,
            },
        ]);
        let text = rendered(&ir);
        assert!(text.contains("(uint32_t)(uintptr_t)p"), "{text}");
        assert!(!text.contains("p->"), "{text}");
    }
}

/// A member's offset that falls in the image's data still reaches the member
/// of the structure the pointer beside it points at.
#[test]
fn a_member_offset_inside_the_data_is_no_table() {
    let mut ir = function(vec![ret(load(0x1008, 8))]);
    ir.declaration.ret_type = CType::U64;
    ir.types.members = vec![Member {
        structure: "record".to_owned(),
        offset: 0x1008,
        name: "total".to_owned(),
        ty: CType::U64,
        width: 8,
    }];
    ir.types.definitions = vec![Definition {
        name: "struct record".to_owned(),
        members: vec![
            "uint8_t gap_0x0[0x1008];".to_owned(),
            "uint64_t total;".to_owned(),
        ],
        fields: vec!["total".to_owned()],
        contains: Vec::new(),
        size: 0x1010,
        alignment: None,
        compatible_with: Vec::new(),
    }];
    let symbols = crate::render::Symbols {
        data: rustc_hash::FxHashMap::from_iter([(0x1000, "counter".to_owned())]),
        ..Default::default()
    };
    let text = crate::render::render(&ir, &[], &symbols, &[(0x1000, 0x100)]);
    assert!(text.contains("return p->total;"), "{text}");
    assert!(!text.contains("counter"), "{text}");
}

/// A recovered structure whose fields all lie at data addresses may have been
/// made of the very accesses that index tables, so it shows no member there;
/// one field that no data address reaches shows the others are members.
#[test]
fn a_recovered_structure_shows_a_member_by_a_field_outside_the_data() {
    let text = |constant: Expr, fields: Vec<(u64, CType)>| {
        let place = Expr::bin(BinOp::Add, Expr::reg(7, 64), constant);
        let mut ir = function(vec![ret(Expr::load(place, 8))]);
        ir.declaration.ret_type = CType::U64;
        ir.declaration.params[0].ty = CType::pointer_to(CType::Named("struct S1".to_owned()));
        ir.types.structures = vec![Structure {
            name: "S1".to_owned(),
            fields,
            size: None,
            elements: Vec::new(),
            names: Default::default(),
        }];
        let symbols = crate::render::Symbols {
            data: rustc_hash::FxHashMap::from_iter([(0x1000, "counter".to_owned())]),
            ..Default::default()
        };
        crate::render::render(&ir, &[], &symbols, &[(0x1000, 0x100)])
    };
    let whole = vec![(0x1000, CType::U64), (0x1008, CType::U64)];
    let tables = text(Expr::address(0x1008), whole);
    assert!(
        tables.contains("(uintptr_t)g_1008 + (uintptr_t)p"),
        "{tables}"
    );
    for constant in [Expr::number(0x1008), Expr::literal(0x1008, Origin::Unknown)] {
        let member = text(constant, vec![(0x8, CType::U64), (0x1008, CType::U64)]);
        assert!(member.contains("return p->f_1008;"), "{member}");
        assert!(!member.contains("counter"), "{member}");
    }
}

/// The address of a datum is an operand of its own wherever no postfix operator follows it.
#[test]
fn the_address_of_a_structure_of_data_takes_no_parentheses_as_a_value() {
    let mut ir = function(vec![
        Stmt::store(Expr::reg(6, 64), Expr::address(0x1000), 8),
        ret(Expr::address(0x1000)),
    ]);
    ir.types.structures = vec![Structure {
        name: "S1".to_owned(),
        fields: vec![(0, CType::U32), (4, CType::U32)],
        size: Some(8),
        elements: Vec::new(),
        names: Default::default(),
    }];
    ir.types.data = vec![(0x1000, CType::Named("struct S1".to_owned()), 8)];
    let symbols = crate::render::Symbols::default();
    let text = crate::render::render(&ir, &[], &symbols, &[(0x1000, 0x100)]);
    assert_eq!(text.matches("&g_1000").count(), 2, "{text}");
    assert!(!text.contains("(&g_1000)"), "{text}");
}

/// Memory at a number the code computed is at an address, so it is the field there; what a
/// pointer adds to the same number is not.
#[test]
fn a_field_of_data_is_named_where_its_address_is_a_number() {
    let structure = || CType::Named("struct S1".to_owned());
    let text = |ty: CType, place: Expr| {
        let mut ir = function(vec![
            Stmt::store(place, Expr::reg(6, 64), 4),
            ret(Expr::number(0)),
        ]);
        ir.types.structures = vec![Structure {
            name: "S1".to_owned(),
            fields: vec![
                (0, CType::U32),
                (4, CType::Array(Box::new(CType::U32))),
                (0x10, CType::U32),
            ],
            size: Some(0x14),
            elements: Vec::new(),
            names: Default::default(),
        }];
        ir.types.data = vec![(0x1000, ty, 0x50)];
        let symbols = crate::render::Symbols::default();
        crate::render::render(&ir, &[], &symbols, &[(0x1000, 0x100)])
    };
    for at in [Expr::number, Expr::address] {
        let one = text(structure(), at(0x1010));
        assert!(one.contains("g_1000.f_10 = "), "{one}");
        let inner = text(structure(), at(0x1004));
        assert!(inner.contains("g_1000.f_4[0] = "), "{inner}");
        let several = text(CType::Array(Box::new(structure())), at(0x1024));
        assert!(several.contains("g_1000[1].f_10 = "), "{several}");
    }
    let sum = Expr::bin(BinOp::Add, Expr::reg(6, 64), Expr::number(0x1004));
    let distance = text(structure(), sum);
    assert!(!distance.contains("f_4"), "{distance}");
}

/// A member's address names the member and an array's names the array, while
/// an access there that is not the member's own stays bytes from the
/// structure's pointer.
#[test]
fn member_addresses_name_the_members_they_reach() {
    let stored = |offset: u64, target: u64| Stmt::store(address(offset), address(target), 8);
    let mut ir = function(vec![
        stored(0, 0x10),
        stored(8, 0x20),
        stored(0x30, 0x10),
        stored(0x38, 0x28),
        store(0x28, 8, 1),
        ret(Expr::number(0)),
    ]);
    let member = |offset: i64, name: &str, ty: CType, width: u64| Member {
        structure: "record".to_owned(),
        offset,
        name: name.to_owned(),
        ty,
        width,
    };
    let inner = || CType::Named("struct inner".to_owned());
    ir.types.members = vec![
        member(0, "link", CType::pointer_to(inner()), 8),
        member(8, "next", CType::pointer_to(CType::U32), 8),
        member(0x10, "in.value", CType::U64, 8),
        member(0x20, "codes", CType::Array(Box::new(CType::U32)), 16),
        member(0x28, "count", CType::U32, 4),
        member(0x30, "bytes", CType::pointer_to(CType::int(1, false)), 8),
        member(0x38, "counter", CType::pointer_to(CType::U32), 8),
    ];
    ir.types.embedded_members = vec![member(0x10, "in", inner(), 16)];
    ir.types.definitions = vec![Definition {
        name: "struct record".to_owned(),
        members: vec![
            "struct inner *link;".to_owned(),
            "uint32_t *next;".to_owned(),
            "struct inner in;".to_owned(),
            "uint32_t codes[4];".to_owned(),
            "uint32_t count;".to_owned(),
            "uint8_t gap_0x2c[0x4];".to_owned(),
            "uint8_t *bytes;".to_owned(),
            "uint32_t *counter;".to_owned(),
        ],
        fields: ["link", "next", "in", "codes", "count", "bytes", "counter"]
            .map(str::to_owned)
            .to_vec(),
        contains: vec!["struct inner".to_owned()],
        size: 0x40,
        alignment: None,
        compatible_with: Vec::new(),
    }];
    let text = rendered(&ir);
    for expected in [
        "p->counter = &p->count;",
        "*(uint64_t *)((uint8_t *)p + 0x28) = 1;",
        "p->link = &p->in;",
        "p->next = p->codes;",
        "p->bytes = (uint8_t *)&p->in;",
    ] {
        assert!(text.contains(expected), "{expected:?} in {text}");
    }
}
