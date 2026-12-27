use super::*;

#[test]
fn reserving_a_name_reserves_the_identifiers_made_from_it() {
    for (name, forms) in [
        ("plain_name", &["plain_name"][..]),
        (
            "<a::Kind as b::Show>::fmt",
            &["_a__Kind_as_b__Show___fmt", "Kind__fmt"],
        ),
        (
            "root::module::Type::method(int)",
            &["root__module__Type__method_int_", "Type__method"],
        ),
    ] {
        let mut reserved = FxHashSet::default();
        reserve_name(&mut reserved, name);
        let expected: FxHashSet<String> = forms.iter().map(|form| (*form).to_owned()).collect();
        assert_eq!(reserved, expected, "{name}");
    }
}

#[test]
fn macho_names_strip_one_prefix_only_when_safe() {
    let mut symbols = Symbols {
        functions: FxHashMap::from_iter([
            (1, "_plain".into()),
            (2, "__double".into()),
            (3, "_int".into()),
            (4, "_1digit".into()),
            (5, "_taken".into()),
        ]),
        import_slots: FxHashMap::from_iter([(6, "_memcpy".into())]),
        library_prototypes: FxHashMap::from_iter([(
            "_memcpy".into(),
            vlk_prototypes::prototypes::of("memcpy", false)
                .unwrap()
                .clone(),
        )]),
        data: FxHashMap::from_iter([(7, "taken".into()), (8, "_object".into())]),
        ..Default::default()
    };
    symbols.use_macho_c_names();
    for (address, expected) in [
        (1, "plain"),
        (2, "_double"),
        (3, "_int"),
        (4, "_1digit"),
        (5, "_taken"),
    ] {
        assert_eq!(symbols.functions[&address], expected);
        let mut ir = vlk_ir::ir::FunctionIr::single_block(
            vlk_base::target::Isa::AArch64,
            vec![vlk_ir::ir::Stmt::ret(vlk_ir::ir::Expr::number(1))],
        );
        ir.addr = address;
        ir.declaration.ret_type = vlk_types::types::CType::I32;
        let code = super::super::render(&ir, &[], &symbols, &[]);
        assert!(
            code.contains(&format!("int32_t {expected}(void)")),
            "{code}"
        );
    }
    assert_eq!(symbols.import_slots[&6], "memcpy");
    assert!(symbols.library_prototypes.contains_key("memcpy"));
    assert!(!symbols.library_prototypes.contains_key("_memcpy"));
    assert_eq!(symbols.data[&8], "object");
    let mut ir = vlk_ir::ir::FunctionIr::single_block(
        vlk_base::target::Isa::AArch64,
        vec![vlk_ir::ir::Stmt::ret(vlk_ir::ir::Expr::load(
            vlk_ir::ir::Expr::number(8),
            4,
        ))],
    );
    ir.declaration.ret_type = vlk_types::types::CType::I32;
    let code = super::super::render(&ir, &[], &symbols, &[(8, 4)]);
    assert!(code.contains("extern uint32_t object;"), "{code}");
    assert!(code.contains("return object;"), "{code}");
}

#[test]
fn shared_names_follow_the_tables_once_told_of_a_change() {
    let mut symbols = Symbols {
        functions: FxHashMap::from_iter([(0x40, "ns::run".to_owned())]),
        import_slots: FxHashMap::from_iter([(0x50, "puts".to_owned())]),
        data: FxHashMap::from_iter([(0x60, "table.1".to_owned())]),
        ..Default::default()
    };
    // Whether a function, an import slot and a datum are printed as `name`.
    let printed = |symbols: &Symbols, name: &str| {
        let [functions, slots] = symbols.code_names();
        [functions, slots, symbols.data_names()].map(|names| names.contains(name))
    };
    assert_eq!(printed(&symbols, "ns__run"), [true, false, false]);
    assert_eq!(printed(&symbols, "ns::run"), [false; 3]);
    assert_eq!(printed(&symbols, "puts"), [false, true, false]);
    assert_eq!(printed(&symbols, "table_1"), [false, false, true]);
    assert_eq!(symbols.addresses("ns__run"), [0x40]);
    symbols.functions.insert(0x40, "renamed".to_owned());
    symbols.renamed();
    assert_eq!(printed(&symbols, "ns__run"), [false; 3]);
    assert_eq!(printed(&symbols, "renamed"), [true, false, false]);
    assert_eq!(symbols.addresses("renamed"), [0x40]);
}
