use super::{CType, Origin, Structure, is_recovered_tag, split_element};
use crate::types::{Convention, Precision};
use vlk_arch::arch::RegisterIndex;

#[test]
fn precision_is_known_only_for_float_and_double() {
    let precision = |name: &str| CType::Named(name.to_owned()).precision();
    assert_eq!(precision("float"), Some(Precision::Single));
    assert_eq!(precision("const float"), Some(Precision::Single));
    assert_eq!(precision("double"), Some(Precision::Double));
    assert_eq!(precision("long double"), None);
    assert_eq!(precision("int"), None);
    assert_eq!(CType::int(4, true).precision(), None);
}

#[test]
fn reserved_identifiers_cover_the_c23_keywords_and_the_names_printed_code_uses() {
    let keywords = [
        "alignas",
        "alignof",
        "auto",
        "bool",
        "break",
        "case",
        "char",
        "const",
        "constexpr",
        "continue",
        "default",
        "do",
        "double",
        "else",
        "enum",
        "extern",
        "false",
        "float",
        "for",
        "goto",
        "if",
        "inline",
        "int",
        "long",
        "nullptr",
        "register",
        "restrict",
        "return",
        "short",
        "signed",
        "sizeof",
        "static",
        "static_assert",
        "struct",
        "switch",
        "thread_local",
        "true",
        "typedef",
        "typeof",
        "typeof_unqual",
        "union",
        "unsigned",
        "void",
        "volatile",
        "while",
        "_Atomic",
        "_BitInt",
        "_Complex",
        "_Decimal128",
        "_Decimal32",
        "_Decimal64",
        "_Generic",
        "_Imaginary",
        "_Noreturn",
    ];
    let alternate_spellings = [
        "_Alignas",
        "_Alignof",
        "_Bool",
        "_Static_assert",
        "_Thread_local",
    ];
    let printed_names = [
        "int8_t",
        "int16_t",
        "int32_t",
        "int64_t",
        "uint8_t",
        "uint16_t",
        "uint32_t",
        "uint64_t",
        "intptr_t",
        "uintptr_t",
        "size_t",
        "ptrdiff_t",
        "__builtin_memcpy",
        "__builtin_memmove",
        "__builtin_memset",
        "__builtin_strlen",
        "__builtin_strcmp",
        "__builtin_strncmp",
        "__builtin_memcmp",
        "__builtin_strchr",
        "__builtin_strcpy",
    ];
    for name in keywords
        .into_iter()
        .chain(alternate_spellings)
        .chain(printed_names)
    {
        assert!(super::reserved_identifier(name), "{name}");
    }
    for name in ["value", "Int", "_bool", "alignas_"] {
        assert!(!super::reserved_identifier(name), "{name}");
    }
}

#[test]
fn integers_of_a_fixed_width_are_known_by_any_spelling() {
    use super::fixed_width_integer;
    for (name, ty) in [
        ("short unsigned int", CType::int(2, false)),
        ("unsigned short", CType::int(2, false)),
        ("short", CType::int(2, true)),
        ("signed char", CType::int(1, true)),
        ("unsigned", CType::int(4, false)),
        ("int", CType::int(4, true)),
        ("uint8_t", CType::int(1, false)),
    ] {
        assert_eq!(fixed_width_integer(name), Some(ty), "{name}");
    }
    for name in [
        "char",
        "long int",
        "long unsigned int",
        "uint64_t",
        "const int",
        "float",
        "_Bool",
        "short short",
        "unsigned uint8_t",
        "struct int",
        "",
    ] {
        assert_eq!(fixed_width_integer(name), None, "{name}");
    }
}

#[test]
fn pointers_convert_without_a_cast_where_c_lets_them() {
    let named = |name: &str| CType::Named(name.to_owned());
    let integer = |bytes, signed| CType::int(bytes, signed);
    let pointer = CType::pointer_to;
    for (from, to) in [
        (named("short unsigned int"), integer(2, false)),
        (integer(1, false), named("unsigned char")),
        (pointer(named("unsigned int")), pointer(integer(4, false))),
        (integer(1, false), CType::Void),
        (pointer(integer(1, false)), CType::Void),
        (named("const void"), named("const uint8_t")),
        (CType::Void, named("const uint8_t")),
        (integer(1, false), named("const void")),
    ] {
        assert!(from.points_as(&to), "{from} to {to}");
    }
    let function = CType::Function {
        params: Vec::new(),
        ret: Box::new(CType::Void),
        variadic: false,
        convention: Convention::Cdecl,
    };
    for (from, to) in [
        // `long` and `long long` are types of their own, as `char` is.
        (named("long unsigned int"), integer(8, false)),
        (named("char"), integer(1, true)),
        (integer(8, true), integer(8, false)),
        (integer(1, false), integer(1, true)),
        (named("const unsigned char"), integer(1, false)),
        (named("const void"), integer(1, false)),
        (named("short unsigned int"), integer(4, false)),
        (named("short unsigned int"), pointer(integer(2, false))),
        (integer(8, true), integer(2, false)),
        (pointer(integer(4, true)), pointer(integer(4, false))),
        (pointer(integer(1, false)), pointer(CType::Void)),
        (named("_Bool"), integer(1, true)),
        (named("double"), integer(8, false)),
        (function.clone(), CType::Void),
        (CType::Void, function),
    ] {
        assert!(!from.points_as(&to), "{from} to {to}");
    }
}

#[test]
fn iterates_set_bits_in_order() {
    use super::Registers;
    assert!(Registers::default().iter().next().is_none());
    let mut registers = Registers::default();
    for index in [127, 0, 64, 63, 127, 128, 300, 383, 384, RegisterIndex::MAX] {
        registers.insert(index);
    }
    assert_eq!(
        registers.iter().collect::<Vec<_>>(),
        [0, 63, 64, 127, 128, 300, 383]
    );
    assert!(registers.contains(300) && !registers.contains(384));
}

#[test]
fn integer_names_have_the_width_of_the_data_model() {
    use vlk_arch::arch::DataModel;
    use vlk_base::target::{Format, Isa};
    let windows = DataModel::of(Isa::X86_64, Format::Pe);
    for (name, expected) in [
        ("long", [64, 32, 32]),
        ("unsigned long int", [64, 32, 32]),
        ("off_t", [64, 32, 32]),
        ("size_t", [64, 32, 64]),
        ("usize", [64, 32, 64]),
        ("time_t", [64, 32, 64]),
        ("long long", [64, 64, 64]),
        ("uint64_t", [64, 64, 64]),
        ("uintmax_t", [64, 64, 64]),
        ("int", [32, 32, 32]),
    ] {
        let ty = CType::Named(name.to_owned());
        let widths = [DataModel::LP64, DataModel::ILP32, windows]
            .map(|model| ty.integer_in(model).expect("an integer").0);
        assert_eq!(widths, expected, "{name}");
    }
}

#[test]
fn an_element_whose_size_depends_on_the_target_has_none_on_32_bits() {
    let pointer = |name: &str| CType::pointer_to(CType::Named(name.to_owned()));
    let words = CType::pointer_to(CType::pointer_to(CType::int(1, true)));
    for (ty, narrow, wide) in [
        (pointer("long"), None, Some(8)),
        (words, None, Some(8)),
        (pointer("long long"), Some(8), Some(8)),
        (pointer("char"), Some(1), Some(1)),
        (CType::pointer_to(CType::U32), Some(4), Some(4)),
    ] {
        assert_eq!((ty.pointee_size(4), ty.pointee_size(8)), (narrow, wide));
    }
    assert_eq!(CType::Named("long".to_owned()).size(4), Some(4));
}

#[test]
fn an_integer_of_16_bytes_has_the_name_compilers_give_it() {
    let integer = |signed| CType::Int { bytes: 16, signed };
    let wide = integer(false);
    assert_eq!(wide.to_string(), "unsigned __int128");
    let pointer = CType::pointer_to(wide);
    assert_eq!(pointer.to_string(), "unsigned __int128 *");
    assert_eq!(integer(true).to_string(), "__int128");
}

#[test]
fn structures_laid_out_alike_are_equal_under_other_tags() {
    let pointer = |tag: &str| CType::pointer_to(CType::Named(format!("struct {tag}")));
    let structure = |tag: &str, fields: Vec<(u64, CType)>| Structure {
        name: tag.to_owned(),
        fields,
        size: None,
        elements: Vec::new(),
        names: Default::default(),
    };
    let returning = |tag: &str| {
        CType::pointer_to(CType::Function {
            params: vec![pointer(tag)],
            ret: Box::new(CType::Named(format!("struct {tag}"))),
            variadic: false,
            convention: Convention::SysV,
        })
    };
    // Each points to itself and to the other, one also as what a function returns.
    let program = |list: &str, owner: &str, last: CType| {
        vec![
            structure(
                list,
                vec![
                    (0, pointer(list)),
                    (8, pointer(owner)),
                    (16, returning(list)),
                ],
            ),
            structure(owner, vec![(0, pointer(list)), (8, last)]),
        ]
    };
    let first = program("S1", "S2", CType::U64);
    let second = program("S2", "S3", CType::U64);
    let third = program("S1", "S2", CType::U32);
    assert_eq!(
        pointer("S1").by_layout(&first),
        pointer("S2").by_layout(&second)
    );
    assert_eq!(
        pointer("S2").by_layout(&first),
        pointer("S3").by_layout(&second)
    );
    assert_ne!(
        pointer("S1").by_layout(&first),
        pointer("S2").by_layout(&first)
    );
    assert_ne!(
        pointer("S2").by_layout(&first),
        pointer("S2").by_layout(&third)
    );
    let library = |tag: &str| {
        let member = structure("S1", vec![(0, pointer(tag))]);
        pointer("S1").by_layout(&[member])
    };
    assert_ne!(library("tm"), library("stat"));
    assert_eq!(pointer("FILE").by_layout(&first), pointer("FILE"));
}

#[test]
fn a_tag_tells_its_place_and_takes_the_name_of_the_function() {
    let name = |addr| (addr == 0xea40).then_some("job_run");
    for (tag, origin, rest, named) in [
        (
            "S_ea40_a2",
            Origin::Parameter(0xea40, 2),
            "",
            Some("S_job_run_a2"),
        ),
        ("S_ea40_r", Origin::Result(0xea40), "", Some("S_job_run_r")),
        (
            "S_ea40_s1_2_e18",
            Origin::Variable(0xea40, 1),
            "_2_e18",
            Some("S_job_run_s1_2_e18"),
        ),
        ("S_1000_a0", Origin::Parameter(0x1000, 0), "", None),
        ("S_ea40", Origin::Data(0xea40), "", None),
        ("S_ea40_e8", Origin::Data(0xea40), "_e8", None),
    ] {
        assert_eq!(Origin::read(tag), Some((origin, rest)), "{tag}");
        assert_eq!(Origin::named(tag, name).as_deref(), named, "{tag}");
        assert!(is_recovered_tag(tag), "{tag}");
    }
    assert_eq!(split_element("S_ea40_s1_e18"), ("S_ea40_s1", "_e18"));
    assert_eq!(split_element("S_ea40_s1"), ("S_ea40_s1", ""));
    for tag in ["S_job_run_a2", "S_job_run_a2_3", "S_job_run_r_e0"] {
        assert!(is_recovered_tag(tag), "{tag}");
        assert_eq!(Origin::read(tag), None, "{tag}");
    }
    for tag in ["job", "S_", "S_job", "S_a0", "S_r", "S_job_a", "S_job_x1"] {
        assert_eq!(is_recovered_tag(tag), tag == "S_a0", "{tag}");
    }
}
