use super::CType;
use crate::types::Precision;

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
