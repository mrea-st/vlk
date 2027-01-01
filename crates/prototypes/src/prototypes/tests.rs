use super::{
    APPLE, Dialect, LIBRARY, RUNTIME, SWIFT, conversion_types, of, parse, parse_type, runtime,
};
use vlk_base::target::{Isa, LongDouble};
use vlk_types::types::CType;

#[test]
fn function_pointer_types_retain_signatures_and_conventions() {
    for (text, convention) in [
        (
            "int (*)(const void *, const void *)",
            vlk_types::types::Convention::Cdecl,
        ),
        (
            "int __attribute__((stdcall)) (*)(struct IUnknown *, const int *, void **)",
            vlk_types::types::Convention::Stdcall,
        ),
        (
            "void * __attribute__((ms_abi)) (*)(unsigned int)",
            vlk_types::types::Convention::Win64,
        ),
        ("void (*)(void)", vlk_types::types::Convention::Cdecl),
        (
            "int (*)(const char *, ...)",
            vlk_types::types::Convention::Cdecl,
        ),
        (
            "int (*)(void (*)(int), void *)",
            vlk_types::types::Convention::Cdecl,
        ),
    ] {
        let ty = parse_type(text);
        let CType::Pointer(target) = &ty else {
            panic!("{text}")
        };
        let CType::Function {
            convention: actual, ..
        } = target.as_ref()
        else {
            panic!("{text}")
        };
        assert_eq!(*actual, convention, "{text}");
        assert_eq!(parse_type(&ty.to_string()), ty, "{text}");
        let declaration = ty.declaration("Method");
        assert!(declaration.contains("(*Method)("), "{declaration}");
    }
    let ty = parse_type("void (**)(int)");
    assert_eq!(ty.to_string(), "void (**)(int)");
    assert_eq!(ty.declaration("methods"), "void (**methods)(int)");
}

#[test]
fn library_names_give_their_arity() {
    assert_eq!(of("fputs", false).map(|p| p.fixed()), Some(2));
    assert_eq!(of("memcpy@GLIBC_2.14", false).map(|p| p.fixed()), Some(3));
    assert_eq!(of("_strlen", true).map(|p| p.fixed()), Some(1));
    for name in ["memcpy", "_memcpy", "memset", "_memset"] {
        assert_eq!(of(name, true).map(|p| p.fixed()), Some(3));
    }
    for name in ["__memcpy_chk", "___memcpy_chk"] {
        assert_eq!(of(name, true).map(|p| p.fixed()), Some(4));
    }
    for name in ["_Unwind_Resume", "__Unwind_Resume"] {
        assert_eq!(of(name, true).map(|p| p.fixed()), Some(1));
    }
    let lsda = of("_Unwind_GetLanguageSpecificData@GCC_3.0", false);
    assert_eq!(lsda.map(|p| p.fixed()), Some(1));
    let printf = of("__printf_chk", false).expect("known");
    assert_eq!((printf.fixed(), printf.format), (2, Some(1)));
    let syslog = of("__syslog_chk", false).expect("known");
    assert_eq!((syslog.fixed(), syslog.format), (3, Some(2)));
    assert_eq!(of("__recvfrom_chk", false).map(|p| p.fixed()), Some(7));
    let open = of("open", false).expect("known");
    assert_eq!((open.fixed(), open.variadic, open.format), (2, true, None));
}

#[test]
fn declarations_give_the_types_of_parameters_and_results() {
    let strlen = of("strlen", false).expect("known");
    assert_eq!(strlen.ret, CType::Named("size_t".to_owned()));
    assert_eq!(
        strlen.params,
        [CType::pointer_to(CType::Named("const char".to_owned()))]
    );
    assert_eq!(strlen.params[0].to_string(), "const char *");
    let qsort = of("qsort", false).expect("known");
    assert_eq!(qsort.params.len(), 4);
    assert_eq!(
        qsort.params[3].to_string(),
        "int (*)(const void *, const void *)"
    );
    assert_eq!(qsort.ret, CType::Void);
    assert_eq!(qsort.pointers(), 0b1001);
    let strtol = of("strtol", false).expect("known");
    assert_eq!(strtol.params[1].to_string(), "char **");
    assert!(of("strcmp", false).expect("known").narrow_return());
    assert!(!of("strlen", false).expect("known").narrow_return());
}

#[test]
fn float_arguments_are_counted_apart() {
    let ldexp = of("ldexp", false).expect("known");
    assert_eq!((ldexp.fixed(), ldexp.floats()), (1, 1));
    let pow = of("_pow", true).expect("known");
    assert_eq!((pow.fixed(), pow.floats()), (0, 2));
}

#[test]
fn decorated_and_demangled_names_find_their_prototypes() {
    assert_eq!(of("_stat$INODE64", true), of("stat", false));
    assert_eq!(of("operator new(unsigned long)", false), of("_Znwm", false));
    assert_eq!(runtime("__rustc::__rust_alloc").map(|p| p.fixed()), Some(2));
    assert_eq!(runtime("runtime.memmove").map(|p| p.fixed()), Some(3));
    assert_eq!(runtime("runtime.mcall").map(|p| p.fixed()), Some(1));
    assert_eq!(runtime("runtime.gopanic").map(|p| p.fixed()), Some(2));
    assert_eq!(runtime("runtime.gopark").map(|p| p.fixed()), Some(5));
    assert_eq!(runtime("runtime.semacquire1").map(|p| p.fixed()), Some(5));
    assert!(runtime("strlen").is_none());
}

#[test]
fn android_checks_the_size_of_a_buffer_last() {
    let mut image =
        vlk_loader::loader::Image::from_code(vlk_base::target::Isa::AArch64, 0x1000, vec![0; 4]);
    let params = |image: &vlk_loader::loader::Image| {
        super::for_image("__fgets_chk", image)
            .expect("declared")
            .params
            .clone()
    };
    let common = params(&image);
    image.android = true;
    let own = params(&image);
    assert_eq!(own[0], common[0]);
    assert_eq!(
        [&own[1], &own[2], &own[3]],
        [&common[2], &common[3], &common[1]]
    );
}

#[test]
fn the_log_of_android_formats_what_follows_the_format() {
    for (name, format) in [
        ("__android_log_print", 2),
        ("__android_log_assert", 2),
        ("__android_log_buf_print", 3),
    ] {
        let prototype = of(name, false).expect("known");
        assert!(prototype.variadic);
        assert_eq!(prototype.format, Some(format), "{name}");
        assert_eq!(prototype.fixed(), format + 1, "{name}");
    }
}

#[test]
fn the_runtime_of_arm_takes_a_length_before_the_byte() {
    use super::effects::lookup;
    for (name, size) in [
        ("__aeabi_memcpy", 2),
        ("__aeabi_memmove4", 2),
        ("__aeabi_memset8", 1),
        ("__aeabi_memclr", 1),
    ] {
        let buffer = lookup(name).and_then(|effects| effects.buffer.as_ref());
        assert_eq!(
            buffer.map(|buffer| buffer.size_argument),
            Some(size),
            "{name}"
        );
        let declared = of(name, false).expect("known");
        assert_eq!(declared.params[size].integer(), Some((64, false)), "{name}");
    }
}

#[test]
fn the_functions_of_the_frameworks_are_known_in_mach_o_files() {
    for (symbol, declaration) in [
        ("_CFRelease", "void (const void *)"),
        (
            "__os_log_impl",
            "void (void *, void *, unsigned char, const char *, uint8_t *, uint32_t)",
        ),
        ("_NSLog", "void (void *, ...)"),
        (
            "_dispatch_once_f",
            "void (intptr_t *, void *, void (*)(void *))",
        ),
    ] {
        let prototype = of(symbol, true).unwrap();
        let mut types: Vec<_> = prototype.params.iter().map(ToString::to_string).collect();
        types.extend(prototype.variadic.then(|| "...".to_owned()));
        assert_eq!(
            format!("{} ({})", prototype.ret, types.join(", ")),
            declaration
        );
        assert!(of(symbol, false).is_none(), "{symbol}");
    }
    assert_eq!(
        of("_dispatch_async", true).unwrap().parameter_names,
        ["queue", "block"]
    );
    // Declared without its parameters.
    assert!(of("_objc_msgSendSuper", true).is_none());
}

#[test]
fn every_declaration_parses_into_a_type_the_analysis_knows() {
    let apple = super::generated::apple_declarations();
    for declaration in [LIBRARY, APPLE, SWIFT, RUNTIME]
        .concat()
        .into_iter()
        .chain(apple)
    {
        let (name, prototype) = parse(declaration);
        assert!(!name.is_empty(), "{declaration}");
        for ty in prototype.params.iter().chain([&prototype.ret]) {
            // Every scalar has a known width; anything else is a pointer,
            // a float or an argument list.
            assert!(
                matches!(ty, CType::Void | CType::Pointer(_))
                    || ty.is_sse_float()
                    || ty.integer().is_some()
                    || *ty == CType::Named("va_list".to_owned()),
                "{declaration}: {ty}"
            );
        }
    }
}

fn names(format: &str, scans: bool) -> Vec<String> {
    names_in(format, scans, Dialect::Posix)
}

fn names_in(format: &str, scans: bool, dialect: Dialect) -> Vec<String> {
    super::conversions(format, scans, dialect)
        .expect("known conversions")
        .iter()
        .map(|conversion| conversion.ty.to_string())
        .collect()
}

/// The bytes of each argument of `format` on targets of each data model:
/// ILP32 (i386 Linux), LLP64 (x86-64 Windows) and LP64 (x86-64 Linux).
fn sizes(format: &str, scans: bool) -> [Vec<u8>; 3] {
    use vlk_base::target::{Format, Isa};
    [
        (Isa::I386, Format::Elf),
        (Isa::X86_64, Format::Pe),
        (Isa::X86_64, Format::Elf),
    ]
    .map(|(isa, format_kind)| {
        let model = vlk_arch::arch::DataModel::of(isa, format_kind);
        super::conversions(format, scans, super::Dialect::Posix)
            .expect("known conversions")
            .iter()
            .map(|conversion| conversion.width.bytes(model))
            .collect()
    })
}

#[test]
fn length_modifiers_give_the_c_types_of_printf_arguments() {
    assert_eq!(
        names("%d %hhd %hd %ld %lld %qd %jd %zd %td", false),
        [
            "int",
            "int",
            "int",
            "long",
            "long long",
            "long long",
            "intmax_t",
            "ssize_t",
            "ptrdiff_t"
        ]
    );
    assert_eq!(
        names("%u %hhx %ho %lX %llu %ju %zu %tx %b", false),
        [
            "unsigned int",
            "unsigned int",
            "unsigned int",
            "unsigned long",
            "unsigned long long",
            "uintmax_t",
            "size_t",
            "size_t",
            "unsigned int"
        ]
    );
    assert_eq!(
        names("%c %lc %s %ls %p %f %lf %Le %a", false),
        [
            "int",
            "wint_t",
            "const char *",
            "const wchar_t *",
            "void *",
            "double",
            "double",
            "long double",
            "double"
        ]
    );
    assert_eq!(
        names("%n %hhn %hn %ln %lln %jn %zn %tn", false),
        [
            "int *",
            "signed char *",
            "short *",
            "long *",
            "long long *",
            "intmax_t *",
            "ssize_t *",
            "ptrdiff_t *"
        ]
    );
}

/// C23's `wN` names the exact-width types, which promote like the
/// standard types of their widths; the fastest types of `wfN` differ
/// between libraries.
#[test]
fn exact_width_modifiers_give_the_exact_width_types() {
    assert_eq!(
        names("%w8d %w16u %w32d %w64x %w64n", false),
        ["int", "unsigned int", "int32_t", "uint64_t", "int64_t *"]
    );
    assert_eq!(
        names("%w8u %w16d %w32x %w64d", true),
        ["uint8_t *", "int16_t *", "uint32_t *", "int64_t *"]
    );
    assert_eq!(
        sizes("%w32d %w64d", false),
        [vec![4, 8], vec![4, 8], vec![4, 8]]
    );
    assert!(super::conversions("%wf16d", false, super::Dialect::Posix).is_none());
    assert!(super::conversions("%w12d", false, super::Dialect::Posix).is_none());
}

/// Microsoft's runtimes read `I`, `I32` and `I64` as integer lengths and
/// `h` and `w` as the widths of characters; the GNU C library reads `I` as
/// a flag.
#[test]
fn microsoft_lengths_follow_the_runtime() {
    assert_eq!(
        names_in(
            "%I64d %I64u %I32x %Id %Iu %hs %ws %wc %S",
            false,
            Dialect::Microsoft
        ),
        [
            "int64_t",
            "uint64_t",
            "uint32_t",
            "ptrdiff_t",
            "size_t",
            "const char *",
            "const wchar_t *",
            "wint_t",
            "const wchar_t *"
        ]
    );
    assert_eq!(
        names_in("%I64d %hs %ws", true, Dialect::Microsoft),
        ["int64_t *", "char *", "wchar_t *"]
    );
    assert_eq!(
        names("%Id %S %C", false),
        ["int", "const wchar_t *", "wint_t"]
    );
    assert!(super::conversions("%hs", false, Dialect::Posix).is_none());
}

#[test]
fn the_dialect_is_the_runtime_a_pe_image_imports() {
    use vlk_base::target::{Format, Isa};
    let image = |imports: &[&str]| {
        let mut image = vlk_loader::loader::Image::from_code(Isa::X86_64, 0x1000, Vec::new());
        image.qualified_imports = (0x2000..)
            .step_by(8)
            .zip(imports.iter().map(|import| (*import).to_owned()))
            .collect();
        image
    };
    assert_eq!(Dialect::of(&image(&[])), Dialect::Posix);
    for (imports, dialect) in [
        (&["ucrtbase.dll!printf"][..], Dialect::Microsoft),
        (
            &["ucrtbase.dll!printf", "cygwin1.dll!printf"],
            Dialect::Posix,
        ),
    ] {
        let mut image = image(imports);
        image.format = Format::Pe;
        assert_eq!(Dialect::of(&image), dialect, "{imports:?}");
    }
}

#[test]
fn length_modifiers_give_the_c_types_scanf_stores_through() {
    assert_eq!(
        names("%d %hhd %hu %ld %llx %jd %zu %td %n %hhn", true),
        [
            "int *",
            "signed char *",
            "unsigned short *",
            "long *",
            "unsigned long long *",
            "intmax_t *",
            "size_t *",
            "ptrdiff_t *",
            "int *",
            "signed char *"
        ]
    );
    assert_eq!(
        names(
            "%f %lf %Lg %c %lc %5s %ls %[a-z] %l[^]x] %p %ms %m[0-9]",
            true
        ),
        [
            "float *",
            "double *",
            "long double *",
            "char *",
            "wchar_t *",
            "char *",
            "wchar_t *",
            "char *",
            "wchar_t *",
            "void **",
            "char **",
            "char **"
        ]
    );
    // `*` suppresses the assignment: a set it reads, `]` and all, takes no argument.
    assert_eq!(
        names("%d %15s %*d %lf %[^,] %*[]x] %*[^]x] %hhu", true),
        ["int *", "char *", "double *", "char *", "unsigned char *"]
    );
}

#[test]
fn widths_and_precisions_take_ints_and_some_conversions_take_nothing() {
    assert_eq!(
        names("100%% %*.*ld %-+ #08.3d %m", false),
        ["int", "int", "long", "int"]
    );
    assert_eq!(names("no conversions, %%", false), Vec::<String>::new());
    assert_eq!(names("%ld: %@", false), ["long", "void *"]);
    // A conversion no library defines leaves the arguments unknown.
    assert!(super::conversions("%y", false, super::Dialect::Posix).is_none());
    assert!(super::conversions("%hf", false, super::Dialect::Posix).is_none());
    assert!(super::conversions("50%\n", false, super::Dialect::Posix).is_none());
    assert!(super::conversions("%Ls", true, super::Dialect::Posix).is_none());
}

/// POSIX: `%n$` takes the nth argument, which more than one conversion may
/// take, and a format numbers all arguments or none.
#[test]
fn numbered_conversions_take_the_arguments_they_name() {
    assert_eq!(
        names("%2$s: %1$d%%", false),
        names("%d %s", false),
        "in the order of the call"
    );
    assert_eq!(names("%1$s %1$s", false), names("%s", false));
    assert_eq!(names("%3$*1$.*2$ld", false), ["int", "int", "long"]);
    assert_eq!(names("%2$d %1$s", true), names("%s %d", true));
    for format in [
        "%1$d %d",
        "%2$d",
        "%0$d",
        "%1$d %1$s",
        "%99999999999999999999$d",
    ] {
        assert!(
            super::conversions(format, false, super::Dialect::Posix).is_none(),
            "{format}"
        );
    }
}

#[test]
fn argument_sizes_follow_the_data_model() {
    // `long` is 4 bytes on ILP32 and LLP64, 8 on LP64; `size_t` and
    // `ptrdiff_t` are a pointer's size; `intmax_t` and `long long` are 8.
    assert_eq!(
        sizes("%d %ld %lld %jd %zu %td %p %s", false),
        [
            vec![4, 4, 8, 8, 4, 4, 4, 4],
            vec![4, 4, 8, 8, 8, 8, 8, 8],
            vec![4, 8, 8, 8, 8, 8, 8, 8],
        ]
    );
    // A wide character is promoted to `wint_t`, passed as an `int`; a wide
    // string is a pointer.
    assert_eq!(
        sizes("%lc %ls %c", false),
        [vec![4, 4, 4], vec![4, 8, 4], vec![4, 8, 4]]
    );
    // `long double` is the x87 format, padded to 12 or 16 bytes, except on
    // Windows, where it is a double.
    assert_eq!(
        sizes("%f %Lf", false),
        [vec![8, 12], vec![8, 8], vec![8, 16]]
    );
    // Whatever it stores, `scanf` takes a pointer.
    assert_eq!(
        sizes("%lld %Lf %jd", true),
        [vec![4, 4, 4], vec![8, 8, 8], vec![8, 8, 8]]
    );
}

#[test]
fn integer_arguments_keep_floats_where_the_convention_passes_them_there() {
    use vlk_base::target::{Format, Isa};
    use vlk_types::types::Convention;
    let types = |isa, format_kind, convention| {
        let model = vlk_arch::arch::DataModel::of(isa, format_kind);
        conversion_types("%d %f %Lf %lld", false, Dialect::Posix, convention, model)
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
    };
    // System V, AArch64 and 32-bit PowerPC pass them in vector or float
    // registers or on the stack, whose places the arguments give.
    for (isa, convention) in [
        (Isa::X86_64, Convention::SysV),
        (Isa::AArch64, Convention::Aapcs64),
        (Isa::PowerPc, Convention::PowerPc),
    ] {
        assert_eq!(
            types(isa, Format::Elf, convention),
            ["int", "double", "long double", "long long"]
        );
    }
    // On Windows a `long double` is a double, in an integer place.
    assert_eq!(
        types(Isa::X86_64, Format::Pe, Convention::Win64),
        ["int", "double", "long double", "long long"]
    );
    assert_eq!(
        types(Isa::Arm32, Format::Elf, Convention::Aapcs32),
        ["int", "double", "long double", "long long"]
    );
    // 32-bit RISC-V passes the address of a `long double`.
    assert_eq!(
        types(Isa::RiscV32, Format::Elf, Convention::Ilp32),
        ["int", "double", "long double *", "long long"]
    );
    // Elsewhere one wider than a double takes the integer places of its
    // bytes: two on 64-bit RISC-V, three words on i386.
    for (isa, convention) in [
        (Isa::RiscV64, Convention::Lp64),
        (Isa::I386, Convention::Cdecl),
    ] {
        assert_eq!(
            types(isa, Format::Elf, convention),
            ["int", "double", "long double", "long long"]
        );
    }
    assert_eq!(
        conversion_types(
            "%d %f",
            false,
            Dialect::Posix,
            Convention::Lp64,
            vlk_arch::arch::DataModel::of(Isa::RiscV64, Format::Elf)
        )
        .len(),
        2
    );
}

#[test]
fn a_register_holds_an_address_for_an_argument_list() {
    let vsnprintf = of("vsnprintf", false).expect("known");
    assert_eq!(vsnprintf.list(), Some(3));
    assert_eq!(vsnprintf.params[3], CType::Named("va_list".to_owned()));
    let passed: Vec<_> = vsnprintf
        .integer_params()
        .map(ToString::to_string)
        .collect();
    assert_eq!(passed, ["char *", "size_t", "const char *", "void *"]);
    assert_eq!(vsnprintf.pointers(), 0b1101);
}

#[test]
fn functions_on_long_double_are_declared_like_those_on_double() {
    let declared = |name| {
        let prototype = super::long_double_library(name, LongDouble::Quad)?;
        let params: Vec<_> = prototype.params.iter().map(ToString::to_string).collect();
        Some(format!("{} ({})", prototype.ret, params.join(", ")))
    };
    for (name, expected) in [
        ("sinl", "_Float128 (_Float128)"),
        ("frexpl@GLIBC_2.27", "_Float128 (_Float128, int *)"),
        ("modfl", "_Float128 (_Float128, _Float128 *)"),
        ("lrintl", "long (_Float128)"),
        ("strtold", "_Float128 (const char *, char **)"),
    ] {
        assert_eq!(declared(name).as_deref(), Some(expected), "{name}");
    }
    for name in ["sin", "ceil", "l", "total", "nexttowardl"] {
        assert_eq!(declared(name), None, "{name}");
    }
    let sine = super::long_double_library("sinl", LongDouble::Pair).expect("known");
    assert_eq!(sine.params, [CType::pair_of_doubles()]);
    assert_eq!(sine.ret, CType::pair_of_doubles());
}

#[test]
fn the_runtime_names_the_format_of_its_floats_of_16_bytes() {
    let (quad, pair) = (CType::quad(), CType::pair_of_doubles());
    for (isa, name, param, ret) in [
        (Isa::RiscV64, "__addtf3", &quad, &quad),
        (Isa::PowerPc64, "__addkf3", &quad, &quad),
        (Isa::PowerPc64, "__powikf2", &quad, &quad),
        (Isa::PowerPc64, "__powitf2", &pair, &pair),
        (Isa::PowerPc64, "__gcc_qadd", &pair, &pair),
        (Isa::PowerPc64, "__extendkftf2", &quad, &pair),
    ] {
        let known = super::wide_float_runtime(name, isa).expect("known");
        assert_eq!((&known.params[0], &known.ret), (param, ret), "{name}");
    }
    assert!(super::wide_float_runtime("__addkf3", Isa::RiscV64).is_none());
    assert!(super::wide_float_runtime("__gcc_qadd", Isa::RiscV64).is_none());
}

#[test]
fn the_objective_c_runtime_is_declared_for_macho_files_only() {
    let retain = of("_objc_retain", true).unwrap();
    assert_eq!(retain.params.len(), 1);
    assert_eq!(retain.ret.to_string(), "void *");
    assert!(of("objc_retain", false).is_none());
}

#[test]
fn the_swift_runtime_is_declared_on_every_system() {
    for (name, macho) in [("_swift_allocObject", true), ("swift_allocObject", false)] {
        assert_eq!(of(name, macho).unwrap().params.len(), 3);
    }
}
