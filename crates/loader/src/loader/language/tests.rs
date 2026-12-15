use super::*;

fn fixture(name: &str) -> Image {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures")
        .join(name);
    crate::loader::load_file(&path).unwrap()
}

fn named(image: &Image, name: &str) -> u64 {
    image
        .functions
        .values()
        .find(|function| function.name.as_deref() == Some(name))
        .unwrap_or_else(|| panic!("no function {name}"))
        .addr
}

#[test]
fn compile_units_name_c_with_or_without_symbols() {
    for fixture_name in [
        "compilers/calls.gcc14.elf",
        "compilers/calls.clang18.elf",
        "compilers/memory.gcc12.elf",
        "compilers/loops.clang23.elf",
    ] {
        let image = fixture(fixture_name);
        assert!(
            image
                .functions
                .keys()
                .all(|addr| image.language_of(*addr) == Some(Language::C)),
            "{fixture_name}"
        );
        let languages = image.languages.get().unwrap();
        assert_eq!(languages.image, Some(Language::C), "{fixture_name}");
    }
}

#[test]
fn debug_information_names_c_without_a_symbol_table() {
    let image = fixture("arm64_debug_stripped.elf");
    assert!(image.stripped);
    assert!(!image.functions.is_empty());
    assert!(
        image
            .functions
            .keys()
            .all(|addr| image.language_of(*addr) == Some(Language::C))
    );
}

#[test]
fn c_without_debug_information_tells_no_language() {
    for fixture_name in [
        "cold_gcc",
        "cold_gcc_stripped",
        "x64_loops_stripped.o",
        "tail_calls_stripped.o",
    ] {
        let image = fixture(fixture_name);
        assert!(
            image
                .functions
                .keys()
                .all(|addr| image.language_of(*addr).is_none()),
            "{fixture_name}"
        );
    }
}

#[test]
fn itanium_symbols_name_cpp_functions() {
    for fixture_name in ["cpp_virtual_x64.elf", "cpp_virtual_a64.elf"] {
        let image = fixture(fixture_name);
        let method = image
            .functions
            .values()
            .find(|function| {
                function
                    .name
                    .as_deref()
                    .is_some_and(|name| name.contains("::"))
            })
            .unwrap();
        assert_eq!(
            image.language_of(method.addr),
            Some(Language::Cpp),
            "{fixture_name}"
        );
        // A name outside the scheme tells nothing, and neither does the image.
        assert_eq!(
            image.language_of(named(&image, "__cxa_pure_virtual")),
            None,
            "{fixture_name}"
        );
    }
}

#[test]
fn rust_images_are_rust_stripped_or_not() {
    for fixture_name in [
        "rust_probe",
        "rust_probe_arm64",
        "rust_demo",
        "rust_demo_arm64",
        "compilers/rust_probe.rust1.66",
        "compilers/rust_probe.rust1.75",
        "compilers/rust_probe.rust1.100",
    ] {
        let image = fixture(fixture_name);
        let open = image
            .functions
            .values()
            .find(|function| function.name.as_deref() == Some("<std::sys::fs::unix::File>::open_c"))
            .or_else(|| {
                image
                    .functions
                    .values()
                    .find(|function| function.name.is_some())
            })
            .unwrap();
        assert_eq!(
            image.language_of(open.addr),
            Some(Language::Rust),
            "{fixture_name}"
        );
    }
    for fixture_name in ["rust_probe_stripped", "rust_probe_arm64_stripped"] {
        let image = fixture(fixture_name);
        assert!(
            image
                .functions
                .keys()
                .all(|addr| image.language_of(*addr) == Some(Language::Rust)),
            "{fixture_name}"
        );
    }
}

#[test]
fn rust_evidence_comes_from_units_symbols_and_panic_locations() {
    let image = fixture("rust_probe");
    let languages = image.languages.get_or_init(|| Languages::read(&image));
    assert!(languages.units.iter().all(|unit| unit.2 == Language::Rust));
    assert!(!languages.units.is_empty());
    assert!(
        languages
            .symbols
            .values()
            .any(|language| *language == Language::Rust)
    );
    assert!(rust_runtime(&image));
    for fixture_name in [
        "rust_probe_stripped",
        "rust_probe_arm64_stripped",
        "compilers/rust_probe.rust1.66",
    ] {
        assert!(rust_runtime(&fixture(fixture_name)), "{fixture_name}");
    }
    for fixture_name in [
        "compilers/calls.gcc14.elf",
        "cpp_virtual_x64.elf",
        "go_probe",
        "arm64_debug_stripped.elf",
    ] {
        assert!(!rust_runtime(&fixture(fixture_name)), "{fixture_name}");
    }
}

#[test]
fn go_function_tables_name_go_functions() {
    for fixture_name in [
        "go_probe",
        "go_stripped",
        "go_probe_arm64",
        "go_stripped_arm64",
        "compilers/go_probe.go1.19",
        "compilers/go_probe.go1.27",
    ] {
        let image = fixture(fixture_name);
        assert!(image.go, "{fixture_name}");
        assert_eq!(
            image.language_of(named(&image, "main.main")),
            Some(Language::Go),
            "{fixture_name}"
        );
        assert_eq!(
            image.languages.get().unwrap().image,
            Some(Language::Go),
            "{fixture_name}"
        );
    }
}

#[test]
fn finer_evidence_wins_over_the_image() {
    let mut image = Image::from_code(vlk_base::target::Isa::X86_64, 0x1000, vec![0xc3; 0x400]);
    image
        .languages
        .set(Languages {
            units: vec![
                (0x1000, 0x1100, Language::C),
                (0x1200, 0x1280, Language::Other),
            ],
            symbols: [(0x1300, Language::Cpp), (0x1050, Language::Rust)]
                .into_iter()
                .collect(),
            image: Some(Language::Rust),
        })
        .unwrap();
    assert_eq!(image.language_of(0x1050), Some(Language::C));
    assert_eq!(image.language_of(0x10ff), Some(Language::C));
    assert_eq!(image.language_of(0x1100), Some(Language::Rust));
    assert_eq!(image.language_of(0x1240), Some(Language::Other));
    assert_eq!(image.language_of(0x1300), Some(Language::Cpp));
    assert_eq!(image.language_of(0x1380), Some(Language::Rust));
    // In an image with a Go function table, a function it does not list is
    // not Go, whatever the image is.
    image.go = true;
    crate::loader::upsert(
        &mut image.functions,
        0x1380,
        Some("main.run".to_owned()),
        Some(0x10),
        NameSource::Pclntab,
    );
    assert_eq!(image.language_of(0x1380), Some(Language::Go));
    assert_eq!(image.language_of(0x13a0), None);
}

#[test]
fn producers_name_languages_without_a_language_attribute() {
    for (producer, language) in [
        (
            "GNU C17 14.2.0 -mtune=generic -march=x86-64 -g",
            Some(Language::C),
        ),
        ("GNU C++17 13.1.0 -g -O2", Some(Language::Cpp)),
        ("GNU C89 12.1.0", Some(Language::C)),
        ("GNU Objective-C 12.1.0", Some(Language::ObjC)),
        ("GNU AS 2.42", Some(Language::Other)),
        (
            "clang LLVM (rustc version 1.92.0 (ded5c06cf 2025-12-08))",
            Some(Language::Rust),
        ),
        ("Go cmd/compile go1.22.12", Some(Language::Go)),
        ("Ubuntu clang version 18.1.3", None),
    ] {
        assert_eq!(Language::from_producer(producer), language, "{producer}");
    }
}

#[test]
fn mangling_schemes_name_languages() {
    for (name, language) in [
        (
            "_ZN4core9panicking5panic17h0123456789abcdefE",
            Some(Language::Rust),
        ),
        (
            "__ZN3std2io5stdio6_print17hfedcba9876543210E",
            Some(Language::Rust),
        ),
        ("_RNvCs1234_7mycrate4main", Some(Language::Rust)),
        ("_ZN3foo3barEv", Some(Language::Cpp)),
        ("_ZN3foo17hello_world_threeE", Some(Language::Cpp)),
        ("_Z3addii", Some(Language::Cpp)),
        ("__Z3addii", Some(Language::Cpp)),
        ("-[Window close]", Some(Language::ObjC)),
        ("+[Window new]", Some(Language::ObjC)),
        ("main", None),
        ("_Rust_like_but_plain", None),
    ] {
        assert_eq!(symbols::language(name), language, "{name}");
    }
}

#[test]
fn string_conventions_follow_the_language() {
    for language in [Language::Rust, Language::Go] {
        assert!(language.sized_strings() && !language.terminated_strings());
    }
    for language in [Language::C, Language::Cpp, Language::ObjC, Language::ObjCpp] {
        assert!(language.terminated_strings() && !language.sized_strings());
    }
    assert!(!Language::Other.sized_strings() && !Language::Other.terminated_strings());
}
