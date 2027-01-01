use super::*;

#[test]
fn targets_without_declarations_of_their_own_take_those_of_linux() {
    let prototype = crate::prototypes::of("memcpy", false).unwrap();
    assert_eq!(prototype.parameter_names, ["__dest", "__src", "__n"]);
    assert!(crate::prototypes::of("unknown_function", false).is_none());
}

#[test]
fn target_library_entries_parse_only_when_looked_up() {
    let dataset = Dataset::parse(include_str!("../linux.json"));
    let library = dataset.target("x86_64-linux-gnu");
    assert!(
        library
            .functions
            .values()
            .all(|function| function.value.get().is_none())
    );
    assert!(
        library
            .records
            .iter()
            .all(|(_, record)| record.value.get().is_none())
    );

    let prototype = library.prototype("memcpy").unwrap();
    assert_eq!(prototype.parameter_names, ["__dest", "__src", "__n"]);
    for (name, function) in &library.functions {
        if *name != "memcpy" {
            assert!(function.value.get().is_none());
        }
    }
    assert!(
        library
            .records
            .iter()
            .all(|(_, record)| record.value.get().is_none())
    );

    let (name, record) = library.records.iter().next().unwrap();
    let name = *name;
    assert!(library.record(name).is_some());
    assert!(record.value.get().is_some());
    for (record_name, record) in library.records.iter() {
        if *record_name != name {
            assert!(record.value.get().is_none());
        }
    }
}

#[test]
fn every_table_of_the_files_lists_its_names_in_order() {
    #[derive(Deserialize)]
    struct File {
        #[serde(borrow)]
        targets: FxHashMap<&'static str, FxHashMap<&'static str, &'static RawValue>>,
        #[serde(default, borrow)]
        headers: FxHashMap<&'static str, &'static RawValue>,
    }
    for (file, text) in [
        ("linux", include_str!("../linux.json")),
        ("macos", include_str!("../macos.json")),
        ("windows", include_str!("../windows.json")),
    ] {
        let File { targets, headers } = serde_json::from_str(text).unwrap();
        assert!(!targets.is_empty(), "{file}");
        let parts = targets
            .iter()
            .chain([(&"headers", &headers)])
            .flat_map(|(target, parts)| parts.iter().map(move |part| (target, part)));
        for (target, (part, text)) in parts.filter(|(_, (_, text))| text.get().starts_with('{')) {
            let table: ByName<&RawValue> = parsed(text);
            let names: Vec<&str> = table.iter().map(|(name, _)| *name).collect();
            assert!(
                names.is_sorted_by(|one, next| one < next),
                "{file}: {target}: {part}"
            );
            for (name, value) in table.iter() {
                assert_eq!(table.get(name).map(|found| found.get()), Some(value.get()));
            }
        }
    }
}

#[test]
fn unqualified_windows_names_leave_type_library_unloaded() {
    use vlk_loader::loader::{Function, NameSource};

    if std::env::var_os("VLK_PROTOTYPE_LOOKUP_CHILD").is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                concat!(
                    "prototypes::generated::tests::",
                    "unqualified_windows_names_leave_type_library_unloaded",
                ),
                "--nocapture",
            ])
            .env("VLK_PROTOTYPE_LOOKUP_CHILD", "1")
            .output()
            .unwrap();
        assert!(
            output.status.success() && String::from_utf8_lossy(&output.stdout).contains("1 passed"),
            "{output:?}"
        );
        return;
    }
    assert!(WINDOWS.get().is_none());
    for isa in [Isa::I386, Isa::X86_64] {
        let mut program =
            vlk_program::program::Program::new(Image::from_code(isa, 0x1000, vec![0xc3]));
        program.image_mut().format = Format::Pe;
        program.image_mut().functions.insert(
            0x1000,
            Function {
                addr: 0x1000,
                size: Some(1),
                size_estimated: false,
                name: Some("reg_div".to_owned()),
                aliases: Vec::new(),
                sources: vec![NameSource::Symtab],
                library: None,
            },
        );
        let symbols = vlk_render::render::callee_names(&program);
        assert_eq!(symbols.functions[&0x1000], "reg_div");
        assert!(WINDOWS.get().is_none());
    }
}

#[test]
fn guid_matches_require_complete_read_only_windows_data() {
    let guids = &windows().target("i686-w64-mingw32").guids;
    assert!(guids.len() >= 600);
    assert_eq!(*guids, windows().target("x86_64-w64-mingw32").guids);
    for arch in ["x86_64", "i686"] {
        let mut image = vlk_analysis::lift::load(
            &std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
                .join(format!("tests/fixtures/com_{arch}.dll")),
        )
        .unwrap();
        let address = *image
            .data_symbols
            .iter()
            .find(|(_, name)| name.trim_start_matches('_') == "IID_IUnknown")
            .unwrap()
            .0;
        let guid = guid_at(&image, address).unwrap();
        assert!(guid.names.iter().any(|name| name == "IID_IUnknown"));
        assert_eq!(guid.value, "00000000-0000-0000-c000-000000000046");
        assert_eq!(
            guid.bytes,
            [0, 0, 0, 0, 0, 0, 0, 0, 0xc0, 0, 0, 0, 0, 0, 0, 0x46]
        );
        let start = image.section_at(address).unwrap().vaddr;
        let section = image
            .sections
            .iter()
            .position(|section| section.vaddr == start)
            .unwrap();
        let size = image.sections[section].size;
        let file_size = image.sections[section].file_size;
        image.sections[section].size = address - start + 15;
        assert!(guid_at(&image, address).is_none());
        image.sections[section].size = size;
        image.sections[section].file_size = address - start + 15;
        assert!(guid_at(&image, address).is_none());
        image.sections[section].file_size = file_size;
        image.sections[section].read_only = false;
        assert!(guid_at(&image, address).is_none());
        image.sections[section].read_only = true;
        image.sections[section].executable = true;
        assert!(guid_at(&image, address).is_none());
        image.sections[section].executable = false;
        image.format = Format::Elf;
        assert!(guid_at(&image, address).is_none());
        assert!(guid_at(&image, u64::MAX).is_none());
    }
}

#[test]
fn rendered_windows_function_pointer_declarations_compile_for_both_targets() {
    use std::process::Command;

    for (target, data) in Dataset::parse(include_str!("../windows.json")).targets {
        let mut pending = Vec::new();
        let mut declarations = Vec::new();
        for record in data.get().records.iter().map(|(_, record)| record.get()) {
            for field in &record.fields {
                let ty = super::super::parse_type(field.ty);
                if !field.ty.contains("(*") {
                    continue;
                }
                record_dependencies(&ty, &mut pending);
                let name = format!("callback_{}", declarations.len());
                declarations.push(format!("typedef {};\n", ty.declaration(&name)));
            }
        }
        assert!(
            declarations.len() > 1000,
            "{target}: {}",
            declarations.len()
        );
        pending.sort();
        pending.dedup();
        let mut text = String::from("#include <stdint.h>\n#include <stddef.h>\n");
        for tag in pending {
            text.push_str(&format!("{tag};\n"));
        }
        text.extend(declarations);
        let directory = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("target/library-function-fields");
        std::fs::create_dir_all(&directory).unwrap();
        let source = directory.join(format!("{target}.c"));
        std::fs::write(&source, text).unwrap();
        let output = Command::new("clang")
            .args([
                "-target",
                target,
                "-ffreestanding",
                "-std=c11",
                "-fsyntax-only",
                "-Werror",
            ])
            .arg(&source)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{target}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn i386_stdcall_import_cleanup_preserves_following_arguments() {
    let code = vec![
        0x6a, 7, 0xff, 0x15, 0x00, 0x20, 0x00, 0x00, 0x8b, 0x44, 0x24, 0x04, 0x50, 0xff, 0x15,
        0x00, 0x20, 0x00, 0x00, 0xc3,
    ];
    let size = code.len() as u64;
    let mut program = vlk_program::program::Program::new(Image::from_code(Isa::I386, 0x1000, code));
    program.image_mut().format = Format::Pe;
    program
        .image_mut()
        .imports
        .insert(0x2000, "GetFileType".into());
    program
        .image_mut()
        .qualified_imports
        .insert(0x2000, "kernel32.dll!GetFileType".into());
    let function = vlk_loader::loader::Function {
        addr: 0x1000,
        size: Some(size),
        size_estimated: false,
        name: Some("two_calls".into()),
        aliases: Vec::new(),
        library: None,
        sources: Vec::new(),
    };
    program
        .image_mut()
        .functions
        .insert(function.addr, function.clone());
    let analysis = vlk_analysis::analysis::analyze(&program, &function, None).unwrap();
    let code = vlk_render::render::render(
        &analysis.ir,
        &[],
        &vlk_render::render::callee_names(&program),
        &[],
    );
    assert!(code.contains("GetFileType((void *)0x7)"), "{code}");
    // The parameter is read only to be passed on, so it takes the type of
    // the parameter it is passed as.
    assert!(code.contains("two_calls(void *a0)"), "{code}");
    assert!(code.contains("GetFileType(a0)"), "{code}");
    assert!(!code.contains("esp"), "{code}");
}

#[test]
fn i386_import_conventions_and_cleanup_use_the_target_library() {
    let mut image = Image::from_code(Isa::I386, 0x1000, Vec::new());
    image.format = Format::Pe;
    assert_eq!(
        i386_import(&image, "kernel32.dll!GetFileType"),
        Some((vlk_types::types::Convention::Stdcall, 4))
    );
    assert_eq!(
        i386_import(&image, "kernel32.dll!GetLastError"),
        Some((vlk_types::types::Convention::Stdcall, 0))
    );
    assert_eq!(
        i386_import(&image, "msvcrt.dll!calloc"),
        Some((vlk_types::types::Convention::Cdecl, 0))
    );
    assert_eq!(
        i386_import(&image, "kernel32.dll!VirtualAlloc"),
        Some((vlk_types::types::Convention::Stdcall, 16))
    );
    assert_eq!(i386_import(&image, "other.dll!GetFileType"), None);
    assert_eq!(
        for_image("msvcrt.dll!time", &image).unwrap().ret.integer(),
        Some((32, true))
    );
    image.isa = Isa::X86_64;
    assert_eq!(
        for_image("msvcrt.dll!time", &image).unwrap().ret.integer(),
        Some((64, true))
    );
    assert_eq!(i386_import(&image, "kernel32.dll!GetFileType"), None);
}

#[test]
fn target_libraries_do_not_cross_formats_or_architectures() {
    let mut image = Image::from_code(Isa::X86_64, 0x1000, Vec::new());
    assert_eq!(
        for_image("umask", &image).unwrap().ret.integer(),
        Some((32, false))
    );
    assert!(!for_image("pthread_self", &image).unwrap().ret.is_pointer());
    assert!(for_image("kernel32.dll!OpenProcess", &image).is_none());
    image.format = Format::Pe;
    assert!(for_image("getgrgid_r", &image).is_none());
    assert!(for_image("OpenProcess", &image).is_none());
    assert!(
        for_image("KERNEL32.DLL!OpenProcess", &image)
            .unwrap()
            .ret
            .is_pointer()
    );
    assert!(for_image("other.dll!OpenProcess", &image).is_none());
    assert!(for_image("kernel32.dll!#1", &image).is_none());
    assert_eq!(
        for_image("kernel32.dll!_lclose", &image)
            .unwrap()
            .ret
            .integer(),
        Some((32, true))
    );
    assert_eq!(
        for_image("user32.dll!GetWindowLongW", &image)
            .unwrap()
            .ret
            .integer(),
        Some((32, true))
    );
    let wide = for_image("kernel32.dll!lstrlenW", &image).unwrap();
    assert_eq!(
        wide.params[0],
        CType::pointer_to(CType::Named("const unsigned short".into()))
    );
    assert_eq!(
        for_image("kernel32.dll!GetModuleHandleW", &image)
            .unwrap()
            .parameter_names,
        ["lpModuleName"]
    );
    image.isa = Isa::AArch64;
    assert!(for_image("kernel32.dll!OpenProcess", &image).is_none());
    image.format = Format::Elf;
    assert_eq!(
        for_image("umask", &image).unwrap().ret.integer(),
        Some((32, false))
    );
    image.isa = Isa::Unsupported;
    assert!(for_image("umask", &image).is_none());
}

#[test]
fn windows_crt_dll_names_and_forwarders_preserve_signatures() {
    let mut image = Image::from_code(Isa::X86_64, 0x1000, Vec::new());
    image.format = Format::Pe;
    for dll in [
        "MSVCRT.DLL",
        "UCRTBASE.DLL",
        "API-MS-WIN-CRT-STRING-L1-1-0.DLL",
    ] {
        let prototype = for_image(&format!("{dll}!wcscpy_s"), &image).unwrap();
        assert_eq!(prototype.fixed(), 3);
        assert_eq!(prototype.params[1].integer(), Some((64, false)));
        assert_eq!(
            prototype.params[0],
            CType::pointer_to(CType::Named("unsigned short".into()))
        );
        assert!(for_image(&format!("{dll}!#42"), &image).is_none());
    }
    assert!(for_image("other.dll!wcscpy_s", &image).is_none());
    assert!(for_image("msvcrt.dll!WCSCPY_S", &image).is_none());
    let number = for_image("msvcrt.dll!strtol", &image).unwrap();
    assert_eq!(number.ret.integer(), Some((32, true)));
    assert!(for_image("api-ms-win-core-file-l1-1-0.dll!GetFileType", &image).is_some());
    assert!(for_image("api-ms-win-security-base-l1-1-0.dll!RegCloseKey", &image).is_some());
    image.imports.insert(0x2000, "wcscpy_s".into());
    image
        .qualified_imports
        .insert(0x2000, "MsVcRt.DlL!wcscpy_s".into());
    assert_eq!(for_image("wcscpy_s", &image).unwrap().fixed(), 3);
    assert!(for_image("msvcrt.dll!printf", &image).is_none());
    assert!(super::super::for_image("printf", &image).unwrap().variadic);
    let x86 = windows().target("i686-w64-mingw32");
    let name = windows_import_name(x86, "msvcrt.dll!wcscpy_s").unwrap();
    let copy = x86.prototype(name).unwrap();
    assert_eq!(copy.params[1].integer(), Some((32, false)));
}

#[test]
fn shared_library_records_require_matching_definitions_without_dependencies() {
    let records = LibraryRecords(Some(macos_library()));
    let mut definition = Definition {
        name: "struct iovec".into(),
        members: vec!["void *iov_base;".into(), "size_t iov_len;".into()],
        fields: vec!["iov_base".into(), "iov_len".into()],
        contains: Vec::new(),
        size: 16,
        alignment: Some(8),
        compatible_with: vec![Convention::SysV, Convention::Aapcs64],
    };
    assert!(records.declares(&definition));
    definition.contains.push("struct custom".into());
    assert!(!records.declares(&definition));
    definition.contains.clear();
    definition.members[0] = "struct custom iov_base;".into();
    assert!(!records.declares(&definition));
}

#[test]
fn only_the_library_of_the_image_declares_a_record() {
    let definition = Definition {
        name: "struct iovec".into(),
        members: vec!["void *iov_base;".into(), "size_t iov_len;".into()],
        fields: vec!["iov_base".into(), "iov_len".into()],
        contains: Vec::new(),
        size: 16,
        alignment: Some(8),
        compatible_with: vec![Convention::SysV],
    };
    assert!(LibraryRecords(Some(macos_library())).declares(&definition));
    let mut image = Image::from_code(Isa::X86_64, 0x1000, vec![0xc3]);
    image.format = Format::Pe;
    assert!(!LibraryRecords::of(&image).declares(&definition));
    assert!(!LibraryRecords::default().declares(&definition));
}

#[test]
fn generated_signatures_have_supported_scalar_abi_types() {
    assert!(macos_library().functions.len() > 800);
    for (name, entry) in &macos_library().functions {
        let prototype = macos_library().prototype(name).unwrap();
        let text: &'static str = parsed(entry.text);
        assert_eq!(super::super::parse(text).0, *name);
        let types = prototype.params.iter().chain([&prototype.ret]);
        for ty in types {
            assert!(
                matches!(ty, CType::Void | CType::Pointer(_))
                    || ty.integer().is_some()
                    || ty.is_sse_float(),
                "{name}: {ty}"
            );
        }
    }
    let mask = of("umask").unwrap();
    assert_eq!(mask.ret.integer(), Some((16, false)));
    assert_eq!(
        crate::prototypes::of("memcpy", false)
            .unwrap()
            .parameter_names,
        ["__dest", "__src", "__n"]
    );
    assert!(
        of("div").is_none(),
        "aggregate return needs ABI classification"
    );
}

#[test]
fn all_target_declarations_use_supported_scalar_types_and_fitted_fields() {
    for text in [
        include_str!("../windows.json"),
        include_str!("../linux.json"),
    ] {
        let targets = Dataset::parse(text).targets;
        assert_eq!(targets.len(), 2);
        for (target, data) in &targets {
            let data = data.get();
            assert!(!data.functions.is_empty(), "{target}");
            for (name, entry) in &data.functions {
                let prototype = data.prototype(name).unwrap();
                let text: &'static str = parsed(entry.text);
                assert_eq!(super::super::parse(text).0, *name, "{target}: {name}");
                for ty in prototype.params.iter().chain([&prototype.ret]) {
                    assert!(
                        matches!(ty, CType::Void | CType::Pointer(_))
                            || ty.integer().is_some()
                            || ty.is_sse_float(),
                        "{target}: {name}: {ty}"
                    );
                }
            }
            for (name, record) in data.records.iter() {
                let record = record.get();
                assert!(record.align.is_power_of_two(), "{target}: {name}");
                assert!(record.size.is_multiple_of(record.align), "{target}: {name}");
                let mut end = 0;
                for field in &record.fields {
                    assert!(field.offset >= end && field.width > 0, "{target}: {name}");
                    end = field.offset.checked_add(field.width).unwrap();
                    assert!(end <= record.size, "{target}: {name}");
                }
            }
        }
    }
}

#[test]
fn generated_fields_fit_the_record_without_overlap() {
    assert!(macos_library().record("struct __sigaction").unwrap().opaque);
    assert!(
        macos_library()
            .record("struct iovec")
            .unwrap()
            .fields
            .iter()
            .any(|field| field.offset == 8
                && field.name == "iov_len"
                && field.ty == "size_t"
                && field.width == 8)
    );
    for (name, record) in macos_library().records.iter() {
        let record = record.get();
        assert!(record.align.is_power_of_two());
        assert!(record.size.is_multiple_of(record.align));
        let mut end = 0;
        for field in &record.fields {
            let ty = super::super::parse_type(field.ty);
            assert!(
                field.offset >= end && field.width > 0,
                "{name}: {}",
                field.ty
            );
            assert!(ty.is_pointer() || ty.integer().is_some() || ty.is_sse_float());
            end = field.offset.checked_add(field.width).unwrap();
            assert!(end <= record.size);
        }
    }
}

#[test]
fn a_record_that_a_standard_header_defines_shows_its_members() {
    for (library, names) in [
        (macos_library(), ["struct timeval", "struct rusage"]),
        (
            linux().target("x86_64-linux-gnu"),
            ["struct timeval", "struct timespec"],
        ),
        (
            linux().target("aarch64-linux-gnu"),
            ["struct timeval", "struct timespec"],
        ),
        (
            windows().target("x86_64-w64-mingw32"),
            ["struct timeval", "struct _heapinfo"],
        ),
    ] {
        for name in names {
            let record = library.record(name).unwrap();
            assert!(!record.opaque && record.fields.len() > 1, "{name}");
        }
    }
}

#[test]
fn macos_declarations_do_not_supply_other_platforms() {
    assert!(super::super::of("strmode", false).is_none());
    assert_eq!(super::super::of("_strmode", true).unwrap().fixed(), 2);
    assert_eq!(super::super::of("_getgrgid_r", true).unwrap().fixed(), 5);
    assert_eq!(
        super::super::of("_pthread_self", true).unwrap().pointers(),
        0
    );
    assert!(
        super::super::of("_pthread_self", true)
            .unwrap()
            .ret
            .is_pointer()
    );
}

#[test]
fn the_types_no_header_declares_by_default_are_listed() {
    use super::super::headers::{Declared, EXTENSION_TYPES, Platform, header};
    let words = |text: &str| -> Vec<String> {
        let words = text.split(|at: char| !at.is_alphanumeric() && at != '_');
        words.map(str::to_owned).collect()
    };
    let data: serde_json::Value = serde_json::from_str(include_str!("../linux.json")).unwrap();
    for target in data["targets"].as_object().unwrap().values() {
        let functions = target["functions"].as_object().unwrap().values();
        let named: std::collections::BTreeSet<String> = functions
            .flat_map(|text| words(text.as_str().unwrap()))
            .filter(|word| target["typedefs"].get(word).is_some_and(|ty| ty == word))
            .filter(|word| header(Platform::Linux, Declared::Type, word).is_none())
            .collect();
        assert!(named.iter().map(String::as_str).eq(EXTENSION_TYPES));
    }
}

#[test]
fn functions_the_headers_declare_have_their_prototypes() {
    let dataset = Dataset::parse(include_str!("../linux.json"));
    let library = dataset.target("x86_64-linux-gnu");
    let execle = library.prototype("execle").unwrap();
    assert!(execle.variadic);
    assert_eq!(execle.params.len(), 2);
    assert_eq!(execle.format, None);
    let printf = library.prototype("printf").unwrap();
    assert!(printf.variadic);
    assert_eq!(printf.format, Some(0));
    assert_eq!(library.prototype("snprintf").unwrap().format, Some(2));
    // Types without a printable layout are named as the headers name them.
    let init = library.prototype("pthread_condattr_init").unwrap();
    assert_eq!(init.params[0].to_string(), "pthread_condattr_t *");
    let mask = library.prototype("pthread_sigmask").unwrap();
    assert_eq!(mask.params[2].to_string(), "sigset_t *");
    assert_eq!(
        library.prototype("opendir").unwrap().ret.to_string(),
        "DIR *"
    );
    let sort = library.prototype("qsort").unwrap();
    assert!(matches!(sort.params[3], CType::Pointer(_)));
    // As declared without the extension macros, which printed code does not define.
    let limit = library.prototype("getrlimit").unwrap();
    assert_eq!(limit.params[0].to_string(), "int");
    let accept = library.prototype("accept").unwrap();
    assert_eq!(accept.params[1].to_string(), "struct sockaddr *");
}

/// Code of one platform compiles with the headers of the other.
#[test]
fn a_record_with_a_tag_of_its_library_is_called_by_its_public_name() {
    let linux = super::linux().target("x86_64-linux-gnu");
    for (function, ty) in [
        ("sigaltstack", "stack_t *"),
        ("pthread_mutex_lock", "pthread_mutex_t *"),
        ("pthread_attr_init", "pthread_attr_t *"),
    ] {
        for library in [super::macos_library(), linux] {
            let prototype = library.prototype(function).unwrap();
            assert_eq!(
                prototype.params.last().unwrap().to_string(),
                ty,
                "{function}"
            );
        }
    }
}

#[test]
fn the_linux_data_is_made_from_the_headers_the_macos_data_is() {
    #[derive(serde::Deserialize)]
    struct Data {
        source: serde_json::Value,
    }
    let macos: Data = serde_json::from_str(include_str!("../macos.json")).unwrap();
    let linux: Data = serde_json::from_str(include_str!("../linux.json")).unwrap();
    let standard = &macos.source["standard_headers"];
    let linux: Vec<&str> = linux.source["headers"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(serde_json::Value::as_str)
        .collect();
    // Of the generator's headers, <sys/event.h> is macOS's alone.
    let missing: Vec<&String> = macos.source["headers"]
        .as_object()
        .unwrap()
        .keys()
        .filter(|header| {
            !header.starts_with("clang/")
                && *header != "sys/event.h"
                && !standard
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|other| other.as_str() == Some(header.as_str()))
                && !linux.contains(&header.as_str())
        })
        .collect();
    assert!(
        missing.is_empty(),
        "linux.json predates {missing:?}: regenerate it with \
         tools/generate_type_library.py --platform linux"
    );
}

#[test]
fn generated_declarations_know_the_formats_the_table_knows() {
    for (name, listed) in super::super::table(super::super::LIBRARY) {
        let macos = super::macos_library().prototype(name);
        let linux = super::linux()
            .targets
            .values()
            .filter_map(|target| target.get().prototype(name));
        for generated in macos.into_iter().chain(linux) {
            assert_eq!(generated.format, listed.format, "{name}");
        }
    }
}
