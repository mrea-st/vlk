use crate::common;

use object::Object;

use vlk::ir::StmtKind;
use vlk::loader::NameSource;
use vlk::prototypes;
use vlk::service::Binary;
use vlk::target::Format;

#[test]
fn pe_import_and_call_coverage() {
    let mut report = String::new();
    for fixture in common::fixtures() {
        let Ok(mut binary) = Binary::open(&common::fixtures_dir().join(&fixture)) else {
            continue;
        };
        if binary.image().format != Format::Pe {
            continue;
        }
        let image = binary.image();
        let bytes = std::fs::read(common::fixtures_dir().join(&fixture)).unwrap();
        let file = object::File::parse(bytes.as_slice()).unwrap();
        let mut imports = Vec::new();
        for import in file.imports().unwrap() {
            let import = import.unwrap();
            let name = match import.name() {
                object::NameOrOrdinal::Name(name) => String::from_utf8_lossy(name).into_owned(),
                object::NameOrOrdinal::Ordinal(ordinal) => format!("#{ordinal}"),
            };
            imports.push(format!(
                "{}!{name}",
                String::from_utf8_lossy(import.library())
            ));
        }
        imports.sort();
        let known = imports
            .iter()
            .filter(|name| prototypes::for_image(name.rsplit_once('!').unwrap().1, image).is_some())
            .count();
        report.push_str(&format!(
            "{}: imports {known}/{}\n",
            fixture.display(),
            imports.len()
        ));
        for name in &imports {
            report.push_str(&format!(
                "  {name}: {}\n",
                if prototypes::for_image(name.rsplit_once('!').unwrap().1, image).is_some() {
                    "known"
                } else {
                    "unknown"
                }
            ));
        }
        let addresses: Vec<_> = image
            .functions
            .values()
            .filter(|function| !function.sources.contains(&NameSource::Plt))
            .map(|function| function.addr)
            .collect();
        let mut calls = 0;
        let mut known_calls = 0;
        for address in addresses {
            let blocks = binary
                .analysis(address, None)
                .unwrap_or_else(|error| panic!("{} {address:#x}: {error}", fixture.display()))
                .ir
                .code
                .blocks
                .clone();
            for statement in blocks.iter().flat_map(|block| &block.stmts) {
                if matches!(&statement.kind, StmtKind::Call(_)) {
                    calls += 1;
                    known_calls +=
                        usize::from(prototypes::called(binary.image(), statement).is_some());
                }
            }
        }
        report.push_str(&format!("  calls {known_calls}/{calls}\n"));
    }
    if let Some(difference) = common::check_expected(
        &common::root().join("tests/golden/pe_prototypes.txt"),
        &report,
    ) {
        panic!("{difference}");
    }
}

#[test]
fn a_runtime_function_is_defined_returning_what_its_callers_take() {
    // Its callers take a pointer from its declaration; one of its own ways
    // out returning a null constant does not make the definition differ.
    let mut binary = Binary::open(&common::fixtures_dir().join("rust_probe")).unwrap();
    for (name, printed) in [
        ("__rustc::__rdl_alloc", "__rustc____rdl_alloc"),
        ("__rustc::__rdl_alloc_zeroed", "__rustc____rdl_alloc_zeroed"),
    ] {
        let addr = binary.find(name).unwrap().addr;
        let code = binary.decompile(addr, None).unwrap();
        assert!(code.contains(&format!("\nuint8_t *{printed}(")), "{code}");
    }
}

#[test]
fn sigaltstack_takes_the_stack_type_its_header_declares() {
    // The header that declares it is included, so the call passes what
    // that declaration takes instead of declaring it anew.
    let mut binary = Binary::open(&common::fixtures_dir().join("rust_probe")).unwrap();
    let addr = binary
        .find("std::sys::pal::unix::stack_overflow::imp::drop_handler")
        .unwrap()
        .addr;
    let code = binary.decompile(addr, None).unwrap();
    assert!(code.contains("#include <signal.h>"), "{code}");
    assert!(
        code.contains("sigaltstack(") && code.contains("stack_t *)"),
        "{code}"
    );
    assert!(!code.contains("sigaltstack();"), "{code}");
}

/// What compilers call of the Objective-C runtime has no header that declares it.
#[test]
fn calls_of_the_objective_c_runtime_pass_what_it_takes() {
    let source = "extern void *objc_retain(void *), *objc_claimAutoreleasedReturnValue(void *);\n\
        extern void objc_release(void *), objc_storeStrong(void **, void *);\n\
        void kept(void **at, void *held) { void *it = objc_claimAutoreleasedReturnValue(held);\n\
            objc_storeStrong(at, objc_retain(it)); objc_release(it); }\n";
    for target in ["arm64-apple-macos13", "x86_64-apple-macos13"] {
        let flags = [&format!("--target={target}"), "-O2"];
        let Some(mut binary) = common::compiler::object("objective-c-runtime", &flags, source)
        else {
            return;
        };
        let code = common::printed(&mut binary, "_kept");
        assert!(!code.contains("unknown call arguments"), "{target}: {code}");
        assert!(
            code.contains("void *(objc_retain)(void *);"),
            "{target}: {code}"
        );
        common::compiler::compiles("objective-c-runtime", &code);
    }
}
