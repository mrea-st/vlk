use crate::common;

use vlk::{loader, service::Session};

#[test]
fn printed_seh_regions_and_discovered_functions() {
    for optimization in ["O0", "O2"] {
        let path = common::fixtures_dir().join(format!("seh.{optimization}.dll"));
        let mut session = Session::default();
        let binary = session.open(&path).unwrap();
        for (name, region, count) in [
            ("seh_except", "__except (filter at ", 1),
            ("seh_finally", "__finally (termination handler at ", 1),
            ("seh_nested", "__except (1)", 3),
        ] {
            let function = binary
                .image()
                .functions
                .values()
                .find(|f| f.name.as_deref() == Some(name))
                .unwrap();
            let address = function.addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(
                code.contains("Windows x64 exception handler: __C_specific_handler"),
                "{optimization}: {code}"
            );
            assert_eq!(
                code.matches("/* __try [").count(),
                count,
                "{optimization}: {code}"
            );
            assert!(code.contains(region), "{optimization}: {code}");
            assert!(code.contains("exception dispatch is not represented by standard C"));
            if name == "seh_nested" {
                assert!(code.contains("__finally (termination handler at "));
            }
            // SEH syntax occurs only in comments, preserving standard-C syntax.
            for line in code.lines().filter(|line| {
                line.contains("__try") || line.contains("__except") || line.contains("__finally")
            }) {
                assert!(line.starts_with("/*"), "{line}");
            }
        }
        for name in [
            "seh_except__except_filter_0",
            "seh_finally__finally_0",
            "seh_nested__finally_0",
        ] {
            let function = binary
                .image()
                .functions
                .values()
                .find(|f| {
                    f.name.as_deref() == Some(name) || f.aliases.iter().any(|alias| alias == name)
                })
                .unwrap_or_else(|| panic!("{optimization}: missing {name}"));
            assert!(function.sources.contains(&loader::NameSource::Unwind));
            assert!(binary.decompile(function.addr, None).is_ok());
        }
    }
}

#[test]
fn cpp_frame_handler3_catches_are_printed_and_named() {
    for optimization in ["O0", "O2"] {
        let path = common::fixtures_dir().join(format!("seh_cpp.{optimization}.dll"));
        let mut session = Session::default();
        let binary = session.open(&path).unwrap();
        let function = binary
            .image()
            .functions
            .values()
            .find(|f| f.name.as_deref() == Some("cpp_catch"))
            .unwrap();
        let address = function.addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(
            code.contains("__CxxFrameHandler3"),
            "{optimization}: {code}"
        );
        assert!(
            code.contains("C++ try states [0, 0]: catch handler at "),
            "{optimization}: {code}"
        );
        let catch = binary
            .image()
            .functions
            .values()
            .find(|f| f.name.as_deref() == Some("cpp_catch__catch_0"))
            .unwrap();
        assert!(code.contains(&format!("catch handler at {:#x}", catch.addr)));
    }
}

#[test]
fn arm64_exception_tables_are_read() {
    let built = common::built("make_arm64_seh_fixtures.sh", &[]);
    for (file, name, expected) in [
        (
            "seh.dll",
            "seh_except",
            &["handler: __C_specific_handler", "__except (filter at "][..],
        ),
        (
            "seh.dll",
            "seh_finally",
            &["__finally (termination handler at "],
        ),
        ("seh.dll", "seh_nested", &["__except (1)", "__finally ("]),
        (
            "seh_cpp.dll",
            "cpp_catch",
            &[
                "Windows ARM64 exception handler: __CxxFrameHandler3",
                "C++ try states [0, 0]: catch handler at ",
                "catch (...)",
            ],
        ),
    ] {
        let mut binary = vlk::service::Binary::open(&built.join(file)).unwrap();
        let address = binary.find(name).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        for expected in expected {
            assert!(code.contains(expected), "{name}: {expected}: {code}");
        }
    }
}

/// The returns the exception paths reach outside the normal flow all read the local the
/// normal flow assigned.
#[test]
fn disconnected_exception_returns_read_the_assigned_local() {
    let mut binary =
        vlk::service::Binary::open(&common::fixtures_dir().join("seh.O2.dll")).unwrap();
    let address = binary.find("seh_nested").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    let returns: std::collections::BTreeSet<_> = code
        .lines()
        .map(str::trim)
        .filter(|line| line.starts_with("return "))
        .collect();
    assert_eq!(returns.len(), 1, "{code}");
    let returned = returns.first().unwrap().trim_start_matches("return ");
    let variable = returned.trim_end_matches(';');
    assert!(
        code.contains(&format!("{variable} = imported_value(a0);")),
        "{code}"
    );
}
