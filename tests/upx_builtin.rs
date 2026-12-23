//! Built-in decoding is compared with independently packed, self-built programs.

use crate::common;

use std::fs;

use vlk::service::Binary;

#[test]
fn elf_matches_the_reference_file() {
    let directory = common::root().join("tests/data/upx");
    for arch in ["x86_64", "i386", "aarch64", "arm"] {
        for method in ["nrv2b", "nrv2d", "nrv2e", "lzma"] {
            let input = directory.join(format!("{arch}.{method}.elf"));
            let recovered =
                Binary::open(&input).unwrap_or_else(|error| panic!("{arch} {method}: {error}"));
            assert!(
                recovered
                    .image()
                    .packing
                    .as_ref()
                    .unwrap()
                    .method
                    .starts_with("built-in"),
                "{arch} {method}"
            );
            let scratch = common::scratch("upx-saved");
            let saved = scratch.join("saved.elf");
            recovered.image().save_unpacked(&saved).unwrap();
            assert_eq!(
                fs::read(&saved).unwrap(),
                fs::read(directory.join(format!("{arch}.elf"))).unwrap(),
                "{arch} {method}"
            );
        }
    }
}

#[test]
fn pe_imports_and_relocations_match_the_reference_file() {
    let directory = common::root().join("tests/data/upx");
    for arch in ["x86_64", "i386"] {
        for method in ["nrv2b", "nrv2d", "nrv2e", "lzma"] {
            for filter in ["0", "26", "46", "49"] {
                let input = directory.join(format!("{arch}.{method}.filter{filter}.exe"));
                let recovered =
                    Binary::open(&input).unwrap_or_else(|error| panic!("{arch} {method}: {error}"));
                assert!(
                    recovered
                        .image()
                        .packing
                        .as_ref()
                        .unwrap()
                        .method
                        .starts_with("built-in")
                );
                let scratch = common::scratch("upx-saved");
                let saved = scratch.join("saved.exe");
                recovered.image().save_unpacked(&saved).unwrap();
                let expected = fs::read(directory.join(format!("{arch}.reference.exe"))).unwrap();
                let actual = fs::read(&saved).unwrap();
                let different = actual.iter().zip(&expected).position(|(a, b)| a != b);
                assert!(
                    actual == expected,
                    "{arch} {method} filter {filter}: first difference {different:x?}"
                );
            }
        }
    }
}

#[test]
fn interfaces_recover_without_the_packer_on_the_path() {
    let scratch = common::scratch("upx-no-tools");
    let no_tools = scratch.join("no-tools");
    fs::create_dir(&no_tools).unwrap();
    let data = common::root().join("tests/data/upx");
    let input = data.join("x86_64.nrv2b.elf");
    let saved = ["command-line", "script"].map(|name| scratch.join(name));
    let script = scratch.join("recover.js");
    fs::write(
        &script,
        format!(
            "vlk.open({input:?}).saveUnpacked({:?}); vlk.open({input:?}).packing.method",
            saved[1]
        ),
    )
    .unwrap();
    let run = |command: &mut std::process::Command| {
        let output = command.env("PATH", &no_tools).output().unwrap();
        assert!(output.status.success(), "{output:?}");
        output
    };
    let printed = run(common::command_line()
        .args(["-D", "--save-unpacked"])
        .arg(&saved[0])
        .arg(&input)
        .arg("add3"));
    assert!(String::from_utf8_lossy(&printed.stdout).contains("add3("));
    let notes = String::from_utf8_lossy(&printed.stderr);
    assert_eq!(notes.matches("direct decoder").count(), 1, "{notes}");
    let method = run(common::command_line().arg("--run").arg(&script));
    assert!(method.stdout.starts_with(b"built-in"), "{method:?}");
    for saved in saved {
        assert!(fs::read(&saved).unwrap() == fs::read(data.join("x86_64.elf")).unwrap());
    }
}

#[test]
fn unsupported_variants_name_the_reason_when_upx_is_unavailable() {
    use std::process::Command;

    let directory = common::scratch("upx-unsupported");
    let no_tools = directory.join("no-tools");
    fs::create_dir_all(&no_tools).unwrap();
    let input = directory.join("overlay.exe");
    let mut bytes =
        fs::read(common::root().join("tests/data/upx/x86_64.nrv2b.filter49.exe")).unwrap();
    bytes.extend_from_slice(b"file overlay");
    fs::write(&input, bytes).unwrap();
    for (allowed, expected) in [(false, "--upx"), (true, "fallback failed")] {
        let output = Command::new(env!("CARGO_BIN_EXE_vlk"))
            .env("PATH", &no_tools)
            .env("TMPDIR", &*directory)
            .args(["-D", "--cache", "off"])
            .args(allowed.then_some("--upx"))
            .arg(&input)
            .arg("add3")
            .output()
            .unwrap();
        assert!(!output.status.success());
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(
            error.contains("unsupported built-in UPX variant (PE file overlay)"),
            "{error}"
        );
        assert!(error.contains(expected), "{error}");
    }
}
