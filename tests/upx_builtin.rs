//! Built-in decoding is compared with independently packed, self-built programs.

use crate::common;

use std::fs;

use vlk::service::Binary;

/// Recovers `input` of `tests/data/upx` without other programs, and compares it with `expected`.
#[track_caller]
fn check(input: &str, expected: &str) {
    let directory = common::root().join("tests/data/upx");
    let recovered =
        Binary::open(&directory.join(input)).unwrap_or_else(|error| panic!("{input}: {error}"));
    let image = recovered.image();
    let method = &image.packing.as_ref().unwrap().method;
    assert!(method.starts_with("built-in"), "{input}: {method}");
    let scratch = common::scratch("upx-saved");
    let saved = scratch.join("saved");
    image.save_unpacked(&saved).unwrap();
    let actual = fs::read(&saved).unwrap();
    let expected = fs::read(directory.join(expected)).unwrap();
    let different = actual.iter().zip(&expected).position(|(a, b)| a != b);
    assert!(
        actual == expected,
        "{input}: first difference {different:x?}"
    );
}

#[test]
fn elf_matches_the_original_file() {
    for arch in ["x86_64", "i386", "aarch64", "arm"] {
        for method in ["nrv2b", "nrv2d", "nrv2e", "lzma"] {
            check(&format!("{arch}.{method}.elf"), &format!("{arch}.elf"));
        }
    }
    for name in [
        "armeb",
        "mips",
        "mipsel",
        "powerpc",
        "powerpc64",
        "powerpc64le",
        "riscv64",
        "pie",
        "library",
    ] {
        for method in ["nrv2e", "lzma"] {
            check(&format!("{name}.{method}.elf"), &format!("{name}.elf"));
        }
    }
}

/// The sizes at the start of the packed data, or the header at the end, may be erased.
#[test]
fn elf_files_with_one_damaged_header_match_the_original_file() {
    let directory = common::root().join("tests/data/upx");
    let scratch = common::scratch("upx-damaged");
    for name in [
        "x86_64", "i386", "aarch64", "armeb", "powerpc", "pie", "library",
    ] {
        let packed = fs::read(directory.join(format!("{name}.nrv2e.elf"))).unwrap();
        let original = fs::read(directory.join(format!("{name}.elf"))).unwrap();
        let trailer = packed
            .windows(4)
            .rposition(|bytes| bytes == b"UPX!")
            .unwrap();
        let word = |at: usize| <[u8; 4]>::try_from(&packed[at..at + 4]).unwrap();
        let record = match packed[5] {
            1 => u32::from_le_bytes(word(trailer + 32)),
            _ => u32::from_be_bytes(word(trailer + 32)),
        };
        let record = record as usize;
        for (what, damaged) in [
            ("record", record - 8..record + 12),
            ("end", trailer..trailer + 36),
        ] {
            let mut bytes = packed.clone();
            bytes[damaged].fill(0);
            bytes.extend_from_slice(b"more");
            let input = scratch.join(format!("{name}.{what}"));
            fs::write(&input, &bytes).unwrap();
            let recovered =
                Binary::open(&input).unwrap_or_else(|error| panic!("{name} {what}: {error}"));
            let saved = scratch.join(format!("{name}.{what}.saved"));
            recovered.image().save_unpacked(&saved).unwrap();
            let expected = [&original[..], b"more"].concat();
            assert!(fs::read(&saved).unwrap() == expected, "{name} {what}");
        }
    }
}

#[test]
fn pe_imports_and_relocations_match_the_reference_file() {
    for arch in ["x86_64", "i386"] {
        for method in ["nrv2b", "nrv2d", "nrv2e", "lzma"] {
            for filter in ["0", "26", "46", "49"] {
                check(
                    &format!("{arch}.{method}.filter{filter}.exe"),
                    &format!("{arch}.reference.exe"),
                );
            }
        }
    }
    for filter in [11, 12, 13, 14, 15, 16, 24, 25] {
        check(
            &format!("i386.nrv2b.filter{filter}.exe"),
            "i386.reference.exe",
        );
    }
}

#[test]
fn pe_resources_and_other_tables_match_the_reference_file() {
    for arch in ["x86_64", "i386"] {
        for icons in [1, 2] {
            check(
                &format!("library.{arch}.icons{icons}.dll"),
                &format!("library.{arch}.reference.dll"),
            );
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
    let input = common::root().join("tests/data/upx/i386.half.exe");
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
            error.contains("unsupported built-in UPX variant (PE relocation encoding)"),
            "{error}"
        );
        assert!(error.contains(expected), "{error}");
    }
}
