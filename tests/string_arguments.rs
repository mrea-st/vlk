use crate::common;

use std::process::Command;

use vlk::service::Binary;

fn decompiled(binary: &mut Binary, name: &str) -> String {
    let address = binary.find(name).expect("a function").addr;
    binary
        .decompile(address, None, None)
        .unwrap_or_else(|error| panic!("{error}"))
}

/// Unoptimized code keeps a string argument in a stack slot and reads its
/// bytes through reloads of it; the argument and the slot are still strings.
/// Skipped without a compiler for the target.
#[test]
fn spilled_string_arguments_stay_strings() {
    let compiler =
        std::env::var_os("VLK_TEST_CC").map_or_else(|| "clang".into(), std::path::PathBuf::from);
    let scratch = common::root().join("target/spilled-string-arguments");
    std::fs::create_dir_all(&scratch).expect("a scratch directory");
    let source = scratch.join("input.c");
    let object = scratch.join("input.o");
    std::fs::write(
        &source,
        "int count_spaces(const char *s) { int n = 0; while (*s) { if (*s == ' ') n++; s++; } return n; }\n\
         void upper(char *s) { for (; *s; s++) if (*s >= 'a' && *s <= 'z') *s -= 32; }\n",
    )
    .expect("a scratch file");
    let built = Command::new(&compiler)
        .args(["--target=x86_64-unknown-linux-gnu", "-O0", "-c"])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .status()
        .is_ok_and(|status| status.success());
    if !built {
        vlk_base::skip_test("the spilled string check: no compiler for the target on PATH");
        return;
    }
    let mut binary = Binary::open(&object).unwrap_or_else(|error| panic!("{error}"));
    let code = decompiled(&mut binary, "count_spaces");
    assert!(code.contains("count_spaces(const char *a0)"), "{code}");
    assert!(code.contains("const char *local_0;"), "{code}");
    let code = decompiled(&mut binary, "upper");
    assert!(code.contains("upper(char *a0)"), "{code}");
    assert!(code.contains("char *local_0;"), "{code}");
    assert!(!code.contains("(uint8_t *)"), "{code}");
}

/// A length beside an untyped argument that reaches past the end of a string shows memory a
/// literal would cut short; one that ends with the string leaves the literal.
#[test]
fn memory_longer_than_the_string_it_starts_with_is_passed_by_address() {
    let directory = common::root().join("target/longer-than-a-literal");
    std::fs::create_dir_all(&directory).expect("a scratch directory");
    let source = directory.join("input.c");
    let object = directory.join("input.o");
    common::compiler::compile_file(
        Command::new("clang")
            .args([
                "--target=x86_64-unknown-linux-gnu",
                "-O2",
                "-g",
                "-fno-pic",
                "-c",
            ])
            .arg(&source)
            .arg("-o")
            .arg(&object),
        &source,
        "extern int sink;\n\
         int first(void) { return 1; }\n\
         static const unsigned char key[16] = { 'k','e','y',0, 1,2,3,4, 5,6,7,8, 9,10,11,12 };\n\
         __attribute__((noinline)) void mix(const void *data, unsigned size) {\n\
           const unsigned *w = data; int s = 0;\n\
           for (unsigned i = 0; i < size / 4; i++) s = s * 31 + w[i];\n\
           sink = s; }\n\
         void use(void) { mix(key, 16); mix(\"abc\", 4); }\n",
    );
    let mut binary = Binary::open(&object).unwrap_or_else(|error| panic!("{error}"));
    let code = decompiled(&mut binary, "use");
    assert!(!code.contains("mix(\"key\""), "{code}");
    assert!(code.contains("mix(\"abc\", 4)"), "{code}");
}
