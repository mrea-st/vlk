use crate::common;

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
    let text = "int count_spaces(const char *s) { int n = 0; while (*s) { if (*s == ' ') n++; s++; } return n; }\n\
         void upper(char *s) { for (; *s; s++) if (*s >= 'a' && *s <= 'z') *s -= 32; }\n";
    let Some(mut binary) = common::compiler::object(
        "spilled-string-arguments",
        &["--target=x86_64-unknown-linux-gnu", "-O0"],
        text,
    ) else {
        return;
    };
    let code = decompiled(&mut binary, "count_spaces");
    assert!(code.contains("count_spaces(const char *a0)"), "{code}");
    assert!(code.contains("    const char *"), "{code}");
    let code = decompiled(&mut binary, "upper");
    assert!(code.contains("upper(char *a0)"), "{code}");
    assert!(code.contains("    char *"), "{code}");
    assert!(!code.contains("(uint8_t *)"), "{code}");
}

/// A length beside an untyped argument that reaches past the end of a string shows memory a
/// literal would cut short; one that ends with the string leaves the literal.
#[test]
fn memory_longer_than_the_string_it_starts_with_is_passed_by_address() {
    let Some(mut binary) = common::compiler::object(
        "memory-longer-than",
        &["--target=x86_64-unknown-linux-gnu", "-O2", "-g", "-fno-pic"],
        "extern int sink;\n\
         int first(void) { return 1; }\n\
         static const unsigned char key[16] = { 'k','e','y',0, 1,2,3,4, 5,6,7,8, 9,10,11,12 };\n\
         __attribute__((noinline)) void mix(const void *data, unsigned size) {\n\
           const unsigned *w = data; int s = 0;\n\
           for (unsigned i = 0; i < size / 4; i++) s = s * 31 + w[i];\n\
           sink = s; }\n\
         void use(void) { mix(key, 16); mix(\"abc\", 4); }\n",
    ) else {
        return;
    };
    let code = decompiled(&mut binary, "use");
    assert!(!code.contains("mix(\"key\""), "{code}");
    assert!(code.contains("mix(\"abc\", 4)"), "{code}");
}
