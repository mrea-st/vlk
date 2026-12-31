use crate::common;

use vlk::service::Binary;

fn decompiled(binary: &mut Binary, name: &str) -> String {
    let address = binary.find(name).expect("a function").addr;
    binary
        .decompile(address, None)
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

/// C linked into a stripped Rust program shows no language of its own. A number after one of
/// its texts cuts none of them, while two texts that lie next to each other as those of Rust do
/// stay apart where the code names the second.
#[test]
fn texts_of_c_in_a_rust_program_are_whole() {
    let source = r#"#define FUNCTION __attribute__((noinline)) int
const char path[] = "/rustc/0123456789abcdef0123456789abcdef01234567/library";
static const char joined[] = "\0opened fileclosed file";
FUNCTION find(const char *text, int unique) {
    int n = 0;
    while (text[n]) n += 1 + (unique == 9);
    return n * 2 + unique;
}
FUNCTION pick(const char *text, unsigned at) {
    unsigned n = 0;
    while (text[n]) n++;
    return text[(n + at) % 7 % n];
}
FUNCTION say(const char *text, unsigned long length) {
    int sum = 0;
    while (length--) sum = sum * 3 + *text++;
    return sum;
}
int all(int more) {
    int sum = find("start", 5) + find("FAIL_DELAY", 1) + find("DELAY", 2) + pick("UMASK", 3);
    if (more > 3) sum += find("LOGIN_RETRIES", 5) + pick("PASS_MAX_DAYS", 4) + pick("%s: %s", 2);
    return sum + say(joined + 1, 11) * 5 + say(joined + 12, 11);
}
"#;
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "arm64-apple-macos",
        "riscv64-linux-gnu",
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2", "-ffreestanding"];
        let Some(object) = common::compiler::object_file("c-in-rust", &flags, source) else {
            continue;
        };
        let open = || Binary::open(&object).unwrap_or_else(|error| panic!("{target}: {error}"));
        let mut binary = open();
        let addresses: Vec<u64> = binary.functions().iter().map(|found| found.addr).collect();
        let units = binary.decompile_many(&addresses, None).expect("pseudo-C");
        let units: Vec<_> = units
            .into_iter()
            .map(|unit| unit.expect("a unit"))
            .collect();
        let program = vlk::render::join(&units);
        let mut alone = open();
        let address = alone
            .find("all")
            .or_else(|_| alone.find("_all"))
            .expect("the function")
            .addr;
        let alone = alone.decompile(address, None).expect("pseudo-C");
        for text in [
            "FAIL_DELAY",
            "DELAY",
            "UMASK",
            "LOGIN_RETRIES",
            "PASS_MAX_DAYS",
            "%s: %s",
            "opened file",
            "closed file",
        ] {
            let passed = format!("\"{text}\", ");
            assert!(program.contains(&passed), "{target}: {text}: {program}");
            assert!(alone.contains(&passed), "{target}: {text}: {alone}");
        }
        common::compiler::run_c(
            "c-in-rust",
            &format!(
                "{program}\n#define path source_path\n#define joined source_joined\n\
                 #define find source_find\n#define pick source_pick\n#define say source_say\n\
                 #define all source_all\n{source}#undef all\n\
                 int main(void) {{ return all(2) != source_all(2) || all(5) != source_all(5); }}\n"
            ),
        );
    }
}

/// The first of the texts of a Rust program has a zero byte before it as one of C has. The code
/// or only a pointer in the data names the text after it, at the length passed or, where that
/// is twice the length and one, at its half.
#[test]
fn a_text_of_rust_does_not_run_on_into_the_next() {
    for (fixture, address, passed, later) in [
        (
            "compilers/rust_probe.rust1.75",
            0x24bc0,
            "on a `None` value\", 43, ",
            "library/core",
        ),
        ("rust_probe_stripped", 0x151e0, "\", 29, ", "UTF-8"),
        (
            "rust_probe_arm64_stripped",
            0x1_0002_0834,
            "\", 173, ",
            "deadlock",
        ),
    ] {
        let path = common::fixtures_dir().join(fixture);
        let mut binary = Binary::open(&path).expect("a fixture");
        let code = binary.decompile(address, None).expect("pseudo-C");
        assert!(
            code.contains(passed) && !code.contains(later),
            "{fixture}: {code}"
        );
    }
}
