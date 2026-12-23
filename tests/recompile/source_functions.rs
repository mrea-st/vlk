//! Functions of `tests/cases/source_functions/functions.c`, decompiled from each build and
//! run beside the source on the same arguments.

use super::*;

/// The function, how many bytes of its result count, and a letter for each argument that
/// `driver.c` makes a value from.
const FUNCTIONS: [(&str, u8, &str); 42] = [
    ("gcd", 4, "ii"),
    ("fib", 8, "f"),
    ("popcount32", 4, "u"),
    ("rotl32", 4, "ur"),
    ("clamp", 4, "iii"),
    ("sign_of", 4, "l"),
    ("sum_array", 4, "An"),
    ("max_array", 4, "An"),
    ("count_if_even", 4, "An"),
    ("index_of", 4, "Ani"),
    ("binary_search", 4, "Sni"),
    ("reverse_array", 0, "An"),
    ("insertion_sort", 0, "An"),
    ("prefix_sum", 0, "OAn"),
    ("my_strlen", 8, "T"),
    ("my_strcmp", 4, "TX"),
    ("to_upper", 0, "T"),
    ("count_char", 4, "Tc"),
    ("parse_int", 4, "D"),
    ("hash_fnv1a", 4, "Bz"),
    ("crc32_bitwise", 4, "Bz"),
    ("xor_buffer", 0, "Bzb"),
    ("classify", 4, "s"),
    ("day_kind", 4, "s"),
    ("manhattan", 8, "PP"),
    ("sum_records", 8, "Rnk"),
    ("init_record", 0, "Wis"),
    ("list_sum", 4, "N"),
    ("list_length", 4, "N"),
    ("power_mod", 8, "lem"),
    ("is_prime", 4, "i"),
    ("collatz_steps", 4, "u"),
    ("ackermann_small", 4, "kk"),
    ("digits_sum", 4, "l"),
    ("saturate_u8", 1, "i"),
    ("mul_hi_signed", 8, "LL"),
    ("bswap32_manual", 4, "u"),
    ("matrix_trace", 4, "Aq"),
    ("matmul2", 0, "WAA"),
    ("copy_until", 4, "WTcy"),
    ("uses_libc", 4, "WTy"),
    ("checked_add", 4, "IIW"),
];

/// Compiles `printed` beside the source and the driver, and runs them.
fn compare(
    scratch: &Path,
    name: &str,
    returns: u8,
    kinds: &str,
    printed: &str,
) -> Result<(), String> {
    let mut reference = String::new();
    for (function, _, _) in FUNCTIONS {
        writeln!(reference, "#define {function} reference_{function}").expect("write to a string");
    }
    reference.push_str(include_str!("../cases/source_functions/functions.c"));
    for (function, _, _) in FUNCTIONS {
        writeln!(reference, "\n#undef {function}").expect("write to a string");
    }
    let source = scratch.join(format!("{name}.c"));
    std::fs::write(
        &source,
        format!(
            "{HEADER}{reference}\n{}\n{}\nint main(void) {{ return run((fn4)reference_{name}, (fn4){name}, {returns}, \"{kinds}\"); }}\n",
            include_str!("../cases/source_functions/driver.c"),
            vlk::render::combine(printed),
        ),
    )
    .expect("the generated test files must be writable");
    common::compiler::compile_and_run(&source)
}

fn check(label: &str) {
    let path = common::root().join(format!("tests/data/source_functions/{label}.so"));
    let mut binary = Binary::open(&path).expect("the fixture opens");
    let scratch = scratch_dir(&format!("source-functions-{label}"));
    let mut wrong = Vec::new();
    for (name, returns, kinds) in FUNCTIONS {
        let address = binary.find(name).expect("the function is exported").addr;
        let printed = binary
            .decompile(address, None, None)
            .expect("the function decompiles");
        if let Err(error) = compare(&scratch, name, returns, kinds, &printed) {
            wrong.push(format!("{name}: {error}\n{printed}"));
        }
    }
    assert!(wrong.is_empty(), "{label}:\n{}", wrong.join("\n"));
    std::fs::remove_dir_all(scratch).ok();
}

#[test]
fn x86_64_unoptimized_functions_run_as_their_source() {
    check("x86_64.O0");
}

#[test]
fn x86_64_optimized_functions_run_as_their_source() {
    check("x86_64.O2");
}

#[test]
fn aarch64_unoptimized_functions_run_as_their_source() {
    check("aarch64.O0");
}

#[test]
fn aarch64_optimized_functions_run_as_their_source() {
    check("aarch64.O2");
}
