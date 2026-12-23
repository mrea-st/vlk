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

type Case = (&'static str, u8, &'static str);

/// Builds whose function does not do what the source does, and the reason.
const KNOWN: &[(&str, &str)] = &[(
    "powerpc.O0 collatz_steps",
    "the low byte of a local prints as its fourth byte, which it is only on a big-endian host",
)];

/// Compiles the printed functions beside the source and the driver, and runs them.
fn compare(
    scratch: &Path,
    name: &str,
    functions: &[(Case, vlk::render::Unit)],
) -> Result<(), String> {
    let mut source = String::from(HEADER);
    for (function, _, _) in FUNCTIONS {
        writeln!(source, "#define {function} reference_{function}").expect("write to a string");
    }
    source.push_str(include_str!("../cases/source_functions/functions.c"));
    for (function, _, _) in FUNCTIONS {
        writeln!(source, "\n#undef {function}").expect("write to a string");
    }
    source.push_str(include_str!("../cases/source_functions/driver.c"));
    source.push_str(&vlk::render::join(functions.iter().map(|(_, unit)| unit)));
    source.push_str("\nint main(void) {\n    int failed = 0;\n");
    for ((function, returns, kinds), _) in functions {
        writeln!(
            source,
            "    failed |= run((fn4)reference_{function}, (fn4){function}, {returns}, \"{kinds}\");"
        )
        .expect("write to a string");
    }
    source.push_str("    return failed;\n}\n");
    let path = scratch.join(format!("{name}.c"));
    std::fs::write(&path, source).expect("the generated test files must be writable");
    common::compiler::compile_and_run(&path)
}

/// What each function of a build gives beside its source: all in one program, and where
/// that fails, each in its own.
fn check(scratch: &Path, label: &str) -> Vec<(String, Result<(), String>)> {
    let path = common::root().join(format!("tests/data/source_functions/{label}.so"));
    let mut binary = Binary::open(&path).expect("the fixture opens");
    let narrow = vlk::arch::pointer_bytes(binary.image().isa) == 4;
    let functions: Vec<(Case, vlk::render::Unit)> = FUNCTIONS
        .into_iter()
        // On this host an address does not fit in 32 bits, and a `long` has 64.
        .filter(|(_, returns, kinds)| {
            !narrow || (*returns <= 4 && kinds.chars().all(|kind| "iursk".contains(kind)))
        })
        .map(|case| {
            let address = binary.find(case.0).expect("the function is exported").addr;
            let printed = binary
                .decompile_unit(address, None)
                .expect("the function decompiles");
            (case, printed)
        })
        .collect();
    let together = compare(scratch, label, &functions).is_ok();
    functions
        .chunks(1)
        .map(|function| {
            let ((name, _, _), printed) = &function[0];
            let outcome = if together {
                Ok(())
            } else {
                compare(scratch, &format!("{label}.{name}"), function)
                    .map_err(|error| format!("{error}\n{}", printed.code()))
            };
            (format!("{label} {name}"), outcome)
        })
        .collect()
}

#[test]
fn functions_of_every_target_run_as_their_source() {
    let scratch = common::scratch("source-functions");
    let labels: Vec<String> = [
        "x86_64",
        "aarch64",
        "riscv64",
        "mips64",
        "powerpc64",
        "i386",
        "arm32",
        "riscv32",
        "mips32",
        "mips32be",
        "powerpc",
    ]
    .iter()
    .flat_map(|target| ["O0", "O2"].map(|level| format!("{target}.{level}")))
    .collect();
    let outcomes: Vec<_> = common::in_parallel(&labels, |label| check(&scratch, label))
        .into_iter()
        .flatten()
        .collect();
    common::only_known_gaps(KNOWN, &outcomes);
}
