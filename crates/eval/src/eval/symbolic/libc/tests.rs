use super::*;
use crate::emulation::{Executable, Loaded};
#[test]
fn smt_decimal_digit_after_range_check() {
    if !smt::Proofs::available() {
        return;
    }
    let mut proofs = smt::Proofs::default();
    let decimal = format!(
        "(and (bvuge r0 {}) (bvule r0 {}))",
        smt::constant(48),
        smt::constant(57)
    );
    let lower = format!("(bvor r0 {})", smt::constant(32));
    let original = digit_value("r0", &decimal, &lower, 16);
    let simplified = digit_value("r0", &decimal, &lower, 10);
    proofs.predicate(
        "decimal digit after range check",
        &format!("(ite {decimal} {simplified} {original})"),
        &original,
    );
    proofs.counterexample(
        "hexadecimal letters need a different conversion",
        &simplified,
        &original,
    );
    proofs.check();
}

#[test]
fn i386_models_read_only_the_requested_stack_slots() {
    use crate::symbolic::Options;
    use vlk_types::types::CallKind;

    if !vlk_smt::smt::Proofs::available() {
        return;
    }
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/metrics/l0_arith.i386.O0.debug.elf");
    let binary = Loaded::open(&path);
    let address = *binary
        .image()
        .functions
        .keys()
        .next()
        .expect("fixture function");
    let mut state =
        State::new(&binary, &format!("0x{address:x}"), &Options::default()).expect("i386 state");
    let top = crate::eval::stack_top(vlk_base::target::Isa::I386);
    let stack = vlk_arch::arch::stack_pointer(vlk_base::target::Isa::I386);
    state.registers.insert(stack, Term::constant(top - 8));
    state.model_call_kind = CallKind::Tail;
    state
        .store(binary.image(), top - 4, &Term::constant(0x10000000), 4)
        .expect("one pointer argument");
    let Ok(length) = state.libc(&binary, "strlen", Convention::Cdecl) else {
        panic!("one argument model must fit the last stack slot");
    };
    assert_eq!(length.concrete, Some(0));
    state.model_call_kind = CallKind::Invoke;
    state
        .store(binary.image(), top - 8, &Term::constant(0x10000000), 4)
        .expect("first argument");
    state
        .store(binary.image(), top - 4, &Term::constant(0), 4)
        .expect("second argument");
    let Ok(length) = state.libc(&binary, "strnlen", Convention::Cdecl) else {
        panic!("two argument model must fit the last two stack slots");
    };
    assert_eq!(length.concrete, Some(0));
    let unknown = state.libc(&binary, "unmodeled_input", Convention::Cdecl);
    assert!(
        matches!(unknown, Err(super::super::Failure::Error(error)) if error.to_string().contains("unsupported symbolic import: unmodeled_input"))
    );
}

#[test]
fn digit_bounds_are_the_largest_values_of_that_many_digits() {
    for base in [10u64, 16] {
        let mut maximum = Some(0);
        for digits in 1..=20 {
            maximum = maximum.and_then(|value| integer_bound(value, base));
            let largest = u128::from(base).pow(digits) - 1;
            assert_eq!(
                maximum.map(u128::from),
                (largest <= u128::from(u64::MAX)).then_some(largest),
                "base {base}, {digits} digits"
            );
        }
    }
}

#[test]
fn smt_integer_overflow_matches_wide_arithmetic() {
    use vlk_smt::smt::Proofs;
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for base in [10, 16] {
        for limit in [
            i16::MAX as u64,
            1u64 << 15,
            u16::MAX as u64,
            u32::MAX as u64,
            i32::MAX as u64,
            1u64 << 31,
            i64::MAX as u64,
            1u64 << 63,
            u64::MAX,
        ] {
            for digit in 0..base {
                let reference = format!(
                    "(bvugt (bvadd (bvmul ((_ zero_extend 64) r0) (_ bv{base} 128)) (_ bv{digit} 128)) (_ bv{limit} 128))"
                );
                proofs.predicate(
                    format!("overflow {base} {limit} {digit}"),
                    &integer_overflow("r0", &smt::constant(digit), base, limit),
                    &reference,
                );
            }
        }
    }
    proofs.counterexample(
        "overflow occurs before wrapped sum",
        &integer_overflow("r0", &smt::constant(9), 10, i64::MAX as u64),
        "false",
    );
    proofs.check();
}

#[test]
fn smt_ascii_case_conversion() {
    use vlk_smt::smt::Proofs;
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let value = smt::low("r0", 32);
    for hook in [Hook::Upper, Hook::Lower] {
        let mut reference = value.clone();
        for byte in 0u8..=127 {
            let converted = if matches!(hook, Hook::Upper) {
                byte.to_ascii_uppercase()
            } else {
                byte.to_ascii_lowercase()
            };
            reference = format!(
                "(ite (= {value} {}) {} {reference})",
                smt::constant(u64::from(byte)),
                smt::constant(u64::from(converted))
            );
        }
        proofs.predicate(
            "ASCII case mapping",
            &case_conversion(&value, hook),
            &reference,
        );
    }
    proofs.counterexample(
        "case conversion changes lowercase",
        &case_conversion(&smt::constant(97), Hook::Upper),
        &smt::constant(97),
    );
    proofs.check();
}
