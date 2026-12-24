use std::io::Write;
use std::process::{Command, Stdio};

use super::super::{BITS, Script};
use vlk_smt::smt::{constant, low};

/// What z3 answers to each query, each with a bound of its own on the work.
fn answers(queries: &[String]) -> Vec<String> {
    queries
        .iter()
        .map(|query| {
            let mut child = Command::new("z3")
                .args(["-in", "-smt2"])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .expect("start z3");
            child
                .stdin
                .take()
                .expect("z3 input")
                .write_all(
                    format!("(set-option :rlimit 50000000)\n{query}(check-sat)\n").as_bytes(),
                )
                .expect("write the query");
            let output = child.wait_with_output().expect("z3 answers");
            String::from_utf8_lossy(&output.stdout).trim().to_owned()
        })
        .collect()
}

fn declared(names: &[&str]) -> String {
    names
        .iter()
        .map(|name| format!("(declare-const {name} {BITS})\n"))
        .collect()
}

const WIDTHS: [u32; 7] = [1, 6, 8, 16, 32, 63, 64];

#[test]
fn each_rule_keeps_the_low_bits_at_every_width() {
    if !vlk_smt::smt::z3_available("low bits") {
        return;
    }
    let mut queries = Vec::new();
    let mut equal = |a: String, b: String| {
        queries.push(format!(
            "{}(assert (not (= {a} {b})))\n",
            declared(&["a", "b"])
        ));
    };
    for bits in WIDTHS.into_iter().filter(|&bits| bits < 64) {
        for inner in WIDTHS.into_iter().filter(|&inner| inner >= bits) {
            let mask = u64::MAX >> (64 - inner);
            equal(
                low(&format!("(bvand a {})", constant(mask)), bits),
                low("a", bits),
            );
            for op in ["bvadd", "bvsub", "bvmul", "bvor", "bvxor"] {
                equal(
                    low(&format!("({op} {} b)", low("a", inner)), bits),
                    low(&format!("({op} a b)"), bits),
                );
                equal(
                    low(&format!("({op} b {})", low("a", inner)), bits),
                    low(&format!("({op} b a)"), bits),
                );
            }
            equal(
                low(&format!("(bvshl {} b)", low("a", inner)), bits),
                low("(bvshl a b)", bits),
            );
        }
    }
    for shift in [1, 8, 16, 32, 48, 63] {
        for factor in [1u64 << shift, 3 << shift] {
            let factor = constant(factor);
            for inner in WIDTHS.into_iter().filter(|&inner| inner >= 64 - shift) {
                let mask = u64::MAX >> (64 - inner);
                equal(
                    format!("(bvmul (bvand a {}) {factor})", constant(mask)),
                    format!("(bvmul a {factor})"),
                );
                equal(
                    format!("(bvmul {factor} {})", low("a", inner)),
                    format!("(bvmul {factor} a)"),
                );
            }
        }
    }
    // The remainder rules at every width up to a byte, for every operand, a divisor of
    // zero included: they follow from the remainder's definition alone, alike at every
    // width.
    for bits in 1..=8 {
        let declarations = format!(
            "(declare-const a (_ BitVec {bits}))\n(declare-const b (_ BitVec {bits}))\n\
             (declare-const x (_ BitVec {bits}))\n"
        );
        let zero = format!("(= b (_ bv0 {bits}))");
        let mut equal = |a: String, b: String| {
            queries.push(format!("{declarations}(assert (not (= {a} {b})))\n"));
        };
        equal(
            format!("(bvmul (ite {zero} x a) b)"),
            "(bvmul a b)".to_owned(),
        );
        for (division, remainder) in [("bvudiv", "bvurem"), ("bvsdiv", "bvsrem")] {
            equal(
                format!("(bvsub a (bvmul ({division} a b) b))"),
                format!("({remainder} a b)"),
            );
            equal(
                format!("(ite {zero} a ({remainder} a b))"),
                format!("({remainder} a b)"),
            );
        }
    }
    // The rules on low bits, in bytes: `k` of 8 bits stand for `k` of 64.
    let declarations = "(declare-const a (_ BitVec 8))\n(declare-const b (_ BitVec 8))\n\
                        (declare-const x (_ BitVec 8))\n";
    let byte_low = |term: &str, k: u32| {
        format!(
            "((_ zero_extend {}) ((_ extract {} 0) {term}))",
            8 - k,
            k - 1
        )
    };
    let zero = "(= b #x00)";
    for k in 1..8 {
        let mut equal = |a: String, b: String| {
            queries.push(format!("{declarations}(assert (not (= {a} {b})))\n"));
        };
        let mask = format!("(_ bv{} 8)", (1u32 << k) - 1);
        equal(format!("(bvand x {mask})"), byte_low("x", k));
        equal(
            format!("(bvmul {} b)", byte_low(&format!("(ite {zero} x a)"), k)),
            format!("(bvmul {} b)", byte_low("a", k)),
        );
        for j in 1..=k {
            let dividend = byte_low("a", j);
            equal(
                format!(
                    "(bvsub {dividend} (bvmul {} b))",
                    byte_low(&format!("(bvudiv {dividend} b)"), k)
                ),
                format!("(bvurem {dividend} b)"),
            );
        }
    }
    for (answer, query) in answers(&queries).iter().zip(&queries) {
        assert_eq!(answer, "unsat", "{query}");
    }
}

/// A generator of numbers from a fixed seed, so that a failure repeats.
struct Numbers(u64);

impl Numbers {
    fn below(&mut self, bound: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % bound
    }
}

/// The low `bits` bits of `value` as an extract and an extension, also for all 64,
/// as an operation on whole words writes them.
fn extracted(value: &str, bits: u32) -> String {
    format!(
        "((_ zero_extend {}) ((_ extract {} 0) {value}))",
        64 - bits,
        bits - 1
    )
}

/// A random term over `a` and `b`, as text and as the definitions of `script` read it,
/// with some of its parts defined there rather than written out.
fn random(numbers: &mut Numbers, script: &mut Script, depth: u32) -> (String, String) {
    let leaf = depth == 0 || numbers.below(4) == 0;
    let (text, defined) = if leaf {
        let text = match numbers.below(4) {
            0 => "a".to_owned(),
            1 => "b".to_owned(),
            2 => constant(u64::MAX >> numbers.below(64)),
            _ => constant(numbers.below(1 << 20)),
        };
        (text.clone(), text)
    } else {
        match numbers.below(8) {
            0 => {
                let bits = WIDTHS[numbers.below(WIDTHS.len() as u64) as usize];
                let (text, defined) = random(numbers, script, depth - 1);
                (extracted(&text, bits), extracted(&defined, bits))
            }
            1 => {
                let (text, defined) = random(numbers, script, depth - 1);
                let count = constant(numbers.below(64));
                (
                    format!("(bvshl {text} {count})"),
                    format!("(bvshl {defined} {count})"),
                )
            }
            2 => {
                // Products by a constant, as of a shift: products of two variables are
                // kept as they are, and the solver shows little about them.
                let (text, defined) = random(numbers, script, depth - 1);
                let factor = constant(numbers.below(1 << 8) << numbers.below(48));
                (
                    format!("(bvmul {text} {factor})"),
                    format!("(bvmul {defined} {factor})"),
                )
            }
            choice => {
                let op = ["bvadd", "bvsub", "bvand", "bvor", "bvxor"][(choice - 3) as usize];
                let (first, first_defined) = random(numbers, script, depth - 1);
                let (second, second_defined) = random(numbers, script, depth - 1);
                (
                    format!("({op} {first} {second})"),
                    format!("({op} {first_defined} {second_defined})"),
                )
            }
        }
    };
    if !leaf && numbers.below(2) == 0 {
        let name = script.define(BITS, defined);
        (text, name)
    } else {
        (text, defined)
    }
}

#[test]
fn normalized_terms_equal_the_terms_they_come_from() {
    if !vlk_smt::smt::z3_available("low bits") {
        return;
    }
    let mut numbers = Numbers(0x9e37_79b9_7f4a_7c15);
    let mut queries = Vec::new();
    let mut narrowed = 0;
    for _ in 0..300 {
        let mut script = Script::default();
        script.declare("a", BITS);
        script.declare("b", BITS);
        let (text, defined) = random(&mut numbers, &mut script, 5);
        let bits = WIDTHS[numbers.below(WIDTHS.len() as u64) as usize];
        let name = script.define(BITS, extracted(&defined, bits));
        let named = &script.definitions[script.named[&name]].2;
        if *named != extracted(&defined, bits) {
            narrowed += 1;
        }
        let (query, _) = script.query(&format!("(not (= {name} {}))", extracted(&text, bits)));
        queries.push(query);
    }
    // Many of the terms have something to drop, so the rules are exercised.
    assert!(narrowed > 50, "{narrowed}");
    let answers = answers(&queries);
    assert_eq!(answers.len(), queries.len(), "{answers:?}");
    for (answer, query) in answers.iter().zip(&queries) {
        assert_eq!(answer, "unsat", "{query}");
    }
}

#[test]
fn a_mask_the_low_part_drops_reads_as_the_value_masked() {
    let mut script = Script::default();
    script.declare("a", BITS);
    script.declare("b", BITS);
    let sum = script.define(BITS, "(bvadd a b)".to_owned());
    let held = script.define(BITS, format!("(bvand {sum} {})", constant(0xffff_ffff)));
    let masked = script.define(BITS, low(&format!("(bvxor {held} a)"), 32));
    let plain = script.define(BITS, low(&format!("(bvxor {sum} a)"), 32));
    assert_eq!(masked, plain);
    // Bits above the low part keep the mask.
    let wide = script.define(BITS, format!("(bvxor {held} a)"));
    assert_ne!(wide, script.define(BITS, format!("(bvxor {sum} a)")));
    // So does a product of two variables, read alike wherever it is.
    let product = script.define(BITS, low(&format!("(bvmul {held} a)"), 32));
    assert_ne!(
        product,
        script.define(BITS, low(&format!("(bvmul {sum} a)"), 32))
    );
}

#[test]
fn a_whole_word_read_as_its_low_bits_keeps_a_mask() {
    let mut script = Script::default();
    script.declare("a", BITS);
    let whole = format!(
        "((_ zero_extend 0) ((_ extract 63 0) (bvand a {})))",
        constant(0x0101_0101_0101_0101)
    );
    let name = script.define(BITS, whole.clone());
    assert_eq!(script.definitions[script.named[&name]].2, whole);
}

#[test]
fn a_body_normalized_again_gets_the_same_form_and_defines_nothing() {
    let mut script = Script::default();
    script.declare("x", BITS);
    let sum = script.define(BITS, format!("(bvadd {} {})", low("x", 32), constant(1)));
    for body in [
        low(&sum, 8),
        format!("(bvand {sum} {})", constant(0xff)),
        format!("(bvadd {sum} {})", low("x", 64)),
        format!("(bvand {sum} {})", constant(0xff00)),
    ] {
        let first = script.normalized(body.clone());
        let defined = script.definitions.len();
        assert_eq!(script.normalized(body), first);
        assert_eq!(script.definitions.len(), defined);
    }
}

/// The quotient `x * factor >> shift` is written as, for an `x` of `bits` bits.
fn quotient(bits: u32, factor: u64, shift: u32) -> Option<(String, u64)> {
    let mut script = Script::default();
    let product = format!("(bvmul {} {})", low("x", bits), constant(factor));
    let before = format!("(bvlshr {product} {})", constant(u64::from(shift)));
    let after = script.normalized(before);
    let divisor = after.strip_prefix(&format!("(bvudiv {} (_ bv", low("x", bits)))?;
    let divisor = divisor.strip_suffix(" 64))")?.parse().expect("a constant");
    Some((after, divisor))
}

#[test]
fn a_product_and_a_shift_are_a_quotient_only_where_they_are_for_every_dividend() {
    // What compilers emit for a dividend of 32 and 14 bits.
    for (bits, factor, shift, divisor) in [
        (32, 0xd1b7_1759, 45, 10_000),
        (32, 0xcccc_cccd, 35, 10),
        (32, 0xaaaa_aaab, 33, 3),
        (14, 0x147b, 19, 100),
        (14, 0x147b, 17, 25),
    ] {
        let found = quotient(bits, factor, shift).map(|(_, divisor)| divisor);
        assert_eq!(found, Some(divisor), "{factor:#x} >> {shift}");
    }
    // Products that pass 64 bits, a factor one off, and a dividend too large for its factor.
    assert_eq!(quotient(33, 0xd1b7_1759, 45), None);
    assert_eq!(quotient(32, 0xd1b7_1758, 45), None);
    assert_eq!(quotient(63, 0xcccc_cccd, 35), None);
    assert_eq!(quotient(16, 0x147b, 19), None);
    // Every dividend of a few bits by every factor and shift.
    let mut found = 0;
    for bits in 1..=6 {
        for factor in 1..=300_u64 {
            for shift in 1..=12 {
                let value = |x: u64| (x * factor) >> shift;
                let dividends = 0..1_u64 << bits;
                if let Some((_, divisor)) = quotient(bits, factor, shift) {
                    found += 1;
                    let mut dividends = dividends;
                    assert!(
                        dividends.all(|x| value(x) == x / divisor),
                        "{bits} {factor} {shift}"
                    );
                }
            }
        }
    }
    assert!(found > 1000, "{found}");
}

#[test]
fn the_high_half_of_a_product_shifted_is_a_quotient_of_a_whole_word() {
    let quotient = |factor: u64, shift: u64| {
        let mut script = Script::default();
        let extended = |term: &str| format!("((_ zero_extend 64) {term})");
        let product = format!("(bvmul {} {})", extended("x"), extended(&constant(factor)));
        let high = format!("((_ extract 127 64) {product})");
        let after = script.normalized(format!("(bvlshr {high} {})", constant(shift)));
        let divisor = after.strip_prefix("(bvudiv x (_ bv")?;
        divisor.strip_suffix(" 64))")?.parse::<u64>().ok()
    };
    assert_eq!(quotient(0x346d_c5d6_3886_594b, 11), Some(10_000));
    assert_eq!(quotient(0xcccc_cccc_cccc_cccd, 3), Some(10));
    // A factor one too low, and one whose error the largest dividends show.
    assert_eq!(quotient(0x346d_c5d6_3886_594a, 11), None);
    assert_eq!(quotient(0x346d_c5d6_3886_5a4b, 11), None);
}
