use super::*;
use std::io::Write as _;
use std::process::{Command, Stdio};

/// A bound on the solver's work for each query, rather than on its time, which depends
/// on the load of the machine: the largest query here takes about a fifth of it.
const RLIMIT: u64 = 100_000_000;

fn z3(script: &str) -> String {
    let script = format!("(set-option :rlimit {RLIMIT})\n{script}");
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
        .write_all(script.as_bytes())
        .expect("write the script");
    let output = child.wait_with_output().expect("z3 answer");
    String::from_utf8_lossy(&output.stdout).trim().to_owned()
}

fn available() -> bool {
    vlk_smt::smt::z3_available("integer translation")
}

/// Proves that `term`, over the 8-bit `X` and `Y`, has the value its
/// translation has, for every `X` and `Y`.
fn exact(term: &str) {
    let translation = Translation {
        unknown: std::cell::RefCell::default(),
        symbols: [
            (
                "ix".to_owned(),
                Symbol::Value(Sort::Bits(8), None, 0xff, None),
            ),
            (
                "iy".to_owned(),
                Symbol::Value(Sort::Bits(8), None, 0xff, None),
            ),
        ]
        .into_iter()
        .collect(),
    };
    let integer_term = term.replace('X', "ix").replace('Y', "iy");
    let term = term.replace('X', "x").replace('Y', "y");
    let parsed = parse(&integer_term).expect("a term");
    let translated = translation
        .term(&parsed[0], &FxHashMap::default())
        .unwrap_or_else(|| panic!("{term} translates"));
    let value = match translated.sort {
        Sort::Bool => term.clone(),
        Sort::Bits(_) => format!("(bv2nat {term})"),
        Sort::Memory { .. } => panic!("{term} is a value"),
    };
    // Here an operation left as an unknown function is that operation.
    let operations: String = translation
        .unknown
        .borrow()
        .keys()
        .map(|name| {
            let (operation, _) = name.split_once('_').expect("an operation and its arity");
            let digits = operation.trim_start_matches(char::is_alphabetic);
            let operation = operation.trim_end_matches(digits);
            format!(
                "(define-fun {name} ((a Int) (b Int)) Int \
                 (bv2nat ({operation} ((_ int2bv {digits}) a) ((_ int2bv {digits}) b))))\n"
            )
        })
        .collect();
    let script = format!(
        "(declare-const x (_ BitVec 8))\n(declare-const y (_ BitVec 8))\n\
         (define-fun ix () Int (bv2nat x))\n(define-fun iy () Int (bv2nat y))\n\
         {operations}(assert (not (= {value} {})))\n(check-sat)\n",
        translated.text
    );
    assert_eq!(z3(&script), "unsat", "{term}\n{script}");
}

#[test]
fn each_operation_has_its_exact_value_over_integers() {
    if !available() {
        return;
    }
    for term in [
        "(bvadd X Y #xf3)",
        "(bvsub X Y)",
        "(bvneg X)",
        "(bvnot X)",
        "((_ extract 191 128) (bvnot ((_ sign_extend 184) X)))",
        "(bvmul X #x0d)",
        "(bvmul #x03 X #x05)",
        "(bvand X #x00)",
        "(bvand X #xff)",
        "(bvand X #x0f)",
        "(bvand X #xa6)",
        "(bvor X #x31)",
        "(bvxor X #x5a)",
        "(bvxor #x0f #xf0)",
        "(bvshl X #x03)",
        "(bvshl X #x09)",
        "(bvlshr X #x02)",
        "(bvlshr X #x08)",
        "(bvashr X #x03)",
        "(bvashr X #x08)",
        "(bvudiv X #x07)",
        "(bvudiv X #x00)",
        "(bvurem X #x0a)",
        "(bvurem X #x00)",
        "(bvsdiv X #x03)",
        "(bvsdiv X #xfd)",
        "(bvsdiv X #x80)",
        "(bvsdiv X #xff)",
        "(bvsrem X #x03)",
        "(bvsrem X #xfd)",
        "(bvsrem X #x80)",
        "(bvult X Y)",
        "(bvule X Y)",
        "(bvugt X Y)",
        "(bvuge X Y)",
        "(bvslt X Y)",
        "(bvsle X Y)",
        "(bvsgt X Y)",
        "(bvsge X Y)",
        "(= X Y)",
        "(distinct X Y #x00)",
        "(ite (bvult X Y) X Y)",
        "((_ extract 6 2) X)",
        "((_ extract 7 0) X)",
        "((_ zero_extend 8) X)",
        "((_ sign_extend 8) X)",
        "((_ rotate_left 3) X)",
        "((_ rotate_right 3) X)",
        "(concat X Y)",
        "(concat ((_ extract 2 0) X) Y)",
        "(bvor ((_ extract 199 136) (concat ((_ zero_extend 184) X) Y)) ((_ zero_extend 56) Y))",
        "(bvor ((_ extract 131 68) ((_ sign_extend 184) X)) ((_ zero_extend 56) Y))",
        "(bvmul ((_ zero_extend 8) X) ((_ zero_extend 8) #xab))",
        "(bvmul ((_ sign_extend 8) X) ((_ sign_extend 8) #xab))",
        "((_ extract 15 8) (bvmul ((_ zero_extend 8) X) (_ bv171 16)))",
        "(and (bvult X Y) (not (= X #x00)))",
        "(bvor ((_ zero_extend 8) X) (bvshl ((_ zero_extend 8) Y) (_ bv8 16)))",
        "(bvxor (concat Y #x00) ((_ zero_extend 8) X))",
        "(bvor (bvand X #x0f) (bvand Y #xf0))",
        "(bvor (bvlshr X #x04) (bvshl (bvand Y #x03) #x06) #x30)",
    ] {
        exact(term);
    }
}

#[test]
fn what_is_not_linear_is_any_function_of_its_operands() {
    let declared = "(set-option :produce-models true)\n\
                    (declare-const x (_ BitVec 64))\n(declare-const y (_ BitVec 64))\n\
                    (declare-const m (Array (_ BitVec 64) (_ BitVec 8)))\n\
                    (declare-fun f ((_ BitVec 64)) (_ BitVec 64))\n";
    // An equality of arrays, and a function the query leaves open, have
    // no translation.
    for assertion in ["(= (store m x #x00) m)", "(= (f x) x)"] {
        assert_eq!(
            translate(&format!("{declared}(assert {assertion})\n")),
            None,
            "{assertion}"
        );
    }
    if !available() {
        return;
    }
    let check = crate::Strategy::Integer.check();
    for (claim, proved) in [
        ("(= (bvmul x y) (bvmul x y))", true),
        ("(= (bvshl x y) (bvshl x y))", true),
        (
            "(=> (= x y) (= (bvudiv #x0000000000000007 x) (bvudiv #x0000000000000007 y)))",
            true,
        ),
        ("(= (bvand x y) (bvand x y))", true),
        // What holds only of the operation itself is not proved.
        ("(= (bvmul x y) (bvmul y x))", false),
        ("(= (bvand x y) (bvand y x))", false),
        ("(bvule (bvand x y) x)", false),
    ] {
        let translated = translate(&format!("{declared}(assert (not {claim}))\n"))
            .unwrap_or_else(|| panic!("{claim} translates"));
        let answer = z3(&format!("{translated}{check}\n"));
        assert_eq!(answer == "unsat", proved, "{claim}: {answer}");
    }
}

#[test]
fn memory_over_integers_reads_back_what_was_written() {
    if !available() {
        return;
    }
    let declared = "(declare-const x (_ BitVec 64))\n(declare-const y (_ BitVec 64))\n\
                    (declare-const v (_ BitVec 8))\n\
                    (declare-const m (Array (_ BitVec 64) (_ BitVec 8)))\n";
    for (claim, holds) in [
        ("(= (select (store m x v) x) v)", true),
        (
            "(=> (distinct x y) (= (select (store m x v) y) (select m y)))",
            true,
        ),
        ("(= (select (store (store m x v) x #x07) x) #x07)", true),
        (
            "(= (select (store m (bvadd x #x0000000000000001) v) (bvadd x #x0000000000000001)) v)",
            true,
        ),
        ("(bvult (select m x) #x00)", false),
        ("(= (select (store m x v) y) v)", false),
        ("(= (select m x) #x00)", false),
    ] {
        let query = format!("{declared}(assert (not {claim}))\n");
        let translated = translate(&query).expect("memory translates");
        let expected = if holds { "unsat" } else { "sat" };
        assert_eq!(z3(&format!("{query}(check-sat)\n")), expected, "{claim}");
        assert_eq!(
            z3(&format!(
                "{translated}{}\n",
                crate::Strategy::Integer.check()
            )),
            expected,
            "{claim} over integers"
        );
    }
}

#[test]
fn a_quotient_by_a_reciprocal_is_proved_over_integers() {
    if !available() {
        return;
    }
    // udiv3 on AArch64: umull by 0xaaaaaaab, then a shift by 33.
    let query = "(set-option :produce-models true)\n\
         (declare-const x (_ BitVec 64))\n\
         (define-fun w () (_ BitVec 64) ((_ zero_extend 32) ((_ extract 31 0) x)))\n\
         (define-fun d () (_ BitVec 64) #x0000000000000003)\n\
         (define-fun scaled () (_ BitVec 64) (bvlshr (bvmul w #x00000000aaaaaaab) #x0000000000000021))\n\
         (assert (not (= scaled (bvudiv w d))))\n";
    let translated = translate(query).expect("a linear query");
    assert_eq!(
        z3(&format!(
            "{translated}{}\n",
            crate::Strategy::Integer.check()
        )),
        "unsat"
    );
    // One more than the reciprocal is not one.
    let wrong = query.replace("aaaaaaab", "aaaaaaac");
    let translated = translate(&wrong).expect("a linear query");
    assert_eq!(
        z3(&format!(
            "{translated}{}\n",
            crate::Strategy::Integer.check()
        )),
        "sat"
    );
    // Parameters of a defined function are integers too.
    let count = "(define-fun twice ((v (_ BitVec 8))) (_ BitVec 8) (bvadd v v))\n\
         (declare-const b (_ BitVec 8))\n\
         (assert (not (= (twice b) (bvshl b #x01))))\n";
    let translated = translate(count).expect("a defined function");
    assert_eq!(
        z3(&format!(
            "{translated}{}\n",
            crate::Strategy::Integer.check()
        )),
        "unsat"
    );
}

/// The quotient is multiplied back from two parts of the high word of one product.
#[test]
fn a_remainder_from_parts_of_a_product_is_the_remainder() {
    let query = "(declare-const x (_ BitVec 32))\n\
         (define-fun w () (_ BitVec 64) ((_ zero_extend 32) x))\n\
         (define-fun h () (_ BitVec 64) (bvlshr (bvmul w #x00000000cccccccd) #x0000000000000020))\n\
         (define-fun r () (_ BitVec 64) (bvsub w (bvadd (bvand h #x00000000fffffffc) (bvlshr h #x0000000000000002))))\n\
         (assert (not (= ((_ extract 31 0) r) (bvurem x #x00000005))))\n";
    let translated = translate(query).expect("a linear query");
    assert!(translated.contains("(div x 5)"), "{translated}");
    let solved = |translated: &str| {
        let check = crate::Strategy::Integer.check();
        available().then(|| z3(&format!("{translated}{check}\n")))
    };
    assert!(solved(&translated).is_none_or(|answer| answer == "unsat"));
    // The next multiplier on either side, or a dividend of one more bit, is no reciprocal.
    for (from, to) in [
        ("cccccccd", "ccccccce"),
        ("cccccccd", "cccccccc"),
        (
            "((_ zero_extend 32) x)",
            "((_ zero_extend 31) (concat x #b1))",
        ),
    ] {
        let wrong = query.replace(from, to);
        let translated = translate(&wrong).expect("a linear query");
        assert_eq!(translated.matches(" 5)").count(), 1, "{translated}");
        assert!(solved(&translated).is_none_or(|answer| answer != "unsat"));
    }
}

#[test]
fn a_multiple_beside_the_bits_below_it_is_a_sum() {
    exact("(bvor (bvand X #x03) (bvmul Y #x04))");
    exact("(bvor (bvand X #x03) (bvmul (bvand Y #xfe) #x06))");
    let with = |factor: &str| {
        let query = format!(
            "(declare-const x (_ BitVec 8))\n(declare-const y (_ BitVec 8))\n\
             (assert (= #x01 (bvor (bvand x #x03) (bvmul y {factor}))))\n"
        );
        translate(&query).expect("a linear query")
    };
    assert!(!with("#x04").contains("bvor"));
    // The multiple may have a bit that is also in the other operand.
    assert!(with("#x02").contains("bvor8_2"));
}
