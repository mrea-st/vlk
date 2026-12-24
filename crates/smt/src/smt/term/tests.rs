use super::*;

#[test]
fn equal_terms_are_one_node() {
    let t = Terms::default();
    let sum = || t.apply("bvadd", &[t.symbol("x", Sort::Bits(64)), t.constant(1)]);
    assert_eq!(sum(), sum());
    assert_ne!(t.zeros(8), t.zeros(9));
    assert_eq!(t.text(sum()), "(bvadd x (_ bv1 64))");
}

#[test]
fn bound_names_are_written_with_what_they_stand_for() {
    let t = Terms::default();
    let [x, y] = ["x", "y"].map(|name| t.symbol(name, Sort::Bits(8)));
    let body = t.apply("bvxor", &[x, y]);
    let bound = t.bound(&[(x, y), (y, t.ones(8))], body);
    assert_eq!(t.text(bound), "(let ((x y) (y (_ bv255 8))) (bvxor x y))");
    assert_eq!(t.width(bound), 8);
}

#[test]
fn a_term_is_short_up_to_its_length_as_text() {
    let t = Terms::default();
    let sum = t.apply("bvadd", &[t.constant(1), t.symbol("x", Sort::Bits(64))]);
    let length = t.text(sum).len();
    assert!(t.is_short(sum, length));
    assert!(!t.is_short(sum, length - 1));
}
