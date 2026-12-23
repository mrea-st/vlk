use super::*;

#[test]
fn control_characters_are_written_out() {
    assert_eq!(visible("std::vector<é>"), "std::vector<é>");
    assert_eq!(
        visible("a\u{1b}]0;title\u{7}\n\u{9b}b"),
        "a\\u{1b}]0;title\\u{7}\\n\\u{9b}b"
    );
    assert_eq!(in_comment("a*/\rb"), "a* /\\rb");
}
