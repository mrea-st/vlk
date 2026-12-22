use super::*;

#[test]
fn a_pointer_member_of_a_32_bit_structure_is_the_word_that_holds_it() {
    for (text, field, expected) in [
        ("struct a *next;", "next", "uint32_t next; /* struct a * */"),
        (
            "struct next *next;",
            "next",
            "uint32_t next; /* struct next * */",
        ),
        (
            "char *const name;",
            "name",
            "uint32_t name; /* char *const */",
        ),
        (
            "char *names[4];",
            "names",
            "uint32_t names[4]; /* char * */",
        ),
        (
            "int (*run)(struct a *, int);",
            "run",
            "uint32_t run; /* int (*)(struct a *, int) */",
        ),
        ("int count;", "count", "int count;"),
    ] {
        assert_eq!(written_member(text, field, 4), expected);
        assert_eq!(written_member(text, field, 8), text);
    }
}

#[test]
fn a_structure_is_packed_where_this_host_would_move_a_member_or_the_end() {
    assert!(!misplaced(&[(0, 4), (8, 8)], Some(16)));
    assert!(misplaced(&[(0, 4), (4, 8)], Some(12)));
    assert!(misplaced(&[(0, 8), (8, 4)], Some(12)));
    assert!(!misplaced(&[(0, 8), (8, 4)], None));
}
