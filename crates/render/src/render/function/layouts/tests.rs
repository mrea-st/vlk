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

#[test]
fn an_alignment_is_printed_only_where_the_members_give_another() {
    let wide = CType::int(8, true);
    let word = CType::int(4, true);
    let elf = Some(Format::Elf);
    let pe = Some(Format::Pe);
    for (isa, format, ty, recorded, attribute, packed) in [
        (Isa::X86_64, elf, &wide, 8, None, false),
        (Isa::X86_64, elf, &word, 4, None, false),
        (Isa::X86_64, elf, &word, 8, Some(8), false),
        (Isa::X86_64, elf, &wide, 32, Some(32), false),
        (Isa::X86_64, elf, &wide, 1, None, true),
        (Isa::X86_64, elf, &wide, 2, Some(2), true),
        (Isa::I386, elf, &wide, 4, None, false),
        (Isa::I386, elf, &wide, 8, Some(8), false),
        (Isa::I386, elf, &wide, 2, Some(2), true),
        (Isa::I386, pe, &wide, 8, None, false),
        (Isa::I386, pe, &word, 4, None, false),
        (Isa::I386, pe, &wide, 4, Some(4), true),
    ] {
        let definitions = [Definition {
            name: "struct s".into(),
            members: vec!["long long a;".into()],
            fields: vec!["a".into()],
            contains: Vec::new(),
            size: 32,
            alignment: Some(recorded),
            compatible_with: vec![vlk_types::types::Convention::SysV],
        }];
        let member = Member {
            structure: "s".into(),
            offset: 0,
            name: "a".into(),
            ty: ty.clone(),
            width: 8,
        };
        let layouts = Layouts::new(
            &definitions,
            [&member],
            vlk_arch::arch::pointer_bytes(isa),
            most_scalar_alignment(isa, format),
        );
        let (members, is_packed) = layouts.declared(&definitions[0]);
        let expected = match attribute {
            Some(alignment) => format!("__attribute__((aligned({alignment}))) long long a;"),
            None => "long long a;".to_owned(),
        };
        assert_eq!(
            (members.as_slice(), is_packed),
            ([expected].as_slice(), packed),
            "{isa:?} {format:?} {ty:?} aligned to {recorded}"
        );
    }
}

#[test]
fn a_structure_is_aligned_as_the_innermost_one_it_holds() {
    const DEPTH: usize = 40;
    let nested = |depth: usize| (0..depth).map(|level| format!("s{level}"));
    let definitions: Vec<Definition> = nested(DEPTH)
        .map(|tag| Definition {
            name: format!("struct {tag}"),
            members: Vec::new(),
            fields: vec!["a".into()],
            contains: Vec::new(),
            size: 8,
            alignment: None,
            compatible_with: Vec::new(),
        })
        .collect();
    let members: Vec<Member> = nested(DEPTH)
        .enumerate()
        .map(|(level, structure)| Member {
            structure,
            offset: 0,
            name: "a".into(),
            ty: match level + 1 {
                DEPTH => CType::int(8, true),
                inner => CType::Named(format!("struct s{inner}")),
            },
            width: 8,
        })
        .collect();
    let layouts = Layouts::new(&definitions, &members, 8, HOST);
    assert_eq!(layouts.natural(&definitions[0], HOST), 8);
}
