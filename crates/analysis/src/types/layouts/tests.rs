use super::{leaves, usable};
use vlk_base::target::Isa;
use vlk_ir::ir::FunctionIr;
use vlk_types::types::{CType, Convention, Definition, Member};

#[test]
fn a_pointer_member_takes_the_target_s_pointer_size() {
    for (isa, bytes, profile) in [
        (Isa::Arm32, 4, Convention::Aapcs32),
        (Isa::AArch64, 8, Convention::Aapcs64),
    ] {
        let mut ir = FunctionIr::single_block(isa, Vec::new());
        let ty = CType::Pointer(Box::new(CType::Named("char".into())));
        ir.types.members = ["first", "second"]
            .into_iter()
            .enumerate()
            .map(|(index, name)| Member {
                structure: "pair".into(),
                offset: index as i64 * bytes,
                name: name.into(),
                ty: ty.clone(),
                width: bytes as u64,
            })
            .collect();
        let definition = Definition {
            name: "struct pair".into(),
            members: vec!["char *first;".into(), "char *second;".into()],
            fields: vec!["first".into(), "second".into()],
            contains: Vec::new(),
            size: 2 * bytes as u64,
            alignment: Some(bytes as u64),
            compatible_with: vec![profile],
        };
        assert!(usable(&ir, &definition, "pair"), "{isa:?}");
    }
}

#[test]
fn an_array_is_read_no_further_than_asked() {
    let member = |name: &str, offset, width, ty| Member {
        structure: "record".to_owned(),
        name: name.to_owned(),
        offset,
        width,
        ty,
    };
    let bytes = CType::Array(Box::new(CType::int(1, false)));
    let members = [
        member("count", 0, 4, CType::U32),
        member("bytes", 4, 1 << 40, bytes),
    ];
    let record = CType::Named("struct record".to_owned());
    let found: Vec<(String, u64)> = leaves(&members, &record, &[(0, 64)])
        .expect("scalars alone")
        .take(3)
        .map(|leaf| (leaf.path, leaf.offset))
        .collect();
    let expected = [("count", 0), ("bytes[0]", 4), ("bytes[1]", 5)];
    assert_eq!(
        found,
        expected.map(|(path, offset)| (path.to_owned(), offset))
    );
}
