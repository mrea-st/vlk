use super::usable;
use vlk_base::target::Isa;
use vlk_ir::ir::FunctionIr;
use vlk_types::types::{AbiProfile, CType, Definition, Member};

#[test]
fn a_pointer_member_takes_the_target_s_pointer_size() {
    for (isa, bytes, profile) in [
        (Isa::Arm32, 4, AbiProfile::Aapcs32),
        (Isa::AArch64, 8, AbiProfile::Aapcs64),
    ] {
        let mut ir = FunctionIr::single_block(isa, Vec::new());
        let ty = CType::Pointer(Box::new(CType::Named("char".into())));
        ir.members = ["first", "second"]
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
            compatible_profiles: vec![profile],
        };
        assert!(usable(&ir, &definition, "pair"), "{isa:?}");
    }
}
