use vlk_base::target::Format;
use vlk_types::types::abi::{LayoutKind, TypeLayout};
use vlk_types::types::{Abi, AbiLocation, Convention, Passing, Precision};

fn locations(passing: &Passing) -> Vec<AbiLocation> {
    match passing {
        Passing::Direct(pieces) => pieces.iter().map(|piece| piece.location).collect(),
        Passing::Indirect { pointer, .. } => vec![*pointer],
    }
}

fn aapcs32_types(params: &[(&str, u64)]) -> vlk_loader::loader::dwarf::FunctionTypes {
    let layout = |name: &str, size| TypeLayout {
        size,
        alignment: Some(size),
        kind: match name {
            "float" => LayoutKind::Float(Precision::Single),
            "double" => LayoutKind::Float(Precision::Double),
            _ => LayoutKind::Integer,
        },
        trivial: true,
    };
    let source = vlk_types::types::calls::TypeSource { unit: 0, die: 1 };
    vlk_loader::loader::dwarf::FunctionTypes {
        globals: Vec::new(),
        locals: Vec::new(),
        registers: Vec::new(),
        params: params
            .iter()
            .map(|(name, _)| {
                (
                    None,
                    Some(vlk_types::types::CType::Named((*name).to_owned())),
                )
            })
            .collect(),
        param_function_results: Vec::new(),
        ret: Some(vlk_types::types::CType::I32),
        ret_aggregate_size: None,
        param_aggregate_sizes: vec![None; params.len()],
        variadic: false,
        members: Vec::new(),
        embedded_members: Vec::new(),
        union_members: Vec::new(),
        definitions: Vec::new(),
        param_layouts: params
            .iter()
            .map(|(name, size)| Ok(layout(name, *size)))
            .collect(),
        ret_layout: Ok(Some(layout("int", 4))),
        abi: Ok(Abi::new(Convention::Aapcs32, Format::Elf)),
        source: vlk_types::types::calls::FunctionSource {
            function: source,
            parameters: vec![Some(source); params.len()],
            result: Some(source),
        },
    }
}

#[test]
fn aapcs32_places_scalars_in_core_and_vfp_registers() {
    use vlk_arch::arch::arm32::D0;
    use vlk_base::target::FloatAbi;
    use vlk_ir::ir::SINGLE_PARAMETER_BASE;
    let register = AbiLocation::Register;
    for (name, params, abi, expected) in [
        // A doubleword goes in an even and odd register pair, and the
        // register it skips is not filled again.
        (
            "int, long long, int",
            &[("int", 4), ("long long", 8), ("int", 4)][..],
            FloatAbi::Double,
            vec![
                vec![register(0)],
                vec![register(2), register(3)],
                vec![AbiLocation::Stack(0)],
            ],
        ),
        // A single after a double fills the single register the double
        // skipped.
        (
            "float, double, float",
            &[("float", 4), ("double", 8), ("float", 4)][..],
            FloatAbi::Double,
            vec![
                vec![register(SINGLE_PARAMETER_BASE)],
                vec![register(D0 + 1)],
                vec![register(SINGLE_PARAMETER_BASE + 1)],
            ],
        ),
        // A float alone in its double register is read from that register.
        (
            "float, double",
            &[("float", 4), ("double", 8)][..],
            FloatAbi::Double,
            vec![vec![register(D0)], vec![register(D0 + 1)]],
        ),
        // The base standard passes floats in core registers.
        (
            "float, double under the soft-float variant",
            &[("float", 4), ("double", 8)][..],
            FloatAbi::Soft,
            vec![vec![register(0)], vec![register(2), register(3)]],
        ),
    ] {
        let signature = super::declared_with(&aapcs32_types(params), abi);
        let abi = signature
            .abi
            .unwrap_or_else(|issue| panic!("{name}: {issue:?}"));
        assert_eq!(
            abi.arguments
                .iter()
                .map(|argument| locations(&argument.passing))
                .collect::<Vec<_>>(),
            expected,
            "{name}"
        );
    }
}
