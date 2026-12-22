use super::allocate;
use vlk_types::types::abi::{LayoutField, LayoutKind, TypeLayout};
use vlk_types::types::{AbiIssue, AbiLocation, AbiProfile, Passing, Precision, RegisterClass};

fn integer() -> TypeLayout {
    TypeLayout {
        size: 8,
        alignment: Some(8),
        kind: LayoutKind::Integer,
        trivial: true,
    }
}

fn float() -> TypeLayout {
    TypeLayout {
        size: 8,
        alignment: Some(8),
        kind: LayoutKind::Float(Precision::Double),
        trivial: true,
    }
}

fn object(members: Vec<TypeLayout>) -> TypeLayout {
    let mut size = 0;
    let fields = members
        .into_iter()
        .map(|layout| {
            let bit_offset = size * 8;
            size += layout.size;
            LayoutField {
                bit_offset,
                bit_size: None,
                defined: true,
                layout,
            }
        })
        .collect();
    TypeLayout {
        size,
        alignment: Some(8),
        kind: LayoutKind::Struct(fields),
        trivial: true,
    }
}

fn locations(passing: &Passing) -> Vec<AbiLocation> {
    match passing {
        Passing::Direct(pieces) => pieces.iter().map(|piece| piece.location).collect(),
        Passing::Indirect { pointer, .. } => vec![*pointer],
    }
}

#[test]
fn sysv_mixed_pieces_use_independent_banks_and_result_registers() {
    let mixed = object(vec![float(), integer()]);
    let abi = allocate(
        AbiProfile::SysV,
        &[mixed.clone(), integer(), float()],
        Some(&mixed),
    )
    .unwrap();
    assert_eq!(
        locations(&abi.arguments[0].passing),
        [AbiLocation::Register(18), AbiLocation::Register(7)]
    );
    assert_eq!(
        locations(&abi.arguments[1].passing),
        [AbiLocation::Register(6)]
    );
    assert_eq!(
        locations(&abi.arguments[2].passing),
        [AbiLocation::Register(20)]
    );
    assert_eq!(
        locations(&abi.result.unwrap().passing),
        [AbiLocation::Register(18), AbiLocation::Register(0)]
    );
}

#[test]
fn sysv_spilled_aggregate_rolls_back_both_banks() {
    let mut arguments = vec![integer(); 5];
    arguments.extend([object(vec![integer(), integer()]), integer()]);
    let abi = allocate(AbiProfile::SysV, &arguments, None).unwrap();
    assert_eq!(
        locations(&abi.arguments[5].passing),
        [AbiLocation::Stack(8)]
    );
    assert_eq!(
        locations(&abi.arguments[6].passing),
        [AbiLocation::Register(9)]
    );

    let mut arguments = vec![float(); 8];
    arguments.extend([object(vec![float(), integer()]), integer()]);
    let abi = allocate(AbiProfile::SysV, &arguments, None).unwrap();
    assert_eq!(
        locations(&abi.arguments[8].passing),
        [AbiLocation::Stack(8)]
    );
    assert_eq!(
        locations(&abi.arguments[9].passing),
        [AbiLocation::Register(7)]
    );
}

#[test]
fn aapcs_spilled_aggregate_exhausts_only_its_bank() {
    let mut arguments = vec![integer(); 7];
    arguments.extend([object(vec![integer(), integer()]), integer(), float()]);
    let abi = allocate(AbiProfile::Aapcs64, &arguments, None).unwrap();
    assert_eq!(
        locations(&abi.arguments[7].passing),
        [AbiLocation::Stack(0)]
    );
    assert_eq!(
        locations(&abi.arguments[8].passing),
        [AbiLocation::Stack(16)]
    );
    assert_eq!(
        locations(&abi.arguments[9].passing),
        [AbiLocation::Register(32)]
    );

    let mut arguments = vec![float(); 7];
    arguments.extend([object(vec![float(), float()]), float(), integer()]);
    let abi = allocate(AbiProfile::Aapcs64, &arguments, None).unwrap();
    assert_eq!(
        locations(&abi.arguments[7].passing),
        [AbiLocation::Stack(0)]
    );
    assert_eq!(
        locations(&abi.arguments[8].passing),
        [AbiLocation::Stack(16)]
    );
    assert_eq!(
        locations(&abi.arguments[9].passing),
        [AbiLocation::Register(0)]
    );
}

#[test]
fn aapcs_alignment_rounds_register_and_stack_cursors() {
    let mut member = integer();
    member.size = 16;
    member.alignment = Some(16);
    let mut aligned = object(vec![member]);
    aligned.alignment = Some(16);
    let abi = allocate(
        AbiProfile::Aapcs64,
        &[integer(), aligned.clone(), integer()],
        None,
    )
    .unwrap();
    assert_eq!(
        locations(&abi.arguments[1].passing),
        [AbiLocation::Register(2), AbiLocation::Register(3)]
    );
    assert_eq!(
        locations(&abi.arguments[2].passing),
        [AbiLocation::Register(4)]
    );

    let mut arguments = vec![integer(); 9];
    arguments.push(aligned);
    let abi = allocate(AbiProfile::Aapcs64, &arguments, None).unwrap();
    assert_eq!(
        locations(&abi.arguments[8].passing),
        [AbiLocation::Stack(0)]
    );
    assert_eq!(
        locations(&abi.arguments[9].passing),
        [AbiLocation::Stack(16)]
    );
}

#[test]
fn aapcs_aggregate_alignment_attribute_does_not_skip_registers_or_stack_slots() {
    let mut aligned = object(vec![integer(), integer()]);
    aligned.alignment = Some(16);
    let abi = allocate(
        AbiProfile::Aapcs64,
        &[integer(), aligned.clone(), integer()],
        None,
    )
    .unwrap();
    assert_eq!(
        locations(&abi.arguments[1].passing),
        [AbiLocation::Register(1), AbiLocation::Register(2)]
    );
    assert_eq!(
        locations(&abi.arguments[2].passing),
        [AbiLocation::Register(3)]
    );
    let mut arguments = vec![integer(); 9];
    arguments.push(aligned);
    let abi = allocate(AbiProfile::Aapcs64, &arguments, None).unwrap();
    assert_eq!(
        locations(&abi.arguments[9].passing),
        [AbiLocation::Stack(8)]
    );
}

#[test]
fn hfa_result_keeps_all_four_low_vector_halves() {
    let hfa = object(vec![float(); 4]);
    let abi = allocate(AbiProfile::Aapcs64, std::slice::from_ref(&hfa), Some(&hfa)).unwrap();
    let expected = [32, 34, 36, 38].map(AbiLocation::Register);
    assert_eq!(locations(&abi.arguments[0].passing), expected);
    let result = abi.result.unwrap();
    assert_eq!(locations(&result.passing), expected);
    let Passing::Direct(pieces) = result.passing else {
        panic!("expected direct result")
    };
    assert!(
        pieces
            .iter()
            .all(|piece| piece.class == Some(RegisterClass::Simd))
    );
    assert_eq!(
        pieces
            .iter()
            .map(|piece| piece.object_offset)
            .collect::<Vec<_>>(),
        [0, 8, 16, 24]
    );
}

#[test]
fn indirect_results_reserve_the_correct_register_without_a_source_parameter() {
    // An unknown alignment of the result changes neither.
    for alignment in [Some(8), None] {
        let mut big = object(vec![integer(); 4]);
        big.alignment = alignment;
        for (profile, pointer, echo, first) in [
            (AbiProfile::SysV, 7, Some(0), 6),
            (AbiProfile::Win64, 1, Some(0), 2),
            (AbiProfile::Aapcs64, 8, None, 0),
        ] {
            let abi = allocate(profile, &[integer()], Some(&big)).unwrap();
            assert_eq!(abi.arguments.len(), 1);
            assert_eq!(
                locations(&abi.arguments[0].passing),
                [AbiLocation::Register(first)],
                "{profile:?} {alignment:?}"
            );
            assert_eq!(
                abi.result.unwrap().passing,
                Passing::Indirect {
                    pointer: AbiLocation::Register(pointer),
                    returned_pointer: echo,
                },
                "{profile:?} {alignment:?}"
            );
        }
    }
}

#[test]
fn windows_indirect_stack_argument_occupies_a_pointer_slot() {
    let big = object(vec![integer(); 4]);
    let mut arguments = vec![integer(); 4];
    arguments.extend([big, integer(), float()]);
    let abi = allocate(AbiProfile::Win64, &arguments, None).unwrap();
    assert_eq!(
        abi.arguments[4].passing,
        Passing::Indirect {
            pointer: AbiLocation::Stack(40),
            returned_pointer: None,
        }
    );
    assert_eq!(
        locations(&abi.arguments[5].passing),
        [AbiLocation::Stack(48)]
    );
    assert_eq!(
        locations(&abi.arguments[6].passing),
        [AbiLocation::Stack(56)]
    );
}

#[test]
fn windows_float_arguments_follow_source_positions() {
    let abi = allocate(
        AbiProfile::Win64,
        &[integer(), float(), integer(), float()],
        None,
    )
    .unwrap();
    assert_eq!(
        locations(&abi.arguments[0].passing),
        [AbiLocation::Register(1)]
    );
    assert_eq!(
        locations(&abi.arguments[1].passing),
        [AbiLocation::Register(20)]
    );
    assert_eq!(
        locations(&abi.arguments[2].passing),
        [AbiLocation::Register(8)]
    );
    assert_eq!(
        locations(&abi.arguments[3].passing),
        [AbiLocation::Register(24)]
    );
}

fn byte_object(alignment: Option<u64>) -> TypeLayout {
    TypeLayout {
        size: 16,
        alignment,
        kind: LayoutKind::Struct(vec![LayoutField {
            bit_offset: 0,
            bit_size: None,
            defined: true,
            layout: TypeLayout {
                size: 16,
                alignment: Some(1),
                kind: LayoutKind::Array {
                    element: Box::new(TypeLayout {
                        size: 1,
                        alignment: Some(1),
                        kind: LayoutKind::Integer,
                        trivial: true,
                    }),
                    count: 16,
                },
                trivial: true,
            },
        }]),
        trivial: true,
    }
}

#[test]
fn sysv_stack_alignment_is_relative_to_the_entry_argument_area() {
    let arguments = |alignment| {
        let mut arguments = vec![integer(); 7];
        arguments.extend([byte_object(alignment), integer()]);
        arguments
    };
    let abi = allocate(AbiProfile::SysV, &arguments(Some(16)), None).unwrap();
    assert_eq!(
        abi.arguments[6..]
            .iter()
            .map(|argument| locations(&argument.passing))
            .collect::<Vec<_>>(),
        [
            [AbiLocation::Stack(8)],
            [AbiLocation::Stack(24)],
            [AbiLocation::Stack(40)]
        ]
    );
    // Without the alignment the placement of what follows is unknown.
    assert_eq!(
        allocate(AbiProfile::SysV, &arguments(None), None),
        Err(AbiIssue::UnknownLayout)
    );
}

#[test]
fn aapcs_unknown_aggregate_alignment_uses_member_alignment() {
    let mut pair = object(vec![integer(), integer()]);
    pair.alignment = None;
    let abi = allocate(AbiProfile::Aapcs64, &[integer(), pair, integer()], None).unwrap();
    assert_eq!(
        locations(&abi.arguments[1].passing),
        [AbiLocation::Register(1), AbiLocation::Register(2)]
    );
    assert_eq!(
        locations(&abi.arguments[2].passing),
        [AbiLocation::Register(3)]
    );
    let mut arguments = vec![integer(); 9];
    arguments.push(byte_object(None));
    let abi = allocate(AbiProfile::Aapcs64, &arguments, None).unwrap();
    assert_eq!(
        locations(&abi.arguments[9].passing),
        [AbiLocation::Stack(8)]
    );
}

#[test]
fn unknown_alignment_keeps_invariant_register_arguments_and_results() {
    let mut point = object(vec![
        TypeLayout {
            size: 4,
            alignment: Some(4),
            kind: LayoutKind::Integer,
            trivial: true,
        };
        2
    ]);
    point.alignment = None;
    for profile in [AbiProfile::SysV, AbiProfile::Aapcs64, AbiProfile::Win64] {
        let abi = allocate(profile, &[point.clone(), integer()], Some(&point)).unwrap();
        assert_eq!(abi.arguments[0].alignment, 4);
        assert_eq!(abi.result.as_ref().unwrap().alignment, 4);
    }
}

#[test]
fn unknown_bit_field_alignment_keeps_defined_bits_and_natural_representative() {
    let field = TypeLayout {
        size: 4,
        alignment: Some(4),
        kind: LayoutKind::Integer,
        trivial: true,
    };
    let flags = TypeLayout {
        size: 4,
        alignment: None,
        kind: LayoutKind::Struct(
            [(0, 1), (1, 3), (4, 4)]
                .into_iter()
                .map(|(bit_offset, bits)| LayoutField {
                    bit_offset,
                    bit_size: Some(bits),
                    defined: true,
                    layout: field.clone(),
                })
                .collect(),
        ),
        trivial: true,
    };
    for profile in [AbiProfile::SysV, AbiProfile::Aapcs64, AbiProfile::Win64] {
        let abi = allocate(profile, std::slice::from_ref(&flags), None).unwrap();
        assert_eq!(abi.arguments[0].alignment, 4);
        assert_eq!(abi.arguments[0].defined_bits, [(0, 8)]);
    }
}

/// The declaration of a 32-bit ARM function taking `params`, each a scalar
/// of the given type and size, and returning `int`.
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
        abi_profile: Ok(AbiProfile::Aapcs32),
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
        let signature = super::aapcs32_declaration(&aapcs32_types(params), abi);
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
