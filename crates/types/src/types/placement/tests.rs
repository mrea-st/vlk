use super::*;
use crate::types::abi::LayoutField;
use vlk_arch::arch::RegisterIndex;

fn allocate(
    convention: Convention,
    arguments: &[TypeLayout],
    result: Option<&TypeLayout>,
) -> Result<SignatureAbi, AbiIssue> {
    Abi::new(convention, Format::Elf).place(arguments, None, result)
}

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
fn a_vector_is_passed_in_the_two_halves_of_one_register() {
    let vector = TypeLayout {
        size: 16,
        alignment: Some(16),
        kind: LayoutKind::Vector,
        trivial: true,
    };
    let held = |members| TypeLayout {
        alignment: Some(16),
        ..object(members)
    };
    let pair = held(vec![vector.clone(), vector.clone()]);
    let arguments = [float(), vector.clone(), held(vec![vector.clone()])];
    let registers = |registers: &[RegisterIndex]| -> Vec<_> {
        let registers = registers.iter().copied();
        registers.map(AbiLocation::Register).collect()
    };
    let placed = |convention, result| {
        let placed = allocate(convention, &arguments, Some(result)).unwrap();
        let result = locations(&placed.result.unwrap().passing);
        (placed.arguments, result)
    };
    let (taken, returned) = placed(Convention::SysV, &vector);
    assert_eq!(locations(&taken[1].passing), registers(&[20, 21]));
    assert_eq!(locations(&taken[2].passing), registers(&[22, 23]));
    assert_eq!(returned, registers(&[18, 19]));
    let (taken, returned) = placed(Convention::Aapcs64, &pair);
    assert_eq!(locations(&taken[1].passing), registers(&[34, 35]));
    assert_eq!(locations(&taken[2].passing), registers(&[36, 37]));
    assert_eq!(returned, registers(&[32, 33, 34, 35]));
    let (taken, returned) = placed(Convention::Win64, &vector);
    assert!(matches!(taken[1].passing, Passing::Indirect { .. }));
    assert_eq!(returned, registers(&[18, 19]));
}

#[test]
fn each_convention_places_a_vector_or_refuses_it() {
    let vector = TypeLayout {
        size: 16,
        alignment: Some(16),
        kind: LayoutKind::Vector,
        trivial: true,
    };
    let word = |convention: Convention| TypeLayout {
        size: convention.stack_slot_bytes() as u64,
        alignment: Some(convention.stack_slot_bytes() as u64),
        ..integer()
    };
    let place = |convention, format, floats| {
        let arguments = [word(convention), vector.clone()];
        let abi = Abi {
            floats,
            ..Abi::new(convention, format)
        };
        let placed = abi.place(&arguments, None, Some(&vector))?;
        Ok::<_, AbiIssue>((
            placed.arguments[1].passing.clone(),
            placed.result.unwrap().passing,
        ))
    };
    let register = |index: &RegisterIndex| AbiLocation::Register(*index);
    let registers = |indices: &[RegisterIndex]| indices.iter().map(register).collect::<Vec<_>>();
    let elf = |convention, floats| place(convention, Format::Elf, floats).unwrap();

    // d0 and d1, or r2, r3 and the stack, and back in r0 to r3.
    let (taken, returned) = elf(Convention::Aapcs32, FloatAbi::Double);
    assert_eq!(locations(&taken), registers(&[64, 65]));
    assert_eq!(locations(&returned), registers(&[64, 65]));
    // A vector begins at an even register, and a later double fills the gap.
    let double = narrow(8, LayoutKind::Float(Precision::Double));
    let abi = Abi {
        floats: FloatAbi::Double,
        ..Abi::new(Convention::Aapcs32, Format::Elf)
    };
    let placed = abi.place(&[double.clone(), vector.clone(), double], None, None);
    let places: Vec<_> = placed
        .unwrap()
        .arguments
        .iter()
        .map(|value| locations(&value.passing))
        .collect();
    assert_eq!(
        places,
        [registers(&[64]), registers(&[66, 67]), registers(&[65])]
    );
    let (taken, returned) = elf(Convention::Aapcs32, FloatAbi::Soft);
    let general = Convention::Aapcs32.arguments();
    assert_eq!(locations(&taken)[..2], registers(&general[2..]));
    assert_eq!(locations(&returned), registers(general));

    // Two words like an integer, from any register on RISC-V and an even one on MIPS.
    let (taken, returned) = elf(Convention::Lp64, FloatAbi::Double);
    let general = Convention::Lp64.arguments();
    assert_eq!(locations(&taken), registers(&general[1..3]));
    assert_eq!(locations(&returned), registers(&general[..2]));
    let (taken, returned) = elf(Convention::N64, FloatAbi::Double);
    let general = Convention::N64.arguments();
    assert_eq!(locations(&taken), registers(&general[2..4]));
    let results = Convention::N64.integer_results();
    assert_eq!(locations(&returned), registers(results));

    // By reference where it is wider than two words.
    let (taken, returned) = elf(Convention::Ilp32, FloatAbi::Double);
    assert!(matches!(taken, Passing::Indirect { .. }));
    assert!(matches!(returned, Passing::Indirect { .. }));
    let (_, returned) = elf(Convention::O32, FloatAbi::Double);
    assert!(matches!(returned, Passing::Indirect { .. }));

    for (convention, format) in [
        (Convention::PowerPc, Format::Elf),
        (Convention::GoAmd64, Format::Elf),
        (Convention::GoArm64, Format::Elf),
        (Convention::Wasm, Format::Wasm),
    ] {
        let placed = Abi::new(convention, format).place(std::slice::from_ref(&vector), None, None);
        assert_eq!(placed, Err(AbiIssue::UnsupportedType), "{convention:?}");
    }
}

#[test]
fn i386_passes_the_first_vectors_in_xmm_registers() {
    let vector = TypeLayout {
        size: 16,
        alignment: Some(16),
        kind: LayoutKind::Vector,
        trivial: true,
    };
    let mut arguments = vec![word()];
    arguments.extend(vec![vector.clone(); 5]);
    let place =
        |format, named| Abi::new(Convention::Cdecl, format).place(&arguments, named, Some(&vector));
    let first = |value: &ValueAbi| locations(&value.passing)[0];
    let begin = Convention::Cdecl.stack_arguments().unwrap();
    for (format, last) in [(Format::Elf, 3), (Format::MachO, 4)] {
        let placed = place(format, None).unwrap();
        for (value, slot) in placed.arguments[1..=last].iter().zip([18, 20, 22, 24]) {
            let halves = [slot, slot + 1].map(AbiLocation::Register);
            assert_eq!(locations(&value.passing), halves);
        }
        assert_eq!(
            first(&placed.arguments[last + 1]),
            AbiLocation::Stack(begin + 16)
        );
        assert_eq!(first(&placed.result.unwrap()), AbiLocation::Register(18));
    }
    let placed = place(Format::Pe, None).unwrap();
    assert!(matches!(
        placed.arguments[4].passing,
        Passing::Indirect { .. }
    ));
    // A variadic function has all its arguments on the stack.
    let placed = place(Format::Elf, Some(2)).unwrap();
    assert_eq!(first(&placed.arguments[1]), AbiLocation::Stack(begin + 16));
}

/// Section 2.2.3.3: a vector goes in the next of v2 to v13 and leaves two doublewords of
/// the parameter area unused, from an even one on. An IEEE quad is passed as one, and the
/// two doubles of the other `long double` as doubles.
#[test]
fn elfv2_passes_vectors_apart_from_floats() {
    let vector = TypeLayout {
        size: 16,
        alignment: Some(16),
        kind: LayoutKind::Vector,
        trivial: true,
    };
    let register = AbiLocation::Register;
    let general = Convention::Elfv2.arguments();
    let arguments = [integer(), vector.clone(), float(), integer()];
    let placed = allocate(Convention::Elfv2, &arguments, Some(&vector)).unwrap();
    // The low doubleword of v2 comes first in little-endian memory.
    let whole = [register(137), register(136)];
    assert_eq!(locations(&placed.arguments[1].passing), whole);
    assert_eq!(locations(&placed.arguments[2].passing), [register(37)]);
    assert_eq!(
        locations(&placed.arguments[3].passing),
        [register(general[5])]
    );
    assert_eq!(locations(&placed.result.unwrap().passing), whole);

    let abi = Abi::new(Convention::Elfv2, Format::Elf);
    let big = Abi {
        big_endian: true,
        ..abi
    };
    let placed = big.place(std::slice::from_ref(&vector), None, None);
    let first = locations(&placed.unwrap().arguments[0].passing);
    assert_eq!(first, [register(136), register(137)]);

    // Past the last register, and unnamed, they are words.
    let many = vec![vector.clone(); 13];
    let placed = allocate(Convention::Elfv2, &many, None).unwrap();
    let begin = Convention::Elfv2.stack_arguments().unwrap();
    assert_eq!(
        locations(&placed.arguments[12].passing),
        [AbiLocation::Stack(begin + 128)]
    );
    let placed = abi.place(&[integer(), vector], Some(1), None).unwrap();
    assert_eq!(
        locations(&placed.arguments[1].passing),
        [register(general[2]), register(general[3])]
    );

    let quads = Abi {
        quad_long_double: true,
        ..abi
    };
    assert_eq!(quads.long_double(), LayoutKind::Vector);
    assert_eq!(abi.long_double(), LayoutKind::LongDouble);
}

#[test]
fn sysv_mixed_pieces_use_independent_banks_and_result_registers() {
    let mixed = object(vec![float(), integer()]);
    let abi = allocate(
        Convention::SysV,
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
    let abi = allocate(Convention::SysV, &arguments, None).unwrap();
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
    let abi = allocate(Convention::SysV, &arguments, None).unwrap();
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
    let abi = allocate(Convention::Aapcs64, &arguments, None).unwrap();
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
    let abi = allocate(Convention::Aapcs64, &arguments, None).unwrap();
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
        Convention::Aapcs64,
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
    let abi = allocate(Convention::Aapcs64, &arguments, None).unwrap();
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
        Convention::Aapcs64,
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
    let abi = allocate(Convention::Aapcs64, &arguments, None).unwrap();
    assert_eq!(
        locations(&abi.arguments[9].passing),
        [AbiLocation::Stack(8)]
    );
}

#[test]
fn hfa_result_keeps_all_four_low_vector_halves() {
    let hfa = object(vec![float(); 4]);
    let abi = allocate(Convention::Aapcs64, std::slice::from_ref(&hfa), Some(&hfa)).unwrap();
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
            (Convention::SysV, 7, Some(0), 6),
            (Convention::Win64, 1, Some(0), 2),
            (Convention::Aapcs64, 8, None, 0),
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
    let abi = allocate(Convention::Win64, &arguments, None).unwrap();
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
        Convention::Win64,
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
    let abi = allocate(Convention::SysV, &arguments(Some(16)), None).unwrap();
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
    // Left out, the alignment is that of the members.
    assert_eq!(
        allocate(Convention::SysV, &arguments(None), None),
        allocate(Convention::SysV, &arguments(Some(1)), None)
    );
    // Where that does not explain the size, the placement of what follows is unknown.
    let mut padded = arguments(None);
    let LayoutKind::Struct(fields) = &mut padded[7].kind else {
        panic!("expected structure")
    };
    fields[0].layout = integer();
    assert_eq!(
        allocate(Convention::SysV, &padded, None),
        Err(AbiIssue::UnknownLayout)
    );
}

#[test]
fn aapcs_unknown_aggregate_alignment_uses_member_alignment() {
    let mut pair = object(vec![integer(), integer()]);
    pair.alignment = None;
    let abi = allocate(Convention::Aapcs64, &[integer(), pair, integer()], None).unwrap();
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
    let abi = allocate(Convention::Aapcs64, &arguments, None).unwrap();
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
    for profile in [Convention::SysV, Convention::Aapcs64, Convention::Win64] {
        let abi = allocate(profile, &[point.clone(), integer()], Some(&point)).unwrap();
        assert_eq!(abi.arguments[0].alignment, 4);
        assert_eq!(abi.result.as_ref().unwrap().alignment, 4);
    }
}

/// Debug information states an alignment only where the source asks for one, so without it
/// a structure has that of its members. Where they do not explain its size, the places have
/// to agree for every alignment.
#[test]
fn an_alignment_left_out_is_that_of_the_members() {
    let word = TypeLayout {
        size: 4,
        alignment: Some(4),
        ..integer()
    };
    let mut wide = object(vec![integer(), integer()]);
    for convention in [Convention::O32, Convention::N64, Convention::Elfv2] {
        let place =
            |layout: &TypeLayout| allocate(convention, &[word.clone(), layout.clone()], None);
        wide.alignment = Some(8);
        let stated = place(&wide).unwrap();
        wide.alignment = None;
        assert_eq!(place(&wide).unwrap(), stated, "{convention:?}");
    }
    let mut padded = object(vec![word.clone()]);
    padded.size = 8;
    padded.alignment = None;
    assert_eq!(
        allocate(Convention::O32, &[word, padded], None),
        Err(AbiIssue::UnknownLayout)
    );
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
    for profile in [Convention::SysV, Convention::Aapcs64, Convention::Win64] {
        let abi = allocate(profile, std::slice::from_ref(&flags), None).unwrap();
        assert_eq!(abi.arguments[0].alignment, 4);
        assert_eq!(abi.arguments[0].defined_bits, [(0, 8)]);
    }
}

/// RISC-V and `PowerPC` split a structure between the last argument register
/// and the stack, 64-bit MIPS does too, and `PowerPC` and MIPS leave the place
/// of a value a float register takes unused.
#[test]
fn words_past_the_last_argument_register_go_on_the_stack() {
    let pair = object(vec![integer(), integer()]);
    let mixed = object(vec![integer(), float()]);
    for (convention, stack) in [
        (Convention::Lp64, 0),
        (Convention::Elfv2, 96),
        (Convention::N64, 0),
    ] {
        let registers = convention.arguments();
        let mut arguments = vec![integer(); registers.len() - 1];
        arguments.extend([pair.clone(), integer()]);
        let abi = allocate(convention, &arguments, Some(&pair)).unwrap();
        let [.., split, last] = abi.arguments.as_slice() else {
            unreachable!();
        };
        assert_eq!(
            locations(&split.passing),
            [
                AbiLocation::Register(*registers.last().unwrap()),
                AbiLocation::Stack(stack)
            ],
            "{convention:?}"
        );
        assert_eq!(
            locations(&last.passing),
            [AbiLocation::Stack(stack + 8)],
            "{convention:?}"
        );
        let result = convention.integer_results();
        assert_eq!(
            locations(&abi.result.unwrap().passing),
            [
                AbiLocation::Register(result[0]),
                AbiLocation::Register(result[1])
            ],
            "{convention:?}"
        );

        let abi = allocate(convention, &[float(), integer()], Some(&mixed)).unwrap();
        let skipped = usize::from(convention != Convention::Lp64);
        assert_eq!(
            locations(&abi.arguments[1].passing),
            [AbiLocation::Register(registers[skipped])],
            "{convention:?}"
        );
        let second = if convention == Convention::Lp64 {
            convention.float_arguments()[0]
        } else {
            result[1]
        };
        assert_eq!(
            locations(&abi.result.unwrap().passing),
            [
                AbiLocation::Register(result[0]),
                AbiLocation::Register(second)
            ],
            "{convention:?}"
        );
    }
}

fn long_double(size: u64) -> TypeLayout {
    TypeLayout {
        size,
        alignment: Some(16),
        kind: LayoutKind::LongDouble,
        trivial: true,
    }
}

fn aligned(alignment: u64, layout: TypeLayout) -> TypeLayout {
    TypeLayout {
        size: layout.size.next_multiple_of(alignment),
        alignment: Some(alignment),
        ..layout
    }
}

#[test]
fn aggregates_of_long_doubles_go_in_float_registers() {
    let pair = aligned(16, object(vec![long_double(16), long_double(16)]));
    for (convention, registers) in [
        (Convention::Aapcs64, [34, 35, 36, 37]),
        (Convention::Elfv2, [38, 39, 40, 41]),
    ] {
        let abi = allocate(convention, &[float(), pair.clone()], Some(&pair)).unwrap();
        let expected = |skipped: RegisterIndex| {
            let step = if convention == Convention::Aapcs64 {
                2
            } else {
                1
            };
            registers.map(|register| AbiLocation::Register(register - skipped * step))
        };
        assert_eq!(locations(&abi.arguments[1].passing), expected(0));
        assert_eq!(locations(&abi.result.unwrap().passing), expected(1));
    }
}

#[test]
fn windows_and_apple_align_a_structure_as_its_type_is_aligned() {
    let wide = aligned(16, object(vec![integer()]));
    let place = |convention, format, before: usize, named| {
        let arguments = [vec![integer(); before], vec![wide.clone()]].concat();
        let abi = Abi::new(convention, format)
            .place(&arguments, named, None)
            .unwrap();
        locations(&abi.arguments[before].passing)
    };
    let pair = [AbiLocation::Register(2), AbiLocation::Register(3)];
    assert_eq!(place(Convention::Aapcs64, Format::Pe, 1, None), pair);
    let next = [AbiLocation::Register(1), AbiLocation::Register(2)];
    assert_eq!(place(Convention::Aapcs64, Format::Elf, 1, None), next);
    for (convention, format, before, named) in [
        (Convention::AppleArm64, Format::MachO, 9, None),
        (Convention::Aapcs64, Format::Pe, 9, Some(1)),
    ] {
        let [AbiLocation::Stack(offset)] = place(convention, format, before, named)[..] else {
            panic!("{convention:?} does not pass it on the stack");
        };
        assert_eq!(offset, 16, "{convention:?}");
    }
    let [AbiLocation::Stack(0)] = place(Convention::Aapcs64, Format::Pe, 7, Some(1))[..] else {
        panic!("split between a register and the stack");
    };
}

fn narrow(size: u64, kind: LayoutKind) -> TypeLayout {
    TypeLayout {
        size,
        alignment: Some(size),
        kind,
        trivial: true,
    }
}

fn word() -> TypeLayout {
    narrow(4, LayoutKind::Integer)
}

#[test]
fn i386_aligns_every_argument_to_a_word() {
    let wide = aligned(16, object(vec![word()]));
    let abi = allocate(Convention::Cdecl, &[word(), wide, word()], None).unwrap();
    let begin = Convention::Cdecl.stack_arguments().unwrap();
    let places: Vec<_> = abi
        .arguments
        .iter()
        .flat_map(|value| locations(&value.passing))
        .collect();
    assert_eq!(
        places,
        [0, 4, 20].map(|offset| AbiLocation::Stack(begin + offset))
    );
}

#[test]
fn windows_passes_an_aligned_structure_by_address_on_i386() {
    let inner = aligned(16, object(vec![word()]));
    let outer = aligned(16, object(vec![inner.clone()]));
    let place = |convention, layout: &TypeLayout, named| {
        let abi = Abi::new(convention, Format::Pe)
            .place(&[word(), layout.clone()], named, None)
            .unwrap();
        abi.arguments[1].passing.clone()
    };
    for layout in [&inner, &outer] {
        assert!(matches!(
            place(Convention::Cdecl, layout, None),
            Passing::Indirect {
                pointer: AbiLocation::Stack(_),
                ..
            }
        ));
        assert!(matches!(
            place(Convention::Cdecl, layout, Some(1)),
            Passing::Direct(_)
        ));
        assert!(matches!(
            place(Convention::Fastcall, layout, None),
            Passing::Indirect {
                pointer: AbiLocation::Register(_),
                ..
            }
        ));
    }
    let double = object(vec![float()]);
    assert!(matches!(
        place(Convention::Cdecl, &double, None),
        Passing::Direct(_)
    ));
}

#[test]
fn apple_returns_small_structures_in_registers_on_i386() {
    let result = |layout: &TypeLayout| {
        Abi::new(Convention::Cdecl, Format::MachO)
            .place(&[], None, Some(layout))
            .unwrap()
            .result
            .unwrap()
            .passing
    };
    assert_eq!(
        locations(&result(&object(vec![word(), word()]))),
        [AbiLocation::Register(0), AbiLocation::Register(2)]
    );
    assert_eq!(
        locations(&result(&object(vec![float()]))),
        [AbiLocation::Register(318)]
    );
    assert!(matches!(
        result(&object(vec![float(), float()])),
        Passing::Indirect { .. }
    ));
}

#[test]
fn fastcall_keeps_its_registers_from_a_result_in_memory() {
    let large = aligned(4, object(vec![word(), word(), word()]));
    let place = |format, wide_uses_registers, arguments: &[TypeLayout]| {
        let abi = Abi {
            wide_uses_registers,
            ..Abi::new(Convention::Fastcall, format)
        }
        .place(arguments, None, Some(&large))
        .unwrap();
        let last = locations(&abi.arguments.last().unwrap().passing)[0];
        (locations(&abi.result.unwrap().passing)[0], last)
    };
    let [first, second] =
        [0, 1].map(|at| AbiLocation::Register(Convention::Fastcall.arguments()[at]));
    let begin = Convention::Fastcall.stack_arguments().unwrap();
    let stack = AbiLocation::Stack(begin);
    assert_eq!(place(Format::Pe, false, &[word()]), (stack, first));
    assert_eq!(place(Format::Pe, true, &[word()]), (first, second));
    let small = aligned(4, object(vec![word()]));
    let after = [small, word()];
    assert_eq!(place(Format::Pe, false, &after), (stack, first));
    assert_eq!(place(Format::Elf, false, &after), (stack, second));
}

fn single() -> TypeLayout {
    narrow(4, LayoutKind::Float(Precision::Single))
}

#[test]
fn a_structure_of_one_float_goes_as_the_float_under_regparm() {
    let arguments = [
        aligned(4, object(vec![single()])),
        object(vec![float()]),
        word(),
    ];
    let abi = allocate(Convention::Regparm, &arguments, None).unwrap();
    let begin = Convention::Regparm.stack_arguments().unwrap();
    let places: Vec<_> = abi
        .arguments
        .iter()
        .flat_map(|value| locations(&value.passing))
        .collect();
    assert_eq!(
        places,
        [
            AbiLocation::Stack(begin),
            AbiLocation::Stack(begin + 4),
            AbiLocation::Register(Convention::Regparm.arguments()[0]),
        ]
    );
}

#[test]
fn a_variadic_arm_function_returns_a_float_in_general_registers() {
    let result = |named| {
        Abi::new(Convention::Aapcs32, Format::Elf)
            .place(&[word()], named, Some(&float()))
            .unwrap()
            .result
            .unwrap()
            .passing
    };
    assert_eq!(locations(&result(None)), [AbiLocation::Register(64)]);
    assert_eq!(
        locations(&result(Some(1))),
        [AbiLocation::Register(0), AbiLocation::Register(1)]
    );
}

#[test]
fn elfv2_right_justifies_a_structure_of_less_than_a_doubleword() {
    let place = |layout: TypeLayout| {
        let arguments = [
            vec![layout.clone()],
            vec![integer(); 7],
            vec![layout.clone()],
        ]
        .concat();
        let abi = Abi {
            big_endian: true,
            ..Abi::new(Convention::Elfv2, Format::Elf)
        }
        .place(&arguments, None, Some(&layout))
        .unwrap();
        let begin = Convention::Elfv2.stack_arguments().unwrap();
        let first = |value: &ValueAbi| match &value.passing {
            Passing::Direct(pieces) => pieces.last().unwrap().clone(),
            Passing::Indirect { .. } => panic!("by address"),
        };
        let AbiLocation::Stack(offset) = first(&abi.arguments[8]).location else {
            panic!("not on the stack");
        };
        (
            first(&abi.arguments[0]).low,
            first(&abi.result.unwrap()).low,
            offset - begin,
        )
    };
    let small = aligned(4, object(vec![word()]));
    assert_eq!(place(small), (0, 0, 4));
    let longer = aligned(4, object(vec![word(), word(), word()]));
    let (register, result, _) = place(longer);
    assert_eq!((register, result), (4, 4));
}

#[test]
fn elfv2_copies_every_float_of_an_unnamed_structure() {
    let copies = |big_endian, before: usize| {
        let floats = aligned(4, object(vec![single(), single(), single()]));
        let arguments = [vec![integer(); before], vec![floats]].concat();
        let abi = Abi {
            big_endian,
            ..Abi::new(Convention::Elfv2, Format::Elf)
        }
        .place(&arguments, Some(1), None)
        .unwrap();
        let Passing::Direct(pieces) = &abi.arguments[before].passing else {
            panic!("by address");
        };
        pieces
            .iter()
            .map(|piece| piece.copy.unwrap())
            .collect::<Vec<_>>()
    };
    let registers = Convention::Elfv2.arguments();
    let [first, second] = [1, 2].map(|at| AbiLocation::Register(registers[at]));
    assert_eq!(copies(false, 1), [(first, 0), (first, 4), (second, 0)]);
    assert_eq!(copies(true, 1), [(first, 4), (first, 0), (second, 4)]);
    let begin = Convention::Elfv2.stack_arguments().unwrap();
    assert_eq!(
        copies(false, 8),
        [0, 4, 8].map(|offset| (AbiLocation::Stack(begin + offset), 0))
    );
}

/// Section 2.2.3.3 aligns an aggregate of floats as one of them, and any other as itself.
#[test]
fn elfv2_skips_no_register_before_a_structure_of_floats() {
    let after = |structure: TypeLayout| {
        let arguments = [integer(), aligned(16, structure), integer()];
        let abi = allocate(Convention::Elfv2, &arguments, None).unwrap();
        locations(&abi.arguments[2].passing)
    };
    let registers = Convention::Elfv2.arguments();
    for (structure, next) in [
        (object(vec![long_double(16)]), 3),
        (object(vec![float(), float()]), 3),
        (object(vec![integer(), integer()]), 4),
    ] {
        let kind = structure.kind.clone();
        assert_eq!(
            after(structure),
            [AbiLocation::Register(registers[next])],
            "{kind:?}"
        );
    }
}

#[test]
fn n64_left_justifies_a_float_on_the_stack() {
    let arguments = [vec![integer(); 8], vec![single(), word()]].concat();
    let abi = Abi {
        big_endian: true,
        ..Abi::new(Convention::N64, Format::Elf)
    }
    .place(&arguments, None, None)
    .unwrap();
    let begin = Convention::N64.stack_arguments().unwrap();
    let place = |at: usize| locations(&abi.arguments[at].passing);
    assert_eq!(place(8), [AbiLocation::Stack(begin)]);
    assert_eq!(place(9), [AbiLocation::Stack(begin + 12)]);
}

#[test]
fn o32_passes_no_float_in_a_float_register_after_the_address_of_a_result() {
    let large = aligned(4, object(vec![word(), word(), word()]));
    let abi = allocate(Convention::O32, &[float()], Some(&large)).unwrap();
    let registers = Convention::O32.arguments();
    assert_eq!(
        locations(&abi.arguments[0].passing),
        [2, 3].map(|at| AbiLocation::Register(registers[at]))
    );
}

#[test]
fn riscv_passes_a_structure_of_a_float_and_a_pointer_in_general_registers() {
    let place = |other: LayoutKind| {
        let layout = object(vec![float(), narrow(8, other)]);
        let abi = allocate(Convention::Lp64, &[layout], None).unwrap();
        locations(&abi.arguments[0].passing)
    };
    let [first, second] = [0, 1].map(|at| AbiLocation::Register(Convention::Lp64.arguments()[at]));
    let float = AbiLocation::Register(Convention::Lp64.float_arguments()[0]);
    assert_eq!(place(LayoutKind::Pointer), [first, second]);
    assert_eq!(place(LayoutKind::Integer), [float, first]);
}
