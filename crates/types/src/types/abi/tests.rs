use super::*;
use crate::types::RegisterClass::{self, Integer, Simd};
use crate::types::{AbiLocation, Convention, Passing, ValueAbi};
use vlk_base::target::Format;

fn abi(convention: Convention) -> Abi {
    Abi::new(convention, Format::Elf)
}

/// How a call passes a value that comes first.
#[derive(Debug, PartialEq, Eq)]
enum Class {
    Registers(Vec<(u64, u64, RegisterClass)>),
    Memory,
    Indirect,
}

fn first(convention: Convention, layout: &TypeLayout) -> Result<ValueAbi, AbiIssue> {
    abi(convention)
        .place(std::slice::from_ref(layout), None, None)
        .map(|signature| signature.arguments[0].clone())
}

fn class(value: &ValueAbi) -> Class {
    match &value.passing {
        Passing::Indirect { .. } => Class::Indirect,
        Passing::Direct(pieces) => pieces
            .iter()
            .map(|piece| {
                piece
                    .class
                    .map(|class| (piece.object_offset, piece.bytes, class))
            })
            .collect::<Option<_>>()
            .map_or(Class::Memory, Class::Registers),
    }
}

fn integer(size: u64) -> TypeLayout {
    TypeLayout {
        size,
        alignment: Some(size),
        kind: LayoutKind::Integer,
        trivial: true,
    }
}

fn float(precision: Precision) -> TypeLayout {
    let size = u64::from(precision.bits() / 8);
    TypeLayout {
        size,
        alignment: Some(size),
        kind: LayoutKind::Float(precision),
        trivial: true,
    }
}

fn field(byte_offset: u64, layout: TypeLayout) -> LayoutField {
    LayoutField {
        bit_offset: byte_offset * 8,
        bit_size: None,
        defined: true,
        layout,
    }
}

fn structure(size: u64, alignment: u64, fields: Vec<LayoutField>) -> TypeLayout {
    TypeLayout {
        size,
        alignment: Some(alignment),
        kind: LayoutKind::Struct(fields),
        trivial: true,
    }
}

fn array(element: TypeLayout, count: u64) -> TypeLayout {
    TypeLayout {
        size: element.size * count,
        alignment: element.alignment,
        kind: LayoutKind::Array {
            element: Box::new(element),
            count,
        },
        trivial: true,
    }
}

#[test]
fn sysv_classifies_each_eightbyte_from_its_members() {
    for (fields, classes) in [
        (
            vec![field(0, integer(8)), field(8, integer(8))],
            [Integer, Integer],
        ),
        (
            vec![
                field(0, float(Precision::Double)),
                field(8, float(Precision::Double)),
            ],
            [Simd, Simd],
        ),
        (
            vec![field(0, float(Precision::Double)), field(8, integer(8))],
            [Simd, Integer],
        ),
    ] {
        let value = first(Convention::SysV, &structure(16, 8, fields)).unwrap();
        assert!(value.aggregate);
        assert_eq!(value.defined_bits, vec![(0, 128)]);
        assert_eq!(
            class(&value),
            Class::Registers(vec![(0, 8, classes[0]), (8, 8, classes[1])])
        );
    }
}

#[test]
fn sysv_integer_union_alternative_overrides_sse() {
    let mut layout = structure(4, 4, vec![]);
    layout.kind = LayoutKind::Union(vec![
        field(0, float(Precision::Single)),
        field(0, integer(4)),
    ]);
    let value = first(Convention::SysV, &layout).unwrap();
    assert_eq!(value.defined_bits, vec![(0, 32)]);
    assert_eq!(class(&value), Class::Registers(vec![(0, 4, Integer)]));
}

#[test]
fn aapcs_hfa_uses_one_simd_piece_per_element_before_large_object_rule() {
    for precision in [Precision::Single, Precision::Double] {
        let element = float(precision);
        for count in 1..=4 {
            let size = element.size * count;
            let layout = structure(
                size,
                element.size,
                vec![field(0, array(element.clone(), count))],
            );
            let value = first(Convention::Aapcs64, &layout).unwrap();
            let pieces = (0..count)
                .map(|n| (n * element.size, element.size, Simd))
                .collect();
            assert_eq!(class(&value), Class::Registers(pieces));
        }
    }
}

#[test]
fn aapcs_overaligned_float_aggregates_with_tail_padding_are_not_hfas() {
    for fields in [
        vec![
            field(0, float(Precision::Single)),
            field(4, float(Precision::Single)),
        ],
        vec![field(0, array(float(Precision::Single), 3))],
    ] {
        let value = first(Convention::Aapcs64, &structure(16, 16, fields)).unwrap();
        assert_eq!(value.alignment, 16);
        assert_eq!(
            class(&value),
            Class::Registers(vec![(0, 8, Integer), (8, 8, Integer)])
        );
    }
}

#[test]
fn aapcs_natural_alignment_follows_nested_members_and_elements() {
    let second = |layout: &TypeLayout| {
        let signature = abi(Convention::Aapcs64)
            .place(&[integer(8), layout.clone()], None, None)
            .unwrap();
        let Passing::Direct(pieces) = &signature.arguments[1].passing else {
            panic!("passed by reference");
        };
        pieces[0].location
    };
    let mut layout = structure(16, 16, vec![field(0, array(integer(8), 2))]);
    assert_eq!(second(&layout), AbiLocation::Register(1));
    assert_eq!(second(&array(layout.clone(), 1)), AbiLocation::Register(2));
    layout.kind = LayoutKind::Union(vec![field(0, layout.clone())]);
    assert_eq!(second(&layout), AbiLocation::Register(2));
    assert_eq!(second(&array(layout, 1)), AbiLocation::Register(2));
}

#[test]
fn values_travel_as_each_abi_classifies_them() {
    use Convention::{Aapcs64, SysV, Win64};
    let bytes = |size| structure(size, 1, vec![field(0, array(integer(1), size))]);
    let words = |count| structure(8 * count, 8, vec![field(0, array(integer(8), count))]);
    let double = || float(Precision::Double);
    let pair = structure(16, 8, vec![field(0, double()), field(8, double())]);
    let mut mixed_union = structure(8, 8, vec![]);
    mixed_union.kind =
        LayoutKind::Union(vec![field(0, double()), field(0, float(Precision::Single))]);
    let registers = |pieces: &[(u64, u64, crate::types::RegisterClass)]| {
        Class::Registers(
            pieces
                .iter()
                .map(|&(offset, bytes, class)| (offset, bytes, class))
                .collect(),
        )
    };
    let integer_bytes = |size| registers(&[(0, size, Integer)]);
    for (row, convention, layout, expected) in [
        (
            "sysv, an unaligned member",
            SysV,
            structure(9, 1, vec![field(0, integer(1)), field(1, integer(8))]),
            Class::Memory,
        ),
        (
            "sysv, a short final eightbyte",
            SysV,
            bytes(9),
            registers(&[(0, 8, Integer), (8, 1, Integer)]),
        ),
        ("sysv, three words", SysV, words(3), Class::Memory),
        ("aapcs64, three words", Aapcs64, words(3), Class::Indirect),
        (
            "aapcs64, two words",
            Aapcs64,
            words(2),
            registers(&[(0, 8, Integer), (8, 8, Integer)]),
        ),
        (
            "aapcs64, a nested homogeneous aggregate",
            Aapcs64,
            structure(24, 8, vec![field(0, pair), field(16, double())]),
            registers(&[(0, 8, Simd), (8, 8, Simd), (16, 8, Simd)]),
        ),
        (
            "aapcs64, a union of different floats",
            Aapcs64,
            mixed_union,
            integer_bytes(8),
        ),
        (
            "aapcs64, five floats",
            Aapcs64,
            structure(20, 4, vec![field(0, array(float(Precision::Single), 5))]),
            Class::Indirect,
        ),
        ("win64, three words", Win64, words(3), Class::Indirect),
        ("win64, 1 byte", Win64, bytes(1), integer_bytes(1)),
        ("win64, 2 bytes", Win64, bytes(2), integer_bytes(2)),
        ("win64, 3 bytes", Win64, bytes(3), Class::Indirect),
        ("win64, 4 bytes", Win64, bytes(4), integer_bytes(4)),
        ("win64, 5 bytes", Win64, bytes(5), Class::Indirect),
        ("win64, 8 bytes", Win64, bytes(8), integer_bytes(8)),
        ("win64, 16 bytes", Win64, bytes(16), Class::Indirect),
        (
            "win64, a float",
            Win64,
            float(Precision::Single),
            registers(&[(0, 4, Simd)]),
        ),
        (
            "win64, a structure holding a float",
            Win64,
            structure(4, 4, vec![field(0, float(Precision::Single))]),
            integer_bytes(4),
        ),
    ] {
        assert_eq!(
            class(&first(convention, &layout).unwrap()),
            expected,
            "{row}"
        );
    }
}

/// RISC-V flattens one or two scalars, 64-bit PowerPC takes up to eight
/// equal floats, and 64-bit MIPS passes each double of a structure and
/// returns one or two floats in float registers; anything else of up to 16
/// bytes goes in integer registers.
#[test]
fn risc_v_powerpc_and_mips_structures_take_float_registers_by_their_own_rules() {
    use Convention::{Elfv2, Lp64, N64};
    let single = || float(Precision::Single);
    let double = || float(Precision::Double);
    let two = |first: TypeLayout, second: TypeLayout| {
        let at = second.size.max(first.size);
        structure(2 * at, at, vec![field(0, first), field(at, second)])
    };
    let floats = |count| structure(4 * count, 4, vec![field(0, array(single(), count))]);
    let registers = |pieces: &[(u64, u64, RegisterClass)]| Class::Registers(pieces.to_vec());
    let words = || registers(&[(0, 8, Integer), (8, 8, Integer)]);
    let word = || registers(&[(0, 8, Integer)]);
    let mixed = || registers(&[(0, 8, Integer), (8, 8, Simd)]);
    let union = TypeLayout {
        kind: LayoutKind::Union(vec![field(0, double()), field(0, integer(8))]),
        ..structure(8, 8, vec![])
    };
    let large = || structure(24, 8, vec![field(0, array(integer(8), 3))]);
    let three = || registers(&[(0, 8, Integer), (8, 8, Integer), (16, 8, Integer)]);
    let rows = [
        (
            "two words",
            Lp64,
            two(integer(8), integer(8)),
            words(),
            words(),
        ),
        (
            "a word and a double",
            Lp64,
            two(integer(8), double()),
            mixed(),
            mixed(),
        ),
        (
            "a byte and a float",
            Lp64,
            two(integer(1), single()),
            registers(&[(0, 1, Integer), (4, 4, Simd)]),
            registers(&[(0, 1, Integer), (4, 4, Simd)]),
        ),
        (
            "two floats",
            Lp64,
            floats(2),
            registers(&[(0, 4, Simd), (4, 4, Simd)]),
            registers(&[(0, 4, Simd), (4, 4, Simd)]),
        ),
        (
            "three floats",
            Lp64,
            floats(3),
            registers(&[(0, 8, Integer), (8, 4, Integer)]),
            registers(&[(0, 8, Integer), (8, 4, Integer)]),
        ),
        ("a union", Lp64, union.clone(), word(), word()),
        (
            "three words",
            Lp64,
            large(),
            Class::Indirect,
            Class::Indirect,
        ),
        (
            "two words",
            Elfv2,
            two(integer(8), integer(8)),
            words(),
            words(),
        ),
        (
            "a word and a double",
            Elfv2,
            two(integer(8), double()),
            words(),
            words(),
        ),
        (
            "three floats",
            Elfv2,
            floats(3),
            registers(&[(0, 4, Simd), (4, 4, Simd), (8, 4, Simd)]),
            registers(&[(0, 4, Simd), (4, 4, Simd), (8, 4, Simd)]),
        ),
        ("three words", Elfv2, large(), three(), Class::Indirect),
        (
            "two words",
            N64,
            two(integer(8), integer(8)),
            words(),
            words(),
        ),
        (
            "a word and a double",
            N64,
            two(integer(8), double()),
            mixed(),
            words(),
        ),
        (
            "two doubles",
            N64,
            two(double(), double()),
            registers(&[(0, 8, Simd), (8, 8, Simd)]),
            registers(&[(0, 8, Simd), (8, 8, Simd)]),
        ),
        ("an array of two floats", N64, floats(2), word(), word()),
        ("a union", N64, union, word(), word()),
        ("three words", N64, large(), three(), Class::Indirect),
    ];
    for (row, convention, layout, passed, returned) in rows {
        let signature = abi(convention)
            .place(std::slice::from_ref(&layout), None, Some(&layout))
            .unwrap();
        assert_eq!(
            class(&signature.arguments[0]),
            passed,
            "{convention:?}, {row}"
        );
        assert_eq!(
            class(&signature.result.unwrap()),
            returned,
            "{convention:?}, {row}"
        );
    }
}

#[test]
fn defined_bits_exclude_padding_and_unused_bitfield_storage() {
    let padded = structure(8, 4, vec![field(0, integer(1)), field(4, integer(2))]);
    assert_eq!(
        first(Convention::SysV, &padded).unwrap().defined_bits,
        vec![(0, 8), (32, 16)]
    );
    let flags = structure(
        4,
        4,
        vec![
            LayoutField {
                bit_offset: 0,
                bit_size: Some(1),
                defined: true,
                layout: integer(4),
            },
            LayoutField {
                bit_offset: 1,
                bit_size: Some(3),
                defined: false,
                layout: integer(4),
            },
            LayoutField {
                bit_offset: 4,
                bit_size: Some(4),
                defined: true,
                layout: integer(4),
            },
        ],
    );
    let value = first(Convention::SysV, &flags).unwrap();
    assert_eq!(value.defined_bits, vec![(0, 1), (4, 4)]);
    assert_eq!(class(&value), Class::Registers(vec![(0, 4, Integer)]));
}

#[test]
fn unresolved_and_nontrivial_layouts_are_rejected() {
    for convention in [Convention::SysV, Convention::Aapcs64, Convention::Win64] {
        let mut unresolved = integer(8);
        unresolved.alignment = None;
        assert_eq!(
            first(convention, &unresolved).unwrap_err(),
            AbiIssue::UnknownLayout
        );
        let mut layout = structure(8, 8, vec![field(0, integer(8))]);
        layout.trivial = false;
        assert_eq!(
            first(convention, &layout).unwrap_err(),
            AbiIssue::NonTrivial
        );
        layout.trivial = true;
        layout.kind = LayoutKind::Float(Precision::Single);
        assert_eq!(
            first(convention, &layout).unwrap_err(),
            AbiIssue::UnsupportedType
        );
        let malformed = structure(4, 4, vec![field(0, integer(8))]);
        assert!(first(convention, &malformed).is_err());
        let mut invalid_alignment = integer(8);
        invalid_alignment.alignment = Some(1 << 63);
        let malformed = structure(8, 8, vec![field(0, invalid_alignment)]);
        assert_eq!(
            first(convention, &malformed).unwrap_err(),
            AbiIssue::UnknownLayout
        );
    }
}

#[test]
fn declaration_compatibility_checks_size_and_register_classes() {
    let original = structure(8, 8, vec![field(0, float(Precision::Double))]);
    let opaque = structure(8, 8, vec![field(0, array(integer(1), 8))]);
    assert_eq!(
        compatible(abi(Convention::SysV), &original, &opaque),
        Err(AbiIssue::IncompatibleDefinition)
    );
    let padded = structure(8, 8, vec![field(0, integer(4))]);
    let storage = structure(8, 8, vec![field(0, integer(8))]);
    assert_eq!(compatible(abi(Convention::SysV), &padded, &storage), Ok(()));
    let mut different_alignment = storage.clone();
    different_alignment.alignment = Some(4);
    assert_eq!(
        compatible(abi(Convention::SysV), &storage, &different_alignment),
        Ok(())
    );
    let larger = structure(16, 8, vec![field(0, array(integer(8), 2))]);
    assert_eq!(
        compatible(abi(Convention::SysV), &storage, &larger),
        Err(AbiIssue::IncompatibleDefinition)
    );
}

#[test]
fn boolean_layout_defines_only_its_value_bit() {
    let layout = TypeLayout {
        size: 1,
        alignment: Some(1),
        kind: LayoutKind::Boolean,
        trivial: true,
    };
    for convention in [Convention::SysV, Convention::Aapcs64, Convention::Win64] {
        let value = first(convention, &layout).unwrap();
        assert_eq!(value.defined_bits, vec![(0, 1)]);
        assert_eq!(class(&value), Class::Registers(vec![(0, 1, Integer)]));
        let mut malformed = layout.clone();
        malformed.size = 2;
        assert_eq!(
            first(convention, &malformed),
            Err(AbiIssue::UnsupportedType)
        );
    }
}

#[test]
fn declaration_compatibility_preserves_every_defined_bit() {
    let boolean = TypeLayout {
        size: 1,
        alignment: Some(1),
        kind: LayoutKind::Boolean,
        trivial: true,
    };
    let original = TypeLayout {
        size: 4,
        alignment: Some(4),
        kind: LayoutKind::Union(vec![
            LayoutField {
                bit_offset: 0,
                bit_size: Some(3),
                defined: true,
                layout: integer(4),
            },
            field(0, boolean.clone()),
        ]),
        trivial: true,
    };
    let generated = TypeLayout {
        kind: LayoutKind::Union(vec![field(0, boolean)]),
        ..original
    };
    for convention in [Convention::SysV, Convention::Aapcs64, Convention::Win64] {
        assert_eq!(
            compatible(abi(convention), &original, &generated),
            Err(AbiIssue::IncompatibleDefinition)
        );
        assert_eq!(compatible(abi(convention), &generated, &original), Ok(()));
        let complete = structure(4, 1, vec![field(0, array(integer(1), 4))]);
        let gaps = structure(4, 1, vec![field(0, integer(1)), field(2, integer(1))]);
        assert_eq!(
            compatible(abi(convention), &complete, &gaps),
            Err(AbiIssue::IncompatibleDefinition)
        );
        assert_eq!(compatible(abi(convention), &gaps, &complete), Ok(()));
    }
}

#[test]
fn unknown_point_alignment_preserves_equivalent_classification() {
    let generated = structure(8, 4, vec![field(0, integer(4)), field(4, integer(4))]);
    let mut original = generated.clone();
    original.alignment = None;
    let mut alignments = alternatives(&original)
        .unwrap()
        .iter()
        .map(|layout| layout.alignment.unwrap())
        .collect::<Vec<_>>();
    alignments.sort_unstable();
    assert_eq!(alignments, vec![1, 2, 4, 8]);
    assert_eq!(canonical(&original).unwrap(), generated);
    assert_eq!(
        compatible(abi(Convention::SysV), &original, &generated),
        Ok(())
    );
}

#[test]
fn unknown_alignment_keeps_overaligned_candidates_and_explicit_values() {
    let mut original = structure(16, 1, vec![field(0, array(integer(1), 16))]);
    original.alignment = None;
    let mut alignments = alternatives(&original)
        .unwrap()
        .iter()
        .map(|layout| layout.alignment.unwrap())
        .collect::<Vec<_>>();
    alignments.sort_unstable();
    assert_eq!(alignments, vec![1, 2, 4, 8, 16]);
    assert_eq!(canonical(&original).unwrap().alignment, Some(1));
    original.alignment = Some(16);
    assert_eq!(alternatives(&original).unwrap(), vec![original.clone()]);
    assert_eq!(canonical(&original).unwrap(), original);
    assert_eq!(
        compatible(abi(Convention::SysV), &original, &original),
        Ok(())
    );
    let mut scalar = integer(8);
    scalar.alignment = None;
    assert_eq!(alternatives(&scalar), Err(AbiIssue::UnknownLayout));
    assert_eq!(canonical(&scalar), Err(AbiIssue::UnknownLayout));
}

#[test]
fn unknown_nested_struct_and_array_alignments_form_all_combinations() {
    let mut element = structure(8, 4, vec![field(0, integer(4)), field(4, integer(4))]);
    element.alignment = None;
    let mut elements = array(element, 2);
    elements.alignment = None;
    let mut original = structure(16, 4, vec![field(0, elements)]);
    original.alignment = None;
    let choices = alternatives(&original).unwrap();
    assert_eq!(choices.len(), 100);
    let mut combinations = choices
        .iter()
        .map(|layout| {
            let LayoutKind::Struct(fields) = &layout.kind else {
                panic!("expected structure")
            };
            let LayoutKind::Array { element, .. } = &fields[0].layout.kind else {
                panic!("expected array")
            };
            (
                layout.alignment.unwrap(),
                fields[0].layout.alignment.unwrap(),
                element.alignment.unwrap(),
            )
        })
        .collect::<Vec<_>>();
    combinations.sort_unstable();
    combinations.dedup();
    assert_eq!(combinations.len(), 100);
    assert!(combinations.contains(&(16, 16, 8)));
    assert!(combinations.contains(&(1, 1, 1)));
}

#[test]
fn unknown_nested_alignment_cannot_hide_a_sysv_memory_class() {
    let inner = structure(8, 4, vec![field(0, integer(4)), field(4, integer(4))]);
    let generated = structure(
        16,
        4,
        vec![field(0, integer(4)), field(4, inner), field(12, integer(4))],
    );
    let mut original = generated.clone();
    let LayoutKind::Struct(fields) = &mut original.kind else {
        panic!("expected structure")
    };
    fields[1].layout.alignment = None;
    let classes = alternatives(&original)
        .unwrap()
        .iter()
        .map(|layout| class(&first(Convention::SysV, layout).unwrap()))
        .collect::<Vec<_>>();
    assert!(classes.contains(&Class::Memory));
    assert!(classes.contains(&Class::Registers(vec![(0, 8, Integer), (8, 8, Integer)])));
    let compare = |original: &TypeLayout| compatible(abi(Convention::SysV), original, &generated);
    // One left out is that of the members, where it explains the size.
    assert_eq!(compare(&original), Ok(()));
    let refused = Err(AbiIssue::IncompatibleDefinition);
    let mut stated = original.clone();
    let mut padded = original;
    for (layout, alignment, members) in [(&mut stated, Some(8), 2), (&mut padded, None, 1)] {
        let LayoutKind::Struct(fields) = &mut layout.kind else {
            panic!("expected structure")
        };
        let inner = &mut fields[1].layout;
        inner.alignment = alignment;
        let LayoutKind::Struct(fields) = &mut inner.kind else {
            panic!("expected structure")
        };
        fields.truncate(members);
    }
    assert_eq!(compare(&stated), refused);
    assert_eq!(compare(&padded), refused);
}

#[test]
fn alignment_alternatives_are_bounded_without_silent_truncation() {
    let mut layout = integer(8);
    for _ in 0..4 {
        layout = structure(8, 8, vec![field(0, layout)]);
        layout.alignment = None;
    }
    assert_eq!(alternatives(&layout).unwrap().len(), 256);
    let mut excessive = structure(8, 8, vec![field(0, layout)]);
    excessive.alignment = None;
    assert_eq!(alternatives(&excessive), Err(AbiIssue::UnknownLayout));
}

/// A packed structure among the members of a union leaves the alignment of the union to
/// the others.
#[test]
fn packed_structures_are_placed() {
    let open = |size, fields| TypeLayout {
        alignment: None,
        ..structure(size, 1, fields)
    };
    let head = open(3, vec![field(0, integer(2)), field(2, integer(1))]);
    let late = open(5, vec![field(0, integer(1)), field(1, integer(4))]);
    let when = TypeLayout {
        size: 8,
        alignment: None,
        kind: LayoutKind::Union(vec![field(0, integer(8)), field(0, late.clone())]),
        trivial: true,
    };
    let whole = open(8, vec![field(0, integer(1)), field(1, integer(4))]);
    assert_eq!(canonical(&head).unwrap().alignment, Some(1));
    assert_eq!(canonical(&whole).unwrap().alignment, Some(1));
    assert_eq!(candidates(&late).unwrap(), [canonical(&late).unwrap()]);
    assert_eq!(candidates(&when).unwrap(), [canonical(&when).unwrap()]);
    let word = |offset, bytes| (offset, bytes, Integer);
    for (convention, layout, expected) in [
        (
            Convention::Aapcs32,
            &head,
            Class::Registers(vec![word(0, 3)]),
        ),
        (
            Convention::Aapcs32,
            &late,
            Class::Registers(vec![word(0, 4), word(4, 1)]),
        ),
        (Convention::SysV, &head, Class::Registers(vec![word(0, 3)])),
        (Convention::SysV, &late, Class::Memory),
        (Convention::Win64, &head, Class::Indirect),
    ] {
        assert_eq!(class(&first(convention, layout).unwrap()), expected);
    }
    let placed = abi(Convention::Aapcs32).place(&[integer(4), when], None, None);
    let Passing::Direct(pieces) = &placed.unwrap().arguments[1].passing else {
        panic!("expected registers")
    };
    let registers = Convention::Aapcs32.arguments();
    let locations: Vec<_> = pieces.iter().map(|piece| piece.location).collect();
    assert_eq!(
        locations,
        [registers[2], registers[3]].map(AbiLocation::Register)
    );
}
