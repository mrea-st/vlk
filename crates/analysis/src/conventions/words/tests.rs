use super::*;

fn named(isa: Isa, abi: FloatAbi, params: &[CType]) -> Vec<String> {
    named_under(isa, Convention::of(isa, Format::Elf, false), abi, params)
}

fn named_under(isa: Isa, convention: Convention, abi: FloatAbi, params: &[CType]) -> Vec<String> {
    locations(isa, convention, abi, params, None)
        .expect("scalar parameters have places")
        .into_iter()
        .map(|(location, pair)| match location {
            Location::Register(register) => format!("r{register}"),
            Location::Stack(offset) => format!("sp+{offset}"),
            Location::Split(register, offset) => format!("r{register}:sp+{offset}"),
            Location::Float(first) if pair => format!("d{}", first / 2),
            Location::Float(first) => format!("s{first}"),
            Location::Whole(register) => format!("f{}", 2 * (register - 34)),
        })
        .collect()
}

fn places(isa: Isa, words_before: usize) -> Vec<String> {
    let mut params = vec![CType::U32; words_before];
    params.extend([CType::U64, CType::U32]);
    named(isa, FloatAbi::Double, &params).split_off(words_before)
}

fn arm(params: &str) -> Vec<String> {
    named(Isa::Arm32, FloatAbi::Double, &types(params))
}

fn o32(params: &str) -> Vec<String> {
    named(Isa::Mips32, FloatAbi::Double, &types(params))
}

fn types(params: &str) -> Vec<CType> {
    params
        .chars()
        .map(|kind| match kind {
            'f' => CType::Named("float".to_owned()),
            'd' => CType::Named("double".to_owned()),
            'l' => CType::U64,
            _ => CType::I32,
        })
        .collect()
}

/// The examples of the MIPS supplement to the System V ABI, table 3-19.
#[test]
fn o32_passes_two_leading_floats_in_float_registers() {
    assert_eq!(o32("dd"), ["f12", "f14"]);
    assert_eq!(o32("fd"), ["f12", "f14"]);
    assert_eq!(o32("df"), ["f12", "f14"]);
    assert_eq!(o32("iiii"), ["r2", "r3", "r4", "r5"]);
    assert_eq!(o32("diii"), ["f12", "r4", "r5", "sp+16"]);
    assert_eq!(o32("dii"), ["f12", "r4", "r5"]);
    assert_eq!(o32("fii"), ["f12", "r3", "r4"]);
    assert_eq!(o32("iiid"), ["r2", "r3", "r4", "sp+16"]);
    assert_eq!(o32("iiif"), ["r2", "r3", "r4", "r5"]);
    assert_eq!(o32("iid"), ["r2", "r3", "r4"]);
    assert_eq!(o32("idii"), ["r2", "r4", "sp+16", "sp+20"]);
    assert_eq!(o32("ff"), ["f12", "f14"]);
    assert_eq!(o32("fi"), ["f12", "r3"]);
    assert_eq!(o32("fff"), ["f12", "f14", "r4"]);
    assert_eq!(o32("ddf"), ["f12", "f14", "sp+16"]);
    assert_eq!(o32("idif"), ["r2", "r4", "sp+16", "sp+20"]);
}

#[test]
fn a_float_fills_a_single_register_a_double_skipped() {
    assert_eq!(arm("fdfi"), ["s0", "d1", "s1", "r0"]);
    assert_eq!(arm("fdffd"), ["s0", "d1", "s1", "s4", "d3"]);
    assert_eq!(arm("dfdf"), ["d0", "s2", "d2", "s3"]);
    assert_eq!(arm("ffdf"), ["s0", "s1", "d1", "s4"]);
}

#[test]
fn once_a_float_argument_is_on_the_stack_every_later_one_is() {
    let mut params = "f".to_owned();
    params.push_str(&"d".repeat(8));
    params.push('f');
    // The ninth argument finds no free pair; s1 stays free but unused.
    assert_eq!(
        arm(&params),
        [
            "s0", "d1", "d2", "d3", "d4", "d5", "d6", "d7", "sp+0", "sp+8"
        ]
    );
    let sixteen = "f".repeat(17);
    assert_eq!(arm(&sixteen)[15..], ["s15", "sp+0"]);
}

#[test]
fn core_and_float_arguments_take_registers_apart_and_share_the_stack() {
    // Integers keep r0 to r3 whatever the floats take, and a float on the
    // stack moves the next integer past it there.
    assert_eq!(arm("idfi"), ["r0", "d0", "s2", "r1"]);
    let mut params = "iiiii".to_owned();
    params.push_str(&"d".repeat(9));
    params.push('i');
    let places = arm(&params);
    assert_eq!(places[..5], ["r0", "r1", "r2", "r3", "sp+0"]);
    assert_eq!(places[13..], ["sp+8", "sp+16"]);
    assert_eq!(arm("ilii"), ["r0", "r2", "sp+0", "sp+4"]);
    assert_eq!(arm("iiil"), ["r0", "r1", "r2", "sp+0"]);
}

#[test]
fn soft_float_arguments_take_core_registers() {
    let params = [
        CType::Named("float".to_owned()),
        CType::Named("double".to_owned()),
        CType::Named("float".to_owned()),
    ];
    assert_eq!(
        named(Isa::Arm32, FloatAbi::Soft, &params),
        ["r0", "r2", "sp+0"]
    );
}

fn composite(
    size: u64,
    alignment: u64,
    homogeneous: Option<(Precision, u8)>,
) -> vlk_types::types::abi::TypeLayout {
    use vlk_types::types::abi::{LayoutField, LayoutKind, TypeLayout};
    let scalar = |size, kind| TypeLayout {
        size,
        alignment: Some(size),
        kind,
        trivial: true,
    };
    let element = match homogeneous {
        Some((precision, count)) => scalar(size / u64::from(count), LayoutKind::Float(precision)),
        None => scalar(alignment, LayoutKind::Integer),
    };
    TypeLayout {
        size,
        alignment: Some(alignment),
        kind: LayoutKind::Struct(vec![LayoutField {
            bit_offset: 0,
            bit_size: None,
            defined: true,
            layout: TypeLayout {
                size,
                alignment: element.alignment,
                kind: LayoutKind::Array {
                    count: size / element.size,
                    element: Box::new(element),
                },
                trivial: true,
            },
        }]),
        trivial: true,
    }
}

/// The places of each argument's words, joined; `w` is an integer word,
/// `f` and `d` scalar floats and doubles, and `s` a composite.
fn composites(
    abi: FloatAbi,
    hidden: bool,
    kinds: &str,
    values: &[vlk_types::types::abi::TypeLayout],
) -> Vec<String> {
    let float = CType::Named("float".to_owned());
    let double = CType::Named("double".to_owned());
    let mut values = values.iter();
    let arguments: Vec<_> = kinds
        .chars()
        .map(|kind| match kind {
            'f' => scalar_layout(&float, 4).unwrap(),
            'd' => scalar_layout(&double, 4).unwrap(),
            's' => values.next().expect("a composite").clone(),
            _ => scalar_layout(&CType::I32, 4).unwrap(),
        })
        .collect();
    let large = composite(8, 4, None);
    let word = |at: Word| match at {
        Word::Core(register) | Word::Whole(register) => format!("r{register}"),
        Word::Single(number) => format!("s{number}"),
        Word::Double(number) => format!("d{number}"),
        Word::Stack(offset) => format!("sp+{offset}"),
    };
    Abi {
        floats: abi,
        ..Abi::new(Convention::Aapcs32, Format::Elf)
    }
    .place(&arguments, None, hidden.then_some(&large))
    .expect("arguments have places")
    .arguments
    .iter()
    .map(|value| Placed::of(Convention::Aapcs32, value).expect("words"))
    .map(|placed| match placed {
        Placed::Address(_) => panic!("the standard passes no address"),
        Placed::Composite(pieces) => pieces
            .iter()
            .map(|piece| word(piece.at))
            .collect::<Vec<_>>()
            .join(","),
        Placed::Scalar(location, pair) => match location {
            Location::Register(register) if pair => {
                format!("r{register},r{}", register + 1)
            }
            Location::Register(register) => format!("r{register}"),
            Location::Stack(offset) => format!("sp+{offset}"),
            Location::Split(register, offset) => format!("r{register},sp+{offset}"),
            Location::Float(first) if pair => format!("d{}", first / 2),
            Location::Float(first) => format!("s{first}"),
            Location::Whole(_) => unreachable!("ARM has no such place"),
        },
    })
    .collect()
}

#[test]
fn composites_take_core_words_in_order_and_split_onto_the_stack() {
    use vlk_base::target::FloatAbi::{Double, Soft};
    for abi in [Soft, Double] {
        let pair = composite(8, 4, None);
        assert_eq!(
            composites(abi, false, "si", std::slice::from_ref(&pair)),
            ["r0,r1", "r2"]
        );
        // An argument aligned to eight starts at an even register.
        let wide = composite(16, 8, None);
        assert_eq!(
            composites(abi, false, "is", std::slice::from_ref(&wide)),
            ["r0", "r2,r3,sp+0,sp+4"]
        );
        // The rest of a composite past r3 continues on the stack.
        let triple = composite(12, 4, None);
        assert_eq!(
            composites(abi, false, "iiisi", std::slice::from_ref(&triple)),
            ["r0", "r1", "r2", "r3,sp+0,sp+4", "sp+8"]
        );
        // The address of a result in memory takes r0.
        assert_eq!(
            composites(abi, true, "s", std::slice::from_ref(&triple)),
            ["r1,r2,r3"]
        );
        // Small composites take a word each, padding included.
        let three = composite(3, 1, None);
        assert_eq!(
            composites(abi, false, "ss", &[three.clone(), three]),
            ["r0", "r1"]
        );
    }
}

#[test]
fn a_composite_is_not_split_once_an_argument_is_on_the_stack() {
    use vlk_base::target::FloatAbi::Double;
    let kinds = format!("iii{}si", "f".repeat(17));
    let places = composites(Double, false, &kinds, &[composite(8, 4, None)]);
    // r3 stays free, but no later argument takes it.
    assert_eq!(places[19..], ["sp+0", "sp+4,sp+8", "sp+12"]);
}

#[test]
fn homogeneous_float_aggregates_take_consecutive_vfp_registers() {
    use vlk_base::target::FloatAbi::{Double, Soft};
    let v2 = composite(8, 4, Some((Precision::Single, 2)));
    let d3 = composite(24, 8, Some((Precision::Double, 3)));
    assert_eq!(
        composites(Double, false, "ss", &[v2.clone(), d3.clone()]),
        ["s0,s1", "d1,d2,d3"]
    );
    // A float back-fills the single a double's alignment skipped; an
    // aggregate needs its registers in one run.
    assert_eq!(
        composites(Double, false, "fdsf", std::slice::from_ref(&v2)),
        ["s0", "d1", "s4,s5", "s1"]
    );
    // One that does not fit goes on the stack, and so does every float
    // after it, though registers remain.
    assert_eq!(
        composites(Double, false, "sssf", &[d3.clone(), d3.clone(), d3]),
        [
            "d0,d1,d2",
            "d3,d4,d5",
            "sp+0,sp+4,sp+8,sp+12,sp+16,sp+20",
            "sp+24"
        ]
    );
    // Without float registers they are words like any other composite.
    assert_eq!(
        composites(Soft, false, "fs", std::slice::from_ref(&v2)),
        ["r0", "r1,r2"]
    );
}

#[test]
fn composite_results_come_back_in_r0_vfp_registers_or_memory() {
    use vlk_base::target::FloatAbi::{Double, Soft};
    let place = |floats, value: vlk_types::types::abi::TypeLayout| {
        let abi = Abi {
            floats,
            ..Abi::new(Convention::Aapcs32, Format::Elf)
        };
        let result = abi.place(&[], None, Some(&value)).unwrap().result?;
        match Placed::of(Convention::Aapcs32, &result)? {
            Placed::Composite(pieces) => Some(
                pieces
                    .iter()
                    .map(|piece| (piece.offset, piece.bytes, piece.at))
                    .collect::<Vec<_>>(),
            ),
            Placed::Address(_) => None,
            Placed::Scalar(..) => panic!("a scalar"),
        }
    };
    for abi in [Soft, Double] {
        assert_eq!(
            place(abi, composite(3, 1, None)),
            Some(vec![(0, 3, Word::Core(0))])
        );
        assert_eq!(place(abi, composite(8, 4, None)), None);
    }
    let v4 = composite(16, 4, Some((Precision::Single, 4)));
    assert_eq!(
        place(Double, v4.clone()),
        Some((0..4).map(|n| (n * 4, 4, Word::Single(n as u8))).collect())
    );
    assert_eq!(place(Soft, v4), None);
    let d2 = composite(16, 8, Some((Precision::Double, 2)));
    assert_eq!(
        place(Double, d2),
        Some(vec![(0, 8, Word::Double(0)), (8, 8, Word::Double(1))])
    );
}

/// Words fill ecx and edx, or ecx alone, before anything is on the stack.
#[test]
fn i386_registers_hold_words_and_a_pair_is_on_the_stack() {
    let soft = FloatAbi::Soft;
    let (word, wide) = (CType::I32, CType::I64);
    let placed = |convention, params: &[CType]| named_under(Isa::I386, convention, soft, params);
    let params = [wide.clone(), word.clone()];
    assert_eq!(placed(Convention::Stdcall, &params), ["sp+4", "sp+12"]);
    let params = [word.clone(), word.clone(), wide.clone(), word.clone()];
    assert_eq!(
        placed(Convention::Fastcall, &params),
        ["r1", "r2", "sp+4", "sp+12"]
    );
    assert_eq!(
        placed(Convention::Thiscall, &params),
        ["r1", "sp+4", "sp+8", "sp+16"]
    );
    for convention in [Convention::Fastcall, Convention::Thiscall] {
        let params = [wide.clone(), word.clone()];
        let places = |removed| locations(Isa::I386, convention, soft, &params, removed);
        let pair = (Location::Stack(4), true);
        assert!(places(None).is_none());
        assert!(places(Some(4)).is_none());
        assert!(places(Some(8)) == Some(vec![pair, (Location::Register(1), false)]));
        assert!(places(Some(12)) == Some(vec![pair, (Location::Stack(12), false)]));
        assert_eq!(
            placed(convention, &[wide.clone(), wide.clone()]),
            ["sp+4", "sp+12"]
        );
    }
}

/// Once a value does not fit in the registers left, all that follow it
/// are on the stack too.
#[test]
fn a_local_i386_function_takes_words_and_pairs_in_three_registers() {
    let soft = FloatAbi::Soft;
    let (word, wide) = (CType::I32, CType::I64);
    let placed = |params: &[CType]| named_under(Isa::I386, Convention::Regparm, soft, params);
    let params = [wide.clone(), word.clone(), word.clone()];
    assert_eq!(placed(&params), ["r0", "r1", "sp+4"]);
    let params = [word.clone(), wide.clone(), word.clone()];
    assert_eq!(placed(&params), ["r0", "r2", "sp+4"]);
    let params = [word.clone(), word.clone(), wide, word];
    assert_eq!(placed(&params), ["r0", "r2", "sp+4", "sp+12"]);
}

#[test]
fn a_risc_v_pair_starting_in_the_last_register_ends_on_the_stack() {
    assert_eq!(places(Isa::RiscV32, 6), ["r6", "sp+0"]);
    assert_eq!(places(Isa::RiscV32, 7), ["r7:sp+0", "sp+4"]);
    assert_eq!(places(Isa::RiscV32, 8), ["sp+0", "sp+8"]);
    assert_eq!(places(Isa::RiscV32, 9), ["sp+8", "sp+16"]);
    // An aligned pair skips the last register instead.
    assert_eq!(places(Isa::Arm32, 3), ["sp+0", "sp+8"]);
}
