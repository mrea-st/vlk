use super::*;

/// What s0 to s7 hold after writes of the singles in `writes`, one
/// write each, and reads of those in `reads`.
fn after(writes: &[u16], reads: u16) -> Results {
    let mut results = Results::returned(None, 0);
    for written in writes {
        results.write(*written);
    }
    results.read((reads, 0));
    results
}

#[test]
fn writing_s0_alone_or_d0_whole_leaves_a_single_or_a_double() {
    let single = after(&[1], 0);
    assert_eq!(
        float_result(&[single], (0, 0)),
        Some((Precision::Single, 1))
    );
    let double = after(&[3], 0);
    assert_eq!(
        float_result(&[double], (0, 0)),
        Some((Precision::Double, 1))
    );
    // s1 written alone after d0 leaves no double there.
    assert_eq!(
        float_result(&[after(&[3, 2], 0)], (0, 0)),
        Some((Precision::Single, 2))
    );
    // r0 written after s0 is the result.
    let mut core = single;
    core.core = true;
    assert_eq!(float_result(&[core], (0, 0)), None);
}

#[test]
fn a_float_read_after_it_was_written_needs_a_caller_reading_it() {
    // A float the function stores is no result of it.
    let stored = after(&[1], 1);
    assert_eq!(float_result(&[stored], (0, 0)), None);
    assert_eq!(
        float_result(&[stored], (1, 0)),
        Some((Precision::Single, 1))
    );
    // One return that leaves it unread is enough.
    assert_eq!(
        float_result(&[stored, after(&[1], 0)], (0, 0)),
        Some((Precision::Single, 1))
    );
    // Every return has to leave one.
    assert_eq!(
        float_result(&[after(&[1], 0), Results::returned(None, 0)], (1, 0)),
        None
    );
    // A caller reading a half of d0 alone reads a float.
    assert_eq!(
        float_result(&[after(&[3], 3)], (1, 0)),
        Some((Precision::Single, 1))
    );
    assert_eq!(float_result(&[], (1, 0)), None);
}

#[test]
fn floats_or_doubles_in_a_row_come_back_as_a_homogeneous_aggregate() {
    // s0 and s1 written apart and left unread: two floats.
    assert_eq!(
        float_result(&[after(&[1, 2], 0)], (0, 0)),
        Some((Precision::Single, 2))
    );
    // d0 to d2 written whole: three doubles.
    assert_eq!(
        float_result(&[after(&[3, 0xc, 0x30], 0)], (0, 0)),
        Some((Precision::Double, 3))
    );
    // s0 to s3, of which callers read s3 though the function reads them all.
    let read = after(&[1, 2, 4, 8], 0xf);
    assert_eq!(float_result(&[read], (8, 0)), Some((Precision::Single, 4)));
    // No more than every return writes in a row from s0.
    assert_eq!(
        float_result(&[after(&[1, 4], 0)], (0, 0)),
        Some((Precision::Single, 1))
    );
    // A call's homogeneous result passed on.
    assert_eq!(
        float_result(&[Results::returned(Some(Precision::Double), 4)], (0, 0)),
        Some((Precision::Double, 4))
    );
}

fn evidence() -> Evidence {
    Evidence {
        isa: Isa::I386,
        convention: Convention::Cdecl,
        high_first: false,
        used: 0,
        reads: 0,
        pairs: 0,
        parameter_pairs: 0,
        carry_pairs: 0,
        values: 0,
        numbers: FxHashMap::default(),
        carried: FxHashSet::default(),
        products: FxHashSet::default(),
        bitwise: FxHashMap::default(),
        floats: None,
        stack_floats: std::collections::BTreeMap::new(),
    }
}

fn word(expr: Expr) -> Expr {
    Expr::bin(BinOp::And, expr, Expr::number(0xffff_ffff))
}

fn load(address: Expr) -> Expr {
    Expr::Load {
        addr: Box::new(address),
        width: 4,
        signed: false,
    }
}

/// eax and edx hold the first two argument words, ecx a value of no
/// argument.
fn arguments() -> State {
    let mut state = State::default();
    state.registers.insert(0, Value::input(0));
    state.registers.insert(2, Value::input(1));
    state.registers.insert(1, Value::default());
    state
}

#[test]
fn the_high_word_of_a_widening_product_belongs_to_its_low_word() {
    let mut evidence = evidence();
    let mut state = arguments();
    // The product is computed once into a temporary, as the lifted
    // multiplication does, and each word is taken from it.
    let product = Expr::bin(BinOp::Mul, word(Expr::reg(0, 64)), word(Expr::reg(2, 64)));
    let temporary = 100;
    let value = evidence.eval(&product, &state);
    state.registers.insert(temporary, value);
    let low = evidence.eval(&word(Expr::reg(temporary, 64)), &state);
    let high = evidence.eval(
        &word(Expr::bin(
            BinOp::Shr,
            Expr::reg(temporary, 64),
            Expr::number(32),
        )),
        &state,
    );
    assert!(low.low_of.is_some());
    assert_eq!(high.high_of, low.low_of);
    // Another product is a value of its own.
    let other = evidence.eval(&product, &state);
    assert_ne!(other.low_of, low.low_of);
    // A shift by anything else takes no word of it.
    let shifted = evidence.eval(
        &Expr::bin(BinOp::Shr, Expr::reg(temporary, 64), Expr::number(31)),
        &state,
    );
    assert_eq!(shifted.high_of, None);
}

#[test]
fn words_loaded_four_bytes_apart_through_one_value_are_placed_by_it() {
    let mut evidence = evidence();
    let state = arguments();
    let at = |evidence: &mut Evidence, base: u16, offset: u64| {
        let address = Expr::bin(BinOp::Add, word(Expr::reg(base, 64)), Expr::number(offset));
        evidence.eval(&load(word(address)), &state).place
    };
    let low = evidence.eval(&load(word(Expr::reg(0, 64))), &state).place;
    assert_eq!(low, Some((Base::Word(0), 0)));
    assert_eq!(at(&mut evidence, 0, 4), Some((Base::Word(0), 4)));
    // Through another argument word, another place.
    assert_eq!(at(&mut evidence, 2, 4), Some((Base::Word(1), 4)));
    // Through a value neither an argument word nor computed here, none.
    assert_eq!(at(&mut evidence, 1, 4), None);
    // The mask that keeps a loaded word to 32 bits keeps where it was.
    let masked = evidence.eval(&word(load(Expr::reg(0, 64))), &state);
    assert_eq!(masked.place, low);
    // The argument word the address is made of is used for the word loaded.
    assert_eq!(evidence.used & 1, 1);
    // Anything else computed from it was not loaded there.
    let sum = Expr::bin(BinOp::Add, load(Expr::reg(0, 64)), Expr::number(1));
    assert_eq!(evidence.eval(&sum, &state).place, None);
}

#[test]
fn a_value_merged_from_two_paths_keeps_only_the_ids_both_agree_on() {
    let pair = Value {
        low_of: Some(1),
        high_of: Some(2),
        place: Some((Base::Word(0), 4)),
        ..Value::default()
    };
    assert_eq!(pair.merge(pair).low_of, Some(1));
    assert_eq!(pair.merge(pair).place, Some((Base::Word(0), 4)));
    let other = Value {
        low_of: Some(3),
        high_of: Some(2),
        place: Some((Base::Word(0), 0)),
        ..Value::default()
    };
    let merged = pair.merge(other);
    assert_eq!(merged.low_of, None);
    assert_eq!(merged.high_of, Some(2));
    assert_eq!(merged.place, None);
}

#[test]
fn two_words_of_one_load_are_the_words_after_one_another() {
    let base = || word(Expr::reg(1, 64));
    let at = |offset: u64| {
        word(load(word(Expr::bin(
            BinOp::Add,
            base(),
            Expr::number(offset),
        ))))
    };
    assert!(loaded_pair(&load(base()), &at(4), false));
    assert!(loaded_pair(&at(8), &at(12), false));
    // A big-endian pair has its high word first.
    assert!(loaded_pair(&at(4), &load(base()), true));
    assert!(!loaded_pair(&load(base()), &at(4), true));
    // Words apart, or through other addresses, are not one value.
    assert!(!loaded_pair(&load(base()), &at(8), false));
    let elsewhere = word(load(Expr::bin(
        BinOp::Add,
        word(Expr::reg(2, 64)),
        Expr::number(4),
    )));
    assert!(!loaded_pair(&load(base()), &elsewhere, false));
    // A narrower load is no word of a pair.
    let byte = Expr::Load {
        addr: Box::new(base()),
        width: 1,
        signed: false,
    };
    assert!(!loaded_pair(&byte, &at(4), false));
}

#[test]
fn words_loaded_at_an_index_lie_beside_each_other() {
    // base + (index << 3), computed once for each load.
    let mut evidence = evidence();
    let mut state = State::default();
    state.registers.insert(4, Value::input(0));
    state.registers.insert(5, Value::input(1));
    let register = |index: u16| word(Expr::reg(index, 64));
    let at = |index: u16, shift: u64| {
        word(Expr::bin(
            BinOp::Add,
            register(4),
            Expr::bin(BinOp::Shl, register(index), Expr::number(shift)),
        ))
    };
    let after = |address: Expr| load(word(Expr::bin(BinOp::Add, address, Expr::number(4))));
    let low = evidence.eval(&load(at(5, 3)), &state);
    let high = evidence.eval(&after(at(5, 3)), &state);
    let (first, second) = (low.place.unwrap(), high.place.unwrap());
    assert_eq!(first.0, second.0);
    assert_eq!((first.1, second.1), (0, 4));
    // Another scale, or an index that changed, is another place.
    let scaled = evidence.eval(&after(at(5, 2)), &state);
    assert_ne!(scaled.place.unwrap().0, first.0);
    evidence.assigned(5, &register(4), &mut state);
    let moved = evidence.eval(&after(at(5, 3)), &state);
    assert_ne!(moved.place.unwrap().0, first.0);
}

#[test]
fn a_carry_computed_from_the_operands_belongs_to_their_sum() {
    let mut state = State::default();
    let mut evidence = evidence();
    let (a, b) = (word(Expr::reg(4, 64)), word(Expr::reg(6, 64)));
    evidence.hold(&a, &mut state);
    evidence.hold(&b, &mut state);
    let ones = Expr::number(0xffff_ffff);
    let complement = |value: &Expr| Expr::bin(BinOp::Xor, value.clone(), ones.clone());
    let carried = |cond, lhs: &Expr, rhs: &Expr| {
        Sum::carried_by(&Expr::truth(cond, lhs.clone(), rhs.clone()), &state)
    };
    let of = |op, lhs, rhs| Sum::of(op, lhs, rhs, &state).unwrap();
    let sum = carried(Cond::Hi, &a, &complement(&b)).unwrap();
    assert!(sum.is(&of(BinOp::Add, &a, &b)));
    assert!(sum.is(&of(BinOp::Add, &b, &a)));
    assert!(!sum.is(&of(BinOp::Sub, &a, &b)));
    let difference = carried(Cond::Cs, &b, &a).unwrap();
    assert!(difference.is(&of(BinOp::Sub, &b, &a)));
    assert!(!difference.is(&of(BinOp::Sub, &a, &b)));
    let zero = Expr::number(0);
    let negation = carried(Cond::Cs, &zero, &a).unwrap();
    assert!(negation.is(&of(BinOp::Sub, &zero, &a)));
    // A comparison that tells no carry, or of something else than registers.
    assert_eq!(carried(Cond::Hi, &a, &b), None);
    assert_eq!(carried(Cond::Gt, &a, &complement(&b)), None);
    assert_eq!(carried(Cond::Cs, &load(a.clone()), &b), None);
}

/// The value assigned last of `statements`, and that of each before it.
fn values(evidence: &mut Evidence, state: &mut State, statements: &[(u16, Expr)]) -> Vec<Value> {
    statements
        .iter()
        .map(|(register, value)| evidence.assigned(*register, value, state))
        .collect()
}

#[test]
fn a_carry_belongs_to_a_sum_whose_word_was_overwritten() {
    let register = |index| word(Expr::reg(index, 64));
    let ones = || Expr::number(0xffff_ffff);
    let hi = |lhs, rhs| Expr::truth(Cond::Hi, lhs, Expr::bin(BinOp::Xor, rhs, ones()));
    // The word saved before the sum replaces it.
    let copied = [
        (50, register(4)),
        (4, word(Expr::bin(BinOp::Add, register(6), register(4)))),
        (vlk_ir::ir::EXCHANGE, hi(register(6), register(50))),
    ];
    // The word found again from the sum, while the other one is replaced.
    let undone = [
        (4, word(Expr::bin(BinOp::Add, register(4), register(6)))),
        (50, Expr::bin(BinOp::Sub, register(4), register(6))),
        (52, register(6)),
        (6, load(Expr::reg(20, 64))),
        (vlk_ir::ir::EXCHANGE, hi(register(50), register(52))),
    ];
    for statements in [&copied[..], &undone[..]] {
        let (mut evidence, mut state) = (evidence(), State::default());
        evidence.name(state.registers.entry(4).or_default());
        let values = values(&mut evidence, &mut state, statements);
        let sum = values.iter().find_map(|value| value.low_of);
        assert!(sum.is_some());
        assert_eq!(values.last().and_then(|value| value.carry_of), sum);
    }
    // A borrow from a word that is itself a product.
    let (mut evidence, mut state) = (evidence(), State::default());
    let difference = values(
        &mut evidence,
        &mut state,
        &[
            (4, word(Expr::bin(BinOp::Mul, register(4), register(5)))),
            (0, word(Expr::bin(BinOp::Sub, register(4), register(6)))),
            (
                vlk_ir::ir::EXCHANGE,
                Expr::truth(Cond::Cs, register(4), register(6)),
            ),
        ],
    );
    assert_eq!(difference[2].carry_of, difference[1].low_of);
}

#[test]
fn a_bitwise_operation_on_the_words_of_two_values_makes_one() {
    let register = |index| word(Expr::reg(index, 64));
    let both = |op, low: (u16, Expr), high: (u16, Expr)| {
        let (mut evidence, mut state) = (evidence(), State::default());
        for index in 0..4u16 {
            state
                .registers
                .insert(10 + index, Value::input(u32::from(index)));
        }
        let result = values(
            &mut evidence,
            &mut state,
            &[
                (0, word(Expr::bin(op, register(low.0), low.1))),
                (2, word(Expr::bin(op, register(high.0), high.1))),
            ],
        );
        evidence.halves(&result[0], &result[1])
    };
    let mask = |value| Expr::number(value);
    assert!(both(BinOp::Xor, (10, register(12)), (11, register(13))));
    assert!(both(BinOp::Xor, (10, register(12)), (13, register(11))));
    assert!(both(BinOp::And, (10, mask(0xff)), (11, mask(0xf))));
    // Two words that are not beside each other, or the high one first.
    assert!(!both(BinOp::Xor, (10, register(12)), (12, register(13))));
    assert!(!both(BinOp::Xor, (11, register(13)), (10, register(12))));
}

#[test]
fn a_carry_from_the_operands_joins_words_once_their_sum_is_computed() {
    // The words of two 64-bit values, the high word of each first.
    let words = |evidence: &mut Evidence, summed: bool| {
        let mut state = State::default();
        for index in 0..4 {
            state
                .registers
                .insert(3 + index, Value::input(u32::from(index)));
        }
        let register = |index: u16| word(Expr::reg(index, 64));
        let (low, high) = (
            Expr::bin(BinOp::Add, register(4), register(6)),
            Expr::bin(BinOp::Add, register(3), register(5)),
        );
        let carry = Expr::truth(
            Cond::Hi,
            register(4),
            Expr::bin(BinOp::Xor, register(6), Expr::number(0xffff_ffff)),
        );
        let carried = evidence.assigned(100, &carry, &mut state);
        assert!(carried.carry_of.is_some());
        let low = if summed {
            evidence.assigned(4, &word(low), &mut state)
        } else {
            Value::default()
        };
        let total = Expr::bin(BinOp::Add, high, Expr::reg(100, 64));
        let high = evidence.assigned(3, &word(total), &mut state);
        (low, high)
    };
    let powerpc = || Evidence {
        isa: Isa::PowerPc,
        convention: Convention::PowerPc,
        high_first: true,
        ..evidence()
    };
    let mut joined = powerpc();
    let (low, high) = words(&mut joined, true);
    assert!(low.low_of.is_some());
    assert_eq!(high.high_of, low.low_of);
    assert_eq!(joined.carry_pairs, 0b101);
    // The same comparison without the sum may join anything.
    let mut compared = powerpc();
    words(&mut compared, false);
    assert_eq!(compared.carry_pairs, 0);
}

#[test]
fn a_store_through_an_unknown_address_leaves_no_stack_word_known() {
    for width in [1, 2, 4, 8] {
        let mut evidence = evidence();
        let mut state = arguments();
        state.registers.insert(
            4,
            Value {
                frame: Some(0),
                known: true,
                ..Value::default()
            },
        );
        let program = vlk_program::program::Program::new(vlk_loader::loader::Image::from_code(
            Isa::I386,
            0,
            vec![0xc3],
        ));
        let mut store = |addr: Expr, value: Expr, width: u8| {
            let stmt = Stmt::store(addr, value, width);
            evidence.step(&program, &stmt, &mut state, &mut Observed::default(), 0)
        };
        let slot = || Expr::bin(BinOp::Sub, Expr::reg(4, 64), Expr::number(8));
        store(slot(), Expr::reg(0, 64), 4).expect("follows");
        store(Expr::reg(1, 64), Expr::number(0), width).expect("follows");
        assert_eq!(evidence.eval(&load(slot()), &state).word, None, "{width}");
    }
}

#[test]
fn the_halves_of_one_value_on_each_path_are_those_of_the_value_they_meet_as() {
    let evidence = evidence();
    let halves = |id| {
        let mut state = State::default();
        let low = Value {
            low_of: Some(id),
            ..Value::default()
        };
        let high = Value {
            high_of: Some(id),
            ..Value::default()
        };
        state.registers.insert(0, low);
        state.registers.insert(2, high);
        state
    };
    let met = evidence.meet(3, &halves(1), &halves(2));
    assert!(met.registers[&0].low_of.is_some());
    assert_eq!(met.registers[&0].low_of, met.registers[&2].high_of);
    // What arrives first and what the loop computes: the first two argument words.
    let met = evidence.meet(3, &arguments(), &halves(2));
    assert_eq!(met.registers[&0].low_of, met.registers[&2].high_of);
    assert!(met.registers[&0].low_of.is_some());
    // The low word of one value and the high word of another.
    let mut crossed = halves(1);
    crossed.registers.insert(2, Value::default());
    let met = evidence.meet(3, &crossed, &halves(2));
    assert_eq!(met.registers[&0].low_of, None);
    assert_eq!(evidence.meet(3, &met, &met), met);
}

#[test]
fn an_i386_function_without_debug_information_takes_its_floats_on_the_stack() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/i386/float.O2.nodebug.elf");
    let program = Program::new(crate::lift::load(&path).unwrap());
    for (name, expected) in [
        ("compare_doubles", &["double", "double"][..]),
        ("truncate_to_int", &["double"]),
        ("lerp", &["float", "float", "float"]),
        ("widen", &["float"]),
    ] {
        let mut functions = program.image().functions.values();
        let function = functions
            .find(|function| function.name.as_deref() == Some(name))
            .expect(name);
        let expected: Vec<CType> = expected
            .iter()
            .map(|name| CType::Named((*name).to_owned()))
            .collect();
        assert_eq!(
            parameters(&program, function.addr),
            Some(expected),
            "{name}"
        );
    }
}
