use super::*;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::FloatAbi;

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
    // One after a call that nothing tells the result of may have left one.
    let unknown = Results::left_unknown();
    assert_eq!(
        float_result(&[after(&[1], 0), unknown], (0, 0)),
        Some((Precision::Single, 1))
    );
    assert_eq!(unknown.meet(after(&[1], 0)), after(&[1], 0));
    let mut integer = unknown;
    integer.write_core();
    assert_eq!(float_result(&[after(&[1], 0), integer], (1, 0)), None);
    assert_eq!(float_result(&[unknown], (1, 0)), None);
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
        function: 0,
        isa: Isa::I386,
        convention: Convention::Cdecl,
        float_abi: vlk_base::target::FloatAbi::Double,
        high_first: false,
        used: 0,
        returned: 0,
        passed: 0,
        reads: 0,
        computed: 0,
        pairs: 0,
        parameter_pairs: 0,
        carry_pairs: 0,
        values: 0,
        numbers: FxHashMap::default(),
        carried: FxHashSet::default(),
        products: FxHashSet::default(),
        numbered: FxHashMap::default(),
        bitwise: FxHashMap::default(),
        floats: None,
        stack_floats: std::collections::BTreeMap::new(),
    }
}

fn word(expr: Expr) -> Expr {
    Expr::bin(BinOp::And, expr, Expr::number(0xffff_ffff))
}

fn load(address: Expr) -> Expr {
    Expr::load(address, 4)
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
    let square = Expr::bin(BinOp::Mul, word(Expr::reg(0, 64)), word(Expr::reg(0, 64)));
    let other = evidence.eval(&square, &state);
    assert!(other.low_of.is_some());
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
    let at = |evidence: &mut Evidence, base: RegisterIndex, offset: u64| {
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
    let constant = evidence.eval(&load(Expr::number(0x1004)), &state).place;
    assert_eq!(constant, Some((Base::Zero, 0x1004)));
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
    let byte = Expr::load(base(), 1);
    assert!(!loaded_pair(&byte, &at(4), false));
}

#[test]
fn words_loaded_at_an_index_lie_beside_each_other() {
    // base + (index << 3), computed once for each load.
    let mut evidence = evidence();
    let mut state = State::default();
    state.registers.insert(4, Value::input(0));
    state.registers.insert(5, Value::input(1));
    let register = |index: RegisterIndex| word(Expr::reg(index, 64));
    let at = |index: RegisterIndex, shift: u64| {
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
fn values(
    evidence: &mut Evidence,
    state: &mut State,
    statements: &[(RegisterIndex, Expr)],
) -> Vec<Value> {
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
    let both = |op, low: (RegisterIndex, Expr), high: (RegisterIndex, Expr)| {
        let (mut evidence, mut state) = (evidence(), State::default());
        for index in 0..4 {
            state.registers.insert(10 + index, Value::input(index));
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
fn the_words_of_a_shifted_value_belong_together() {
    let register = |index| word(Expr::reg(index, 64));
    let shift = |op, index, by| word(Expr::bin(op, register(index), Expr::number(by)));
    let or = |lhs, rhs| Expr::bin(BinOp::Or, lhs, rhs);
    let apart = |statements: &[(RegisterIndex, Expr)]| {
        let (mut evidence, mut state) = (evidence(), State::default());
        values(&mut evidence, &mut state, statements);
        shifted_apart(&state.registers[&0], &state.registers[&2])
    };
    // A word made wide and shifted, and both words of a value shifted each way.
    assert!(apart(&[
        (2, register(0)),
        (2, shift(BinOp::Shr, 2, 12)),
        (0, shift(BinOp::Shl, 0, 20)),
    ]));
    assert!(apart(&[
        (2, or(shift(BinOp::Shl, 5, 20), shift(BinOp::Shr, 4, 12))),
        (0, shift(BinOp::Shl, 4, 20)),
    ]));
    assert!(apart(&[
        (0, or(shift(BinOp::Shr, 4, 12), shift(BinOp::Shl, 5, 20))),
        (2, shift(BinOp::Shr, 5, 12)),
    ]));
    // Other amounts, another word, and one word shifted around.
    assert!(!apart(&[
        (2, shift(BinOp::Shr, 4, 11)),
        (0, shift(BinOp::Shl, 4, 20)),
    ]));
    assert!(!apart(&[
        (2, shift(BinOp::Shr, 5, 12)),
        (0, shift(BinOp::Shl, 4, 20)),
    ]));
    assert!(!apart(&[
        (2, shift(BinOp::Shr, 4, 12)),
        (0, or(register(2), shift(BinOp::Shl, 4, 20))),
    ]));
    // A word turned around, of which another is put in the place of one part.
    let masked = |index, mask| Expr::bin(BinOp::And, register(index), Expr::number(mask));
    let turned = |index, up| {
        or(
            shift(BinOp::Shl, index, up),
            shift(BinOp::Shr, index, 32 - up),
        )
    };
    let inserted = |mask| {
        let upper = Expr::bin(
            BinOp::And,
            shift(BinOp::Shl, 5, 20),
            Expr::number(0xfff0_0000),
        );
        [
            (2, turned(4, 20)),
            (2, or(upper, masked(2, mask))),
            (0, shift(BinOp::Shl, 4, 20)),
        ]
    };
    assert!(apart(&inserted(0xf_ffff)));
    assert!(!apart(&inserted(0xff_ffff)));
    assert!(!apart(
        &[(2, turned(4, 20)), (0, shift(BinOp::Shl, 4, 20)),]
    ));
}

/// PowerPC computes each word of a product with an instruction of its own.
#[test]
fn the_two_words_of_a_product_computed_apart_belong_together() {
    let (mut evidence, mut state) = (evidence(), State::default());
    for (register, input) in [(4, 0), (5, 1)] {
        state.registers.insert(register, Value::input(input));
    }
    let register = |index| word(Expr::reg(index, 64));
    let product = |a, b| Expr::bin(BinOp::Mul, register(a), register(b));
    values(
        &mut evidence,
        &mut state,
        &[
            (0, word(product(4, 5))),
            (1, Expr::bin(BinOp::Shr, product(5, 4), Expr::number(32))),
            (2, Expr::bin(BinOp::Shr, product(4, 4), Expr::number(32))),
        ],
    );
    assert!(state.registers[&0].low_of.is_some());
    assert_eq!(state.registers[&0].low_of, state.registers[&1].high_of);
    assert_ne!(state.registers[&0].low_of, state.registers[&2].high_of);
}

/// ARM adds a pair of words to the 64 bits of a product.
#[test]
fn a_product_with_more_added_keeps_its_two_words() {
    let register = |index| word(Expr::reg(index, 64));
    let (mut evidence, mut state) = (evidence(), State::default());
    let product = Expr::bin(BinOp::Mul, register(4), register(5));
    let long = Expr::bin(BinOp::Add, product, register(6));
    values(
        &mut evidence,
        &mut state,
        &[
            (7, long),
            (0, word(Expr::reg(7, 64))),
            (1, Expr::bin(BinOp::Shr, Expr::reg(7, 64), Expr::number(32))),
        ],
    );
    assert!(state.registers[&0].low_of.is_some());
    assert_eq!(state.registers[&0].low_of, state.registers[&1].high_of);
}

#[test]
fn words_mixed_over_and_over_still_belong_together() {
    let register = |index| word(Expr::reg(index, 64));
    let (mut evidence, mut state) = (evidence(), State::default());
    for index in 0..4 {
        state.registers.insert(10 + index, Value::input(index));
    }
    let round = [(10, 12), (11, 13), (12, 10), (13, 11)].map(|(to, from)| {
        let mixed = Expr::bin(BinOp::Xor, register(to), register(from));
        (to, word(mixed))
    });
    for _ in 0..1000 {
        values(&mut evidence, &mut state, &round);
    }
    assert!(evidence.halves(&state.registers[&10], &state.registers[&11]));
}

#[test]
fn a_carry_from_the_operands_joins_words_once_their_sum_is_computed() {
    // The words of two 64-bit values, the high word of each first.
    let words = |evidence: &mut Evidence, summed: bool| {
        let mut state = State::default();
        for index in 0..4 {
            state.registers.insert(3 + index, Value::input(index));
        }
        let register = |index: RegisterIndex| word(Expr::reg(index, 64));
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

/// It returns a structure of one double in memory, and takes only the address of that off
/// the stack.
#[test]
fn an_i386_function_that_removes_its_result_address_takes_what_follows_it() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/i386/aggregate_abi.O2.nodebug.elf");
    let program = Program::new(crate::lift::load(&path).unwrap());
    let mut functions = program.image().functions.values();
    let function = functions
        .find(|function| function.name.as_deref() == Some("abi_hfa1_adjust"))
        .unwrap();
    let double = || CType::Named("double".to_owned());
    assert_eq!(
        parameters(&program, function.addr),
        Some(vec![CType::U32, double(), double()])
    );
}

#[test]
fn a_borrow_taken_away_with_the_high_word_joins_the_words_of_the_difference() {
    let register = |index| word(Expr::reg(index, 64));
    let product = Expr::bin(BinOp::Mul, register(4), register(5));
    let high = Expr::bin(BinOp::Shr, Expr::reg(50, 64), Expr::number(32));
    // Only a processor without a carry flag computes the borrow into a register.
    let mut evidence = Evidence {
        isa: Isa::RiscV32,
        ..evidence()
    };
    let mut state = State::default();
    let values = values(
        &mut evidence,
        &mut state,
        &[
            (50, product),
            (0, word(Expr::reg(50, 64))),
            (1, word(high)),
            (51, Expr::truth(Cond::Cc, register(0), register(6))),
            (7, word(Expr::bin(BinOp::Add, register(7), register(51)))),
            (1, word(Expr::bin(BinOp::Sub, register(1), register(7)))),
            (0, word(Expr::bin(BinOp::Sub, register(0), register(6)))),
        ],
    );
    let [.., high, low] = values.as_slice() else {
        unreachable!("seven statements")
    };
    assert!(low.low_of.is_some());
    assert_eq!(high.high_of, low.low_of);
}

/// The program of `words`, each named function from its start to the next.
fn program_of(isa: Isa, abi: FloatAbi, words: &[u32], names: &[(u64, &str)]) -> Program {
    Program::new(image_of(isa, abi, words, names))
}

fn image_of(
    isa: Isa,
    abi: FloatAbi,
    words: &[u32],
    names: &[(u64, &str)],
) -> vlk_loader::loader::Image {
    let big_endian = isa == Isa::PowerPc;
    let code: Vec<u8> = words
        .iter()
        .flat_map(|word| {
            if big_endian {
                word.to_be_bytes()
            } else {
                word.to_le_bytes()
            }
        })
        .collect();
    let mut image = vlk_loader::loader::Image::from_code(isa, 0, code);
    image.float_abi = abi;
    let ends = names.iter().skip(1).map(|(start, _)| *start);
    for ((addr, name), end) in names.iter().zip(ends.chain([words.len() as u64 * 4])) {
        let function = vlk_loader::loader::Function {
            addr: *addr,
            size: Some(end - addr),
            size_estimated: false,
            name: Some((*name).to_owned()),
            aliases: Vec::new(),
            library: None,
            sources: Vec::new(),
        };
        image.functions.insert(*addr, function);
    }
    image
}

#[test]
fn a_float_parameter_one_path_leaves_in_place_is_a_result_another_computes() {
    let double = after(&[3], 0);
    let passed = |doubles| Results::entered().of_parameters(0, doubles);
    let result = Some((Precision::Double, 1));
    assert_eq!(float_result(&[passed(3), double], (0, 0)), result);
    let met = Results::entered().meet(double).of_parameters(0, 3);
    assert_eq!(float_result(&[met], (0, 0)), result);
    // No parameter is there, or no path gives the register a value.
    assert_eq!(float_result(&[passed(0), double], (0, 0)), None);
    assert_eq!(float_result(&[passed(3)], (0, 3)), None);

    // cmp r0, #0; bxeq lr; b f; bx lr; f: vadd.f64 d0, d0, d0; bx lr
    let words = [
        0xe350_0000,
        0x012f_ff1e,
        0xea00_0000,
        0xe12f_ff1e,
        0xee30_0b00,
        0xe12f_ff1e,
    ];
    let names = [(0, "left"), (16, "doubled")];
    let program = program_of(Isa::Arm32, FloatAbi::Double, &words, &names);
    let ret = declaration(&program, 0, 2).and_then(|declaration| declaration.ret);
    assert_eq!(ret, Some(CType::Named("double".to_owned())));
}

/// On one path the function computes with the bits of the float in r0 and leaves them there.
#[test]
fn a_float_a_caller_reads_is_the_result_beside_a_word_left_in_r0() {
    let declared = |after_call: u32| {
        let words = [
            // f: vmov r2, s0; cmp r2, #0; beq 1f; vadd.f32 s0, s0, s0; mov r0, r2; 1: bx lr
            0xee10_2a10,
            0xe352_0000,
            0x0a00_0001,
            0xee30_0a00,
            0xe1a0_0002,
            0xe12f_ff1e,
            // g: push {r4, lr}; bl f; after_call; pop {r4, pc}
            0xe92d_4010,
            0xebff_fff7,
            after_call,
            0xe8bd_8010,
        ];
        let names = [(0, "f"), (24, "g")];
        let program = program_of(Isa::Arm32, FloatAbi::Double, &words, &names);
        declaration(&program, 0, 2).expect("takes a float")
    };
    let float = super::super::vfp::float(Precision::Single);
    // vadd.f32 s0, s0, s0
    let read = declared(0xee30_0a00);
    assert_eq!(read.params, std::slice::from_ref(&float));
    assert_eq!(read.ret, Some(float.clone()));
    // add r0, r0, #1
    let unread = declared(0xe280_0001);
    assert_eq!(unread.params, [CType::U32, float.clone()]);
    assert_ne!(unread.ret, Some(float));
}

/// The constants after the code may read as a jump out of the function.
#[test]
fn constants_no_path_reaches_leave_the_declaration_known() {
    // vadd.f64 d0, d0, d0; bx lr; b 0x100000
    let words = [0xee30_0b00, 0xe12f_ff1e, 0xea03_fffc];
    let program = program_of(Isa::Arm32, FloatAbi::Double, &words, &[(0, "f")]);
    let declaration = declaration(&program, 0, 2).expect("a double of a double");
    let double = super::super::vfp::float(Precision::Double);
    assert_eq!(declaration.params, std::slice::from_ref(&double));
    assert_eq!(declaration.ret, Some(double));
}

#[test]
fn a_double_a_caller_moves_to_two_core_registers_is_no_pair_of_floats() {
    let returned = |after_call: [u32; 2]| {
        let words = [
            // f: vadd.f64 d0, d0, d0; bx lr; g: push {r4, lr}; bl f; after_call; pop {r4, pc}
            0xee30_0b00,
            0xe12f_ff1e,
            0xe92d_4010,
            0xebff_fffb,
            after_call[0],
            after_call[1],
            0xe8bd_8010,
        ];
        let names = [(0, "f"), (8, "g")];
        let program = program_of(Isa::Arm32, FloatAbi::Double, &words, &names);
        declaration(&program, 0, 2).and_then(|declaration| declaration.ret)
    };
    let double = Some(super::super::vfp::float(Precision::Double));
    // vmov r0, r1, d0; vmov r1, s1 and vmov r0, s0; and vmov r0, s0 alone, each before nop
    // where it is one instruction
    let nop = 0xe320_f000;
    assert_eq!(returned([0xec51_0b10, nop]), double);
    assert_eq!(returned([0xee10_1a90, 0xee10_0a10]), double);
    assert_ne!(returned([0xee10_0a10, nop]), double);
}

/// `uint64_t f(uint64_t a) { return g(g(a)); }`, where nothing declares the import `g` and
/// another function passes it two words and reads two of its result.
#[test]
fn a_function_returns_both_words_its_undeclared_callee_leaves() {
    // push {r11, lr}; bl g; bl g; pop {r11, pc}
    // h: push {r11, lr}; mov r0, #1; mov r1, #2; bl g; eor r0, r0, r1; pop {r11, pc}
    // g: bx lr
    let words = [
        0xe92d_4800,
        0xeb00_0007,
        0xeb00_0006,
        0xe8bd_8800,
        0xe92d_4800,
        0xe3a0_0001,
        0xe3a0_1002,
        0xeb00_0001,
        0xe020_0001,
        0xe8bd_8800,
        0xe12f_ff1e,
    ];
    let names = [(0, "f"), (16, "h"), (40, "g")];
    let mut program = program_of(Isa::Arm32, FloatAbi::Soft, &words, &names);
    let callee = program.image_mut().functions.get_mut(&40).unwrap();
    callee.sources.push(vlk_loader::loader::NameSource::Plt);
    assert_eq!(
        types(&program, 0),
        Some((vec![CType::U32, CType::U32], CType::U64))
    );
}

#[test]
fn a_double_in_general_registers_is_returned_in_both_words() {
    // A jump to the helper, whose code is a return; the last is
    // vmov d17, r0, r1; vadd.f64 d16, d17, d17; vmov r0, r1, d16; bx lr
    let arm = [0xea00_0000, 0xe12f_ff1e, 0xe12f_ff1e];
    let risc_v = [0x0080_006f, 0x0000_8067, 0x0000_8067];
    let powerpc = [0x4800_0008, 0x4e80_0020, 0x4e80_0020];
    let moved = [0xec41_0b31, 0xee71_0ba1, 0xec51_0b30, 0xe12f_ff1e];
    for (isa, words, names) in [
        (Isa::Arm32, &arm[..], &[(0, "f"), (8, "__aeabi_dmul")][..]),
        (Isa::RiscV32, &risc_v[..], &[(0, "f"), (8, "__muldf3")][..]),
        (Isa::PowerPc, &powerpc[..], &[(0, "f"), (8, "__muldf3")][..]),
        (Isa::Arm32, &moved[..], &[(0, "f")][..]),
    ] {
        let program = program_of(isa, FloatAbi::Soft, words, names);
        let ret = declaration(&program, 0, 2).and_then(|declaration| declaration.ret);
        assert_eq!(
            ret,
            Some(CType::Named("double".into())),
            "{isa:?} {words:x?}"
        );
    }
}

#[test]
fn an_o32_function_takes_its_leading_double_and_one_on_the_stack() {
    // double f(double a, int b, double c) { return a * b + c; }
    // mtc1 $6, $f0; cvt.d.w $f0, $f0; ldc1 $f2, 16($sp); jr $ra; madd.d $f0, $f2, $f12, $f0
    let words = [
        0x4486_0000,
        0x4680_0021,
        0xd7a2_0010,
        0x03e0_0008,
        0x4c40_6021,
    ];
    let program = program_of(Isa::Mips32, FloatAbi::Double, &words, &[(0, "f")]);
    let double = CType::Named("double".into());
    let found = declaration(&program, 0, 2).expect("a declaration");
    assert_eq!(found.ret, Some(double.clone()));
    assert_eq!(found.params.len(), 3, "{:?}", found.params);
    assert_eq!([&found.params[0], &found.params[2]], [&double, &double]);
}

#[test]
fn the_words_after_the_floats_of_an_o32_function_are_on_the_stack() {
    // double f(float a, double b, int c, int d) { sink = c + d; return a * b; }
    // lw $1, 20($sp); lw $2, 16($sp); addu $1, $1, $2; sw $1, 0($zero); cvt.d.s $f0, $f12;
    // jr $ra; mul.d $f0, $f14, $f0
    let words = [
        0x8fa1_0014,
        0x8fa2_0010,
        0x0022_0821,
        0xac01_0000,
        0x4600_6021,
        0x03e0_0008,
        0x4620_7002,
    ];
    let program = program_of(Isa::Mips32, FloatAbi::Double, &words, &[(0, "f")]);
    let found = declaration(&program, 0, 2).expect("a declaration");
    let [single, double] = ["float", "double"].map(|name| CType::Named(name.into()));
    assert_eq!(found.ret, Some(double.clone()));
    assert_eq!(found.params, [single, double, CType::U32, CType::U32]);
}

/// The caller's arguments are in the order of the declaration already, floats first.
#[test]
fn a_call_of_an_o32_function_with_leading_floats_lists_them_first() {
    // double f(double a, int b, double c) { return a * b + c; }
    let words = [
        0x4486_0000,
        0x4680_0021,
        0xd7a2_0010,
        0x03e0_0008,
        0x4c40_6021,
    ];
    let program = program_of(Isa::Mips32, FloatAbi::Double, &words, &[(0, "f")]);
    assert!(crate::analysis::word_calls::listed_as_declared(&program, 0));
}

#[test]
fn a_word_filled_with_a_sign_and_copied_is_a_value_of_two_words() {
    let result = |count: u32| {
        // mov edx, [esp + 4]; sar edx, count; mov eax, edx; ret; nop; nop
        let words = [0x0424_548b, count << 16 | 0x8900_fac1, 0x9090_c3d0];
        let program = program_of(Isa::I386, FloatAbi::Soft, &words, &[(0, "f")]);
        declaration(&program, 0, 2).and_then(|declaration| declaration.ret)
    };
    assert_eq!(result(31), Some(CType::U64));
    assert_ne!(result(30), Some(CType::U64));
}

#[test]
fn a_word_moved_down_and_the_sign_of_the_word_it_came_from_are_one_value() {
    let result = |down: u32| {
        // addic 6, 5, 1; addze 5, 5; stw 5, 0(6); srawi 4, 3, 15; srawi 3, 3, down; blr
        let words = [
            0x30c5_0001,
            0x7ca5_0194,
            0x90a6_0000,
            0x7c64_7e70,
            0x7c63_0670 | down << 11,
            0x4e80_0020,
        ];
        let program = program_of(Isa::PowerPc, FloatAbi::Double, &words, &[(0, "f")]);
        declaration(&program, 0, 2).and_then(|declaration| declaration.ret)
    };
    assert_eq!(result(31), Some(CType::U64));
    assert_ne!(result(30), Some(CType::U64));
}

#[test]
fn a_float_loaded_for_nothing_else_is_the_result_beside_two_words_that_are_stored() {
    let returned = |load: u32| {
        // stwu 1, -32(1); stfs 1, 24(1); srawi 3, 4, 31; stw 4, 16(1); stw 3, 12(1); load;
        // addi 1, 1, 32; blr
        let words = [
            0x9421_ffe0,
            0xd021_0018,
            0x7c83_fe70,
            0x9081_0010,
            0x9061_000c,
            load,
            0x3821_0020,
            0x4e80_0020,
        ];
        let program = program_of(Isa::PowerPc, FloatAbi::Double, &words, &[(0, "f")]);
        let wide = declaration(&program, 0, 2).and_then(|declaration| declaration.ret);
        let summary = crate::analysis::summary::summary(&program, 0);
        (wide == Some(CType::U64), summary.float_return)
    };
    // lfs 1, 24(1), and a nop
    assert_eq!(returned(0xc021_0018), (false, 8));
    assert_eq!(returned(0x6000_0000), (true, 0));
}

#[test]
fn a_zero_double_made_after_a_call_is_returned_and_not_what_the_call_left() {
    let result = |low: u32, high: u32| {
        let words = [
            // f: addiu $sp, $sp, -24; sw $ra, 20($sp); jal g; nop; low; high;
            //    lw $ra, 20($sp); jr $ra; addiu $sp, $sp, 24
            0x27bd_ffe8,
            0xafbf_0014,
            0x0c00_0009,
            0,
            low,
            high,
            0x8fbf_0014,
            0x03e0_0008,
            0x27bd_0018,
            // g: addu $2, $4, $6; sltu $1, $2, $6; addu $3, $5, $7; jr $ra; addu $3, $3, $1
            0x0086_1021,
            0x0046_082b,
            0x00a7_1821,
            0x03e0_0008,
            0x0061_1821,
        ];
        let names = [(0, "f"), (36, "g")];
        let program = program_of(Isa::Mips32, FloatAbi::Double, &words, &names);
        declaration(&program, 0, 2).and_then(|declaration| declaration.ret)
    };
    // mtc1 $zero, $f0; mthc1 $zero, $f0
    let zero = result(0x4480_0000, 0x44e0_0000);
    assert_eq!(zero, Some(super::super::vfp::float(Precision::Double)));
    assert_eq!(result(0, 0), Some(CType::U64));
}

#[test]
fn a_zero_loaded_through_the_result_register_on_powerpc_is_the_result() {
    let returned = |load: u32| {
        // stwu 1, -16(1); bl g; lis 3, 32; load; addi 1, 1, 16; blr; g: li 4, 1; li 3, 0; blr;
        // h: stwu 1, -16(1); bl f; li 3, 0; addi 1, 1, 16; blr
        let mut words = vec![
            0x9421_fff0,
            0x4800_0015,
            0x3c60_0020,
            load,
            0x3821_0010,
            0x4e80_0020,
            0x3880_0001,
            0x3860_0000,
            0x4e80_0020,
            0x9421_fff0,
            0x4bff_ffd9,
            0x3860_0000,
            0x3821_0010,
            0x4e80_0020,
        ];
        words.resize(20, 0);
        let names = [(0, "f"), (24, "g"), (36, "h")];
        let mut image = image_of(Isa::PowerPc, FloatAbi::Double, &words, &names);
        image.sections.push(vlk_loader::loader::Section {
            name: ".rodata".to_owned(),
            vaddr: 0x20_0000,
            size: 16,
            file_offset: Some(64),
            file_size: 16,
            executable: false,
            loaded: true,
            read_only: true,
        });
        image.constant_sections.push(0x20_0000..0x20_0010);
        crate::analysis::summary::summary(&Program::new(image), 0).float_return
    };
    // lfs 1, 8(3), and a nop
    assert_eq!(returned(0xc023_0008), 8);
    assert_eq!(returned(0x6000_0000), 0);
}

#[test]
fn a_zero_left_as_the_second_word_is_told_without_callers() {
    // xor edx, edx; mov [ecx], edx; mov eax, edx; ret
    let left = [0x1189_d231, 0x90c3_d089];
    // xor edx, edx; mov [ecx], edx; mov eax, ecx; ret
    let copied = [0x1189_d231, 0x90c3_c889];
    // li a1, 0; sub a0, a1, a0; ret
    let used = [0x0000_0593, 0x40a5_8533, 0x0000_8067];
    // li a1, 0; sw a1, 0(a0); ret
    let stored = [0x0000_0593, 0x00b5_2023, 0x0000_8067];
    for (isa, words, told) in [
        (Isa::I386, &left[..], true),
        (Isa::I386, &copied, false),
        (Isa::RiscV32, &used, true),
        (Isa::RiscV32, &stored, false),
    ] {
        let program = program_of(isa, FloatAbi::Soft, words, &[(0, "f")]);
        let function = &program.image().functions[&0];
        let ir = crate::analysis::analyze(&program, function, None)
            .expect("the code lifts")
            .ir;
        assert_eq!(ir.render().contains("results("), told, "{}", ir.render());
    }
}

#[test]
fn a_computed_word_left_in_the_second_result_register_is_told_without_callers() {
    // addi a1, a0, -1; and a0, a1, a2; ret
    let mask = [0xfff5_0593, 0x00c5_f533, 0x0000_8067];
    // slli a1, a0, 2; add a1, a1, a2; lw a0, 0(a1); ret
    let address = [0x0025_1593, 0x00c5_85b3, 0x0005_a503, 0x0000_8067];
    // f: mask; g: addi sp, sp, -16; sw ra, 12(sp); jal f; lw ra, 12(sp); addi sp, sp, 16; ret
    let called = [
        0xfff5_0593,
        0x00c5_f533,
        0x0000_8067,
        0xff01_0113,
        0x0011_2623,
        0xfedf_f0ef,
        0x00c1_2083,
        0x0101_0113,
        0x0000_8067,
    ];
    let cases = [
        (&mask[..], &[(0, "f")][..], Some(1)),
        (&address, &[(0, "f")], None),
        (&called, &[(0, "f"), (12, "g")], None),
    ];
    for (words, names, told) in cases {
        let program = program_of(Isa::RiscV32, FloatAbi::Soft, words, names);
        let function = &program.image().functions[&0];
        let ir = crate::analysis::analyze(&program, function, None)
            .expect("the code lifts")
            .ir;
        assert_eq!(ir.declaration.second_word, told, "{}", ir.render());
    }
}

#[test]
fn a_caller_that_hands_a_result_on_where_paths_meet_does_not_tell_its_words() {
    let result = |last: u32| {
        let words = [
            // f: lwz 4, 32(3); li 3, 0; blr
            0x8083_0020,
            0x3860_0000,
            0x4e80_0020,
            // g: mflr 0; cmpwi 3, 0; beq 1f; bl f; 1: mtlr 0; last; blr
            0x7c08_02a6,
            0x2c03_0000,
            0x4182_0008,
            0x4bff_ffe9,
            0x7c08_03a6,
            last,
            0x4e80_0020,
        ];
        let program = program_of(
            Isa::PowerPc,
            FloatAbi::Double,
            &words,
            &[(0, "f"), (12, "g")],
        );
        declaration(&program, 0, 2).and_then(|declaration| declaration.ret)
    };
    // nop, and add 3, 3, 3
    assert_eq!(result(0x6000_0000), Some(CType::U64));
    assert_ne!(result(0x7c63_1a14), Some(CType::U64));
}

/// The register of the high word is one any function may write.
#[test]
fn what_a_division_or_a_loop_leaves_in_the_second_result_register_is_not_returned() {
    let result = |code: &[u8]| {
        let mut code = code.to_vec();
        code.resize(code.len().next_multiple_of(4), 0x90);
        let words: Vec<u32> = code
            .as_chunks()
            .0
            .iter()
            .map(|&word| u32::from_le_bytes(word))
            .collect();
        let program = program_of(Isa::I386, FloatAbi::Soft, &words, &[(0, "f")]);
        declaration(&program, 0, 2).and_then(|declaration| declaration.ret)
    };
    let narrow: [(&str, &[u8]); 5] = [
        (
            "cdq; idiv",
            &[0x8b, 0x44, 0x24, 0x04, 0x99, 0xf7, 0x7c, 0x24, 0x08, 0xc3],
        ),
        (
            "mul by the inverse of 10",
            &[
                0x8b, 0x4c, 0x24, 0x04, 0xba, 0xcd, 0xcc, 0xcc, 0xcc, 0x89, 0xc8, 0xf7, 0xe2, 0x89,
                0xd0, 0xc1, 0xe8, 0x03, 0xc3,
            ],
        ),
        (
            "mul by the inverse of 7",
            &[
                0x8b, 0x4c, 0x24, 0x04, 0xba, 0x25, 0x49, 0x92, 0x24, 0x89, 0xc8, 0xf7, 0xe2, 0x89,
                0xc8, 0x29, 0xd0, 0xd1, 0xe8, 0x01, 0xd0, 0xc1, 0xe8, 0x02, 0xc3,
            ],
        ),
        (
            "imul by the inverse of 7",
            &[
                0x8b, 0x4c, 0x24, 0x04, 0xb8, 0x93, 0x24, 0x49, 0x92, 0xf7, 0xe9, 0x01, 0xca, 0x89,
                0xd0, 0xc1, 0xe8, 0x1f, 0xc1, 0xfa, 0x02, 0x01, 0xd0, 0xc3,
            ],
        ),
        (
            "a counter beside a sum",
            &[
                0x8b, 0x4c, 0x24, 0x04, 0x31, 0xc0, 0x31, 0xd2, 0x03, 0x04, 0x91, 0x83, 0xc2, 0x01,
                0x3b, 0x54, 0x24, 0x08, 0x75, 0xf4, 0xc3,
            ],
        ),
    ];
    for (code, bytes) in narrow {
        assert_ne!(result(bytes), Some(CType::U64), "{code}");
    }
    // mov eax, [esp + 4]; mul dword ptr [esp + 8]; ret
    assert_eq!(
        result(&[0x8b, 0x44, 0x24, 0x04, 0xf7, 0x64, 0x24, 0x08, 0xc3]),
        Some(CType::U64)
    );
}

/// Whether the result of the first function has two words.
fn returns_two_words(isa: Isa, words: &[u32], names: &[(u64, &str)]) -> bool {
    let program = program_of(isa, FloatAbi::Soft, words, names);
    declaration(&program, 0, 2).and_then(|declaration| declaration.ret) == Some(CType::U64)
}

#[test]
fn a_constant_no_instruction_reads_is_a_word_of_the_result_in_either_order() {
    let cases: [(Isa, &[u32]); 18] = [
        // li a1, 0; mv a0, a1; ret
        (Isa::RiscV32, &[0x0000_0593, 0x0005_8513, 0x0000_8067]),
        // li v1, 0; jr ra; move v0, v1
        (Isa::Mips32, &[0x2403_0000, 0x03e0_0008, 0x0060_1025]),
        // li v1, 5; move v0, v1; jr ra; nop
        (Isa::Mips32, &[0x2403_0005, 0x0060_1025, 0x03e0_0008, 0]),
        // li 3, 2; li 4, 7; blr
        (Isa::PowerPc, &[0x3860_0002, 0x3880_0007, 0x4e80_0020]),
        // li 4, 7; li 3, 2; blr
        (Isa::PowerPc, &[0x3880_0007, 0x3860_0002, 0x4e80_0020]),
        // lis 3, -84; ori 4, 3, 18992; li 3, 2; blr
        (
            Isa::PowerPc,
            &[0x3c60_ffac, 0x6064_4a30, 0x3860_0002, 0x4e80_0020],
        ),
        // lis 4, -84; ori 4, 4, 18992; li 3, 2; blr
        (
            Isa::PowerPc,
            &[0x3c80_ffac, 0x6084_4a30, 0x3860_0002, 0x4e80_0020],
        ),
        // li 4, 7; stwu 1, -16(1); mflr 0; stw 0, 20(1); li 3, 2; lwz 0, 20(1); mtlr 0;
        // addi 1, 1, 16; blr
        (
            Isa::PowerPc,
            &[
                0x3880_0007,
                0x9421_fff0,
                0x7c08_02a6,
                0x9001_0014,
                0x3860_0002,
                0x8001_0014,
                0x7c08_03a6,
                0x3821_0010,
                0x4e80_0020,
            ],
        ),
        // mov eax, 7; mov edx, 2; ret
        (Isa::I386, &[0x0000_07b8, 0x0002_ba00, 0x90c3_0000]),
        // mov edx, 2; mov eax, 7; ret
        (Isa::I386, &[0x0000_02ba, 0x0007_b800, 0x90c3_0000]),
        // mov r0, #7; mov r1, #2; bx lr
        (Isa::Arm32, &[0xe3a0_0007, 0xe3a0_1002, 0xe12f_ff1e]),
        // mov r1, #2; mov r0, #7; bx lr
        (Isa::Arm32, &[0xe3a0_1002, 0xe3a0_0007, 0xe12f_ff1e]),
        // li a0, 7; li a1, 2; ret
        (Isa::RiscV32, &[0x0070_0513, 0x0020_0593, 0x0000_8067]),
        // li a1, 2; li a0, 7; ret
        (Isa::RiscV32, &[0x0020_0593, 0x0070_0513, 0x0000_8067]),
        // li a1, 2; bnez a0, 1f; li a0, 7; j 2f; 1: li a0, 5; 2: ret
        (
            Isa::RiscV32,
            &[
                0x0020_0593,
                0x0005_1663,
                0x0070_0513,
                0x0080_006f,
                0x0050_0513,
                0x0000_8067,
            ],
        ),
        // li v0, 7; jr ra; li v1, 2
        (Isa::Mips32, &[0x2402_0007, 0x03e0_0008, 0x2403_0002]),
        // li v1, 2; jr ra; li v0, 7
        (Isa::Mips32, &[0x2403_0002, 0x03e0_0008, 0x2402_0007]),
        // lui at, 0x1234; ori v1, at, 0x5678; jr ra; li v0, 5
        (
            Isa::Mips32,
            &[0x3c01_1234, 0x3423_5678, 0x03e0_0008, 0x2402_0005],
        ),
    ];
    for (isa, words) in cases {
        assert!(
            returns_two_words(isa, words, &[(0, "f")]),
            "{isa:?} {words:x?}"
        );
    }
}

#[test]
fn a_constant_something_needs_is_no_word_of_the_result() {
    let cases: [(Isa, &[u32]); 11] = [
        // lis 6, 0x1234; ori 4, 6, 0x5678; mr 5, 3; mr 3, 4; stw 6, 0(5); blr
        (
            Isa::PowerPc,
            &[
                0x3cc0_1234,
                0x60c4_5678,
                0x7c65_1b78,
                0x7c83_2378,
                0x90c5_0000,
                0x4e80_0020,
            ],
        ),
        // cmplwi 3, 0; li 4, 7; li 3, 9; beq 1f; mr 3, 4; 1: blr
        (
            Isa::PowerPc,
            &[
                0x2803_0000,
                0x3880_0007,
                0x3860_0009,
                0x4182_0008,
                0x7c83_2378,
                0x4e80_0020,
            ],
        ),
        // li 4, 7; addi 5, 4, -7; stw 5, 0(3); li 3, 2; blr
        (
            Isa::PowerPc,
            &[
                0x3880_0007,
                0x38a4_fff9,
                0x90a3_0000,
                0x3860_0002,
                0x4e80_0020,
            ],
        ),
        // mov r1, #2; cmp r1, #3; mov r0, #7; bx lr
        (
            Isa::Arm32,
            &[0xe3a0_1002, 0xe351_0003, 0xe3a0_0007, 0xe12f_ff1e],
        ),
        // li 4, 7; ori 5, 4, 8; stw 5, 0(3); li 3, 2; blr
        (
            Isa::PowerPc,
            &[
                0x3880_0007,
                0x6085_0008,
                0x90a3_0000,
                0x3860_0002,
                0x4e80_0020,
            ],
        ),
        // li v1, 2; jr ra; addiu v0, v1, 5
        (Isa::Mips32, &[0x2403_0002, 0x03e0_0008, 0x2462_0005]),
        // lui v1, 0x1234; ori a1, v1, 0x5678; sw a1, 0(a0); jr ra; li v0, 5
        (
            Isa::Mips32,
            &[
                0x3c03_1234,
                0x3465_5678,
                0xac85_0000,
                0x03e0_0008,
                0x2402_0005,
            ],
        ),
        // li a1, 2; bnez a0, 1f; li a0, 7; ret; 1: mv a0, a1; ret
        (
            Isa::RiscV32,
            &[
                0x0020_0593,
                0x0005_1663,
                0x0070_0513,
                0x0000_8067,
                0x0005_8513,
                0x0000_8067,
            ],
        ),
        // bnez a0, 1f; li a1, 2; li a0, 7; j 2f; 1: li a0, 5; 2: ret
        (
            Isa::RiscV32,
            &[
                0x0005_1863,
                0x0020_0593,
                0x0070_0513,
                0x0080_006f,
                0x0050_0513,
                0x0000_8067,
            ],
        ),
        // mov r1, #2; mov r0, #7; svc #0; bx lr
        (
            Isa::Arm32,
            &[0xe3a0_1002, 0xe3a0_0007, 0xef00_0000, 0xe12f_ff1e],
        ),
        // mov edx, 3; mov eax, 4; int 0x80; ret
        (
            Isa::I386,
            &[0x0000_03ba, 0x0004_b800, 0x80cd_0000, 0x9090_90c3],
        ),
    ];
    for (isa, words) in cases {
        assert!(
            !returns_two_words(isa, words, &[(0, "f")]),
            "{isa:?} {words:x?}"
        );
    }
    // f: mov r1, #2; mov r0, #7; b g; g: add r0, r0, r1; bx lr
    let words = [
        0xe3a0_1002,
        0xe3a0_0007,
        0xeaff_ffff,
        0xe080_0001,
        0xe12f_ff1e,
    ];
    assert!(!returns_two_words(
        Isa::Arm32,
        &words,
        &[(0, "f"), (12, "g")]
    ));
}
