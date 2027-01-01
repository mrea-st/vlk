use super::*;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::RegRef;

#[test]
fn horn_clauses_relate_unmodeled_applications_by_their_arguments() {
    let mut script = Script::default();
    let [x, y] = ["x", "y"].map(|name| script.declare(name, BITS));
    let op = Operation::Crc32 {
        castagnoli: false,
        bits: 8,
    };
    let a = script.function(op, &[x]);
    let b = script.function(op, &[y]);
    let (query, _) = script.query(script.terms.test("distinct", &[a, b]));
    assert!(query.contains("(declare-fun op1_Crc32"), "{query}");
    let t = &script.terms;
    let (clause, ..) = script.clause(t.boolean(true), t.equal(a, b));
    let [a, b] = [a, b].map(|term| t.text(term));
    assert!(!clause.contains("op1_"), "{clause}");
    assert!(
        clause.contains(&format!("(=> (and true (= y x)) (= {b} {a}))")),
        "{clause}"
    );
}

fn assign(index: RegisterIndex, width: u8, value: Expr) -> Stmt {
    Stmt::assign(RegRef::new(index, width), value)
}

fn answer(prefix: &[Stmt], before: &Stmt, after: &Stmt) -> Option<Answer> {
    let _serial = SERIAL.lock().expect("serial validation tests");
    begin("test", |_| true);
    Block::after(prefix).rewrite("test", ApplicationKey::default(), before, after);
    let recorded = take();
    assert!(recorded.skipped.is_empty(), "{:?}", recorded.skipped);
    let mut answers = solve(
        &recorded.obligations,
        1,
        50_000_000,
        &[Strategy::WordLevel, Strategy::Integer],
        None,
        &|_, _, _| {},
    );
    assert!(answers.len() <= 1, "one rewrite records one obligation");
    answers.pop().flatten()
}

static SERIAL: Mutex<()> = Mutex::new(());

fn refuted(answer: Option<Answer>) -> bool {
    matches!(answer, Some(Answer::Counterexample(_)))
}

/// The whole-function verdict on rewriting a function returning
/// `before` to one returning `after`, on `isa`.
fn verdict_on(isa: vlk_base::target::Isa, before: Expr, after: Expr) -> product::Verdict {
    verdict_returning(isa, [(before, Expr::reg(1, 64)), (after, Expr::reg(1, 64))])
}

/// The same for functions that compute a value into r1 and return
/// another.
fn verdict_returning(isa: vlk_base::target::Isa, sides: [(Expr, Expr); 2]) -> product::Verdict {
    let [before, after] =
        sides.map(|(value, returned)| vec![assign(1, 64, value), Stmt::ret(returned)]);
    whole_verdict(isa, false, [before, after])
}

/// The whole-function verdict on rewriting a function of one block of
/// `isa` with the statements of the first side to the second's.
fn whole_verdict(
    isa: vlk_base::target::Isa,
    big_endian: bool,
    sides: [Vec<Stmt>; 2],
) -> product::Verdict {
    let application = application_of_blocks(isa, big_endian, sides);
    product::check(&application, 50_000_000, 1_000_000_000)
}

fn application_of_blocks(
    isa: vlk_base::target::Isa,
    big_endian: bool,
    sides: [Vec<Stmt>; 2],
) -> product::Application {
    let [before, after] =
        sides.map(|stmts| zero_divisors(vec![vlk_ir::ir::Block { start: 0, stmts }], isa));
    product::Application {
        site: "test",
        tag: String::new(),
        index: Default::default(),
        before,
        after,
        unmodeled: None,
        other_words: false,
        narrowed: None,
        compared: BTreeMap::new(),
        faulting_division: false,
        addressed_saves: false,
        own_return: BTreeMap::new(),
        stack_guard: false,
        frame_disputed: false,
        landing_pads: Vec::new(),
        separated: None,
        narrow_stack: None,
        big_endian,
        stack_entries: (vlk_arch::arch::stack_pointer(isa), Default::default()),
        private_frame: None,
        unseen_frame: None,
        private_first: false,
        frame_addresses: Default::default(),
        frames: None,
        convention: vlk_types::types::Convention::SysV,
        entry_alignment: None,
        returned: Some(64),
        narrow_results: BTreeSet::new(),
        single_arguments: BTreeMap::new(),
        declared_calls: BTreeSet::new(),
        passing_by: BTreeSet::new(),
        scratch_reads: BTreeMap::new(),
        narrow_registers: BTreeSet::new(),
        entry_pairs: BTreeMap::new(),
        entry_halves: BTreeMap::new(),
        entry_extensions: BTreeMap::new(),
        typed_parameters: BTreeSet::new(),
        result_extensions: Default::default(),
        constant_reads: BTreeMap::new(),
        loaded: Vec::new(),
        unset_on_entry: BTreeSet::new(),
        variable_arguments: BTreeSet::new(),
        list_fields: Vec::new(),
        spills: None,
        own_arguments: None,
        unreached: BTreeSet::new(),
        first: None,
    }
}

#[test]
fn memory_of_either_byte_order_is_checked() {
    use vlk_base::target::Isa;
    if !vlk_smt::smt::z3_available("rewrite validation") {
        return;
    }
    let r = |index| Expr::reg(index, 64);
    let load = |offset, width, signed| Expr::Load {
        addr: Box::new(Expr::unfolded(BinOp::Add, r(0), Expr::number(offset))),
        width,
        signed,
    };
    let ret = |value| Stmt::ret(value);
    let store = Stmt::store(r(0), r(1), 4);
    let byte = |shift| {
        Expr::unfolded(
            BinOp::And,
            Expr::unfolded(BinOp::Shr, r(1), Expr::number(shift)),
            Expr::number(0xff),
        )
    };
    // The byte stored first is the high one when memory holds the most
    // significant byte first, and the low one otherwise.
    for isa in [Isa::Mips32, Isa::Mips64, Isa::PowerPc] {
        for (big_endian, first, last) in [(true, 24, 0), (false, 0, 24)] {
            let verdict = |offset, shift| {
                whole_verdict(
                    isa,
                    big_endian,
                    [
                        vec![store.clone(), ret(load(offset, 1, false))],
                        vec![store.clone(), ret(byte(shift))],
                    ],
                )
            };
            assert!(matches!(verdict(0, first), product::Verdict::Proved));
            assert!(matches!(verdict(3, last), product::Verdict::Proved));
            assert!(matches!(
                verdict(0, last),
                product::Verdict::NotProved { .. }
            ));
        }
        // A value loaded whole reads back what was stored, and a signed
        // halfword takes its sign from the byte it reads first.
        let word = |big_endian, value| {
            whole_verdict(
                isa,
                big_endian,
                [
                    vec![store.clone(), ret(value)],
                    vec![
                        store.clone(),
                        ret(Expr::unfolded(BinOp::And, r(1), Expr::number(0xffff_ffff))),
                    ],
                ],
            )
        };
        assert!(matches!(
            word(true, load(0, 4, false)),
            product::Verdict::Proved
        ));
        let halfword = |big_endian, shift| {
            whole_verdict(
                isa,
                big_endian,
                [
                    vec![store.clone(), ret(load(0, 2, true))],
                    vec![
                        store.clone(),
                        ret(Expr::SignExtend {
                            value: Box::new(Expr::unfolded(
                                BinOp::Or,
                                Expr::unfolded(BinOp::Shl, byte(shift), Expr::number(8)),
                                byte(shift - 8),
                            )),
                            width: 2,
                        }),
                    ],
                ],
            )
        };
        assert!(matches!(halfword(true, 24), product::Verdict::Proved));
        assert!(matches!(
            halfword(false, 24),
            product::Verdict::NotProved { .. }
        ));
    }
}

#[test]
fn a_zero_divisor_gives_what_the_architecture_computes() {
    use vlk_base::target::Isa;
    if !vlk_smt::smt::z3_available("rewrite validation") {
        return;
    }
    let proved = |verdict| matches!(verdict, product::Verdict::Proved);
    let refuted = |verdict| matches!(verdict, product::Verdict::NotProved { .. });
    let r = |index| Expr::reg(index, 64);
    let division = |op| Expr::unfolded(op, r(0), r(2));
    let when_zero = |value, op| Expr::choice(Cond::Eq, r(2), Expr::number(0), value, division(op));
    // On x86 and WebAssembly a zero divisor faults, and nothing after it is compared...
    for isa in [Isa::X86_64, Isa::Wasm32] {
        assert!(proved(verdict_on(
            isa,
            division(BinOp::DivU),
            when_zero(Expr::number(7), BinOp::DivU)
        )));
    }
    // ...but elsewhere the quotient and remainder are values.
    for (isa, quotient) in [
        (Isa::AArch64, 0),
        (Isa::Arm32, 0),
        (Isa::RiscV32, u64::MAX),
        (Isa::RiscV64, u64::MAX),
    ] {
        for op in [BinOp::DivU, BinOp::DivS] {
            assert!(
                proved(verdict_on(
                    isa,
                    division(op),
                    when_zero(Expr::number(quotient), op)
                )),
                "{isa:?} {op:?}"
            );
            assert!(
                refuted(verdict_on(
                    isa,
                    division(op),
                    when_zero(Expr::number(7), op)
                )),
                "{isa:?} {op:?}"
            );
        }
        for op in [BinOp::ModU, BinOp::ModS] {
            assert!(
                proved(verdict_on(isa, division(op), when_zero(r(0), op))),
                "{isa:?} {op:?}"
            );
            assert!(
                refuted(verdict_on(
                    isa,
                    division(op),
                    when_zero(Expr::number(0), op)
                )),
                "{isa:?} {op:?}"
            );
        }
    }
    // MIPS and PowerPC leave the result undefined, so any value refines it,
    // but the function goes on past it: what follows is compared.
    for isa in [Isa::Mips32, Isa::Mips64, Isa::PowerPc, Isa::PowerPc64] {
        assert!(proved(verdict_on(
            isa,
            division(BinOp::DivU),
            when_zero(Expr::number(7), BinOp::DivU)
        )));
        // Any other divisor gives the quotient.
        for wrong in [division(BinOp::ModU), Expr::number(0)] {
            assert!(
                refuted(verdict_on(isa, division(BinOp::DivU), wrong.clone())),
                "{isa:?} {wrong:?}"
            );
        }
    }
    let exploited = Expr::choice(Cond::Eq, r(2), Expr::number(0), Expr::number(5), r(2));
    for (isa, kept) in [
        (Isa::X86_64, true),
        (Isa::Mips32, false),
        (Isa::Mips64, false),
        (Isa::PowerPc, false),
        (Isa::PowerPc64, false),
        (Isa::AArch64, false),
    ] {
        let verdict = verdict_returning(
            isa,
            [
                (division(BinOp::DivU), r(2)),
                (division(BinOp::DivU), exploited.clone()),
            ],
        );
        assert_eq!(proved(verdict), kept, "{isa:?}");
    }
    // RV32 divides its registers as words.
    let word = |op| Expr::unfolded(op, Expr::reg(0, 32), Expr::reg(2, 32));
    let when_zero = |value| {
        Expr::choice(
            Cond::Eq,
            Expr::reg(2, 32),
            Expr::number(0),
            Expr::number(value),
            word(BinOp::DivU),
        )
    };
    let verdict = |value| verdict_on(Isa::RiscV32, word(BinOp::DivU), when_zero(value));
    assert!(proved(verdict(u64::from(u32::MAX))));
    assert!(refuted(verdict(0)));
    // A division by a constant other than zero is left as it is.
    let mut by_three = Expr::unfolded(BinOp::DivU, r(0), Expr::number(3));
    guard_divisions(&mut by_three, ZeroDivisor::Zero);
    assert_eq!(by_three, Expr::unfolded(BinOp::DivU, r(0), Expr::number(3)));
}

#[test]
fn a_quotient_recovered_from_a_reciprocal_is_proved() {
    if !vlk_smt::smt::z3_available("rewrite validation") {
        return;
    }
    // udiv3: the low word times 0xaaaaaaab, shifted right by 33.
    let word = || Expr::unfolded(BinOp::And, Expr::reg(0, 64), Expr::number(0xffff_ffff));
    let product = Expr::unfolded(BinOp::Mul, word(), Expr::number(0xaaaa_aaab));
    let scaled = Expr::unfolded(BinOp::Shr, product, Expr::number(33));
    let quotient = |divisor| Expr::unfolded(BinOp::DivU, word(), Expr::number(divisor));
    assert_eq!(
        answer(
            &[],
            &assign(1, 64, scaled.clone()),
            &assign(1, 64, quotient(3))
        ),
        Some(Answer::Proved)
    );
    // Over integers only proofs are taken; the word-level search finds
    // the counterexample to a wrong divisor.
    assert!(refuted(answer(
        &[],
        &assign(1, 64, scaled),
        &assign(1, 64, quotient(5))
    )));
}

#[test]
fn rewrites_are_checked_against_the_statements_before_them() {
    if !vlk_smt::smt::z3_available("rewrite validation") {
        return;
    }
    let r = |index| Expr::reg(index, 64);
    let sum = |index, k| Expr::unfolded(BinOp::Add, r(index), Expr::number(k));
    assert!(refuted(answer(
        &[],
        &assign(1, 64, sum(0, 1)),
        &assign(1, 64, sum(0, 2))
    )));
    // A constant the block assigned before the statement is known...
    let five = assign(3, 64, Expr::number(5));
    assert_eq!(
        answer(
            std::slice::from_ref(&five),
            &assign(4, 64, sum(3, 1)),
            &assign(4, 64, Expr::number(6))
        ),
        Some(Answer::Proved)
    );
    // ...until something the block does not model may change it.
    let unknown = Stmt::from(StmtKind::Unsupported {
        text: String::new(),
        writes: None,
        reads: None,
    });
    assert!(refuted(answer(
        &[five, unknown],
        &assign(4, 64, sum(3, 1)),
        &assign(4, 64, Expr::number(6))
    )));
    // Only the bits the destination keeps are compared.
    assert_eq!(
        answer(&[], &assign(1, 32, sum(0, 1 << 32)), &assign(1, 32, r(0))),
        Some(Answer::Proved)
    );
    assert!(refuted(answer(
        &[],
        &assign(1, 64, sum(0, 1 << 32)),
        &assign(1, 64, r(0))
    )));
    // A division by zero may not become a value.
    assert!(refuted(answer(
        &[],
        &assign(
            1,
            64,
            Expr::unfolded(
                BinOp::Mul,
                Expr::unfolded(BinOp::DivU, r(0), r(2)),
                Expr::number(0)
            )
        ),
        &assign(1, 64, Expr::number(0))
    )));
    let store = Stmt::store(r(0), r(1), 8);
    let load = Expr::load(r(0), 8);
    assert_eq!(
        answer(&[store], &assign(2, 64, load), &assign(2, 64, r(1))),
        Some(Answer::Proved)
    );
    // A branch keeps the truth of its condition, not its operands.
    let branch = |cond, lhs, rhs| Stmt::brif(cond, lhs, rhs, 0x10);
    assert_eq!(
        answer(
            &[],
            &branch(Cond::Lt, r(0), r(1)),
            &branch(Cond::Gt, r(1), r(0))
        ),
        Some(Answer::Proved)
    );
    assert!(refuted(answer(
        &[],
        &branch(Cond::Lt, r(0), r(1)),
        &branch(Cond::Cc, r(0), r(1))
    )));
}

#[test]
fn a_repeated_query_keeps_its_application() {
    let _serial = SERIAL.lock().expect("serial validation tests");
    begin("test", |_| true);
    let (before, after) = (
        assign(1, 64, Expr::reg(0, 64)),
        assign(1, 64, Expr::reg(2, 64)),
    );
    Block::after(&[]).rewrite("test", key(1), &before, &after);
    Block::after(&[]).rewrite("test", key(2), &before, &after);
    let recorded = take();
    assert_eq!(recorded.obligations.len(), 1);
    let [repeat] = &recorded.repeats[..] else {
        panic!("{:?}", recorded.repeats);
    };
    assert_eq!(repeat.application, key(2));
    assert_eq!(repeat.key, recorded.obligations[0].key);
}

#[test]
fn reordered_blocks_go_to_the_whole_check() {
    let _serial = SERIAL.lock().expect("serial validation tests");
    let block = |start| vlk_ir::ir::Block {
        start,
        stmts: vec![assign(0, 64, Expr::number(start))],
    };
    let mut before = FunctionIr::single_block(vlk_base::target::Isa::X86_64, Vec::new());
    *before.code.blocks = vec![block(0x10), block(0x20), block(0x30)];
    let mut ir = before.clone();
    *ir.code.blocks = vec![block(0x10), block(0x30), block(0x20)];
    begin("test", |_| true);
    applied(
        "test",
        0,
        before,
        &ir,
        &vlk_analysis::observer::Callees::default(),
    );
    let recorded = take();
    assert!(
        recorded
            .skipped
            .contains_key(&("test", "blocks were reordered".to_owned())),
        "{:?}",
        recorded.skipped
    );
    assert!(recorded.unchecked.contains(&ApplicationKey::default()));
}

/// The whole-function application `applied` makes of a pass that turned
/// `before` into `after`.
fn whole_application(before: FunctionIr, after: &FunctionIr) -> product::Application {
    application_of("test", before, after)
}

fn application_of(
    site: &'static str,
    before: FunctionIr,
    after: &FunctionIr,
) -> product::Application {
    application_with(site, before, after, &Default::default())
}

fn application_with(
    site: &'static str,
    before: FunctionIr,
    after: &FunctionIr,
    callees: &vlk_analysis::observer::Callees,
) -> product::Application {
    let _serial = SERIAL.lock().expect("serial validation tests");
    let taken = std::sync::Arc::new(Mutex::new(Vec::new()));
    let sink = std::sync::Arc::clone(&taken);
    begin("test", |_| true);
    revisit(
        "test",
        BTreeSet::from([key_of(&before, 0)]),
        move |application| {
            sink.lock().expect("applications").push(application);
        },
    );
    applied(site, 0, before, after, callees);
    take();
    let mut taken = taken.lock().expect("applications");
    assert_eq!(taken.len(), 1, "the application goes to the whole check");
    taken.pop().expect("one application")
}

#[test]
fn a_call_through_a_declared_pointer_passes_all_that_the_declaration_names() {
    use vlk_ir::ir::Call;
    use vlk_types::types::Convention;
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let registers = Convention::SysV.arguments();
    let of = |args: Option<Vec<Expr>>, told: bool| {
        let mut call = Call {
            target: None,
            through: Some(Expr::reg(registers[5], 64)),
            args,
            floats_named: told,
            undecided: !told,
            ..Call::to(0, Convention::SysV)
        };
        call.set_outputs(Vec::new());
        let call = Stmt::from(call).with_origin(Some(0x10));
        let ret = Stmt::ret(Expr::number(0));
        FunctionIr::single_block(vlk_base::target::Isa::X86_64, vec![call, ret])
    };
    let whole = |register: &RegisterIndex| Expr::reg(*register, 64);
    let named = |count: usize| Some(registers[..count].iter().map(whole).collect::<Vec<_>>());
    let application = |before, after: &FunctionIr, declared: Option<usize>| {
        let pointer_arguments = declared.map(|count| {
            let values = registers[..count].iter().map(whole).collect();
            let renamed = false;
            let convention = Convention::SysV;
            let arguments = PointerArguments {
                values,
                convention,
                renamed,
            };
            (0x10, arguments)
        });
        let callees = vlk_analysis::observer::Callees {
            pointer_arguments: pointer_arguments.into_iter().collect(),
            ..Default::default()
        };
        application_with("test", before, after, &callees)
    };
    let verdict = |before, args, declared: Option<usize>| {
        let application = application(of(before, false), &of(args, true), declared);
        product::check(&application, 50_000_000, 1_000_000_000)
    };
    for before in [None, named(2), named(3)] {
        let application = application(of(before.clone(), false), &of(named(2), true), Some(2));
        let check = product::check_measured(&application, 50_000_000, 1_000_000_000, None, None);
        assert_eq!(check.verdict, product::Verdict::Proved, "{before:?}");
        let assumed = product::Assumption::DeclaredPointer;
        assert!(check.assumed.contains(&assumed), "{before:?}");
    }
    // The address of a result in memory is the first of them: the list of the declared
    // parameters alone is one short.
    let short = verdict(None, named(1), Some(2));
    assert_ne!(short, product::Verdict::Proved);
    // So is one that leaves out an argument that is zero.
    let zero = |mut ir: FunctionIr| {
        let second = RegRef {
            index: registers[1],
            width: 64,
        };
        let set = Stmt::assign(second, Expr::number(0));
        ir.code.blocks[0].stmts.insert(0, set);
        ir
    };
    let short = application(zero(of(None, false)), &zero(of(named(1), true)), Some(2));
    let short = product::check(&short, 50_000_000, 1_000_000_000);
    assert_ne!(short, product::Verdict::Proved);
    let swapped = named(2).map(|args| args.into_iter().rev().collect());
    let swapped = verdict(None, swapped, Some(2));
    assert!(
        matches!(swapped, product::Verdict::NotProved { .. }),
        "{swapped:?}"
    );
    for (args, declared) in [(named(2), None), (named(3), Some(2))] {
        let verdict = verdict(None, args, declared);
        assert_ne!(verdict, product::Verdict::Proved, "{declared:?}");
    }
}

#[test]
fn a_call_passes_two_words_as_the_value_they_are_the_halves_of() {
    use vlk_ir::ir::Call;
    use vlk_types::types::Convention;
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A register of the machine holds one word.
    let whole = RegRef {
        index: vlk_ir::ir::VARIABLE_BASE,
        width: 64,
    };
    let value = || Expr::reg(whole.index, 64);
    let low = || Expr::bin(BinOp::And, value(), Expr::number(0xffff_ffff));
    let high = || Expr::bin(BinOp::Shr, value(), Expr::number(32));
    let arm = (vlk_base::target::Isa::Arm32, Convention::Aapcs32);
    let check_at = |(isa, convention), first, before: Vec<Expr>, after: Vec<Expr>, left_out| {
        let of = |args: Vec<Expr>| {
            let call = Call {
                args: Some(args),
                floats_named: true,
                ..Call::to(0x1000, convention)
            };
            let call = Stmt::from(call).with_origin(Some(0x10));
            let set = Stmt::assign(whole, Expr::load(Expr::reg(4, 64), 8));
            FunctionIr::single_block(isa, vec![set, call, Stmt::ret(Expr::number(0))])
        };
        let (before, after) = (of(before), of(after));
        let pair = WordPair { first, left_out };
        let block = before.code.blocks[0].start;
        let callees = vlk_analysis::observer::Callees {
            joined_arguments: BTreeMap::from([((block, 0x10), vec![pair])]),
            ..Default::default()
        };
        let application = application_with("test", before, &after, &callees);
        product::check_measured(&application, 50_000_000, 1_000_000_000, None, None)
    };
    let check = |before, after, left_out| check_at(arm, 2, before, after, left_out);
    let one = || Expr::number(1);
    let other = || Expr::reg(1, 32);
    let words = || vec![one(), other(), low(), high()];
    let kept = check(words(), vec![one(), other(), value()], false);
    assert_eq!(kept.verdict, product::Verdict::Proved);
    let passed_by = product::Assumption::PassedByScratch;
    assert!(!kept.assumed.contains(&passed_by));
    let left_out = check(words(), vec![one(), value()], true);
    assert_eq!(left_out.verdict, product::Verdict::Proved);
    assert!(left_out.assumed.contains(&passed_by));
    let swapped = vec![one(), other(), high(), low()];
    for (before, after, left_out) in [
        (swapped, vec![one(), other(), value()], false),
        (words(), vec![one(), other(), low()], false),
        (words(), vec![one(), value()], false),
    ] {
        let check = check(before, after, left_out);
        assert_ne!(check.verdict, product::Verdict::Proved);
    }
    // Two arguments after a value of two words, the pair is aligned; one after it, not.
    let long = || vec![value(), one(), other(), low(), high()];
    let after_long = check_at(arm, 3, long(), vec![value(), one(), value()], true);
    assert_eq!(after_long.verdict, product::Verdict::Proved);
    let long = || vec![value(), other(), low(), high()];
    let i386 = (vlk_base::target::Isa::I386, Convention::Regparm);
    let odd = vec![one(), other(), other(), low(), high()];
    let start = vec![low(), high()];
    for (target, first, before, after) in [
        (arm, 3, odd, vec![one(), other(), value()]),
        (arm, 1, vec![other(), low(), high()], vec![value()]),
        (arm, 0, start, vec![value()]),
        (arm, 2, long(), vec![value(), value()]),
        (i386, 2, words(), vec![one(), value()]),
    ] {
        let check = check_at(target, first, before, after, true);
        assert_ne!(check.verdict, product::Verdict::Proved, "at {first}");
    }
}

/// The callee finds what follows an argument in the next register or slot, so that the words of
/// each count, also where one of them is zero.
#[test]
fn a_call_passes_each_argument_in_as_many_words() {
    use vlk_ir::ir::Call;
    use vlk_types::types::Convention;
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let variable = RegRef {
        index: vlk_ir::ir::VARIABLE_BASE,
        width: 64,
    };
    let word = || Expr::reg(4, 32);
    let low = |value| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
    let high = |value| Expr::bin(BinOp::Shr, value, Expr::number(32));
    let value = || Expr::reg(variable.index, 64);
    let check = |set: &Expr, before: Vec<Expr>, after: Vec<Expr>, pair: Option<WordPair>, known| {
        let of = |args| {
            let call = Call {
                args: Some(args),
                floats_named: true,
                ..Call::to(0x1000, Convention::Aapcs32)
            };
            let call = Stmt::from(call).with_origin(Some(0x10));
            let set = Stmt::assign(variable, set.clone());
            let stack = Expr::bin(BinOp::Sub, Expr::reg(13, 64), Expr::number(16));
            let stack = Stmt::assign(
                RegRef {
                    index: 13,
                    width: 64,
                },
                stack,
            );
            let stmts = vec![stack, set, call, Stmt::ret(Expr::number(0))];
            let mut ir = FunctionIr::single_block(vlk_base::target::Isa::Arm32, stmts);
            if known {
                ir.callee_mut(0x1000).wide.insert(1);
            }
            ir
        };
        let (before, after) = (of(before), of(after));
        let block = before.code.blocks[0].start;
        let callees = vlk_analysis::observer::Callees {
            joined_arguments: pair
                .map(|pair| ((block, 0x10), vec![pair]))
                .into_iter()
                .collect(),
            ..Default::default()
        };
        let application = application_with("test", before, &after, &callees);
        product::check(&application, 50_000_000, 1_000_000_000)
    };
    let one = || Expr::number(1);
    // Never negative and below 2^32, which only the solver finds.
    let even = Expr::bin(
        BinOp::Sub,
        low(word()),
        Expr::bin(BinOp::And, word(), Expr::number(1)),
    );
    let (wide, narrow) = (vec![one(), value()], vec![one(), low(value())]);
    let refused = check(&even, wide.clone(), narrow.clone(), None, false);
    assert!(
        matches!(&refused, product::Verdict::NotProved { what, .. } if what == product::OTHER_WORDS),
        "{refused:?}"
    );
    // The parameter the callee declares has two words whatever the call lists.
    let declared = check(&even, wide, narrow, None, true);
    assert_eq!(declared, product::Verdict::Proved);
    // The words of a value are two where the register it is in holds only one.
    let pair = WordPair {
        first: 2,
        left_out: false,
    };
    let register = || Expr::reg(4, 64);
    let words = vec![one(), word(), low(register()), high(register())];
    let short = vec![one(), word(), low(register())];
    let refused = check(&word(), words, short, Some(pair), false);
    assert!(
        matches!(&refused, product::Verdict::NotProved { what, .. } if what == product::OTHER_WORDS),
        "{refused:?}"
    );
    // A variable of 64 bits that only a word is assigned to is one.
    let single = check(
        &word(),
        vec![one(), value()],
        vec![one(), word()],
        None,
        false,
    );
    assert_eq!(single, product::Verdict::Proved);
    // So is a difference of words that is never negative, without the mask it had.
    let difference = || {
        let odd = Expr::bin(BinOp::And, word(), Expr::number(1));
        Expr::bin(BinOp::Sub, word(), odd)
    };
    let unmasked = check(
        &word(),
        vec![one(), low(difference())],
        vec![one(), difference()],
        None,
        false,
    );
    assert_eq!(unmasked, product::Verdict::Proved);
    // An address in the frame is one, whatever its offset.
    let slot = || {
        Expr::bin(
            BinOp::Add,
            Expr::reg(13, 64),
            Expr::number(8_u64.wrapping_neg()),
        )
    };
    let address = check(
        &slot(),
        vec![one(), low(value())],
        vec![one(), slot()],
        None,
        false,
    );
    assert_eq!(address, product::Verdict::Proved);
}

#[test]
fn a_call_that_lists_more_passes_what_its_callee_finds_on_the_stack() {
    use vlk_ir::ir::Call;
    use vlk_types::types::Convention;
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let word = |at: u64, width: u8| Expr::Load {
        addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::number(at))),
        width,
        signed: false,
    };
    let verdict_from = |unnamed: bool, convention: Convention, further: &[Expr]| {
        let named = [Expr::reg(0, 64), Expr::reg(1, 64)];
        let of = |further: &[Expr]| {
            let listed = !(unnamed && further.is_empty());
            let mut call = Call {
                args: listed.then(|| named.iter().chain(further).cloned().collect()),
                floats_named: true,
                ..Call::to(0x1000, convention)
            };
            call.set_outputs(Vec::new());
            let store = Stmt::from(StmtKind::Store {
                addr: Expr::reg(31, 64),
                value: Expr::reg(2, 64),
                width: 8,
            });
            let call = Stmt::from(call).with_origin(Some(0x10));
            let ret = Stmt::ret(Expr::number(0));
            FunctionIr::single_block(vlk_base::target::Isa::AArch64, vec![store, call, ret])
        };
        let application = application_with("test", of(&[]), &of(further), &Default::default());
        product::check(&application, 50_000_000, 1_000_000_000)
    };
    let verdict = |convention, further: &[Expr]| verdict_from(false, convention, further);
    let apple = Convention::AppleArm64;
    for further in [vec![word(0, 8)], vec![word(0, 4), word(8, 8)]] {
        for unnamed in [false, true] {
            let verdict = verdict_from(unnamed, apple, &further);
            assert_eq!(verdict, product::Verdict::Proved);
        }
    }
    let other = verdict_from(true, apple, &[word(8, 8)]);
    assert!(
        matches!(other, product::Verdict::NotProved { .. }),
        "{other:?}"
    );
    let other = verdict(apple, &[word(8, 8)]);
    assert!(
        matches!(other, product::Verdict::NotProved { .. }),
        "{other:?}"
    );
    // A value of no known place on the stack, and a convention that has registers left.
    for (convention, further) in [(apple, Expr::reg(2, 64)), (Convention::Aapcs64, word(0, 8))] {
        let verdict = verdict(convention, &[further]);
        assert!(
            matches!(verdict, product::Verdict::Unchecked(_)),
            "{verdict:?}"
        );
    }
}

#[test]
fn a_call_that_lists_more_than_its_registers_passes_the_words_of_the_stack() {
    use vlk_ir::ir::Call;
    use vlk_types::types::Convention;
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let word = |at: u64| {
        Expr::load(
            Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::number(at)),
            8,
        )
    };
    let verdict = |listed: usize, kept: Expr| {
        let of = |further: Option<Expr>| {
            let named = (0..listed as RegisterIndex).map(|index| Expr::reg(index, 64));
            let mut call = Call {
                args: Some(named.chain(further).collect()),
                ..Call::to(0x1000, Convention::Aapcs64)
            };
            call.set_outputs(Vec::new());
            let stmts = vec![
                Stmt::store(word(8), Expr::reg(9, 64), 8),
                Stmt::assign(RegRef::new(10, 64), kept.clone()),
                Stmt::from(call).with_origin(Some(0x10)),
                Stmt::ret(Expr::number(0)),
            ];
            FunctionIr::single_block(vlk_base::target::Isa::AArch64, stmts)
        };
        let application = whole_application(of(None), &of(Some(Expr::reg(10, 64))));
        product::check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(verdict(8, word(0)), product::Verdict::Proved);
    let other = verdict(8, word(8));
    assert!(
        matches!(other, product::Verdict::NotProved { .. }),
        "{other:?}"
    );
    let registers_left = verdict(7, word(0));
    assert!(
        matches!(registers_left, product::Verdict::Unchecked(_)),
        "{registers_left:?}"
    );
}

#[test]
fn a_call_may_list_the_address_of_its_result_after_its_arguments() {
    use vlk_ir::ir::Call;
    use vlk_types::types::Convention;
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let isa = vlk_base::target::Isa::AArch64;
    let whole = |register: RegisterIndex| Expr::reg(register, 64);
    let of = |set: Option<Expr>, args: Option<Vec<Expr>>| {
        let mut call = Call {
            target: None,
            through: Some(whole(9)),
            args,
            ..Call::to(0, Convention::Aapcs64)
        };
        call.set_outputs(Vec::new());
        let set = set.map(|value| {
            Stmt::assign(
                RegRef {
                    index: 8,
                    width: 64,
                },
                value,
            )
        });
        let call = Stmt::from(call).with_origin(Some(0x10));
        let stmts = set.into_iter().chain([call, Stmt::ret(Expr::number(0))]);
        FunctionIr::single_block(isa, stmts.collect())
    };
    let verdict = |before: Option<Vec<Expr>>, set: Expr, args: Vec<Expr>| {
        let before = of(Some(whole(1)), before);
        let application = whole_application(before, &of(Some(set), Some(args)));
        product::check(&application, 50_000_000, 1_000_000_000)
    };
    for before in [None, Some(vec![whole(0)])] {
        let listed = verdict(before.clone(), whole(1), vec![whole(0), whole(8)]);
        assert_eq!(listed, product::Verdict::Proved, "{before:?}");
        let other = verdict(before.clone(), whole(2), vec![whole(0), whole(8)]);
        assert!(
            matches!(other, product::Verdict::NotProved { .. }),
            "{before:?} {other:?}"
        );
        let other = verdict(before.clone(), whole(1), vec![whole(0), whole(10)]);
        assert_ne!(other, product::Verdict::Proved, "{before:?}");
    }
    // A last argument may come from that register and be no such address.
    let before = Some(vec![whole(0), whole(1)]);
    let copied = verdict(before.clone(), whole(1), vec![whole(0), whole(8)]);
    assert_eq!(copied, product::Verdict::Proved);
    let other = verdict(before, whole(2), vec![whole(0), whole(8)]);
    assert!(
        matches!(other, product::Verdict::NotProved { .. }),
        "{other:?}"
    );
}

fn returning(value: Expr) -> FunctionIr {
    FunctionIr::single_block(vlk_base::target::Isa::X86_64, vec![Stmt::ret(value)])
}

#[test]
fn the_original_side_keeps_the_function_it_was_given() {
    let before = returning(Expr::reg(0, 64));
    let mut after = returning(Expr::reg(0, 32));
    after.declaration.ret_type = vlk_types::types::CType::U32;
    after.declaration.entry_extensions.insert(
        0,
        vlk_types::types::Extension {
            bits: 32,
            width: 64,
            signed: true,
        },
    );
    let application = whole_application(before.clone(), &after);
    assert_eq!(
        application.unmodeled,
        Some("the pass changed what the function takes of its callers or callees")
    );
    assert!(application.entry_extensions.is_empty());
    assert_eq!(application.returned, Some(32));
    assert!(application.narrowed.is_some());
    assert!(matches!(
        product::check(&application, 50_000_000, 1_000_000_000),
        product::Verdict::Unchecked(_)
    ));

    let mut win64 = before.clone();
    win64.declaration.convention = vlk_types::types::Convention::Win64;
    let application = whole_application(before, &win64);
    assert_eq!(
        application.unmodeled,
        Some("the pass changed the function's convention")
    );
    assert_eq!(application.convention, vlk_types::types::Convention::SysV);
}

#[test]
fn a_parameter_either_side_reads_enters_as_its_registers() {
    let pair = vlk_ir::ir::PARAMETER_BASE;
    let mut before = returning(Expr::reg(pair, 64));
    before.isa = vlk_base::target::Isa::Arm32;
    before.declaration.params.push(vlk_types::types::Param::new(
        pair,
        "a",
        vlk_types::types::CType::U64,
    ));
    let mut after = before.clone();
    after.declaration.params.clear();
    after.code.blocks[0].stmts[0] = Stmt::ret(Expr::unfolded(
        BinOp::Or,
        Expr::unfolded(BinOp::Shl, Expr::reg(1, 64), Expr::number(32)),
        Expr::unfolded(BinOp::And, Expr::reg(0, 64), Expr::number(0xffff_ffff)),
    ));
    let application = whole_application(before, &after);
    assert_eq!(application.unmodeled, None);
    assert_eq!(application.entry_pairs.get(&pair), Some(&(0, 1)));
}

#[test]
fn a_parameter_of_two_words_enters_in_the_pair_its_convention_names() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let (eax, ecx, edx) = (0, 1, 2);
    let checked = |first: RegisterIndex, low: RegisterIndex, high: RegisterIndex| {
        let pair = vlk_ir::ir::PARAMETER_BASE + first;
        let mut before = returning(Expr::reg(pair, 64));
        before.isa = vlk_base::target::Isa::I386;
        before.declaration.convention = vlk_types::types::Convention::Regparm;
        before.declaration.params.push(vlk_types::types::Param::new(
            pair,
            "a",
            vlk_types::types::CType::U64,
        ));
        let mut after = before.clone();
        after.code.blocks[0].stmts[0] = Stmt::ret(Expr::unfolded(
            BinOp::Or,
            Expr::unfolded(BinOp::Shl, Expr::reg(high, 64), Expr::number(32)),
            Expr::unfolded(BinOp::And, Expr::reg(low, 64), Expr::number(0xffff_ffff)),
        ));
        let application = whole_application(before, &after);
        product::check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(checked(eax, eax, edx), product::Verdict::Proved);
    assert_eq!(checked(edx, edx, ecx), product::Verdict::Proved);
    for (first, low, high) in [(eax, eax, ecx), (eax, edx, eax), (edx, edx, eax)] {
        let verdict = checked(first, low, high);
        assert!(
            matches!(verdict, product::Verdict::NotProved { .. }),
            "{verdict:?}"
        );
    }
}

#[test]
fn a_second_result_is_compared_by_its_place_in_the_return() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let results = |second: RegisterIndex| {
        Stmt::ret(Expr::Apply {
            op: Operation::Results,
            args: Box::new([Expr::reg(0, 64), Expr::reg(second, 64)]),
        })
    };
    let returning = |moved: RegisterIndex, returned: Stmt| {
        FunctionIr::single_block(
            vlk_base::target::Isa::X86_64,
            vec![assign(moved, 64, Expr::reg(6, 64)), returned],
        )
    };
    let before = returning(2, results(2));
    let boundary = Boundary {
        read: Some(BTreeMap::from([(
            2,
            boundary::Read {
                bits: 64,
                sure: true,
            },
        )])),
        places: {
            let mut places = Vec::new();
            boundary::result_places(&before, &mut places);
            places
        },
        ..Boundary::default()
    };
    let verdict = |before: &FunctionIr, after: &FunctionIr| {
        let application = product::Application {
            compared: compared(before, &boundary),
            ..whole_application(before.clone(), after)
        };
        product::check(&application, 50_000_000, 1_000_000_000)
    };
    let refuted = |verdict| matches!(verdict, product::Verdict::NotProved { .. });
    let renamed = returning(9, results(9));
    assert_eq!(verdict(&before, &renamed), product::Verdict::Proved);
    // Renamed by a pass before.
    assert_eq!(
        verdict(&renamed, &returning(10, results(10))),
        product::Verdict::Proved
    );
    assert!(refuted(verdict(&before, &returning(9, results(7)))));
    // A result a caller reads that the return does not name.
    let alone = Stmt::ret(Expr::reg(0, 64));
    assert!(refuted(verdict(
        &returning(2, alone.clone()),
        &returning(9, alone)
    )));
}

#[test]
fn what_a_piece_of_its_callers_leaves_in_a_preserved_register_is_compared_by_its_place() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let leaving = |stmts: Vec<Stmt>, returned: Expr| {
        let stmts = [stmts, vec![Stmt::ret(returned)]].concat();
        FunctionIr::single_block(vlk_base::target::Isa::X86_64, stmts)
    };
    let set = || vec![assign(3, 64, Expr::reg(6, 64))];
    let before = leaving(set(), Expr::reg(3, 64));
    let boundary = |of: &FunctionIr| {
        let mut places = Vec::new();
        boundary::result_places(of, &mut places);
        Boundary {
            returns: boundary::Returned {
                left: BTreeMap::from([(3, boundary::Return::Changed)]),
                ..Default::default()
            },
            places,
            ..Boundary::default()
        }
    };
    let proved = |before: &FunctionIr, after: &FunctionIr| {
        let application = product::Application {
            compared: compared(before, &boundary(before)),
            ..whole_application(before.clone(), after)
        };
        product::check(&application, 50_000_000, 1_000_000_000) == product::Verdict::Proved
    };
    assert!(proved(&before, &leaving(Vec::new(), Expr::reg(6, 64))));
    assert!(!proved(&before, &leaving(Vec::new(), Expr::reg(7, 64))));
    // Where the return does not name it, it is compared itself.
    let unnamed = leaving(set(), Expr::number(0));
    assert!(!proved(&unnamed, &leaving(Vec::new(), Expr::number(0))));
}

#[test]
fn what_a_function_leaves_in_the_frame_pointer_of_go_is_assumed_unread() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    use vlk_types::types::Convention;
    let verdict = |convention, register: RegisterIndex| {
        let mut before = FunctionIr::single_block(
            vlk_base::target::Isa::AArch64,
            vec![
                assign(register, 64, Expr::reg(6, 64)),
                Stmt::ret(Expr::reg(0, 64)),
            ],
        );
        before.declaration.convention = convention;
        let mut after = before.clone();
        after.code.blocks[0].stmts.remove(0);
        let boundary = Boundary {
            returns: boundary::changed(&before),
            ..Boundary::default()
        };
        let application = product::Application {
            compared: compared(&before, &boundary),
            ..whole_application(before.clone(), &after)
        };
        product::check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(verdict(Convention::GoArm64, 29), product::Verdict::Proved);
    for (convention, register) in [(Convention::GoArm64, 28), (Convention::Aapcs64, 29)] {
        let verdict = verdict(convention, register);
        assert!(
            matches!(verdict, product::Verdict::NotProved { .. }),
            "{verdict:?}"
        );
    }
}

#[test]
fn a_wider_result_is_compared_whole() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    use vlk_types::types::CType;
    let low = || Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::number(0xffff_ffff));
    for narrow in [CType::U32, CType::Void] {
        let mut before = returning(Expr::reg(0, 64));
        before.declaration.ret_type = narrow;
        let widened = |value: Expr| {
            let mut after = returning(value);
            after.declaration.ret_type = CType::U64;
            let application = whole_application(before.clone(), &after);
            assert_eq!(application.returned, Some(64));
            assert!(application.narrowed.is_none());
            product::check(&application, 50_000_000, 1_000_000_000)
        };
        let kept = widened(Expr::bin(BinOp::Or, Expr::reg(0, 64), low()));
        assert_eq!(kept, product::Verdict::Proved);
        let cut = widened(low());
        assert!(matches!(cut, product::Verdict::NotProved { .. }), "{cut:?}");
    }
}

#[test]
fn a_changed_result_alone_goes_to_the_whole_check() {
    let _serial = SERIAL.lock().expect("serial validation tests");
    let before = returning(Expr::reg(0, 64));
    let mut after = before.clone();
    after.declaration.ret_type = vlk_types::types::CType::Void;
    begin("test", |_| true);
    applied(
        "test",
        0,
        before,
        &after,
        &vlk_analysis::observer::Callees::default(),
    );
    let recorded = take();
    assert!(
        recorded.unchecked.contains(&ApplicationKey::default()),
        "{:?}",
        recorded.skipped
    );
    assert!(
        recorded
            .fingerprints
            .contains_key(&ApplicationKey::default())
    );
}

#[derive(Default)]
struct Kept(Mutex<BTreeMap<Digest, String>>);

impl Replies for Kept {
    fn recall(&self, key: &Digest) -> Option<String> {
        self.0.lock().expect("kept replies").get(key).cloned()
    }

    fn keep(&self, key: &Digest, reply: &str) {
        self.0
            .lock()
            .expect("kept replies")
            .insert(*key, reply.to_owned());
    }
}

#[test]
fn a_statement_is_decided_from_kept_replies_as_solving_it_decides_it() {
    if !vlk_smt::smt::z3_available("kept statement replies") {
        return;
    }
    let _serial = SERIAL.lock().expect("serial validation tests");
    let x = Expr::reg(0, 64);
    let doubled = Expr::unfolded(BinOp::Add, x.clone(), x.clone());
    let shifted = Expr::unfolded(BinOp::Shl, x.clone(), Expr::number(1));
    let tripled = Expr::unfolded(BinOp::Mul, x, Expr::number(3));
    begin("test", |_| true);
    Block::after(&[]).rewrite(
        "test",
        key(0),
        &assign(1, 64, doubled.clone()),
        &assign(1, 64, shifted),
    );
    Block::after(&[]).rewrite(
        "test",
        key(1),
        &assign(1, 64, doubled),
        &assign(1, 64, tripled),
    );
    let recorded = take();
    assert_eq!(recorded.obligations.len(), 2);
    let strategies = [Strategy::WordLevel, Strategy::Integer];
    let kept: std::sync::Arc<dyn Replies> = std::sync::Arc::new(Kept::default());
    for obligation in &recorded.obligations {
        assert_eq!(recalled(&*kept, obligation, 50_000_000, &strategies), None);
    }
    let answers = solve(
        &recorded.obligations,
        1,
        50_000_000,
        &strategies,
        Some(&kept),
        &|_, _, _| {},
    );
    for (obligation, answer) in recorded.obligations.iter().zip(answers) {
        assert_eq!(
            recalled(&*kept, obligation, 50_000_000, &strategies),
            Some(answer == Some(Answer::Proved))
        );
    }
    assert_eq!(
        recalled(&*kept, &recorded.obligations[0], 50_000_000, &strategies),
        Some(true)
    );
    assert_eq!(
        recalled(&*kept, &recorded.obligations[0], 60_000_000, &strategies),
        None
    );
}

/// The verdict on `original` against `replaced` with each `va_start` and
/// `va_arg` in the statements it stands for, as the validator sees them.
fn va_list_verdict(original: Vec<Stmt>, replaced: Vec<Stmt>) -> product::Verdict {
    let isa = vlk_base::target::Isa::X86_64;
    let [before, after] =
        [&original, &replaced].map(|stmts| FunctionIr::single_block(isa, stmts.clone()));
    let mut blocks = after.code.blocks.clone();
    vlk_ir::ir::va_list::expand(&mut blocks, false);
    let expanded = blocks.pop().expect("one block").stmts;
    let mut application = application_of_blocks(isa, false, [original, expanded]);
    application.list_fields = VariableArguments::of(&before, &after).list_fields;
    product::check(&application, 50_000_000, 1_000_000_000)
}

fn list_field(by: u64) -> Expr {
    Expr::unfolded(BinOp::Add, Expr::reg(7, 64), Expr::number(by))
}

fn list_load(addr: Expr, width: u8) -> Expr {
    Expr::load(addr, width)
}

fn list_store(addr: Expr, value: Expr, width: u8) -> Stmt {
    Stmt::store(addr, value, width)
}

#[test]
fn a_recovered_variable_argument_lies_apart_from_its_list_on_an_assumption() {
    if !vlk_smt::smt::z3_available("va_arg validation") {
        return;
    }
    use vlk_ir::ir::va_list::{Arg, Layout};
    let (cursor, argument) = (vlk_ir::ir::VARIABLE_BASE + 1, vlk_ir::ir::VARIABLE_BASE + 9);
    let slot = || Expr::unfolded(BinOp::Add, Expr::reg(4, 64), Expr::number(-24_i64 as u64));
    let past = |by: u64| Expr::unfolded(BinOp::Add, Expr::reg(cursor, 64), Expr::number(by));
    let ret = |index| Stmt::ret(Expr::reg(index, 64));
    // The list's address is handed out, so an address read from memory may be the list's.
    let handed_out = || list_store(Expr::reg(7, 64), slot(), 8);
    // The argument is read before the list moves past it; `va_arg` moves the list first.
    let original = |read: Expr, step: u64| {
        FunctionIr::single_block(
            vlk_base::target::Isa::X86_64,
            vec![
                handed_out(),
                assign(cursor, 64, list_load(slot(), 8)),
                assign(0, 64, list_load(read, 8)),
                list_store(slot(), past(step), 8),
                ret(0),
            ],
        )
    };
    let recovered = FunctionIr::single_block(
        vlk_base::target::Isa::X86_64,
        vec![
            handed_out(),
            Stmt::machine(
                vlk_ir::ir::MachineInstruction::VaArg(Arg {
                    layout: Layout::Pointer {
                        word: 8,
                        pairs_aligned: false,
                    },
                    float: false,
                    width: 8,
                    signed: false,
                }),
                vec![slot()],
                vec![RegRef::new(argument, 64)],
            ),
            ret(argument),
        ],
    );
    let checked = |original| {
        let application = application_of("test", original, &recovered);
        let check = product::check_measured(&application, 50_000_000, 1_000_000_000, None, None);
        let assumed = check.assumed.contains(&product::Assumption::ApartArguments);
        (check.verdict, assumed)
    };
    assert_eq!(
        checked(original(past(0), 8)),
        (product::Verdict::Proved, true)
    );
    for original in [
        original(past(8), 8),
        original(past(0), 16),
        original(slot(), 8),
    ] {
        let (verdict, _) = checked(original);
        assert!(
            matches!(verdict, product::Verdict::NotProved { .. }),
            "{verdict:?}"
        );
    }
}

#[test]
fn va_arg_proves_only_with_the_class_and_the_width_it_reads() {
    if !vlk_smt::smt::z3_available("va_arg validation") {
        return;
    }
    use vlk_ir::ir::va_list::{Arg, Layout};
    let count = Expr::reg(vlk_ir::ir::VARIABLE_BASE + 1, 32);
    let in_registers =
        |then: Expr, els: Expr| Expr::choice(Cond::Ls, count.clone(), Expr::number(40), then, els);
    let stack = list_load(list_field(8), 8);
    // The System V `va_arg` of an int as a compiler may emit it without
    // branches.
    let original = vec![
        assign(
            vlk_ir::ir::VARIABLE_BASE + 1,
            32,
            list_load(Expr::reg(7, 64), 4),
        ),
        assign(
            vlk_ir::ir::VARIABLE_BASE + 9,
            32,
            list_load(
                in_registers(
                    Expr::unfolded(BinOp::Add, list_load(list_field(16), 8), count.clone()),
                    stack.clone(),
                ),
                4,
            ),
        ),
        list_store(
            list_field(8),
            in_registers(
                stack.clone(),
                Expr::unfolded(BinOp::Add, stack, Expr::number(8)),
            ),
            8,
        ),
        list_store(
            Expr::reg(7, 64),
            in_registers(
                Expr::unfolded(BinOp::Add, count.clone(), Expr::number(8)),
                count.clone(),
            ),
            4,
        ),
        Stmt::ret(Expr::reg(vlk_ir::ir::VARIABLE_BASE + 9, 32)),
    ];
    let check = |float, width| {
        va_list_verdict(
            original.clone(),
            vec![
                Stmt::machine(
                    vlk_ir::ir::MachineInstruction::VaArg(Arg {
                        layout: Layout::SysV,
                        float,
                        width,
                        signed: false,
                    }),
                    vec![Expr::reg(7, 64)],
                    vec![RegRef::new(vlk_ir::ir::VARIABLE_BASE + 9, 32)],
                ),
                Stmt::ret(Expr::reg(vlk_ir::ir::VARIABLE_BASE + 9, 32)),
            ],
        )
    };
    let verdict = check(false, 4);
    assert!(matches!(verdict, product::Verdict::Proved), "{verdict:?}");
    assert!(matches!(check(true, 4), product::Verdict::NotProved { .. }));
    assert!(matches!(
        check(false, 2),
        product::Verdict::NotProved { .. }
    ));
}

#[test]
fn va_copy_proves_only_for_a_copy_of_every_field() {
    if !vlk_smt::smt::z3_available("va_copy validation") {
        return;
    }
    let base = vlk_ir::ir::VARIABLE_BASE + 1;
    let from = |by: u64| Expr::unfolded(BinOp::Add, Expr::reg(base, 64), Expr::number(by));
    let word = |by: u64, width| list_store(list_field(by), list_load(from(by), width), width);
    let done = Stmt::ret(Expr::number(0));
    let copy = Stmt::machine(
        vlk_ir::ir::MachineInstruction::VaCopy(vlk_ir::ir::va_list::Layout::SysV),
        vec![Expr::reg(7, 64), Expr::reg(base, 64)],
        Vec::new(),
    );
    let apart = |mut stmts: Vec<Stmt>| {
        // The two lists are a constant apart, so that no store reaches the other.
        stmts.insert(0, assign(base, 64, list_field(64)));
        stmts.push(done.clone());
        stmts
    };
    let check = |original| va_list_verdict(apart(original), apart(vec![copy.clone()]));
    let whole = vec![word(0, 4), word(4, 4), word(8, 8), word(16, 8)];
    assert_eq!(check(whole), product::Verdict::Proved);
    let part = vec![word(0, 4), word(8, 8), word(16, 8)];
    assert!(matches!(check(part), product::Verdict::NotProved { .. }));
}

#[test]
fn va_start_proves_only_with_the_named_count_it_stores() {
    if !vlk_smt::smt::z3_available("va_start validation") {
        return;
    }
    use vlk_ir::ir::va_list::{Layout, Start};
    let area = Expr::reg(vlk_ir::ir::VARIABLE_BASE + 1, 64);
    let incoming = Expr::reg(vlk_ir::ir::VARIABLE_BASE + 2, 64);
    let done = Stmt::ret(Expr::number(0));
    // One named integer and no named floating-point parameter.
    let original = vec![
        list_store(Expr::reg(7, 64), Expr::number(8), 4),
        list_store(list_field(4), Expr::number(48), 4),
        list_store(list_field(8), incoming.clone(), 8),
        list_store(list_field(16), area.clone(), 8),
        done.clone(),
    ];
    let check = |named, named_floats| {
        va_list_verdict(
            original.clone(),
            vec![
                Stmt::machine(
                    vlk_ir::ir::MachineInstruction::VaStart(Start {
                        layout: Layout::SysV,
                        named,
                        named_floats,
                        first: 6,
                        floats: 0,
                        guarded: false,
                        again: false,
                    }),
                    vec![Expr::reg(7, 64), incoming.clone(), area.clone()],
                    Vec::new(),
                ),
                done.clone(),
            ],
        )
    };
    let verdict = check(1, 0);
    assert!(matches!(verdict, product::Verdict::Proved), "{verdict:?}");
    assert!(matches!(check(2, 0), product::Verdict::NotProved { .. }));
    assert!(matches!(check(1, 1), product::Verdict::NotProved { .. }));
}

/// The key of the `index`-th application of `function`'s own analysis.
fn key_of(function: &FunctionIr, index: usize) -> ApplicationKey {
    ApplicationKey {
        function: function.addr,
        index,
    }
}

fn key(index: usize) -> ApplicationKey {
    ApplicationKey { function: 0, index }
}

#[test]
fn printed_rewrites_follow_the_pipeline_and_what_is_not_checked_shows() {
    use vlk_analysis::observer::Step;
    let _serial = SERIAL.lock().expect("serial validation tests");
    let function = |value: u64| {
        let mut ir = FunctionIr::single_block(
            vlk_base::target::Isa::X86_64,
            vec![
                assign(1, 64, Expr::number(value)),
                Stmt::ret(Expr::reg(1, 64)),
            ],
        );
        ir.addr = 0x40;
        ir
    };
    let step = |site, before, after| Step {
        site,
        before: function(before),
        after: function(after),
        callees: vlk_analysis::observer::Callees::default(),
    };
    begin("test", |_| true);
    let mut analyzed = function(0);
    analyzed.code.blocks[0]
        .stmts
        .insert(0, assign(2, 64, Expr::reg(2, 64)));
    vlk_analysis::observer::pipeline(0x40, || {
        vlk_analysis::passes::dce::drop_self_copies(&mut analyzed);
    });
    // The third step does not start where the second ended: something between them
    // rewrote the function without reporting it.
    vlk_analysis::observer::printed(
        0x40,
        &[
            step("passes::dce::drop_self_copies", 0, 1),
            step("passes::signature::physical_float_parameters", 1, 2),
            step("passes::read_once::fold_values_read_once", 3, 4),
        ],
    );
    let recorded = take();
    let at = |index| ApplicationKey {
        function: 0x40,
        index,
    };
    assert_eq!(
        recorded.fingerprints.keys().copied().collect::<Vec<_>>(),
        (0..5).map(at).collect::<Vec<_>>()
    );
    // The pipeline's own application removed a statement, which only the whole check
    // takes.
    assert_eq!(
        recorded.unchecked,
        BTreeSet::from([at(0), at(3)]),
        "{:?}",
        recorded.skipped
    );
    assert!(recorded.skipped.contains_key(&(
        observer::UNREPORTED,
        "rewritten to print outside a reported pass".to_owned()
    )));
}

/// A 32-bit ARM function that saves r4, keeps a parameter in its frame and hands the
/// parameter's address out, then returns what the frame holds and restores r4.
fn saving() -> FunctionIr {
    let sp = |past: i64| {
        let sp = Expr::reg(13, 64);
        Expr::unfolded(BinOp::Add, sp, Expr::number(past as u64))
    };
    let store = |addr: Expr, value: Expr| Stmt::store(addr, value, 4);
    let load = |addr: Expr| Expr::load(addr, 4);
    let low = |value: Expr| Expr::unfolded(BinOp::And, value, Expr::number(0xffff_ffff));
    FunctionIr::single_block(
        vlk_base::target::Isa::Arm32,
        vec![
            assign(13, 64, sp(-16)),
            store(sp(12), Expr::reg(4, 64)),
            assign(
                4,
                64,
                low(Expr::unfolded(
                    BinOp::Add,
                    Expr::reg(0, 64),
                    Expr::number(1),
                )),
            ),
            store(sp(4), Expr::reg(4, 64)),
            store(Expr::number(0x3000), low(sp(4))),
            store(load(Expr::number(0x3004)), Expr::reg(4, 64)),
            assign(0, 64, load(sp(4))),
            assign(4, 64, low(load(sp(12)))),
            assign(13, 64, sp(16)),
            Stmt::ret(Expr::reg(0, 64)),
        ],
    )
}

#[test]
fn a_pass_that_drops_callee_saves_beside_other_changes_is_checked_in_two_halves() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let before = saving();
    let mut settled = before.clone();
    vlk_analysis::passes::frame_slots::settle(&mut settled);
    let saves = |ir: &FunctionIr| {
        let stmts = &ir.code.blocks[0].stmts;
        let stores = stmts
            .iter()
            .filter(|stmt| matches!(&stmt.kind, StmtKind::Store { .. }));
        stores.count()
    };
    assert_eq!(saves(&before), 4);
    assert_eq!(saves(&settled), 3, "{:?}", settled.code.blocks);
    let verdict = |before: &FunctionIr, after: &FunctionIr| {
        let application = whole_application(before.clone(), after);
        let verdict = product::check(&application, 50_000_000, 1_000_000_000);
        (application, verdict)
    };
    let (application, proved) = verdict(&before, &settled);
    assert!(application.first.is_some());
    assert_eq!(proved, product::Verdict::Proved);
    assert!(
        product::check_measured(&application, 50_000_000, 1_000_000_000, None, None)
            .assumed
            .contains(&product::Assumption::UnaddressedSaves)
    );
    let whole = product::Application {
        first: None,
        ..application.clone()
    };
    assert_ne!(application.key(), whole.key());

    // The other changes are held to the original's meaning.
    for (index, stmt) in settled.code.blocks[0].stmts.iter().enumerate() {
        let mut wrong = settled.clone();
        match &mut wrong.code.blocks[0].stmts[index].kind {
            StmtKind::Store { value, .. } | StmtKind::Ret { value, .. } => {
                *value = Expr::unfolded(BinOp::Add, value.clone(), Expr::number(4));
            }
            _ => continue,
        }
        let (_, found) = verdict(&before, &wrong);
        assert!(
            matches!(found, product::Verdict::NotProved { .. }),
            "{stmt:?}: {found:?}"
        );
        if matches!(&stmt.kind, StmtKind::Store { .. }) {
            let mut dropped = settled.clone();
            dropped.code.blocks[0].stmts.remove(index);
            let (_, found) = verdict(&before, &dropped);
            assert_ne!(found, product::Verdict::Proved, "without {stmt:?}");
        }
    }

    // What is no save, or is read before the reload, may not go with them.
    let changed = |index: usize, stmt: Stmt| {
        let mut before = before.clone();
        before.code.blocks[0].stmts[index] = stmt;
        let mut application = whole_application(before.clone(), &settled);
        let returns = boundary::changed(&before).left;
        let returns = returns
            .keys()
            .map(|&register| (register, (64, product::Compared::Changed)));
        application.compared.extend(returns);
        product::check(&application, 50_000_000, 1_000_000_000)
    };
    let slot = |past: u64| {
        Expr::load(
            Expr::unfolded(
                BinOp::And,
                Expr::unfolded(BinOp::Add, Expr::reg(13, 32), Expr::number(past)),
                Expr::number(0xffff_ffff),
            ),
            4,
        )
    };
    for past in [12, 9, (1 << 32) + 12] {
        let read = changed(6, assign(0, 64, slot(past)));
        assert_ne!(read, product::Verdict::Proved, "sp + {past:#x} is read");
    }
    let elsewhere = changed(7, assign(5, 64, slot(12)));
    assert_ne!(elsewhere, product::Verdict::Proved);
}

#[test]
fn a_spilled_float_argument_is_no_scratch_register() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // fa0 and fa1 of RV32 spilled whole, and the low half of the first read back.
    let sp = |past: i64| Expr::unfolded(BinOp::Add, Expr::reg(28, 64), Expr::number(past as u64));
    let function = |stmts: Vec<Stmt>, value: Expr| {
        let ret = Stmt::ret(value);
        FunctionIr::single_block(vlk_base::target::Isa::RiscV32, [stmts, vec![ret]].concat())
    };
    let spill = || list_store(sp(-40), Expr::reg(42, 64), 8);
    let before = function(vec![spill()], list_load(sp(-40), 4));
    let checked = |after: &FunctionIr| {
        let application = whole_application(before.clone(), after);
        product::check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(
        checked(&function(vec![], Expr::reg(42, 32))),
        product::Verdict::Proved
    );
    let other = checked(&function(vec![], Expr::reg(43, 32)));
    assert!(
        matches!(other, product::Verdict::NotProved { .. }),
        "{other:?}"
    );
    // The load is left to read what the spill would have written over.
    let dropped = checked(&function(vec![], list_load(sp(-40), 4)));
    assert_ne!(dropped, product::Verdict::Proved);
}

#[test]
fn a_pass_may_drop_overwritten_stores_beside_other_changes() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let sp = |past: i64| Expr::unfolded(BinOp::Add, Expr::reg(4, 64), Expr::number(past as u64));
    let (zero, seven) = (|| Expr::number(0), || Expr::number(7));
    let function = |moved: i64, stmts: Vec<Stmt>| {
        let mut all = Vec::new();
        if moved != 0 {
            all.push(assign(4, 64, sp(-moved)));
        }
        all.extend(stmts);
        if moved != 0 {
            all.push(assign(4, 64, sp(moved)));
        }
        all.push(Stmt::ret(Expr::reg(0, 64)));
        FunctionIr::single_block(vlk_base::target::Isa::X86_64, all)
    };
    // The slot's address goes to memory, and what memory holds is written through.
    let rest = |slot: Expr| {
        vec![
            list_store(slot.clone(), seven(), 8),
            list_store(Expr::reg(7, 64), slot.clone(), 8),
            list_store(list_load(Expr::reg(6, 64), 8), zero(), 8),
            assign(0, 64, list_load(slot, 8)),
        ]
    };
    let with = |first: Vec<Stmt>| function(32, [first, rest(sp(8))].concat());
    let settled = function(0, rest(sp(-24)));
    let checked = |before: &FunctionIr, after: &FunctionIr| {
        let application = whole_application(before.clone(), after);
        product::check(&application, 50_000_000, 1_000_000_000)
    };
    let cleared = with(vec![list_store(sp(8), zero(), 8)]);
    assert_eq!(checked(&cleared, &settled), product::Verdict::Proved);
    let mut wrong = settled.clone();
    let StmtKind::Store { value, .. } = &mut wrong.code.blocks[0].stmts[0].kind else {
        panic!("the slot is written first");
    };
    *value = zero();
    let verdict = checked(&cleared, &wrong);
    assert!(
        matches!(verdict, product::Verdict::NotProved { .. }),
        "{verdict:?}"
    );
    // Read before it is written over.
    let read = with(vec![
        list_store(sp(8), zero(), 8),
        list_store(Expr::reg(2, 64), list_load(sp(8), 8), 8),
    ]);
    assert_ne!(checked(&read, &settled), product::Verdict::Proved);
    // Not written over at all: what memory holds may point there where it is read through.
    let through = || {
        let held = list_load(Expr::reg(6, 64), 8);
        vec![assign(0, 64, list_load(held, 8))]
    };
    let reading = function(0, [rest(sp(-24)), through()].concat());
    for past in [16, 4] {
        let first = || vec![list_store(sp(past), zero(), 8)];
        assert_eq!(checked(&with(first()), &settled), product::Verdict::Proved);
        let before = function(32, [first(), rest(sp(8)), through()].concat());
        assert_ne!(checked(&before, &reading), product::Verdict::Proved);
    }
}

#[test]
fn a_pass_that_drops_unread_stores_from_a_kept_frame_is_checked_in_two_halves() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let sp = |past: i64| Expr::unfolded(BinOp::Add, Expr::reg(4, 64), Expr::number(past as u64));
    let function = |stmts: Vec<Stmt>, value: Expr| {
        let ret = Stmt::ret(value);
        FunctionIr::single_block(vlk_base::target::Isa::X86_64, [stmts, vec![ret]].concat())
    };
    // A load reaches past a slot, and the two together no register holds.
    let kept = || list_store(sp(-24), Expr::reg(7, 64), 8);
    let part = || list_load(sp(-28), 8);
    let before = |stored: i64| {
        function(
            vec![
                list_store(sp(stored), Expr::reg(6, 64), 8),
                kept(),
                assign(0, 64, part()),
            ],
            Expr::reg(0, 64),
        )
    };
    let checked = |before: &FunctionIr, after: &FunctionIr| {
        let application = whole_application(before.clone(), after);
        let verdict = product::check(&application, 50_000_000, 1_000_000_000);
        (application.first.is_some(), verdict)
    };
    let after = function(vec![kept()], part());
    assert_eq!(
        checked(&before(-16), &after),
        (true, product::Verdict::Proved)
    );
    let (halves, verdict) = checked(&before(-16), &function(vec![kept()], list_load(sp(-24), 4)));
    assert!(halves && matches!(verdict, product::Verdict::NotProved { .. }));
    // A slot that is read, and one of the caller's.
    let mut read = before(-16);
    read.code.blocks[0]
        .stmts
        .insert(3, assign(0, 64, list_load(sp(-16), 8)));
    let mut undefined = after.clone();
    undefined.code.blocks[0]
        .stmts
        .insert(1, assign(0, 64, list_load(sp(-16), 8)));
    let Some(Stmt {
        kind: StmtKind::Ret { value, .. },
        ..
    }) = undefined.code.blocks[0].stmts.last_mut()
    else {
        panic!("the function returns");
    };
    *value = Expr::reg(0, 64);
    for (before, after) in [(&read, &undefined), (&before(16), &after)] {
        let (_, verdict) = checked(before, after);
        assert_ne!(verdict, product::Verdict::Proved);
    }
}

#[test]
fn a_step_of_printing_is_one_rewrite_whatever_passes_it_runs() {
    let _serial = SERIAL.lock().expect("serial validation tests");
    begin("test", |_| true);
    let mut ir = saving();
    let ((), steps) = vlk_analysis::observer::steps(|| {
        vlk_analysis::passes::frame_slots::settle(&mut ir);
        vlk_analysis::passes::frame_slots::settle(&mut ir);
    });
    take();
    let sites: Vec<&str> = steps.iter().map(|step| step.site).collect();
    assert_eq!(sites, ["passes::frame_slots::settle"]);
}

#[test]
fn main_with_the_parameters_the_standard_names_keeps_its_body() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let site = "passes::signature::standard_main";
    let main = |value: Expr| {
        let mut ir = returning(value);
        ir.declaration.ret_type = vlk_types::types::CType::U64;
        ir
    };
    let before = main(Expr::unfolded(
        BinOp::Add,
        Expr::reg(7, 64),
        Expr::number(1),
    ));
    let mut after = before.clone();
    vlk_analysis::passes::signature::standard_main(&mut after, Some("main"), false);
    assert_ne!(before.declaration.ret_type, after.declaration.ret_type);
    let application = application_of(site, before.clone(), &after);
    assert_eq!(application.returned, Some(32));
    let check = product::check_measured(&application, 50_000_000, 1_000_000_000, None, None);
    assert_eq!(check.verdict, product::Verdict::Proved);
    assert!(check.assumed.contains(&product::Assumption::UnseenCallers));
    let mut wrong = after;
    wrong.code.blocks = main(Expr::unfolded(
        BinOp::Add,
        Expr::reg(7, 64),
        Expr::number(2),
    ))
    .code
    .blocks;
    assert!(matches!(
        product::check(
            &application_of(site, before, &wrong),
            50_000_000,
            1_000_000_000
        ),
        product::Verdict::NotProved { .. }
    ));
}

/// Objects passed in memory are reached through variables that the first statements set
/// to where the convention passes them, so the pass is checked as any other.
#[test]
fn objects_passed_in_memory_are_read_where_the_original_reads_them() {
    use vlk_analysis::passes::abi_objects::{Object, Source, prepare};
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let at = |register: RegisterIndex, by: u64| {
        Expr::unfolded(BinOp::Add, Expr::reg(register, 64), Expr::number(by))
    };
    let before = FunctionIr::single_block(
        vlk_base::target::Isa::X86_64,
        vec![
            list_store(Expr::reg(7, 64), Expr::number(1), 8),
            list_store(at(7, 8), list_load(at(4, 16), 8), 8),
            Stmt::ret(list_load(Expr::reg(7, 64), 8)),
        ],
    );
    let object = |source, output| Object {
        offset: 0,
        size: 16,
        source,
        output,
        extension: None,
        defined_bits: vec![(0, 128)],
    };
    let mut after = before.clone();
    prepare(
        &mut after,
        &[
            object(Source::Register(7), true),
            object(Source::Stack(8), false),
        ],
    )
    .expect("two objects");
    let checked = |after: &FunctionIr| {
        let application = application_of("passes::abi_objects::prepare", before.clone(), after);
        product::check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(after.code.blocks[0].stmts.len(), 5);
    assert_eq!(checked(&after), product::Verdict::Proved);
    for index in 0..2 {
        let mut wrong = after.clone();
        let StmtKind::Assign { value, .. } = &mut wrong.code.blocks[0].stmts[index].kind else {
            panic!("an object's address is set first");
        };
        *value = Expr::unfolded(BinOp::Add, value.clone(), Expr::number(8));
        let verdict = checked(&wrong);
        assert!(
            matches!(verdict, product::Verdict::NotProved { .. }),
            "{verdict:?}"
        );
    }
}

#[test]
fn a_read_of_the_float_unit_is_dropped_only_where_nothing_uses_it() {
    if !vlk_smt::smt::z3_available("float status validation") {
        return;
    }
    use vlk_ir::ir::MachineInstruction::{ArmFloatStatus, X87Word};
    for (isa, instruction) in [
        (vlk_base::target::Isa::I386, X87Word { status: true }),
        (vlk_base::target::Isa::I386, X87Word { status: false }),
        (
            vlk_base::target::Isa::Arm32,
            ArmFloatStatus { write: false },
        ),
    ] {
        let word = vlk_ir::ir::VARIABLE_BASE;
        let read = Stmt::machine(instruction, Vec::new(), vec![RegRef::new(word, 64)]);
        let returned = |value| Stmt::ret(value);
        let function = |stmts: Vec<Stmt>| FunctionIr::single_block(isa, stmts);
        let site = "passes::dce::dce";
        let unused = function(vec![read.clone(), returned(Expr::reg(0, 32))]);
        let mut dropped = unused.clone();
        vlk_analysis::passes::dce::dce(&mut dropped);
        assert_eq!(dropped.code.blocks[0].stmts, [returned(Expr::reg(0, 32))]);
        let verdict = product::check(
            &application_of(site, unused, &dropped),
            50_000_000,
            1_000_000_000,
        );
        assert_eq!(verdict, product::Verdict::Proved, "{instruction:?}");
        let used = function(vec![read, returned(Expr::reg(word, 32))]);
        let mut kept = used.clone();
        vlk_analysis::passes::dce::dce(&mut kept);
        assert_eq!(kept.code.blocks[0].stmts, used.code.blocks[0].stmts);
        let wrong = function(vec![returned(Expr::reg(word, 32))]);
        let verdict = product::check(
            &application_of(site, used.clone(), &wrong),
            50_000_000,
            1_000_000_000,
        );
        assert_ne!(verdict, product::Verdict::Proved, "{instruction:?}");
        // The next block reads it.
        let split = |mut ir: FunctionIr| {
            let stmts = vec![ir.code.blocks[0].stmts.pop().expect("a return")];
            let start = ir.code.blocks[0].start + 0x10;
            ir.code.blocks.push(vlk_ir::ir::Block { start, stmts });
            ir
        };
        let mut kept = split(used.clone());
        vlk_analysis::passes::dce::dce(&mut kept);
        assert_eq!(kept.code.blocks[0].stmts.len(), 1);
        let verdict = product::check(
            &application_of(site, split(used), &split(wrong)),
            50_000_000,
            1_000_000_000,
        );
        assert_ne!(verdict, product::Verdict::Proved, "{instruction:?}");
    }
}

/// Each load writes its address eight times over: twelve of them, one from the other,
/// would take a term of 8^12 copies of the first address.
#[test]
fn loads_from_loaded_addresses_are_written_by_name() {
    let chain = |last: u64| {
        (0..12).fold(Expr::reg(2, 64), |addr, level| {
            Expr::load(
                Expr::unfolded(
                    BinOp::Add,
                    addr,
                    Expr::number(if level == 11 { last } else { 8 }),
                ),
                8,
            )
        })
    };
    let written = |expr: Expr| assign(1, 64, expr);
    let added = Expr::unfolded(BinOp::Add, Expr::number(0), chain(16));
    assert_eq!(
        answer(&[], &written(chain(16)), &written(added)),
        Some(Answer::Proved)
    );
    assert!(refuted(answer(
        &[],
        &written(chain(16)),
        &written(chain(24))
    )));
}

#[test]
fn a_store_from_outside_misses_the_frame_of_a_function_with_landing_pads() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let r = |index| Expr::reg(index, 64);
    let plus =
        |index, offset: i64| Expr::unfolded(BinOp::Add, r(index), Expr::number(offset as u64));
    let store = |addr, value| Stmt::store(addr, value, 8);
    let load = |addr| Expr::load(addr, 8);
    let call = Stmt {
        at: Some(0x10),
        kind: StmtKind::Call(Box::new(vlk_ir::ir::Call {
            target: Some(0x2000),
            args: Some(Vec::new()),
            ..vlk_ir::ir::Call::new(
                vlk_types::types::CallKind::Invoke,
                vlk_types::types::Convention::SysV,
            )
        })),
    };
    let leave = || [assign(4, 64, plus(4, 32)), Stmt::ret(Expr::number(0))];
    let function = |slot: Expr, stored: Expr| {
        let entry = [
            assign(4, 64, plus(4, -32)),
            store(slot, r(3)),
            store(r(7), r(6)),
            store(r(2), stored),
            call.clone(),
        ];
        let mut function = returning(Expr::number(0));
        *function.code.blocks = vec![
            vlk_ir::ir::Block {
                start: 0,
                stmts: entry.into_iter().chain(leave()).collect(),
            },
            vlk_ir::ir::Block {
                start: 0x40,
                stmts: leave().into(),
            },
        ];
        function.code.landing_pads = vec![(0x40, vec![(0, 0x20)])];
        function
    };
    let checked = |slot: Expr| {
        let before = function(slot.clone(), load(slot.clone()));
        let application = whole_application(before, &function(slot, r(3)));
        product::check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(checked(plus(4, 8)), product::Verdict::Proved);
    assert!(matches!(
        checked(plus(1, 8)),
        product::Verdict::NotProved { .. }
    ));
}

/// The digest kept verdicts are tied to leaves out modules built only for tests, so
/// editing a test keeps them, and the check runs no code of the analysis, which the
/// digest leaves out too.
#[test]
fn the_check_digest_covers_the_code_the_check_runs() {
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let files: Vec<&str> = env!("VLK_CHECK_FILES").split(':').collect();
    for test_only in [
        "../smt/src/smt/tests.rs",
        "../smt/src/smt/coverage.rs",
        "../smt/src/smt/c.rs",
        "../smt/src/smt/render_tests.rs",
        "src/tests.rs",
        "src/product/tests.rs",
        "../ir/src/ir/proofs.rs",
        "../ir/src/ir/tests.rs",
        "../arch/src/arch/x86/tests.rs",
    ] {
        assert!(manifest.join(test_only).exists(), "{test_only}");
        assert!(!files.contains(&test_only), "{test_only}");
    }
    for file in files.iter().filter(|file| file.ends_with(".rs")) {
        let source = std::fs::read_to_string(manifest.join(file)).expect("a digested file");
        let mut lines = source.lines().map(str::trim).peekable();
        while let Some(line) = lines.next() {
            if line == "#[cfg(test)]" {
                let next = lines.peek().copied().unwrap_or_default();
                assert!(
                    !(next.starts_with("mod ") || next.starts_with("pub mod "))
                        || next.ends_with(';'),
                    "{file} holds a test module inline: {next}"
                );
            }
            // A module path of the analysis crate names the file it is defined
            // in; the observer and what it hands over are what the check is given, not
            // code it runs.
            for (at, _) in line.match_indices("vlk_analysis::") {
                let path: Vec<&str> = line[at + "vlk_analysis::".len()..]
                    .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == ':'))
                    .next()
                    .unwrap_or_default()
                    .split("::")
                    .collect();
                if path[0] == "observer" {
                    continue;
                }
                panic!("{file} runs {}", path.join("::"));
            }
        }
    }
}

#[test]
fn a_word_is_returned_with_what_its_calls_print_above_it() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let mut before = returning(Expr::bin(
        BinOp::And,
        Expr::reg(6, 64),
        Expr::number(0xffff_ffff),
    ));
    before.declaration.ret_type = vlk_types::types::CType::U64;
    let mut after = before.clone();
    after.declaration.ret_type = vlk_types::types::CType::I32;
    let whole = boundary::Read {
        bits: 64,
        sure: true,
    };
    for word in [false, true] {
        let boundary = Boundary {
            read: Some(BTreeMap::from([(0, whole)])),
            word,
            ..Boundary::default()
        };
        let application = product::Application {
            narrowed: narrowed(&before, &after, returned(&after), &boundary),
            ..whole_application(before.clone(), &after)
        };
        let verdict = product::check(&application, 50_000_000, 1_000_000_000);
        assert_eq!(verdict == product::Verdict::Proved, word, "{verdict:?}");
    }
}

#[test]
fn a_return_of_the_part_of_a_register_a_function_sets_keeps_what_its_callers_read() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    const SITE: &str = "analysis::typing::apply_partial_return";
    let low = |register, mask| Expr::unfolded(BinOp::And, Expr::reg(register, 64), mask);
    let byte = |register| low(register, Expr::number(0xff));
    let merged = Expr::unfolded(BinOp::Or, low(0, Expr::number(!0xff)), byte(6));
    let checked = |site, returned: Expr, read: Option<u32>| {
        let (before, after) = (returning(merged.clone()), returning(returned));
        let read = read.map(|bits| BTreeMap::from([(0, boundary::Read { bits, sure: true })]));
        let boundary = Boundary {
            read,
            ..Boundary::default()
        };
        let application = product::Application {
            narrowed: narrowed(&before, &after, kept(site, &after), &boundary),
            ..application_of(site, before, &after)
        };
        product::check(&application, 50_000_000, 1_000_000_000) == product::Verdict::Proved
    };
    assert!(checked(SITE, byte(6), None));
    assert!(checked(SITE, byte(6), Some(8)));
    assert!(!checked(SITE, byte(6), Some(9)));
    assert!(!checked(SITE, byte(7), None));
    assert!(!checked(SITE, low(6, Expr::number(0xf)), None));
    assert!(!checked("test", byte(6), None));
}

#[test]
fn a_copy_of_a_narrow_parameter_is_the_parameter_as_its_type_has_it() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let ty = vlk_types::types::CType::Named("uint8_t".to_owned());
    let function = |passed: Expr| {
        let mut ir = returning(passed);
        ir.declaration
            .params
            .push(vlk_types::types::Param::new(6, "a", ty.clone()));
        ir
    };
    let low = |bits| Expr::unfolded(BinOp::And, Expr::reg(6, 64), Expr::number(bits));
    let verdict = |site, copy: Expr| {
        let application = application_of(site, function(copy), &function(Expr::reg(6, 64)));
        product::check(&application, 50_000_000, 1_000_000_000)
    };
    let site = "passes::parameters::fold_parameter_copies";
    assert_eq!(verdict(site, low(0xff)), product::Verdict::Proved);
    assert_ne!(verdict(site, low(0x7f)), product::Verdict::Proved);
    assert_ne!(verdict("test", low(0xff)), product::Verdict::Proved);
}

#[test]
fn a_factor_set_before_a_loop_is_known_in_it() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let block = |start, stmts| vlk_ir::ir::Block { start, stmts };
    let dividend = || Expr::reg(0, 32);
    let function = |factor: u64, quotient: Vec<Stmt>| {
        let next = Stmt::brif(
            vlk_ir::ir::Cond::Hi,
            Expr::reg(0, 64),
            Expr::number(9),
            0x20,
        );
        let mut ir = FunctionIr::single_block(vlk_base::target::Isa::X86_64, Vec::new());
        *ir.code.blocks = vec![
            block(0x10, vec![assign(9, 64, Expr::number(factor))]),
            block(0x20, [quotient, vec![next]].concat()),
            block(0x30, vec![Stmt::ret(Expr::reg(0, 64))]),
        ];
        ir
    };
    let product = || Expr::unfolded(BinOp::Mul, dividend(), Expr::reg(9, 64));
    let shifted = || Expr::unfolded(BinOp::Shr, Expr::reg(6, 64), Expr::number(45));
    let before = |factor| {
        function(
            factor,
            vec![assign(6, 64, product()), assign(0, 64, shifted())],
        )
    };
    let after = |factor| {
        let divided = Expr::unfolded(BinOp::DivU, dividend(), Expr::number(10_000));
        function(
            factor,
            vec![assign(6, 64, product()), assign(0, 64, divided)],
        )
    };
    let checked = |factor| {
        let application = whole_application(before(factor), &after(factor));
        product::check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(checked(0xd1b7_1759), product::Verdict::Proved);
    assert_ne!(checked(0xd1b7_1700), product::Verdict::Proved);
}

/// Each statement gives the value it gave, and the function reads the place twice.
#[test]
fn a_load_copied_to_where_its_value_is_used_goes_to_the_whole_check() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let read = || list_load(Expr::reg(7, 64), 8);
    let function = |second: Expr| {
        let sum = Expr::unfolded(BinOp::Add, Expr::reg(0x1100, 64), second);
        let mut ir = FunctionIr::single_block(
            vlk_base::target::Isa::X86_64,
            vec![assign(0x1100, 64, read()), Stmt::ret(sum)],
        );
        ir.addr = 0x40;
        ir
    };
    let once = function(Expr::reg(0x1100, 64));
    let checked = |after: &FunctionIr| {
        let _serial = SERIAL.lock().expect("serial validation tests");
        begin("test", |_| true);
        applied("test", 0, once.clone(), after, &Default::default());
        !take().unchecked.is_empty()
    };
    assert!(checked(&function(read())));
    assert!(!checked(&function(Expr::unfolded(
        BinOp::Or,
        Expr::reg(0x1100, 64),
        Expr::number(0)
    ))));
    let application = whole_application(once.clone(), &function(read()));
    let verdict = product::check(&application, 50_000_000, 1_000_000_000);
    assert!(
        matches!(verdict, product::Verdict::NotProved { .. }),
        "{verdict:?}"
    );
}
