use super::*;
use crate::smt::raw_bin;
use vlk_ir::ir::RegRef;

#[test]
fn horn_clauses_relate_unmodeled_applications_by_their_arguments() {
    let mut script = Script::default();
    script.declare("x", BITS);
    script.declare("y", BITS);
    let op = Operation::Crc32 {
        castagnoli: false,
        bits: 8,
    };
    let a = script.function(op, &["x".to_owned()]);
    let b = script.function(op, &["y".to_owned()]);
    let (query, _) = script.query(&format!("(distinct {a} {b})"));
    assert!(query.contains("(declare-fun op1_Crc32"), "{query}");
    let (clause, ..) = script.clause("true", &format!("(= {a} {b})"));
    assert!(!clause.contains("op1_"), "{clause}");
    assert!(
        clause.contains(&format!("(=> (and true (= y x)) (= {b} {a}))")),
        "{clause}"
    );
}

fn assign(index: u16, width: u8, value: Expr) -> Stmt {
    Stmt::Assign {
        at: None,
        dest: RegRef { index, width },
        value,
    }
}

fn answer(prefix: &[Stmt], before: &Stmt, after: &Stmt) -> Option<Answer> {
    let _serial = SERIAL.lock().expect("serial validation tests");
    begin("test");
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
    let [before, after] = sides.map(|(value, returned)| {
        vec![
            assign(1, 64, value),
            Stmt::Ret {
                at: None,
                value: returned,
            },
        ]
    });
    whole_verdict(isa, false, [before, after])
}

/// The whole-function verdict on rewriting a function of one block of
/// `isa` with the statements of the first side to the second's.
fn whole_verdict(
    isa: vlk_base::target::Isa,
    big_endian: bool,
    sides: [Vec<Stmt>; 2],
) -> product::Verdict {
    let [before, after] = sides.map(|stmts| {
        let blocks = vec![vlk_ir::ir::Block { start: 0, stmts }];
        if divisions_fault(isa) {
            blocks
        } else {
            zero_divisors(blocks, isa)
        }
    });
    product::check(
        &product::Application {
            site: "test",
            tag: String::new(),
            index: Default::default(),
            before,
            after,
            unmodeled: None,
            result_narrowed: false,
            frame_disputed: false,
            landing_pads: Vec::new(),
            separated: None,
            narrow_stack: None,
            big_endian,
            stack_entries: Default::default(),
            private_frame: None,
            frame_addresses: Default::default(),
            frames: None,
            convention: vlk_types::types::Convention::SysV,
            entry_alignment: None,
            returned: Some(64),
            narrow_results: BTreeSet::new(),
            without_result_address: BTreeSet::new(),
            scratch_reads: BTreeMap::new(),
            narrow_registers: BTreeSet::new(),
            entry_pairs: BTreeMap::new(),
            entry_halves: BTreeMap::new(),
            entry_extensions: BTreeMap::new(),
            result_extensions: Default::default(),
            constant_reads: BTreeMap::new(),
            loaded: Vec::new(),
            unset_on_entry: BTreeSet::new(),
            spills: None,
            unreached: BTreeSet::new(),
        },
        50_000_000,
        1_000_000_000,
    )
}

#[test]
fn memory_of_either_byte_order_is_checked() {
    use vlk_base::target::Isa;
    if !crate::smt::z3_available("rewrite validation") {
        return;
    }
    let r = |index| Expr::reg(index, 64);
    let load = |offset, width, signed| Expr::Load {
        addr: Box::new(raw_bin(BinOp::Add, r(0), Expr::Const(offset))),
        width,
        signed,
    };
    let ret = |value| Stmt::Ret { at: None, value };
    let store = Stmt::Store {
        at: None,
        addr: r(0),
        value: r(1),
        width: 4,
    };
    let byte = |shift| {
        raw_bin(
            BinOp::And,
            raw_bin(BinOp::Shr, r(1), Expr::Const(shift)),
            Expr::Const(0xff),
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
                        ret(raw_bin(BinOp::And, r(1), Expr::Const(0xffff_ffff))),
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
                            value: Box::new(raw_bin(
                                BinOp::Or,
                                raw_bin(BinOp::Shl, byte(shift), Expr::Const(8)),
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
    if !crate::smt::z3_available("rewrite validation") {
        return;
    }
    let proved = |verdict| matches!(verdict, product::Verdict::Proved);
    let refuted = |verdict| matches!(verdict, product::Verdict::NotProved { .. });
    let r = |index| Expr::reg(index, 64);
    let division = |op| raw_bin(op, r(0), r(2));
    let when_zero = |value, op| Expr::Select {
        cond: Cond::Eq,
        lhs: Box::new(r(2)),
        rhs: Box::new(Expr::Const(0)),
        then: Box::new(value),
        els: Box::new(division(op)),
    };
    // On x86 a zero divisor faults, and nothing after it is compared...
    assert!(proved(verdict_on(
        Isa::X86_64,
        division(BinOp::DivU),
        when_zero(Expr::Const(7), BinOp::DivU)
    )));
    // ...but elsewhere the quotient and remainder are values.
    for (isa, quotient) in [(Isa::AArch64, 0), (Isa::Arm32, 0), (Isa::RiscV64, u64::MAX)] {
        for op in [BinOp::DivU, BinOp::DivS] {
            assert!(
                proved(verdict_on(
                    isa,
                    division(op),
                    when_zero(Expr::Const(quotient), op)
                )),
                "{isa:?} {op:?}"
            );
            assert!(
                refuted(verdict_on(isa, division(op), when_zero(Expr::Const(7), op))),
                "{isa:?} {op:?}"
            );
        }
        for op in [BinOp::ModU, BinOp::ModS] {
            assert!(
                proved(verdict_on(isa, division(op), when_zero(r(0), op))),
                "{isa:?} {op:?}"
            );
            assert!(
                refuted(verdict_on(isa, division(op), when_zero(Expr::Const(0), op))),
                "{isa:?} {op:?}"
            );
        }
    }
    // MIPS and PowerPC leave the result undefined, so any value refines it,
    // but the function goes on past it: what follows is compared.
    for isa in [Isa::Mips32, Isa::Mips64, Isa::PowerPc] {
        assert!(proved(verdict_on(
            isa,
            division(BinOp::DivU),
            when_zero(Expr::Const(7), BinOp::DivU)
        )));
    }
    let exploited = Expr::Select {
        cond: Cond::Eq,
        lhs: Box::new(r(2)),
        rhs: Box::new(Expr::Const(0)),
        then: Box::new(Expr::Const(5)),
        els: Box::new(r(2)),
    };
    for (isa, kept) in [
        (Isa::X86_64, true),
        (Isa::Mips32, false),
        (Isa::Mips64, false),
        (Isa::PowerPc, false),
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
    // A division by a constant other than zero is left as it is.
    let mut by_three = raw_bin(BinOp::DivU, r(0), Expr::Const(3));
    guard_divisions(&mut by_three, Isa::AArch64);
    assert_eq!(by_three, raw_bin(BinOp::DivU, r(0), Expr::Const(3)));
}

#[test]
fn a_quotient_recovered_from_a_reciprocal_is_proved() {
    if !crate::smt::z3_available("rewrite validation") {
        return;
    }
    // udiv3: the low word times 0xaaaaaaab, shifted right by 33.
    let word = || raw_bin(BinOp::And, Expr::reg(0, 64), Expr::Const(0xffff_ffff));
    let product = raw_bin(BinOp::Mul, word(), Expr::Const(0xaaaa_aaab));
    let scaled = raw_bin(BinOp::Shr, product, Expr::Const(33));
    let quotient = |divisor| raw_bin(BinOp::DivU, word(), Expr::Const(divisor));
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
    if !crate::smt::z3_available("rewrite validation") {
        return;
    }
    let r = |index| Expr::reg(index, 64);
    let sum = |index, k| raw_bin(BinOp::Add, r(index), Expr::Const(k));
    assert!(refuted(answer(
        &[],
        &assign(1, 64, sum(0, 1)),
        &assign(1, 64, sum(0, 2))
    )));
    // A constant the block assigned before the statement is known...
    let five = assign(3, 64, Expr::Const(5));
    assert_eq!(
        answer(
            std::slice::from_ref(&five),
            &assign(4, 64, sum(3, 1)),
            &assign(4, 64, Expr::Const(6))
        ),
        Some(Answer::Proved)
    );
    // ...until something the block does not model may change it.
    let unknown = Stmt::Unsupported {
        at: None,
        text: String::new(),
        writes: None,
    };
    assert!(refuted(answer(
        &[five, unknown],
        &assign(4, 64, sum(3, 1)),
        &assign(4, 64, Expr::Const(6))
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
            raw_bin(BinOp::Mul, raw_bin(BinOp::DivU, r(0), r(2)), Expr::Const(0))
        ),
        &assign(1, 64, Expr::Const(0))
    )));
    let store = Stmt::Store {
        at: None,
        addr: r(0),
        value: r(1),
        width: 8,
    };
    let load = Expr::Load {
        addr: Box::new(r(0)),
        width: 8,
        signed: false,
    };
    assert_eq!(
        answer(&[store], &assign(2, 64, load), &assign(2, 64, r(1))),
        Some(Answer::Proved)
    );
    // A branch keeps the truth of its condition, not its operands.
    let branch = |cond, lhs, rhs| Stmt::Brif {
        at: None,
        cond,
        lhs,
        rhs,
        target: 0x10,
    };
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
    begin("test");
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
        stmts: vec![assign(0, 64, Expr::Const(start))],
    };
    let mut before = FunctionIr::single_block(vlk_base::target::Isa::X86_64, Vec::new());
    before.blocks = vec![block(0x10), block(0x20), block(0x30)];
    let mut ir = before.clone();
    ir.blocks = vec![block(0x10), block(0x30), block(0x20)];
    begin("test");
    applied(
        "test",
        0,
        before,
        &ir,
        &vlk_analysis::passes::Callees::default(),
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
    let _serial = SERIAL.lock().expect("serial validation tests");
    let taken = std::sync::Arc::new(Mutex::new(Vec::new()));
    let sink = std::sync::Arc::clone(&taken);
    revisit(
        "test",
        BTreeSet::from([key_of(&before, 0)]),
        move |application| {
            sink.lock().expect("applications").push(application);
        },
    );
    applied(
        "test",
        0,
        before,
        after,
        &vlk_analysis::passes::Callees::default(),
    );
    take();
    let mut taken = taken.lock().expect("applications");
    assert_eq!(taken.len(), 1, "the application goes to the whole check");
    taken.pop().expect("one application")
}

fn returning(value: Expr) -> FunctionIr {
    FunctionIr::single_block(
        vlk_base::target::Isa::X86_64,
        vec![Stmt::Ret { at: None, value }],
    )
}

#[test]
fn the_original_side_keeps_the_function_it_was_given() {
    let before = returning(Expr::reg(0, 64));
    let mut after = returning(Expr::reg(0, 32));
    after.ret_type = vlk_types::types::CType::U32;
    after.entry_extensions.insert(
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
    assert!(application.result_narrowed);
    assert_eq!(
        application.assumptions(),
        ["the narrower return type keeps the whole result"]
    );
    assert!(matches!(
        product::check(&application, 50_000_000, 1_000_000_000),
        product::Verdict::Unchecked(_)
    ));

    let mut win64 = before.clone();
    win64.convention = vlk_types::types::Convention::Win64;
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
    before.params.push(vlk_types::types::Param {
        index: pair,
        name: "a".to_owned(),
        ty: vlk_types::types::CType::U64,
    });
    let mut after = before.clone();
    after.params.clear();
    after.blocks[0].stmts[0] = Stmt::Ret {
        at: None,
        value: raw_bin(
            BinOp::Or,
            raw_bin(BinOp::Shl, Expr::reg(1, 64), Expr::Const(32)),
            raw_bin(BinOp::And, Expr::reg(0, 64), Expr::Const(0xffff_ffff)),
        ),
    };
    let application = whole_application(before, &after);
    assert_eq!(application.unmodeled, None);
    assert_eq!(application.entry_pairs.get(&pair), Some(&(0, 1)));
}

#[test]
fn a_changed_result_alone_goes_to_the_whole_check() {
    let _serial = SERIAL.lock().expect("serial validation tests");
    let before = returning(Expr::reg(0, 64));
    let mut after = before.clone();
    after.ret_type = vlk_types::types::CType::Void;
    begin("test");
    applied(
        "test",
        0,
        before,
        &after,
        &vlk_analysis::passes::Callees::default(),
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
    if !crate::smt::z3_available("kept statement replies") {
        return;
    }
    let _serial = SERIAL.lock().expect("serial validation tests");
    let x = Expr::reg(0, 64);
    let doubled = raw_bin(BinOp::Add, x.clone(), x.clone());
    let shifted = raw_bin(BinOp::Shl, x.clone(), Expr::Const(1));
    let tripled = raw_bin(BinOp::Mul, x, Expr::Const(3));
    begin("test");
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
    let mut blocks = vec![vlk_ir::ir::Block {
        start: 0,
        stmts: replaced,
    }];
    vlk_ir::ir::va_list::expand(&mut blocks, false);
    let replaced = blocks.pop().expect("one block").stmts;
    whole_verdict(vlk_base::target::Isa::X86_64, false, [original, replaced])
}

fn list_field(by: u64) -> Expr {
    raw_bin(BinOp::Add, Expr::reg(7, 64), Expr::Const(by))
}

fn list_load(addr: Expr, width: u8) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width,
        signed: false,
    }
}

fn list_store(addr: Expr, value: Expr, width: u8) -> Stmt {
    Stmt::Store {
        at: None,
        addr,
        value,
        width,
    }
}

#[test]
fn va_arg_proves_only_with_the_class_and_the_width_it_reads() {
    if !crate::smt::z3_available("va_arg validation") {
        return;
    }
    use vlk_ir::ir::va_list::{Arg, Layout};
    let count = Expr::reg(vlk_ir::ir::VARIABLE_BASE + 1, 32);
    let in_registers = |then: Expr, els: Expr| Expr::Select {
        cond: Cond::Ls,
        lhs: Box::new(count.clone()),
        rhs: Box::new(Expr::Const(40)),
        then: Box::new(then),
        els: Box::new(els),
    };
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
                    raw_bin(BinOp::Add, list_load(list_field(16), 8), count.clone()),
                    stack.clone(),
                ),
                4,
            ),
        ),
        list_store(
            list_field(8),
            in_registers(stack.clone(), raw_bin(BinOp::Add, stack, Expr::Const(8))),
            8,
        ),
        list_store(
            Expr::reg(7, 64),
            in_registers(
                raw_bin(BinOp::Add, count.clone(), Expr::Const(8)),
                count.clone(),
            ),
            4,
        ),
        Stmt::Ret {
            at: None,
            value: Expr::reg(vlk_ir::ir::VARIABLE_BASE + 9, 32),
        },
    ];
    let check = |float, width| {
        va_list_verdict(
            original.clone(),
            vec![
                Stmt::Machine {
                    at: None,
                    instruction: vlk_ir::ir::MachineInstruction::VaArg(Arg {
                        layout: Layout::SysV,
                        float,
                        width,
                        signed: false,
                    }),
                    inputs: vec![Expr::reg(7, 64)],
                    outputs: vec![RegRef {
                        index: vlk_ir::ir::VARIABLE_BASE + 9,
                        width: 32,
                    }],
                },
                Stmt::Ret {
                    at: None,
                    value: Expr::reg(vlk_ir::ir::VARIABLE_BASE + 9, 32),
                },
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
fn va_start_proves_only_with_the_named_count_it_stores() {
    if !crate::smt::z3_available("va_start validation") {
        return;
    }
    use vlk_ir::ir::va_list::{Layout, Start};
    let area = Expr::reg(vlk_ir::ir::VARIABLE_BASE + 1, 64);
    let incoming = Expr::reg(vlk_ir::ir::VARIABLE_BASE + 2, 64);
    let done = Stmt::Ret {
        at: None,
        value: Expr::Const(0),
    };
    // One named integer and no named floating-point parameter.
    let original = vec![
        list_store(Expr::reg(7, 64), Expr::Const(8), 4),
        list_store(list_field(4), Expr::Const(48), 4),
        list_store(list_field(8), incoming.clone(), 8),
        list_store(list_field(16), area.clone(), 8),
        done.clone(),
    ];
    let check = |named, named_floats| {
        va_list_verdict(
            original.clone(),
            vec![
                Stmt::Machine {
                    at: None,
                    instruction: vlk_ir::ir::MachineInstruction::VaStart(Start {
                        layout: Layout::SysV,
                        named,
                        named_floats,
                        first: 6,
                        floats: 0,
                        guarded: false,
                    }),
                    inputs: vec![Expr::reg(7, 64), incoming.clone(), area.clone()],
                    outputs: Vec::new(),
                },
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
    use vlk_analysis::passes::Step;
    let _serial = SERIAL.lock().expect("serial validation tests");
    let function = |value: u64| {
        let mut ir = FunctionIr::single_block(
            vlk_base::target::Isa::X86_64,
            vec![
                assign(1, 64, Expr::Const(value)),
                Stmt::Ret {
                    at: None,
                    value: Expr::reg(1, 64),
                },
            ],
        );
        ir.addr = 0x40;
        ir
    };
    let step = |site, before, after| Step {
        site,
        before: function(before),
        after: function(after),
    };
    begin("test");
    let mut analyzed = function(0);
    analyzed.blocks[0]
        .stmts
        .insert(0, assign(2, 64, Expr::reg(2, 64)));
    vlk_analysis::passes::pipeline(0x40, || {
        vlk_analysis::passes::copies::drop_self_copies(&mut analyzed);
    });
    // The third step does not start where the second ended: something between them
    // rewrote the function without reporting it.
    vlk_analysis::passes::printed(
        0x40,
        &[
            step("passes::copies::drop_self_copies", 0, 1),
            step("passes::signature::standard_main", 1, 2),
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
        BTreeSet::from([at(0), at(2), at(3)]),
        "{:?}",
        recorded.skipped
    );
    assert!(recorded.skipped.contains_key(&(
        "passes::signature::standard_main",
        "the parameters' relation to the entry state is not stated".to_owned()
    )));
    assert!(recorded.skipped.contains_key(&(
        vlk_analysis::passes::UNREPORTED,
        "rewritten to print outside a reported pass".to_owned()
    )));
}
